(** We run the ordinary contract checker first. When
    it refuses an allocating procedure, we try the
    [[validator]]'s combined ranges under the same
    allocation contract.

    We record the names and indices of the additional
    procedures that pass. A later refusal still stops
    the compiler from emitting any assembly. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Compile Amd64Labels
  Amd64AuditInterface Amd64AuditCompiler Amd64AuditCompilerExplain
  Amd64AuditSelected Amd64AuditContracts Amd64AuditAlloc Amd64AllocCursorEntry.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Trying another proof

    We retain an ordinary success and its original
    contract. A new success requires the control and
    floating point checks for the allocation helpers. *)

Definition result_fallback rounds md sy lines it piece :=
  match it,piece with
  | IFunc f,[code] =>
      if existsb calls_allocator code then
        match function_interface sy f with
        | Some spec =>
            if common_checks allocation_helpers rounds spec code &&
                result_entry rounds md (SelectedEntry f spec code lines)
            then Some (symbol spec) else None
        | None => None
        end
      else None
  | _,_ => None
  end.

Definition try_result rounds md sy lines item it piece
    : option entry_contract * option string + compiler_issue :=
  match piece_contract rounds md sy lines item it piece with
  | inl c => inl (c,None)
  | inr why =>
      match result_fallback rounds md sy lines it piece with
      | Some entry => inl (Some AllocationInputs,Some entry)
      | None => inr why
      end
  end.

Definition add_entry (c : option entry_contract)
    (tail : list (option entry_contract) + compiler_issue) :=
  match tail with
  | inl cs => inl (c :: cs)
  | inr why => inr why
  end.

Definition add_result (item : nat) (entry : option string) (extra : list (nat * string)) :=
  match entry with Some name => (item,name) :: extra | None => extra end.

Fixpoint scan_results rounds md sy lines item items outputs
    : (list (option entry_contract) + compiler_issue) * list (nat * string) :=
  match items,outputs with
  | [],_ => (inl [],[])
  | _::_,[] => (inr (MissingPiece item),[])
  | it::tail,piece::rest =>
      match try_result rounds md sy lines item it piece with
      | inr why => (inr why,[])
      | inl (c,entry) =>
          let '(answer,extra) := scan_results rounds md sy lines (S item) tail rest in
          (add_entry c answer,add_result item entry extra)
      end
  end.

Definition audit_results rounds md outputs :=
  let lines := output_lines outputs in
  if unique_labels lines then
    if existsb is_todo lines then (inr UnfinishedInstruction,[])
    else scan_results rounds md (module_symbols md) lines 0 md outputs
  else (inr RepeatedSymbol,[]).

(** ## Existing successes

    The second checker never changes a contract selected
    by the first one. A complete success of the original
    checker therefore yields an empty list of additions. *)

Lemma scanned_preserved rounds md sy lines item items outputs cs :
  scan_contracts rounds md sy lines item items outputs = inl cs ->
  scan_results rounds md sy lines item items outputs = (inl cs,[]).
Proof.
  revert outputs cs item. induction items as [|it tail IH]; intros outputs cs item.
  - intro Done. now injection Done as <-.
  - destruct outputs as [|piece rest]; [discriminate|].
    cbn [scan_contracts scan_results]. unfold try_result.
    destruct (piece_contract _ _ _ _ _ _ _) as [c|]; [|discriminate].
    destruct (scan_contracts _ _ _ _ _ _ _) as [more|] eqn:Right; [|discriminate].
    intro Done. injection Done as <-. now rewrite (IH _ _ _ Right).
Qed.

Theorem audited_preserved rounds md outputs cs :
  audit_contracts rounds md outputs = inl cs ->
  audit_results rounds md outputs = (inl cs,[]).
Proof.
  unfold audit_contracts, audit_results. cbv zeta.
  destruct (unique_labels _); [|discriminate].
  destruct (existsb _ _); [discriminate|]. apply scanned_preserved.
Qed.

(** ## Looking up a function

    After a complete success we can replay the choice
    at any index. The test compares the actual function
    and code at that position, including all earlier data
    items when it counts indices. *)

Lemma scanned_result rounds md sy lines item items outputs cs extra k f :
  scan_results rounds md sy lines item items outputs = (inl cs,extra) ->
  nth_error items k = Some (IFunc f) ->
  exists piece c marker,
    nth_error outputs k = Some piece /\ nth_error cs k = Some c /\
    try_result rounds md sy lines (item+k) (IFunc f) piece = inl (c,marker).
Proof.
  revert outputs cs extra item k. induction items as [|it tail IH]; intros outputs cs extra item k.
  - destruct k; discriminate.
  - destruct outputs as [|piece rest]; [discriminate|]. cbn [scan_results].
    destruct (try_result _ _ _ _ _ _ _) as [[c marker]|] eqn:Test; [|discriminate].
    destruct (scan_results _ _ _ _ _ _ _) as [[more|] later] eqn:Rest; [|discriminate].
    intro Pass. injection Pass as <- <-. destruct k as [|k].
    + intro At. injection At as ->. exists piece,c,marker. rewrite Nat.add_0_r.
      exact (conj eq_refl (conj eq_refl Test)).
    + rewrite Nat.add_succ_r. exact (IH _ _ _ _ k Rest).
Qed.

(** Even on refusal, each extra entry in the report
    passed the new test after the ordinary one refused
    it. This lets a caller distinguish partial progress
    from permission to emit the whole file. *)

Lemma scanned_extra rounds md sy lines item items outputs answer extra i entry :
  scan_results rounds md sy lines item items outputs = (answer,extra) ->
  In (i,entry) extra ->
  exists k it piece,
    i = item + k /\ nth_error items k = Some it /\ nth_error outputs k = Some piece /\
    (exists why, piece_contract rounds md sy lines i it piece = inr why) /\
    result_fallback rounds md sy lines it piece = Some entry.
Proof.
  revert outputs answer extra item. induction items as [|it tail IH]; intros outputs answer extra item.
  - intro Done. injection Done as <- <-. contradiction.
  - destruct outputs as [|piece rest]; [intro Done; injection Done as <- <-; contradiction|].
    cbn [scan_results].
    destruct (try_result _ _ _ _ _ _ _) as [[c marker]|] eqn:Test;
      [|intro Done; injection Done as <- <-; contradiction].
    destruct (scan_results _ _ _ _ _ _ _) as [more later] eqn:Rest.
    intro Done. injection Done as <- <-.
    assert (Tail : In (i,entry) later -> exists k it0 piece0,
      i = item + k /\ nth_error (it::tail) k = Some it0 /\
      nth_error (piece::rest) k = Some piece0 /\
      (exists why, piece_contract rounds md sy lines i it0 piece0 = inr why) /\
      result_fallback rounds md sy lines it0 piece0 = Some entry).
    { intro Member. destruct (IH _ _ _ _ Rest Member) as (k & it0 & piece0 & Index & Found).
      exists (S k),it0,piece0. split; [lia|exact Found]. }
    destruct marker as [name|]; [|exact Tail]. intros [Same|Later]; [|exact (Tail Later)].
    injection Same as -> ->. exists 0,it,piece. split; [lia|].
    split; [reflexivity|]. split; [reflexivity|].
    unfold try_result in Test. destruct (piece_contract _ _ _ _ _ _ _) as [|why] eqn:Basic;
      [discriminate|].
    destruct (result_fallback _ _ _ _ _ _) as [name|]; [|discriminate].
    injection Test as <- ->. split; [now exists why|reflexivity].
Qed.
