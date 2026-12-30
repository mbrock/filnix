(** Two files call the C library's abs. The linker keeps one copy
    of its thunk, but each caller retains its own return address. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Layout Regs Amd64Flow Amd64File Amd64Word Amd64Machine
  Amd64ProcedureLoop Amd64Compiled Amd64AuditCompiler Gimso SelectCrossEdge FunctionImage.
From Backend Require ImageBinding.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Source.
Import IRNotation.
Definition first := ir_fn{ "export" "first"(W %"x") -> (RClass W) {
  @"start": call %"y" : W = $"abs"(W %"x") => ret %"y"
} }.
Definition second := ir_fn{ "export" "second"(W %"x") -> (RClass W) {
  @"start": call %"y" : W = $"abs"(W %"x") => ret %"y"
} }.
End Source.
Definition md (side : bool) := [IFunc (if side then Source.first else Source.second)].
Definition groups side := match force_pieces (module_code_allocated (md side)) with
  | Some out => out | None => [] end.
Definition listing (side : bool) := if side then ltac:(let v := eval vm_compute in (output_lines (groups true)) in exact v)
  else ltac:(let v := eval vm_compute in (output_lines (groups false)) in exact v).
Definition thunks := Eval vm_compute in Abi.lower_thunks (Abi.module_symbols (md true)) (md true).
Definition body := Eval vm_compute in firstn 64 (skipn 125 (listing true)).
Definition symbol := "pizlonatedFI135_abs".
Definition a : Fin.t 2 := Fin.F1.
Definition b : Fin.t 2 := Fin.FS Fin.F1.
Definition side (i : Fin.t 2) := if Fin.eq_dec i a then true else false.
Lemma either (i : Fin.t 2) : i = a \/ i = b.
Proof.
  refine (Fin.caseS' i (fun j => j = a \/ j = b) (or_introl eq_refl) _).
  intro k. right. refine (Fin.caseS' k (fun j => Fin.FS j = b) eq_refl _). apply Fin.case0.
Qed.
Definition shared p := (125 <=? p)%nat && (p <? 189)%nat.
Definition pc i p := (if side i && negb (shared p) then 2000 else 1000) + Z.of_nat p.
Definition symbols i s := match label_pc (listing (side i)) s with
  | Some p => Some (pc i p) | None => Some 5000 end.
Definition runtime i := mkLinkage (symbols i) (fun _ _ => None) no_stops.
Definition index i x := find (fun p => pc i p =? x) (seq 0 191).
Lemma length_code i : List.length (listing (side i)) = 191%nat.
Proof. destruct (either i) as [->| ->]; reflexivity. Qed.
Lemma own i p : (p < 191)%nat -> index i (pc i p) = Some p.
Proof.
  intro Bound. assert (All : forallb (fun j => match index i (pc i j) with
    | Some k => Nat.eqb k j | None => false end) (seq 0 191) = true)
    by (destruct (either i) as [->| ->]; vm_compute; reflexivity).
  apply forallb_forall with (x:=p) in All; [|rewrite in_seq; lia].
  destruct (index _ _) as [k|]; [apply Nat.eqb_eq in All; now subst|discriminate].
Qed.
Definition addresses_for i : addresses (runtime i) (listing (side i)).
Proof.
  refine (exact_addresses _ _ (pc i) (index i) _ _ (fun _ => None) _ _).
  - intros p. rewrite length_code. unfold pc. change (size_modulus S64) with 18446744073709551616.
    destruct (_ && _); lia.
  - intros x p. rewrite length_code. split.
    + intro H. apply find_some in H. rewrite in_seq,Z.eqb_eq in H. intuition lia.
    + intros [Bound <-]. now apply own.
  - discriminate.
  - intros s p At. change (symbols i s = Some (pc i p)). unfold symbols. now rewrite At.
Defined.
Definition files i := File (md (side i)) _ (runtime i) (addresses_for i)
  (mkGenv (md (side i)) [] (fun _ _ => None)) (fun _ => None).
Definition locate x := match index b x with
  | Some p => Some (b,p) | None => option_map (fun p => (a,p)) (index a x) end.
Definition units (_ : Fin.t 2) := O.

Lemma emitted i : weak_body files i symbol 125 body.
Proof.
  let ts := eval cbv in thunks in lazymatch ts with Some [?t] =>
    exists t,(firstn 119 (listing (side i))),(skipn 190 (listing (side i))),6%nat end.
  destruct (either i) as [->| ->]; vm_compute; repeat split; auto 6.
Qed.

Lemma weak i s p : weak_entry files i s p -> s = symbol /\ p = 125%nat.
Proof.
  intros [Member [_ At]]. assert (Only : forall l, In l (code (files i)) ->
    match l with Dir (DWeak (LSym n)) => String.eqb n symbol | _ => true end = true).
  { apply forallb_forall. destruct (either i) as [->| ->]; vm_compute; reflexivity. }
  specialize (Only _ Member). apply String.eqb_eq in Only. subst s.
  destruct (either i) as [->| ->]; vm_compute in At; now injection At as <-.
Qed.
Lemma library i s j p : ~ overrides files units i s j p.
Proof.
  intros (_ & _ & (q & Weak) & Global & _). destruct (weak _ _ _ Weak) as [-> _].
  assert (Only : forall l, In l (code (files j)) ->
    match l with Dir (DGlobl (LSym n)) => negb (String.eqb n symbol) | _ => true end = true).
  { apply forallb_forall. destruct (either j) as [->| ->]; vm_compute; reflexivity. }
  specialize (Only _ Global). discriminate.
Qed.

Lemma both p : shared p = true -> pc a p = pc b p.
Proof. intro H. unfold pc. now rewrite H. Qed.

Lemma operands : Forall (fun l => match l with
  | Ins _ _ args => Forall (same_operand files locate symbols a b) args
  | _ => True end) body.
Proof.
  unfold body. repeat (apply Forall_cons; [cbn beta iota; repeat (apply Forall_cons; [|]); try apply Forall_nil|]);
    try apply Forall_nil.
  all: try exact I.
  all: first [match goal with |- same_operand _ _ _ _ _ (OSym (ELit (LSym ?s))) =>
      let t := eval vm_compute in (label_pc (listing true) s) in
      lazymatch t with Some ?p => exists p,p; vm_compute; auto end end |
    exists 5000; repeat split; try (left; vm_compute; reflexivity); reflexivity].
Qed.

Lemma shared_line p : shared p = true -> folded files locate units symbols a p b p.
Proof.
  intro H. unfold shared in H. rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt in H.
  exists symbol,125%nat,125%nat,body,(p-125)%nat.
  split; [discriminate|]. split; [reflexivity|]. split; [apply library|].
  split; [apply emitted|]. split; [apply emitted|]. split; [lia|]. split; [lia|].
  change (List.length body) with 64%nat. split; [lia|]. split.
  - intros k Bound. split; [apply both; unfold shared; rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt; lia|].
    intros _. change (locate (pc a (125+k)%nat) = Some (b,(125+k)%nat)).
    rewrite both by (unfold shared; rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt; lia).
    unfold locate. now rewrite own by lia.
  - split.
    + assert (No : forall l, In l body -> match l with
        | Ins "call" None [OSym _] => false | _ => true end = true).
      { apply forallb_forall. reflexivity. }
      intros l s Member. specialize (No _ Member). unfold helper_form.
      destruct l as [| |op suf args|]; try discriminate.
      repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
        try discriminate; auto.
    + intros op suf args Member. exact (proj1 (Forall_forall _ _) operands _ Member).
Qed.

Lemma layout : placed files locate units symbols.
Proof.
  split.
  - intros x i p. unfold locate. destruct (index b x) as [q|] eqn:B.
    + intro Eq. injection Eq as <- <-. exact B.
    + destruct (index a x) as [q|] eqn:A; [|discriminate]. intro Eq. injection Eq as <- <-. exact A.
  - intros x i p At. apply Amd64File.located in At as [Bound <-].
    change (p < List.length (listing (side i)))%nat in Bound. rewrite length_code in Bound.
    change (address_of (addr (files i)) p) with (pc i p).
    destruct (either i) as [->| ->].
    + destruct (shared p) eqn:Same.
      * right. exists b,p. split; [|now apply shared_line]. rewrite both by assumption. unfold locate. now rewrite own.
      * left. unfold locate. rewrite own by assumption. destruct (index b (pc a p)) as [q|] eqn:B; [|reflexivity].
        apply find_some in B. rewrite in_seq,Z.eqb_eq in B. unfold pc in B.
        rewrite Same in B. change (side b) with false in B. change (side a) with true in B.
        cbn [andb negb] in B. lia.
    + left. unfold locate. now rewrite own.
Qed.

Example two_callers : placed files locate units symbols /\ image_linked files locate units symbols /\
  folded files locate units symbols a 125 b 125 /\ locate 5000 = None /\
  (forall i, symbol_address (rt (files i)) (getter_symbol "abs") = Some 5000) /\
  forall i, validated (program (files i)) /\ compiles_to_amd64 (program (files i)) (code (files i)).
Proof.
  split; [exact layout|]. split.
  - apply ImageBinding.preserve.
    + intros i s. right. split; [apply library|reflexivity].
    + intros i j s p q _ I J _ _. destruct (weak _ _ _ I) as [_ ->]. destruct (weak _ _ _ J) as [_ ->].
      change (pc i 125 = pc j 125). unfold pc. change (shared 125) with true.
      destruct (side i), (side j); reflexivity.
  - split; [apply shared_line; reflexivity|]. split; [reflexivity|]. split.
    + intro i. destruct (either i) as [->| ->]; reflexivity.
    + intro i. split; [destruct (either i) as [->| ->]; vm_compute; reflexivity|].
      exists (groups (side i)). destruct (either i) as [->| ->]; vm_compute; easy.
Qed.
