(** The caller jumps to a thunk in its own file. We check the code at
    that label and the epilogue independently. The fast path jumps over
    the generic adapter between them. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64ProcedureLoop Amd64AuditCompiler Amd64Compiled
  Amd64File Amd64Machine Amd64Word Amd64Procedure Amd64LoopGuard Gimso SelectDriver SelectWindows SelectImportSegment SelectRep.
From Backend Require SelectMemoryALU SelectPacket SelectResult SelectStubGetter SelectStubRun SelectImport
  SelectThunkExit SelectCold SelectRuntime SelectRoutes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** To check that no proof starts inside a thunk, we can ask about
    each machine instruction in turn. That makes us compute the same
    return addresses for every instruction. Instead we compute the
    addresses once and check each against the whole interval. *)
Definition clear_span os md pc size :=
  let stop := (pc + size)%nat in
  forallb (fun x => forallb (fun j => (j <? pc)%nat || (stop <=? j)%nat)
    (start os x :: resumes os md x)) (items md).

Lemma clear_span_eq os md pc size : clear_span os md pc size =
  forallb (fun j => negb (cuts os md j)) (seq pc size).
Proof.
  unfold clear_span. apply eq_true_iff_eq. rewrite !forallb_forall. split.
  - intros All j J. apply in_seq in J. apply negb_true_iff. destruct (cuts os md j) eqn:Cut; [|reflexivity].
    unfold cuts in Cut. apply existsb_exists in Cut as (x & X & Hit).
    apply existsb_exists in Hit as (k & K & Eq). apply Nat.eqb_eq in Eq.
    specialize (All x X). apply forallb_forall with (x:=k) in All; [|exact K].
    rewrite orb_true_iff,Nat.ltb_lt,Nat.leb_le in All. lia.
  - intros All x X. apply forallb_forall. intros j J. rewrite orb_true_iff,Nat.ltb_lt,Nat.leb_le.
    destruct (in_dec Nat.eq_dec j (seq pc size)) as [Inside|Away].
    + specialize (All j Inside). rewrite (cut_member os md x j X ltac:(destruct J; [left; now symmetry|now right])) in All. discriminate.
    + assert (~ (pc <= j < pc + size)%nat) by (intro H; apply Away; now apply in_seq). lia.
Qed.

From Backend Require Import SelectLayout Amd64Survives Amd64StaticUsesLines.
Local Open Scope nat_scope.

(** The compiler puts the thunks after the module items. We can skip
    the search for return addresses if the first line of the thunk
    lies past the end of every function body. Each nonempty piece
    starts with the function's entry, which carries its whole plan. *)
Definition body_end os x := List.length (head os (index x) (fn x) (lowered x) (context x)) +
  List.length (reblocks_lines_acc (context x) (allocated_blocks (lowered x)) []).

Definition item_end os md := fold_right Nat.max 0 (map (fun piece => match piece with
  | Some (x :: _) => body_end os x | _ => 0 end) (pieces md)).

(** Even if the supplied output came from another module, both
    calculations use the same offset for the start of each function. *)
Lemma end_bound os md x : In x (items md) -> finish os x <= item_end os md.
Proof.
  intro X. apply item_origin in X as (i & f & p & r & At & Plain & Plan & Ctx & Member).
  eapply Nat.le_trans; [exact (proj2 (proj1 (function_partition os i f p r) x Member))|].
  assert (Here : In (Some (function_items i f p r)) (pieces md)).
  { unfold pieces. apply numbered_in. exists i,(IFunc f). split; [exact At|]. left.
    cbn [items_of Nat.add]. now rewrite Plain,Plan,Ctx. }
  unfold item_end. generalize (pieces md) Here. intros xs H. induction xs as [|y ys IH]; [contradiction|].
  cbn [map fold_right]. destruct H as [->|H]; [apply Nat.le_max_l|apply Nat.le_trans with (2:=Nat.le_max_r _ _); auto].
Qed.

(** Each function fits in its own output piece, including its private
    entry. The compiler appends the thunk piece after these pieces. *)
Lemma emitted_end os md : force_pieces (module_code_allocated md) = Some os ->
  item_end os md <= file_offset os (List.length md).
Proof.
  intro Built. unfold item_end. assert (Each : forall part, In part (pieces md) ->
    match part with Some (x :: _) => body_end os x | _ => 0 end <= file_offset os (List.length md)).
  { intros part H. apply numbered_in in H as (i & it & At & [<-|[]]).
    assert (Len : i < List.length md) by (apply nth_error_Some; congruence).
    destruct it as [f| | |]; try apply Nat.le_0_l. cbn [Nat.add items_of].
    destruct (setjmp_func f) eqn:Plain; [apply Nat.le_0_l|].
    destruct (Abi.lower_function _ _) as [p|] eqn:Plan; [|apply Nat.le_0_l].
    destruct (allocated_context _ _ _) as [r|] eqn:Ctx; [|apply Nat.le_0_l].
    apply Nat.le_trans with (file_offset os (S i)); [|now apply file_mono].
    destruct (function_piece _ _ _ _ Built At Plain) as (q & ls & P & Emit & Piece).
    rewrite Plan in P. injection P as <-. destruct (allocated_body_at _ _ _ _ Emit) as (s & tail & R & _ & Lines).
    rewrite Ctx in R. injection R as <-.
    change (List.length (head os i f p r) + List.length (reblocks_lines_acc r (allocated_blocks p) []) <= file_offset os (S i)).
    unfold head,file_offset. destruct (nth_error_split _ _ Piece) as (pre & post & -> & Eq). subst i.
    rewrite !firstn_app, firstn_all, (firstn_all2 pre) by lia. rewrite Nat.sub_diag, Nat.sub_succ_l by lia.
    rewrite Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. unfold output_lines. rewrite !concat_app.
    cbn [List.concat app]. rewrite Lines,!length_app. lia. }
  generalize (pieces md) Each. intros xs H. induction xs as [|x xs IH]; [apply Nat.le_0_l|].
  cbn [map fold_right]. apply Nat.max_lub; [apply H; now left|apply IH; intros; apply H; now right].
Qed.

(** A call at the end of an item can return to its upper endpoint.
    The shortcut therefore requires a strict inequality. *)
Definition shortcut os md pc := item_end os md <? pc.

Lemma shortcut_clear os md pc size : shortcut os md pc = true -> clear_span os md pc size = true.
Proof.
  unfold shortcut,clear_span. intro H. apply Nat.ltb_lt in H. apply forallb_forall. intros x X.
  pose proof (end_bound os _ _ X) as Bound. apply forallb_forall. intros j J. apply orb_true_iff. left. apply Nat.ltb_lt.
  destruct J as [<-|J]; [unfold finish in Bound; lia|pose proof (resume_bound os md x j J); lia].
Qed.

(** When a span lies earlier in the file, we still check every cut.
    All calls share the list of items, and each item supplies its
    starting address once for both the entry and the returns. *)
Definition shared_clear os md pc size :=
  let xs := items md in let code := output_lines os in
  let entry := fun target => existsb (fun x => match action x with
    | Entry | PrivateEntry => Nat.eqb target (start os x) | _ => false end) xs in
  let call := fun l => match local_call code l with
    | Some target => entry target || variadic_thunk md l | None => fast_indirect l end in
  let stop := pc + size in
  forallb (fun x => let first := start os x in
    forallb (fun j => (j <? pc) || (stop <=? j))
      (first :: numbered (fun p l => if call l then [S p] else []) first (emitted x))) xs.

Lemma shared_clear_eq os md pc size : shared_clear os md pc size = clear_span os md pc size.
Proof. reflexivity. Qed.

Definition quiet os md pc size := if shortcut os md pc then true else shared_clear os md pc size.

Lemma quiet_eq os md pc size : quiet os md pc size = clear_span os md pc size.
Proof.
  unfold quiet. rewrite shared_clear_eq. destruct (shortcut os md pc) eqn:H; [symmetry; now apply shortcut_clear|reflexivity].
Qed.

Definition span os md pc lines :=
  let size := List.length lines in
  if SelectMemoryALU.same_lines (firstn size (skipn pc (output_lines os))) lines
  then quiet os md pc size else false.

Definition thunk_spans os md name sig args :=
  let code := output_lines os in let target := entry_symbol (SigNumber sig) (name_text name) in
  let g := (".L" ++ target)%string in let out := (g ++ ".out")%string in
  match label_pc code target,label_pc code out with
  | Some entry,Some exit =>
    let setup := SelectStubRun.setup args name (g ++ ".fail")%string sig (g ++ ".generic")%string g in
    negb (variadic_thunk md (ins0 "call" [sym target])) && SelectStubGetter.external md code RefStrong name &&
    span os md entry (setup ++ [SelectImport.fast_line;ins0 "jmp" [sym out]]) &&
    span os md exit SelectThunkExit.epilogue
  | _,_ => false end.

Lemma span_spec os md pc lines : span os md pc lines = true -> straight md os pc lines.
Proof.
  unfold span. destruct (SelectMemoryALU.same_lines _ _) as [Same|]; [|discriminate].
  rewrite quiet_eq,clear_span_eq. intro Clear. split.
  - exact (SelectCold.subrows (pc:=0) (xs:=output_lines os) pc lines
      ltac:(intros k line At; exact At) Same).
  - intros j J. apply forallb_forall with (x:=j) in Clear; [now apply negb_true_iff|now apply in_seq].
Qed.

Lemma split_span md os pc left right : straight md os pc (left ++ right) ->
  straight md os pc left /\ straight md os (pc + List.length left) right.
Proof.
  intros [Here Quiet]. destruct (SelectRoutes.placed_split _ _ _ _ Here) as [A B]. rewrite length_app in Quiet.
  split; split; try assumption; intros; apply Quiet; lia.
Qed.

(** An external call returns through its thunk without entering another
    IR function in this file. Its caller needs no return cut. *)
Lemma not_entry md os pc : cuts os md pc = false -> entry_at os md pc = false.
Proof.
  intros Clear. apply not_true_iff_false. intro H. apply existsb_exists in H as (x & X & Eq).
  destruct (action x); try discriminate; apply Nat.eqb_eq in Eq;
    now rewrite (cut_member os md x pc X (or_introl Eq)) in Clear.
Qed.

Definition target n sig := entry_symbol (SigNumber sig) (name_text n).
Definition prefix_name n sig := (".L" ++ target n sig)%string.
Definition out n sig := (prefix_name n sig ++ ".out")%string.
Definition setup n sig args := let g := prefix_name n sig in
  SelectStubRun.setup args n (g ++ ".fail")%string sig (g ++ ".generic")%string g.

Lemma thunk_spec os md n sig args : thunk_spans os md n sig args = true ->
  SelectStubGetter.external md (output_lines os) RefStrong n = true /\ exists entry exit,
  label_pc (output_lines os) (target n sig) = Some entry /\
  (entry_at os md entry || variadic_thunk md (ins0 "call" [sym (target n sig)])) = false /\
  label_pc (output_lines os) (out n sig) = Some exit /\ straight md os entry (setup n sig args) /\
  straight md os (entry + List.length (setup n sig args)) [SelectImport.fast_line;ins0 "jmp" [sym (out n sig)]] /\
  straight md os exit SelectThunkExit.epilogue.
Proof.
  unfold thunk_spans. cbn zeta. fold (target n sig) (prefix_name n sig) (out n sig) (setup n sig args).
  destruct (label_pc (output_lines os) (target n sig)) as [entry|] eqn:Entry; [|discriminate].
  destruct (label_pc (output_lines os) (out n sig)) as [exit|] eqn:Exit; [|discriminate]. rewrite !andb_true_iff.
  intros [[[External Getter] Start] End]. apply span_spec,split_span in Start as [Begin Fast].
  split; [exact Getter|]. exists entry,exit. split; [reflexivity|]. split.
  - apply orb_false_iff. split; [|now apply negb_true_iff].
    apply not_entry,(proj2 Begin). split; [lia|]. apply Nat.lt_add_pos_r. apply Nat.lt_0_succ.
  - split; [reflexivity|]. split; [exact Begin|]. split; [exact Fast|now apply span_spec].
Qed.
