(** The caller resumes inside the call item. Its status test and
    copies introduce no further return addresses. The last addition
    reaches the next ordinary instruction with the result in place. *)
From Stdlib Require Import String List ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout EmitInst EmitObject Emit Regs Fuse Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64LoopGuard Amd64AuditCompiler
  Amd64Compiled Amd64Survives Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep
  SelectFile SelectFragment SelectLayout SelectDriver SelectWindows SelectInv SelectRouting
  SelectRoutes ResultArea SelectTerms.
From Backend Require SelectDirect SelectSavedSend SelectSavedSuspend SelectSavedCopies SelectSavedStatus.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module S := SelectSavedStatus.

Section Window.
Context {rt os} (a : addresses rt (output_lines os)) (mode : routing a) (md : Syntax.module).
Let quiet line := plan_call os md line = false /\ forall u, stays mode line u.

Lemma copies rc ks d : Forall quiet (rbuffer_slot_copies_acc rc ks d []).
Proof.
  revert d. induction ks as [|k ks IH]; intro d; [constructor|].
  cbn [rbuffer_slot_copies_acc]. rewrite SelectSavedCopies.accumulate,rev_append_rev,app_nil_r,rev_involutive.
  apply Forall_app. split; [|apply IH]. constructor.
  - split; [reflexivity|intro u; apply ordinary_here; discriminate].
  - destruct k; cbn [rstore_key]; unfold slot_store,with_slot;
      repeat match goal with
      | |- context [match ?v with Some _ => _ | None => _ end] => destruct v
      end; unfold slot_store,with_slot;
      repeat match goal with |- context [slot ?cx ?key] => destruct (slot cx key) end.
    all: constructor; [split; [reflexivity|intro u; apply ordinary_here; discriminate]|constructor].
Qed.

Lemma suffix rc n ws ks : Forall quiet (S.suffix rc n ws ks).
Proof.
  unfold S.suffix,stack_release. apply Forall_app. split.
  - destruct (_ >? _)%Z; [|constructor]. constructor; [|constructor].
    split; [reflexivity|intro u; apply ordinary_here; discriminate].
  - apply Forall_app. split.
    + cbn [rfast_result app]. constructor; [|constructor; [|apply copies]].
      all: split; [reflexivity|intro u; apply ordinary_here; discriminate].
    + constructor; [|constructor]. split; [reflexivity|intro u; apply ordinary_here; discriminate].
Qed.

(** A cut in the middle of the suffix would have to belong to this
    item. Its preceding instruction would have to be another call. *)
Lemma interior x prefix tail : force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> emitted x = prefix ++ tail -> Forall quiet tail ->
  forall j, start os x + length prefix < j < finish os x -> cuts os md j = false.
Proof.
  intros Built X Code Free j Range. destruct (cuts os md j) eqn:Test; [|reflexivity].
  apply existsb_exists in Test as (y & Y & Test). apply existsb_exists in Test as (k & At & Eq).
  apply Nat.eqb_eq in Eq. subst k.
  assert (InY : start os y <= j <= finish os y).
  { destruct At as [<-|R]; [unfold finish; lia|pose proof (resume_bound os md _ _ R); lia]. }
  destruct (file_apart os md x y Built X Y) as [<-|Away]; [|lia].
  destruct At as [Eq|R]; [lia|]. unfold resumes in R. apply numbered_in in R as (i & line & N & Here).
  destruct (plan_call os md line) eqn:Call; [|contradiction]. destruct Here as [<-|[]].
  rewrite Code,nth_error_app2 in N by lia.
  pose proof (proj1 (Forall_forall _ _) Free line (nth_error_In _ _ N)) as [No _]. congruence.
Qed.

Theorem window x block eb b pre group post off idx g tag n args ks :
  let rc := context x in let ws := fast_args args in
  let op := EPlain idx (PAbi (SelectSavedSuspend.actions g tag n args (ChSlots ks))) in
  let rest := flat_map source post ++ residual b (pre ++ group :: post) in
  let site := start os x + length (SelectSavedSend.setup rc n ws) in
  let lines := S.suffix rc n ws ks in let last := S site + length lines in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  action x = Instruction block eb off op ->
  nth_error (fn_blocks (fn x)) block = Some b -> nth_error (allocated_blocks (lowered x)) block = Some eb ->
  aligned (lowered x) b eb (pre ++ group :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen group = [op] -> real_head rest ->
  stays_on mode lines /\ placed_at (output_lines os) (S site) lines /\
  (forall j, S site < j < last -> cuts os md j = false) /\ ordinary_cut os md last /\
  forall l, lf_fn (lc_frame l) = fn x -> lf_at (lc_frame l) = Exec (b_label b) rest (b_jump b) ->
    exists y, SelectDriver.site os md y l last.
Proof.
  intros rc ws op rest site lines last Built X Act B E Aligned Prefix Pick Head.
  destruct (item_facts _ _ X) as (Member & Plain & Plan & Alloc & _).
  destruct (emitted_listing _ _ _ _ Built Member Plain) as (p & r & P & R & Listed).
  rewrite Plan in P. injection P as <-. rewrite Alloc in R. injection R as <-.
  assert (Here : placed_at (output_lines os) (start os x) (emitted x)).
  { refine (position_lines _ _ _ _ _ Listed _ _ _ (instruction_position os x block eb off op _ Act _)).
    exists b,pre,group,post. split; [exact B|]. split; [exact E|]. split; [exact Aligned|].
    split; [exact Prefix|]. split; [exact Pick|]. split; [reflexivity|exact I]. }
  set (front := SelectSavedSend.setup rc n ws ++ [area_call (fn_name g) tag]).
  assert (Code : emitted x = front ++ lines).
  { unfold emitted. rewrite Act. unfold front,op,lines,SelectSavedSend.setup. rewrite <- app_assoc.
    exact (S.emitted rc (eb_label eb) (Text.decimal idx) (fn_name g) tag n ws ks). }
  assert (PC : start os x + length front = S site) by (unfold front,site; rewrite length_app; cbn [length]; lia).
  assert (End : finish os x = last) by (unfold finish; rewrite Code,length_app; unfold last; lia).
  pose proof (suffix rc n ws ks) as Free. fold lines in Free.
  split; [intros line I; exact (proj2 (proj1 (Forall_forall _ _) Free line I))|].
  split; [rewrite <- PC; rewrite Code in Here; exact (proj2 (placed_split _ _ _ _ Here))|].
  rewrite <- End. split; [rewrite <- PC; exact (interior _ _ _ Built X Code Free)|].
  exact (SelectDirect.call_successor os md x block eb b pre group post off op X Listed Act B E Aligned Prefix Pick Head).
Qed.
End Window.
