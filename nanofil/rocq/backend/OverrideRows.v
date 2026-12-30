(** Each of the two files has one function. Its prologue and epilogue
    stay in the file. It reaches a block label only while executing a
    branch, so the label never starts a separate segment. *)
From Stdlib Require Import List String ZArith Bool Relations.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Amd64AuditCompiler Amd64Compiled Amd64Labels Located LocatedAllocation Gimso
  OpenLocated SelectRep SelectFile SelectDriver SelectRouting SelectTrack SelectInv SelectFamilies.
From Backend Require SelectRuntime SelectRun SelectFileExit SelectTyped OpenIR Regs LocatedTyped SelectLiveness
  SelectScope.
Import ListNotations.

Definition local_item md x :=
  negb (fam_dynamic md x) &&
  (negb (match action x with Entry | PrivateEntry => true | _ => fam_return x end) ||
    forallb (fun l => match l with Ins op _ _ => negb (String.eqb op "call") | _ => false end) (emitted x)).

Section Rows.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module)
  (ge : genv) {rt : linkage} (os : list (list (list line))) (a : addresses rt (output_lines os))
  (mode : routing a) (c : function_call).
Let allowed := fun d => d = c.
Let task := row (OutsideStep:=E) w md os a ge false mode allowed.
Hypothesis Built : force_pieces (Regs.module_code_allocated md) = Some os.
Hypothesis Honest : SelectRuntime.honest w rt.
Hypothesis Checks : forallb (local_item md) (items md) = true.

Lemma stays_here x : In x (items md) -> (action x = Entry \/ action x = PrivateEntry \/ fam_return x = true) ->
  stays_on mode (emitted x).
Proof.
  intros X Kind l Member u. pose proof (proj1 (forallb_forall _ _) Checks x X) as Check.
  unfold local_item in Check. apply andb_true_iff in Check as [_ Test].
  assert (Head : match action x with Entry | PrivateEntry => true | _ => fam_return x end = true).
  { destruct (action x); intuition congruence. }
  rewrite Head in Test. cbn [negb orb] in Test. apply forallb_forall with (x:=l) in Test; [|exact Member].
  destruct l; try discriminate. apply ordinary_here. now apply negb_true_iff, String.eqb_neq in Test.
Qed.

Lemma entry (Labels : forall name u, stays mode (label name) u) : task fam_entry.
Proof.
  intros x d l pc u _ _. refine (entry_run_by (OutsideStep:=E) w md os a ge (fun _ _ _ => false) false false Built mode _ Labels Honest x d l pc u).
  intros y Y Kind. apply stays_here; [exact Y|tauto].
Qed.

Lemma jump (Only : forallb (fun x => match action x with BlockEntry _ _ => true | _ => negb (fam_jump x) end) (items md) = true) : task fam_jump.
Proof.
  intros x d l pc u _ _ Ok [X [_ [_ Match]]] _ _ Inv.
  apply forallb_forall with (x:=x) in Only; [|exact X]. rewrite Ok in Only.
  destruct (action x) as [| | | |n eb] eqn:Act; try discriminate.
  unfold matches in Match. rewrite Act in Match.
  destruct Inv as [_ _ _ _ _ _ Phase].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u (_ & _ & _ & Block) _ _|l pc u r d0 _ _ Block|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat in Fr; [discriminate|]. destruct (fn_blocks _) in Fr; [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. now elim (Block name (Some pred) eq_refl).
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. now elim (Block name (Some pred) eq_refl).
Qed.

End Rows.
