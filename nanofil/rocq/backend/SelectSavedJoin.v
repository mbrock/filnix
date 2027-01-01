(** A caller can receive two pointers in a buffer even when the child
    calls a function that returns a pointer in registers. The child
    must finish copying both registers before it writes the buffer.
    We check each kind of return against its own continuation. *)
From Stdlib Require Import List Bool Relations.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Plan Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler
  Amd64Compiled Amd64Labels Amd64StaticUsesLines Located LocatedAllocation LocatedTyped Gimso
  SelectRep SelectTerms SelectFile SelectDriver SelectRouting SelectInv SelectLiveness.
From Backend Require SelectFamilies SelectScope SelectWire SelectRuntime SelectTyped SelectFileExit
  SelectSavedDriver SelectSavedPacket SelectBufferItems.
Import ListNotations.
Module F := SelectFamilies.
Module D := SelectSavedDriver.

Definition shifted md x := match action x, pl_return (lowered x) with
  | (Entry | PrivateEntry), Buffer _ => negb (variadic_func (fn x)) &&
    match SelectWire.direct_image (fn x) (lowered x) (context x) with
    | None => true
    | Some im => negb (SelectWire.direct_check md (fn x) (lowered x) (context x) im) end
  | _,_ => false end.

Lemma shifted_ok md x : shifted md x = true -> D.shifted md x.
Proof.
  unfold shifted. destruct (action x) eqn:Act; try discriminate;
    destruct (pl_return _) eqn:Ret; try discriminate;
    rewrite andb_true_iff,negb_true_iff; intros [Fixed Test].
  all: split; [auto|]; split; [eauto|]; split; [exact Fixed|];
    intros im Eq; rewrite Eq in Test; now apply negb_true_iff.
Qed.

(** We check each function once. A function that returns in registers
    may itself call another function that returns through a buffer. *)
Definition accepts os md x :=
  (F.family md x || shifted md x || SelectBufferItems.accepts x || SelectSavedPacket.check os md false x) &&
  negb (F.fam_dynamic_for false md x) &&
  negb (existsb (fun test => test x) (F.linked_tests md false false)).

(** Only the ordinary entry rule can accept an entry with a register
    return. The buffered entry rule checks the opposite convention. *)
Lemma register_entry os md y : accepts os md y = true ->
  (action y = Entry \/ action y = PrivateEntry) -> pl_return (lowered y) = Plan.Registers -> F.family md y = true.
Proof.
  unfold accepts. rewrite !andb_true_iff,!orb_true_iff. intros [[[[[Old|Shift]|Exit]|Call] _] _] Kind Ret.
  - exact Old.
  - unfold shifted in Shift. destruct Kind as [K|K]; rewrite K,Ret in Shift; discriminate.
  - unfold SelectBufferItems.accepts in Exit. destruct Kind as [K|K]; rewrite K in Exit; discriminate.
  - unfold SelectSavedPacket.check in Call. destruct Kind as [K|K]; rewrite K in Call; discriminate.
Qed.

Definition checked s md f := s f = true /\
  exists os, force_pieces (module_code_allocated md) = Some os /\ SelectScope.covered_on (accepts os) md s.

Lemma allocates s md f : checked s md f -> plain_module md /\ no_dropped_reads md.
Proof. intros (_ & os & _ & Plain & Keep & _). now split. Qed.

Section File.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (s : func -> bool).

(** The register exit can leave a pointer pending. The ordinary driver
    copies its lower at the next cut. A buffered exit instead carries
    the complete suffix from the return address to the next item. *)
Theorem selection md code rt (a : line_addresses rt code) hs ge f :
  validated md -> In (IFunc f) md -> checked s md f -> compiles_to_amd64 md code ->
  environment_of md rt ge -> SelectRuntime.honest w rt ->
  inhabited (SelectFile.selected (OutsideStep:=E) (fun c => from_entry (SelectRuntime.ready w) f md c /\
    returns_outside a c /\ F.sites w rt code a md c) FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    a hs ge (layout_of md)).
Proof.
  intros Valid Member (Active & os & Built & Plain & Keep & Closed & Checks) (os' & Build & -> & Unique) Env Honest.
  rewrite Built in Build. injection Build as <-.
  set (allowed := from_entry (SelectRuntime.ready w) f md).
  pose proof (environment_base _ _ _ Env) as Base.
  pose proof (SelectRuntime.linked_origins _ _ Honest) as Origins.
  assert (Bound : SelectScope.confined E md ge allowed s).
  { apply SelectScope.reached_inside; [exact (proj1 Base)|exact Closed|]. intros c [_ ->]. now split. }
  assert (Typed : forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l).
  { intros c l Ready (fuel & init & first & Neg & Start & Reach).
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Keep (proj1 Base)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start
      (SelectTyped.typed_call w md Valid ge c fuel init first Base Ready Neg Start) l Reach). }
  assert (Here : forall x, In x (items md) -> s (fn x) = true -> accepts os md x = true)
    by (intros; eapply SelectScope.checked_on; eassumption).
  refine (D.select a hs E w md ge false false allowed s Built Unique Honest Valid Typed _ Bound _ _ allowed _
    (conj Valid (conj Plain (conj Keep Base))) _ _).
  - intros x X On. specialize (Here x X On). unfold accepts in Here.
    rewrite !andb_true_iff,!orb_true_iff in Here. destruct Here as [[[[[Old|Shift]|Exit]|Call] _] _].
    + now left.
    + right. left. now apply shifted_ok.
    + right. right. left. unfold SelectBufferItems.accepts in Exit.
      destruct (action x) as [| | |block eb|] eqn:Act; try discriminate.
      destruct (eb_jump eb) as [j| |] eqn:J; try discriminate. destruct j; try discriminate. eauto.
    + exact (SelectSavedPacket.covered a hs E w md ge false false allowed x Built Call).
  - intros x c l pc u Link Path On Channel Site Cut Machine Inv.
    specialize (Here x (proj1 Site) On). unfold accepts in Here. rewrite !andb_true_iff,negb_true_iff in Here.
    rewrite (proj2 (proj1 Here)),orb_false_r in Channel.
    destruct (F.return_run w md os a ge hs false false Built Unique Typed Origins Valid Plain Keep Base
      x c l pc u Channel Site Cut Machine Inv Path) as [Normal|Pair]; [left|now right].
    eapply settle_by with (before:=rep os md (inv w md os a ge false)); [|exact Normal].
    intros last j v _ [At State]. exists last. split; [apply rt_refl|]. split; [exact At|now left].
  - apply (F.file_rows w md os a ge hs false false Built Unique Typed Valid allowed Plain Keep Env Honest).
    + intros x c l pc u Link Path Call Site Cut Machine Inv.
      pose proof (F.site_selected _ _ _ _ _ _ _ _ _ Bound Link Path Site) as On.
      apply (forget_regions (FileRun a hs)).
      refine (F.call_preserving_at w md os a ge hs false false Built Unique Typed Valid s
        (SelectFileExit.local_result E w ge) (FileRun a hs)
        Honest x c l pc u (SelectScope.outgoing_at _ _ _ Closed (proj1 Site) On) _ Call Site Cut Machine Inv (file_stays a hs _)).
      intros y Y Chosen. exact (register_entry os md y (Here y Y Chosen)).
    + apply Forall_forall. intros test T. eapply F.unreached_row; [exact Bound|].
      intros x X On. specialize (Here x X On). unfold accepts in Here.
      apply andb_true_iff in Here as [_ None].
      destruct (test x) eqn:Pass; [|reflexivity].
      assert (Has : existsb (fun t => t x) (F.linked_tests md false false) = true)
        by (apply existsb_exists; now exists test).
      rewrite Has in None. discriminate.
  - intros c [Ready Eq]. split; [exact Ready|]. split; [now split|]. rewrite Eq. split; [exact Active|].
    destruct (In_nth_error _ _ Member) as [i At].
    destruct (SelectScope.selected_piece _ _ _ _ _ Checks At Active) as (xs & Piece & _).
    cbn [items_of] in Piece. now destruct (setjmp_func _).
  - intros c why v o m [Result _]. exact Result.
Qed.

Definition local_links rt code (_ : line_addresses rt code) (_ : Syntax.module) (_ : genv) := True.

Theorem safe md code f : validated md -> In (IFunc f) md -> checked s md f ->
  compiles_to_amd64 md code -> memory_safe E (SelectRuntime.honest w)
    (from_entry (SelectRuntime.ready w) f) FileCall.owned local_links (F.sites w) md code.
Proof.
  exact (GIMSO_entry E (checked s) (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (FileCall.result (SelectRuntime.function_lower w)) local_links (F.sites w) (allocates s)
    (fun p asm rt a hs ge g V M H C Env Honest _ => selection p asm rt a hs ge g V M H C Env Honest) md code f).
Qed.

Theorem outcomes md code f : validated md -> In (IFunc f) md -> checked s md f ->
  compiles_to_amd64 md code -> preserves_outcomes E (SelectRuntime.honest w)
    (from_entry (SelectRuntime.ready w) f) (FileCall.result (SelectRuntime.function_lower w)) local_links (F.sites w) md code.
Proof.
  exact (partial_correctness_entry E (checked s) (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (FileCall.result (SelectRuntime.function_lower w)) local_links (F.sites w) (allocates s)
    (fun p asm rt a hs ge g V M H C Env Honest _ => selection p asm rt a hs ge g V M H C Env Honest) md code f).
Qed.
End File.
