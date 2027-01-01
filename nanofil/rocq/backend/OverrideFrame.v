(** The caller resumes with its frame still linked and the result in
    R10. Both temporaries occupy that register. No slot in the frame
    holds a pointer that the collector needs to trace. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine Amd64Memory Amd64Word Amd64Step Amd64Flow
  Amd64File Amd64ProcedureLoop Amd64StaticUsesLines Amd64Survives Located LocatedAllocation Gimso SelectRuntime SelectDriver SelectRep
  SelectStack SelectReturn SelectInv SelectRetained SelectContext SelectImportRoots SelectLayout
  SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossExample SelectCrossPair
  OverrideBranch OverrideArgument OverrideDelivery.
From Backend Require OverrideRequest SelectForwardWindow SelectImportResult.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition terminator : plan_item.
Proof.
  let x := eval vm_compute in (nth_error (items md) 6) in lazymatch x with Some ?y => exact y end.
Defined.
Definition pl := lowered terminator.
Definition rc := SelectDriver.context terminator.
Lemma lowered_at : lower_function (module_symbols md) f = Some pl.
Proof. vm_compute. reflexivity. Qed.
Lemma allocated_at : allocated_context (module_symbols md) f pl = Some rc.
Proof. vm_compute. reflexivity. Qed.

Section Recovered.
Variable hs : list havoc.
Let v := OverrideRequest.result hs.
Let K := kept (OverrideRequest.frame hs).
Variable st : store.
Variable z : Z.
Let next := after st z v.

Lemma restored : SelectRep.frame rc input v.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [exists 8; reflexivity|].
  split; [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]] _; vm_compute; reflexivity|].
  intros a x [[-> ->]|[[-> ->]|[(d & D & -> & ->)|[(r & d & Bad & _)|[(d & Buf & _)|Link]]]]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - change (Some 8 = Some d) in D. injection D as <-. vm_compute. reflexivity.
  - contradiction.
  - discriminate Buf.
  - cbn [rc terminator SelectDriver.context rc_framed] in Link. destruct Link as [[-> ->]|[-> ->]]; vm_compute; reflexivity.
Qed.

Lemma active_after : active md input next v.
Proof.
  exists pl,rc. split; [exact lowered_at|]. split; [exact allocated_at|]. constructor; [|exact restored].
  intros n k h Member Occ. change (In (n,k) [(TAtom "x",W);(TAtom "y",W)]) in Member.
  destruct Member as [Eq|[Eq|[]]]; injection Eq as <- <-; vm_compute in Occ;
    destruct Occ as [Eq|[Bad _]]; [subst h|discriminate Bad|subst h|discriminate Bad].
  all: vm_compute; split; [right; now left|reflexivity].
Qed.

Lemma recovered : active_frame shared md os caller call input next v.
Proof.
  constructor.
  - exact active_after.
  - intros (outer & block & g & d & args & _ & _ & Member & Has & _).
    assert (Empty : forallb (fun item => match item with IFunc fn => SelectInvoke.no_local_objects fn | _ => true end) md = true)
      by (vm_compute; reflexivity).
    apply forallb_forall with (x:=IFunc g) in Empty; [|exact Member].
    exfalso. apply Has. change (SelectInvoke.no_local_objects g = true) in Empty.
    unfold SelectInvoke.no_local_objects in Empty. destruct (local_objects g); [reflexivity|discriminate Empty].
  - intros p r Lower Ctx. change (lower_function (module_symbols md) f = Some p) in Lower.
    rewrite lowered_at in Lower. injection Lower as <-. change (allocated_context (module_symbols md) f pl = Some r) in Ctx.
    rewrite allocated_at in Ctx. injection Ctx as <-. constructor.
    + vm_compute. discriminate.
    + vm_compute. discriminate.
    + vm_compute. discriminate.
    + vm_compute. discriminate.
    + left. vm_compute. discriminate.
    + reflexivity.
    + intros p Range. reflexivity.
    + intros r d Bad. contradiction.
    + intro Framed. split; [vm_compute; split; discriminate|]. exists 8. split; [reflexivity|]. vm_compute. split; discriminate.
  - intros p r n k d g pm Lower Ctx Member Occ. change (lower_function (module_symbols md) f = Some p) in Lower.
    rewrite lowered_at in Lower. injection Lower as <-. change (allocated_context (module_symbols md) f pl = Some r) in Ctx.
    rewrite allocated_at in Ctx. injection Ctx as <-. change (In (n,k) [(TAtom "x",W);(TAtom "y",W)]) in Member.
    destruct Member as [Eq|[Eq|[]]]; injection Eq as <- <-; destruct Occ as [Bad|[Bad _]]; vm_compute in Bad; discriminate.
  - exists []. split; constructor.
  - intros p o Path. assert (NZ : top_link input input <> 0) by (induction Path; assumption). apply False_rect,NZ. reflexivity.
  - reflexivity.
  - reflexivity.
  - vm_compute. reflexivity.
  - intros p r g Lower Ctx Frame. change (lower_function (module_symbols md) f = Some p) in Lower.
    rewrite lowered_at in Lower. injection Lower as <-. change (allocated_context (module_symbols md) f pl = Some r) in Ctx.
    rewrite allocated_at in Ctx. injection Ctx as <-. exists "c". split; [right; now left|vm_compute; reflexivity].
Qed.

Lemma roots_after : SelectForwardWindow.vacant f (lf_at (lc_frame next)) -> resident shared md call next v.
Proof.
  intro Empty. exists K,(readonly (OverrideRequest.frame hs)),(arrays (OverrideRequest.frame hs)). split.
  - destruct (OverrideRequest.retained_image hs v (or_intror eq_refl)) as [A B C D F G H I].
    refine (Build_retained_on shared md call next v _ _ _ A B C D F G H I _ _).
    2: { intros b Bad. contradiction. }
    constructor; [intros x Bad|intros p cap Bad|intros x Bad|exact (OverrideRequest.outer_links v)|intros i Bad|intros b Bad|intros k i Bad];
      exact (False_rect _ Bad).
  - split; [apply empty_locals; reflexivity|]. split.
    + apply at_cut; [exact Empty|]. intros n p Member. change (In (n,P) [(TAtom "x",W);(TAtom "y",W)]) in Member.
      destruct Member as [Bad|[Bad|[]]]; discriminate Bad.
    + split; [exists []; split; [constructor|intros Bad; elim Bad; reflexivity]|].
      split; [exact (OverrideRequest.slots hs v (or_intror eq_refl))|reflexivity].
Qed.
End Recovered.

Lemma at_return st z v : site os md terminator (after st z v) 37.
Proof.
  split; [apply nth_error_In with (n:=6%nat); vm_compute; reflexivity|]. split; [reflexivity|]. split.
  - destruct (emitted_listing md os O f eq_refl eq_refl eq_refl) as (p & r & Lower & Ctx & List).
    rewrite lowered_at in Lower. injection Lower as <-. rewrite allocated_at in Ctx. injection Ctx as <-. exact List.
  - split; [vm_compute; reflexivity|].
    let b := eval vm_compute in (nth_error (fn_blocks f) 2) in lazymatch b with Some ?x =>
      destruct (block_groups f pl 2 x (lower_aligned _ _ _ lowered_at) eq_refl) as (eb & gs & At & Aligned);
      exists x,gs,[] end.
    let c := eval vm_compute in (nth_error (allocated_blocks pl) 2) in lazymatch c with Some ?y =>
      change (Some y = Some eb) in At; injection At as <- end.
    rewrite app_nil_r. split; [reflexivity|]. split; [reflexivity|]. split; [exact Aligned|].
    destruct Aligned as (_ & _ & _ & Ops & _ & End & _). split; [now symmetry|]. split; [reflexivity|].
    unfold residual in *. destruct (List.length (flat_map source gs)) as [|[|n]]; [destruct End as [_ Bad]; discriminate Bad|reflexivity|reflexivity].
Qed.
