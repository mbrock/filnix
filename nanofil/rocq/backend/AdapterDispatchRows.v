(** A variadic function runs its body in a private [[frame]]. Each
    instruction must preserve the public caller’s roots until the next
    cut, even when the instruction calls the runtime. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64Compiled
  Located Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectRouting SelectFamilies.
From Backend Require AdapterEntry Joint JointFamilies JointInvariant LinkedIR BufferedOrigin PacketRoot NextChoice DirectManifest LibraryOffer
  DirectGetter Dispatch AdapterSplit.
From Backend Require JointOpen AdapterCases ArrivalSetup AdapterExit RootArrival RootBody RootPositionRows
  RootSlots RootCounts RootInteger RootAdd RootMath RootReal RootJump RootPhi RootSnapshotRow RootPolling
  RootSpan RootSplitConvert RootClear SelectClearForm RootConsume RootPlain RootBranch
  RootUnreachable RootLoad RootNullLoad RootTouch RootLocalAccess AdapterAlloc AdapterDeclaration AdapterStore AdapterCas AdapterForward AdapterPointerLoad.
From Backend Require Import Amd64Labels.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let E := LinkedIR.E_link_roots extra (NextChoice.links files owner).
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Let row (fam : plan_item -> bool) := AdapterSplit.row (extra:=extra) raw V providers i D c os a m (fun x => fam x = true).
Let handles (fam : plan_item -> bool) := AdapterCases.handles E w md os a ge m c [] (fun x _ => fam x = true).
Let arrival := ArrivalSetup.handler (OutsideStep:=E) w md os a ge m.

Lemma handle fam : handles fam -> row fam.
Proof.
  intros Run x l p u inner Site Cut Prefix _ Now Path Bank Ok.
  exact (Run x l p u inner Site Cut Prefix Ok Now Path Bank).
Qed.

Lemma arrive fam : honest w (rt A) -> force_pieces (module_code_allocated md) = Some os ->
  PacketRoot.adapter c = true -> arrival fam -> row fam.
Proof.
  intros Honest Built Test Run. apply handle.
  intros x l p u inner Site Cut _ Ok Now Path Bank. apply AdapterExit.provider.
  refine (Run Honest Built x c inner _ l p u _ Test Ok Site Cut Now Path Bank _).
  intros next j v At Current Reach Account. split; [reflexivity|]. split; [exact At|].
  left. exists inner. exact (conj Current (conj Reach Account)).
Qed.


Lemma dispatch : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
  PacketRoot.adapter c = true -> JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary ->
  force_pieces (module_code_allocated md) = Some os -> row (Dispatch.handles md).
Proof.
  intros G Test Entry Built.
  pose proof G as (Good & _). pose proof Entry as (_ & _ & _ & Honest & _).
  destruct (Good i) as (Vld & [Plain Keep] & (out & Build & Code & Unique) & _).
  change (force_pieces (module_code_allocated md) = Some out) in Build.
  rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  pose proof (linked_origins _ _ Honest) as Links.
  assert (Rows : Forall row Dispatch.plain).
  { unfold Dispatch.plain.
    constructor; [apply arrive; [exact Honest|exact Built|exact Test|apply RootArrival.entry]|].
    constructor; [apply arrive; [exact Honest|exact Built|exact Test|apply RootBody.body]|].
    constructor; [apply handle; exact (RootPositionRows.adjustment_row E w md os a ge m c Built Links Test)|].
    constructor; [apply handle; exact (RootPositionRows.address_row E w md os a ge m c Built Links Test)|].
    constructor; [apply handle; apply RootSlots.row; [apply RootInteger.run_compare_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootCounts.run_predicate_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootInteger.run_extend_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootCounts.run_widen_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootAdd.run_add_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootInteger.run_alu_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootCounts.run_shift_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootMath.run_spill_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootMath.run_three_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootMath.run_staged_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootMath.run_shortcut_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootCounts.run_divide_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootReal.run_float_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootReal.run_binary_float_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootReal.run_sign_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootReal.run_parity_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootReal.run_truncate_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; exact (RootPlain.fence_row E w md os a ge m c Built Links Test)|].
    constructor; [apply arrive; [exact Honest|exact Built|exact Test|exact (RootUnreachable.unreachable w md os a ge m Unique)]|].
    constructor; [apply arrive; [exact Honest|exact Built|exact Test|exact (RootLoad.load w md os a ge m Unique)]|].
    constructor; [exact (AdapterPointerLoad.pointer_load (extra:=extra) raw locate units relocate V providers library provide marks start first i D c os a m G Test Entry Built)|].
    constructor; [exact (AdapterStore.local_store (extra:=extra) raw locate units relocate V providers library provide marks start first i D c os a m G Test Entry Built)|].
    constructor; [exact (AdapterCas.local_cas (extra:=extra) raw locate units relocate V providers library provide marks start first i D c os a m G Test Entry Built)|].
    constructor; [apply arrive; [exact Honest|exact Built|exact Test|exact (RootNullLoad.null_load w md os a ge m Unique)]|].
    constructor; [apply arrive; [exact Honest|exact Built|exact Test|exact (RootTouch.touch w md os a ge m Unique)]|].
    constructor; [apply handle; apply RootSnapshotRow.row; assumption|].
    constructor; [apply handle; apply RootConsume.row; assumption|].
    constructor; [apply handle; exact (RootPlain.flight E w md os a ge m c Built Links Test)|].
    constructor; [apply handle; exact (RootPlain.copy E w md os a ge m c Built Links Test)|].
    constructor; [apply handle; apply RootJump.row; assumption|].
    constructor; [apply handle; apply RootBranch.branch; assumption|].
    constructor; [apply handle; apply RootPhi.row; assumption|].
    constructor; [apply handle; apply RootPhi.scheduled; assumption|].
    constructor; [apply handle; apply RootSlots.row; [apply RootSpan.run_span_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootSplitConvert.run_unsigned_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootSlots.row; [apply RootSplitConvert.run_restore_by; assumption|exact Links|exact Test]|].
    constructor; [apply handle; apply RootBranch.fused; assumption|].
    constructor; [apply handle; apply RootBranch.pair; assumption|].
    constructor; [apply arrive; [exact Honest|exact Built|exact Test|exact (RootLocalAccess.local_access w md os a ge m Unique)]|].
    constructor; [apply handle; apply (RootClear.row w md os a ge m c false (fun _ v => match v with Const _ => true | _ => false end)); try assumption; intros x [| |]; easy|].
    constructor; [apply handle; apply (RootClear.row w md os a ge m c false (fun x v => match v with Tmp n => SelectClearForm.saved_source x n | _ => false end)); try assumption; intros x [| |]; easy|].
    constructor; [apply handle; apply (RootClear.row w md os a ge m c true (fun x v => match v with Tmp n => SelectClearForm.saved_source x n | Const _ => true | _ => false end)); try assumption; intros x [| |]; easy|].
    constructor; [exact (AdapterForward.local_forward (extra:=extra) raw locate units relocate V providers library provide marks start first i D c os a m G Test Entry Built)|].
    constructor; [apply handle; apply RootPolling.row; assumption|].
    constructor. }
  intros x l p u inner Site Cut Prefix Start Now Path Bank Ok.
  unfold Dispatch.handles in Ok. rewrite !orb_true_iff in Ok.
  destruct Ok as [[Ok|Ok]|Ok].
  - exact (AdapterAlloc.local_alloc (extra:=extra) raw locate units relocate V providers library provide marks start first i D c os a m G Test Entry Built x l p u inner Site Cut Prefix Start Now Path Bank Ok).
  - exact (AdapterDeclaration.local_declaration (extra:=extra) raw locate units relocate V providers library provide marks start first i D c os a m G Test Entry Built x l p u inner Site Cut Prefix Start Now Path Bank Ok).
  - apply existsb_exists in Ok as (fam & Member & Ok).
    apply Forall_forall with (x:=fam) in Rows; [|exact Member].
    exact (Rows x l p u inner Site Cut Prefix Start Now Path Bank Ok).
Qed.
End Image.
End PrivateRoots.
