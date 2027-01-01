(** A variadic [[fast-generic-convention|adapter]] checks the size of
    the original packet before it calls the snapshot helper. Conversion
    changes the named arguments, but the helper still receives every
    word the caller sent. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Syntax ExternalMachine.
From Backend Require Import Amd64File Located SelectTerms SelectRep SelectImport ProviderPrefix.
From Backend Require BufferBody BufferEntry MissEntry SelectVariadicDepth ProviderOpen PacketRoot ImageOrigin RootInstall.
Local Open Scope Z_scope.

(** The call site supplies the argument count and the live roots. The
    parameter list supplies only the minimum packet size. *)
Theorem start {rt code} (a : addresses rt code) c lo w md short l K ro call ys words rc :
  MissEntry.entry w md c K ro call ys words rc -> lc_mem l = call_memory c ->
  ProviderPrefix.saved a c lo w md short l (buffer_args (site_args call)) K ro.
Proof.
  intros (( _ & _ & _ & Body & Facts & _) & Cells & _ & _ & _ & _ & _ & Align & _ & Low & _ &
    Back & Heap & Roots & Data & Shadows & Meta & _ & Number & Space & Slots & Pins & Handles & Rows & Live) Mem.
  destruct Cells as (Test & Few & _ & Len & Packet & _).
  unfold BufferEntry.check in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[[[Count _] _] _] _]. apply Nat.leb_le in Count.
  pose proof (proj2 (proj2 (SelectVariadicDepth.mixed_depth _ Count))) as Bound.
  refine (save_packet a c lo w md short l _ K ro Mem Facts (BufferBody.memory_at_entry _ _ _ Body)
    (BufferBody.lock _ _ _ Body) (BufferBody.arrays_at_entry _ _ _ Body) (BufferBody.origins _ _ _ Body)
    Align _ Back Heap Roots Data Shadows Meta Number Space Slots Pins Handles Rows Live _ _ Packet).
  - lia.
  - unfold buffer_args. rewrite length_map. now split.
  - unfold buffer_args. now rewrite length_map.
Qed.

(** The public label determines the stack loan. The continuation of
    [ProviderOpen.route] receives the very same roots and packet that
    the caller supplied, even when the named arguments change. *)
Theorem admission {rt code} (a : addresses rt code) c w md K ro call ys words rc :
  variadic_func (call_function c) = true -> MissEntry.entry w md c K ro call ys words rc ->
  PacketRoot.adapter c = true /\ ProviderOpen.admission a c w md
    (fun before flags args => before = K /\ flags = ro /\ args = buffer_args (site_args call)).
Proof.
  intros Var Entry. pose proof Entry as ((_ & Label & _ & Body & Facts & _) & (Test & _) &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & [Low _] & _ & _ & _ & _ & _ & Away & _).
  assert (Adapter : PacketRoot.adapter c = true).
  { unfold BufferEntry.label,Abi.public_object in Label. cbv zeta in Label.
    destruct (Abi.adapter_return _) in Label; [|discriminate]. rewrite Var in Label.
    unfold PacketRoot.adapter. cbv zeta. injection Label as Eq. now rewrite Var,Eq,String.eqb_refl. }
  split; [exact Adapter|]. refine (conj Facts (conj _ (conj Low (conj (proj2 (BufferBody.regions _ _ _ Body)) _)))).
  - intros x X Loan. apply (proj1 (Away x X)). apply (proj2 (BufferEntry.buffer_loan c Label x)).
    apply ImageOrigin.lender_loan in Loan. unfold ImageOrigin.lent,PacketRoot.lent,PacketRoot.stack_end in Loan.
    rewrite Adapter,Z.mul_0_r,Z.add_0_r in Loan. exact Loan.
  - intros short l Mem. exists (buffer_args (site_args call)),K,ro. split; [repeat split|]. split.
    + unfold BufferEntry.check in Test. rewrite !andb_true_iff in Test.
      unfold buffer_args. rewrite length_map. apply Nat.leb_le. tauto.
    + exact (start a c _ w md short l K ro call ys words rc Entry Mem).
Qed.

(** The public bound covers the adapter's three saved registers, the
    private return address and the frame that follows it. *)
Lemma public w md c K ro call ys words pl rc : let f := call_function c in let s := call_machine c in
  MissEntry.entry w md c K ro call ys words rc -> PacketRoot.adapter c = true ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  Amd64StaticUsesLines.allocated_context (Abi.module_symbols md) f pl = Some rc ->
  RootInstall.public w md c /\ limit s <= stack s - 24 + SelectVariadicDepth.promotion_bound /\
  (List.length (fn_params f) <= 32)%nat.
Proof.
  intros f s ((M & _ & _ & Body & Facts & _) & (Test & Few & _) & _ & _ & _ & No & _ & Align & Top & Low & Fit & Back & _ & Roots & _) Adapter Plan Ctx.
  pose proof (MissEntry.fits_at_site _ _ _ Fit Test) as Depth.
  unfold BufferEntry.check in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[[[Count _] _] _] _]. apply Nat.leb_le in Count.
  pose proof (proj2 (proj2 (SelectVariadicDepth.mixed_depth _ Count))) as Bound.
  fold s f in Low,Few,Depth. split; [|split;lia].
  refine (conj M (conj Adapter (conj No (conj Facts (conj (BufferBody.arrays_at_entry _ _ _ Body)
    (conj Align (conj Top _))))))). exists pl,rc,K,ro. split; [exact Plan|]. split; [exact Ctx|].
  split; [fold s f;lia|now split].
Qed.
