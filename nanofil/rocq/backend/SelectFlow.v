(** A [[flight]] copies a pointer's lower word even when the collector
    has replaced that word with the address of the free singleton.
    We follow the bits through the copy and use liveness to identify
    the pointers that survive without a copy. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64StaticUsesLines
  Located LocatedAllocation LocatedNeed Gimso SelectRep SelectDriver SelectFragment SelectRetained SelectRuntime
  SelectScalar SelectFootprint SelectForwardKeep.
Import ListNotations.
Local Open Scope Z_scope.

(** When a check reads a pointer, the linker must identify the
    singleton whose header the check may read. We need no information
    about the other pointers that used this slot earlier. *)
Lemma named_operand w md rt K m ro u fr n ptr d :
  let f := lf_fn fr in let pm := lo_place (layout_of md) f in
  honest w rt -> demands w md K m ro u fr (get_reg S64 RBP u) [] ->
  In (n,P) (function_temps f) -> In n (next_uses (lf_at fr)) ->
  read_temp pm (lf_store fr) n P = Some (WPtr ptr) -> pm_lower pm n = HSlot d ->
  let lw := word_at u (get_reg S64 RBP u-d) in
  lower_on K m ro u lw (ptr_cap ptr) /\ linked_lower rt ro lw (ptr_cap ptr).
Proof.
  intros f pm Link Roots Class Use Read Slot lw.
  pose proof (Roots n ptr Class (operand _ _ _ Use) ltac:(simpl; tauto) Read d Slot) as Home.
  destruct (home_evidence _ _ _ _ _ _ _ Home) as [Live Named].
  split; [exact Live|]. split.
  - intros b E Ne. unfold lw. rewrite (Named b E Ne). exact (linked_singleton _ _ Link).
  - intros f' E. rewrite E in Home. destruct Home as [[[Root _]|(b & obj & _ & _ & _ & Bad & _)]|[(g & Eq & Pin & _)|[(d0 & Bad & _)|(k & i & Bad & _)]]].
    + inversion Root; subst. unfold Amd64Checks.object_cap in *. destruct (ro _); congruence.
    + destruct (ro b); discriminate.
    + injection Eq as <-. exact (proj1 (linked_functions _ _ Link _ _ Pin)).
    + discriminate.
    + discriminate.
Qed.

(** A check tests the lower word before it reads the object header.
    A null pointer must take the zero branch of that test. *)
Lemma null_home w K m ro v lw : home_lower w K m ro v lw CNone <-> lw = 0.
Proof.
  split; [|intros ->; left; left; split; [constructor|now left]].
  intros [[[Root _]|(b & obj & _ & _ & _ & Eq & _)]|[(f & Bad & _)|[(d0 & Bad & _)|(k & i & Bad & _)]]]; [| |discriminate|discriminate|discriminate].
  - inversion Root; subst; [reflexivity|]. unfold Amd64Checks.object_cap in *. destruct (ro _); congruence.
  - unfold Amd64Checks.object_cap in Eq. destruct (ro b); discriminate.
Qed.

Lemma local_demands w md ge c s l u next v K ro results :
  let lo := layout_of md in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> local_path ge lo results l next ->
  slot_flow lo s l u (lf_store (lc_frame next)) v results ->
  SelectRep.active md s l u -> SelectRep.active md s next v -> metadata_kept w u v -> lc_mem next = lc_mem l ->
  body_demands w md l u K ro -> body_demands w md next v K ro.
Proof.
  intros lo V Plain Reads Env Ready Path Steps [_ Flow] (pl & rc & _ & _ & Before) (pl' & rc' & _ & _ & After) Meta Mem (Old & Roots & Homes).
  destruct (carry_path _ _ _ _ _ _ _ V Plain Reads Env Ready Path Steps) as (_ & Fn & Carry).
  pose proof (proj1 (body_frame _ _ _ _ _ Before)) as BP.
  pose proof (proj1 (body_frame _ _ _ _ _ After)) as BP'.
  split.
  2: { eapply SelectForwardKeep.keep with (K:=K); [exact V|exact Plain|exact Reads|exact Env|exact Ready|exact Path|exact Steps|auto|exact Old|exact Roots|exact Homes|].
       intros n [addr cap] d Class Slot Read. cbn zeta. rewrite BP in Old. rewrite BP,BP'.
       change (body (lo_place lo (lf_fn (lc_frame next))) rc' s (lf_store (lc_frame next)) v) in After. rewrite Fn in After.
       assert (Member : In (n,P) (pm_temps (lo_place lo (lf_fn (lc_frame l))))) by (unfold lo,layout_of; now rewrite allocated_inventory).
       destruct (body_homes _ _ _ _ _ After n P (HSlot d) Member (or_intror (conj eq_refl (eq_sym Slot)))) as (_ & _ & Al & _).
       pose proof (LocatedLive.lower_read _ _ _ _ _ Read) as Cell. rewrite Slot in Cell.
       destruct (Flow _ _ _ Slot Al Cell) as [Same|[(src & ptr & off & Decl & Use & Input & Cap & Lower & Bits)|[Null Zero]]]; [now left| |right; rewrite Null; now apply null_home].
       right. change (home_lower w K (lc_mem l) ro u (contents s v d) cap). rewrite Bits, <- Cap. eapply Old; [|exact Use|simpl; tauto|exact Input|exact Lower].
       unfold lo,layout_of in Decl. now rewrite allocated_inventory in Decl. }
  rewrite BP in Old. rewrite BP',Mem. unfold demands in *. cbn zeta in Old |- *.
  rewrite Fn in Carry |- *. set (f := lf_fn (lc_frame l)) in *.
  fold lo in Old,Carry |- *. set (pm := lo_place lo f) in *. intros n p Class Need _ Read d Slot.
  assert (Member : In (n,P) (pm_temps pm)) by (unfold pm,lo,layout_of; now rewrite allocated_inventory).
  change (body (lo_place lo (lf_fn (lc_frame next))) rc' s (lf_store (lc_frame next)) v) in After.
  rewrite Fn in After.
  destruct (body_homes _ _ _ _ _ After n P (HSlot d) Member (or_intror (conj eq_refl (eq_sym Slot)))) as (_ & _ & Al & _).
  assert (Cell : lf_store (lc_frame next) (HSlot d) = CCap (ptr_cap p)).
  { unfold read_temp in Read. rewrite Slot in Read.
    destruct (lf_store (lc_frame next) (pm_home pm n)) as [[x| |]| |]; try discriminate.
    destruct (lf_store (lc_frame next) (HSlot d)); try discriminate. now injection Read as <-. }
  change (home_lower w K (lc_mem l) ro v (contents s v d) (ptr_cap p)).
  eapply home_change with (K:=K) (ro:=ro); [|reflexivity|auto|auto|auto|exact Meta].
  destruct (Flow n d _ Slot Al Cell) as [[Not Bits]|[(src & ptr & off & Decl & Use & Input & Cap & Lower & Bits)|[Null Zero]]].
  - rewrite Bits. destruct (Carry n Need Class Not d Slot) as [Needed Eq].
    eapply Old; [exact Class|exact Needed|simpl; tauto|now rewrite <- Eq|exact Slot].
  - rewrite Bits, <- Cap. eapply Old; [|exact Use|simpl; tauto|exact Input|exact Lower].
    unfold pm,lo,layout_of in Decl. now rewrite allocated_inventory in Decl.
  - rewrite Null. now apply null_home.
Qed.

(** A private write can touch the active frame but cannot reach the
    caller's slots. We use the old chain to identify those slots and
    the new frame to locate the chain after the write. *)
Lemma local_callers w md c s l u next v K ro ls {A : (lframe * Semantics.pending) -> Z -> Prop} :
  chain md (call_machine c) (lc_callers l) s u ls -> Forall2 A (lc_callers l) ls ->
  chain md (call_machine c) (lc_callers l) s v ls ->
  SelectRep.active md s l u -> SelectRep.active md s next v ->
  lc_callers next = lc_callers l -> m_regions (lc_mem next) = m_regions (lc_mem l) ->
  keeps_rows K (lc_mem l) (lc_mem next) ->
  local_bytes s u v -> metadata_kept w u v ->
  suspended_demands w md c l u K ro -> suspended_demands w md c next v K ro.
Proof.
  intros Chain Count New Before After CS Regions Rows Bytes Meta Old.
  pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain Before Count Old) as Wait.
  eapply waiting_intro with (ls:=ls) (entry:=s); [now rewrite CS|exact After|rewrite CS].
  eapply waiting_change; [exact Chain|exact Wait|exact Regions|exact Rows|exact Meta|]. intros. apply Bytes. lia.
Qed.
