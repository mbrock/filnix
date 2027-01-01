(** A [[flight]] copies a pointer's lower word even when the collector
    has replaced that word with the address of the free singleton.
    We follow the bits through the copy and use liveness to identify
    the pointers that survive without a copy. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64StaticUsesLines
  Located LocatedAllocation LocatedNeed Gimso SelectRep SelectDriver SelectFragment SelectRetained SelectRuntime
  SelectScalar SelectFootprint SelectForwardKeep SelectFlow.
Import ListNotations.
Local Open Scope Z_scope.
Lemma local_demands_body w md ge s l u next v K ro results :
  let lo := layout_of md in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  body_history md l -> local_path ge lo results l next ->
  slot_flow lo s l u (lf_store (lc_frame next)) v results ->
  SelectRep.active md s l u -> SelectRep.active md s next v -> metadata_kept w u v -> lc_mem next = lc_mem l ->
  body_demands w md l u K ro -> body_demands w md next v K ro.
Proof.
  intros lo V Plain Reads Env Path Steps [_ Flow] (pl & rc & _ & _ & Before) (pl' & rc' & _ & _ & After) Meta Mem (Old & Roots & Homes).
  destruct (carry_path_body _ _ _ _ _ V Plain Reads Env Path Steps) as (_ & Fn & Carry).
  pose proof (proj1 (body_frame _ _ _ _ _ Before)) as BP.
  pose proof (proj1 (body_frame _ _ _ _ _ After)) as BP'.
  split.
  2: { eapply SelectForwardKeep.keep_body with (K:=K); [exact V|exact Plain|exact Reads|exact Env|exact Path|exact Steps|auto|exact Old|exact Roots|exact Homes|].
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

(** An ordinary call binds the same arguments that it saves. Its
    execution supplies the history used by the shared proof. *)
Lemma local_demands_member w md ge c s l u next v K ro results :
  let lo := layout_of md in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  In (IFunc (call_function c)) md -> reached md ge c l -> local_path ge lo results l next ->
  slot_flow lo s l u (lf_store (lc_frame next)) v results ->
  SelectRep.active md s l u -> SelectRep.active md s next v -> metadata_kept w u v -> lc_mem next = lc_mem l ->
  body_demands w md l u K ro -> body_demands w md next v K ro.
Proof.
  intros lo V P R G M Path.
  exact (local_demands_body w md ge s l u next v K ro results V P R G (reached_body _ _ _ _ V P R G M Path)).
Qed.
