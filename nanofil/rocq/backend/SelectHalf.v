(** A program can check one end of an array and leave the other
    end for a later access. What if it frees the array between the
    two checks? We consider the instructions that test the free flag
    before they let the processor touch the array. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Renew.
From Backend Require Import Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Checks Amd64Access Amd64NativeHeap SelectFootprint.
Import ListNotations.
Local Open Scope Z_scope.

Definition half_agrees side m a n c r al := exists pass,
  half_passes side m a n c r al = Some (Some pass) /\
  access_decision (access_res m a c n r al) = Some pass.

(** Would checking both ends of the array change the result? If so,
    the IR would report an [[unchecked]] access. Once we rule that
    out, we know which branch the processor should take. *)
Lemma half_instruction ge fr m q p old side n r al a c result :
  let i := Let q A (HalfCheck side 0 n r al) [Tmp old;Tmp p] in
  lookup p (fr_env fr) = Some (WPtr (mkPtr a c)) -> raw_address a 0 = a ->
  access_res m a c n r al = Some result ->
  (forall why, inst_step ge fr m i <> Some (IStop (Unchecked why))) ->
  (exists prev, lookup old (fr_env fr) = Some (WPtr prev) /\ ptr_cap prev = c) ->
  half_agrees side m a n c r al /\ inst_step ge fr m i =
    Some (bind_res q (checked_res result (WPtr (mkPtr a c))) (fr_env fr) (fr_locals fr) m).
Proof.
  intros i Input Exact Access Safe ([b cap] & Earlier & Eq). cbn in Eq. subst cap.
  specialize (Safe Half). unfold half_agrees. rewrite Access.
  cbn [i inst_step op_arg_classes map2_option value_x] in Safe |- *.
  rewrite Earlier,Input in Safe |- *. cbn [word_at_class op_res op_res_int ptr_addr ptr_cap] in Safe |- *.
  rewrite Renew.cap_eqb_refl,Z.sub_0_r,Exact,Access in Safe |- *.
  destruct (half_passes side m a n c r al) as [[pass|]|] eqn:Test.
  - destruct result,pass; try (exfalso; apply Safe; reflexivity); split; [now eexists|reflexivity|now eexists|reflexivity].
  - exfalso. apply Safe. reflexivity.
  - destruct c; try discriminate; unfold half_passes in Test; unfold access_res,cap_access_res in Access;
      destruct (object_region _ _) eqn:Found; discriminate.
Qed.

(** The collector may redirect a pointer to a shared empty object.
    Both half checks test the free flag, so the singleton and the
    original object give the same answer even when their bounds differ. *)
Theorem retained_half K m ro arrays v lw c cx u side n r al :
  heap_on K m ro arrays v -> lower_on K m ro v lw c ->
  bytes u = bytes v -> mapped u = mapped v -> get_reg S64 RCX u = lw ->
  supported_check n al -> half_agrees side m (get_reg S64 RAX u) n c r al ->
  let k := mkKind n (rights_write r) al in
  lw <> 0 /\ exists pass, access_decision (access_res m (get_reg S64 RAX u) c n r al) = Some pass /\
    decides (heap_check cx (HalfCheck side 0 n r al) k) u (check_fail_label cx k) pass.
Proof.
  intros Heap [[[Root Kept]|(b & obj & Found & Dead & End & -> & Cases)]|(f & -> & _)] B M L Width [pass [Half Eq]] k.
  3: discriminate.
  - destruct Root as [|b obj Found]; [discriminate|].
    destruct Kept as [Bad|Kept]; [destruct (ro b); discriminate|].
    destruct Kept as (i & EqCap & Kept). assert (i = b) by (unfold object_cap in EqCap; destruct (ro b), (ro i); congruence). subst i.
    pose proof (header_reloaded _ _ _ _ _ B M L (headers_on _ _ _ _ _ Heap b obj Kept Found)) as H.
    split; [pose proof (lower_range _ _ _ _ H); lia|]. exists pass. split; [exact Eq|].
    destruct (half_check_correct cx u m b obj (ro b) side n r al H Found Width) as (answer & Pass & D).
    rewrite Half in Pass. now injection Pass as <-.
  - destruct Cases as [[-> Header]|[_ [Header _]]]; split; try (pose proof (lower_range _ _ _ _ Header); lia).
    + exists pass. split; [exact Eq|]. destruct (half_check_correct cx u m b obj (ro b) side n r al
        (header_reloaded _ _ _ _ _ B M L Header) Found Width) as (answer & Pass & D).
      rewrite Half in Pass. now injection Pass as <-.
    + exists false. split; [now rewrite (empty_access _ _ _ _ _ _ _ _ Found End (proj1 (proj1 Width)))|].
      set (single := mkRegion (global_id lw) lw GlobalData Freed).
      set (physical := mkMem (m_bytes m) [single] (m_aux m) (atomic_address m)).
      assert (Here : object_region (global_id lw) (m_regions physical) = Some single) by
        (unfold physical,single; cbn [object_region m_regions r_id]; now rewrite oid_eqb_refl).
      destruct (half_check_correct cx u physical (global_id lw) single true side n r al
        (header_reloaded _ _ _ _ _ B M L Header) Here Width) as (answer & Pass & D).
      cbn [half_passes object_cap] in Pass. rewrite Here in Pass. now injection Pass as <-.
Qed.
