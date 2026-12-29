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

(** This proof covers lower bound checks and upper bound checks
    for writes. The emitter also tests the free flag on upper reads. *)
Definition tests_free side r := side = Lower \/ r = Write.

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

(** Even if the upper bound belongs to a different empty object,
    the flag test rejects a write to a freed object. *)
Lemma upper_write cx u b obj ro n al :
  header_at u b obj ro -> supported_check n al ->
  let k := mkKind n true al in let a := get_reg S64 RAX u in
  decides (heap_check cx (HalfCheck Upper 0 n Write al) k) u (check_fail_label cx k)
    (((a+n <=? r_end obj) && (live_bit obj && negb ro)) && (a mod al =? 0)).
Proof.
  intros H [Width Align] k a. unfold heap_check. apply finish_check; [exact Align|].
  cbn [k ck_write]. rewrite app_nil_r. unfold upper_check. apply decides_app.
  - pose proof (end_decides u (check_fail_label cx k) n) as D. cbn zeta in D.
    rewrite (lower_reg _ _ _ _ H),(end_word _ _ _ _ H) in D.
    apply D; [apply (lower_range _ _ _ _ H)|apply (end_mapped _ _ _ _ H)|exact Width].
  - intros _ t Keep. apply (lower_flags_decide t b obj ro true). eapply header_kept; eassumption.
Qed.

Lemma dead_half cx u b obj ro side n r al :
  header_at u b obj ro -> r_life obj = Freed -> tests_free side r -> supported_check n al ->
  let k := mkKind n (rights_write r) al in
  decides (heap_check cx (HalfCheck side 0 n r al) k) u (check_fail_label cx k) false.
Proof.
  intros Header Dead Test Width k. destruct side.
  - destruct Test as [Bad| ->]; [discriminate|]. pose proof (upper_write cx u b obj ro n al Header Width) as D.
    cbn zeta in D. unfold live_bit in D. rewrite Dead,andb_false_l,andb_false_r in D. exact D.
  - unfold heap_check. change false with (false && (get_reg S64 RAX u mod al =? 0)).
    apply finish_check; [exact (proj2 Width)|].
    pose proof (lower_decides u (check_fail_label cx k)) as D.
    match goal with |- decides (_::_::?ys) _ _ _ =>
      enough (Tail : forall t, check_keeps u t -> decides ys t (check_fail_label cx k) false) by
        (pose proof (decides_app _ ys _ _ _ false D (fun _ => Tail)) as Both; now rewrite andb_false_r in Both) end.
    intros t Keep. pose proof (lower_flags_decide t b obj ro (rights_write r) (check_fail_label cx k)
      (header_kept _ _ _ _ _ Keep Header)) as Flags. unfold live_bit in Flags. rewrite Dead in Flags. exact Flags.
Qed.

(** The collector may redirect a pointer to a shared empty object.
    We read the header at the physical address and compare the result
    with the bounds of the original object. *)
Theorem retained_half K m ro arrays v lw c cx u side n r al :
  heap_on K m ro arrays v -> lower_on K m ro v lw c ->
  bytes u = bytes v -> mapped u = mapped v -> get_reg S64 RCX u = lw ->
  supported_check n al -> tests_free side r -> half_agrees side m (get_reg S64 RAX u) n c r al ->
  let k := mkKind n (rights_write r) al in
  lw <> 0 /\ exists pass, access_decision (access_res m (get_reg S64 RAX u) c n r al) = Some pass /\
    decides (heap_check cx (HalfCheck side 0 n r al) k) u (check_fail_label cx k) pass.
Proof.
  intros Heap [[[Root Kept]|(b & obj & Found & Dead & End & -> & Cases)]|(f & -> & _)] B M L Width Test [pass [Half Eq]] k.
  3: discriminate.
  - destruct Root as [|b obj Found]; [discriminate|].
    destruct Kept as [Bad|Kept]; [destruct (ro b); discriminate|].
    pose proof (header_reloaded _ _ _ _ _ B M L (headers_on _ _ _ _ _ Heap b obj Kept Found)) as H.
    split; [pose proof (lower_range _ _ _ _ H); lia|]. exists pass. split; [exact Eq|].
    destruct (r_life obj) eqn:Life.
    + destruct side.
      * destruct Test as [Bad| ->]; [discriminate|].
        pose proof (upper_write cx u b obj (ro b) n al H Width) as D.
        unfold live_bit in D. rewrite Life in D. destruct (ro b); cbn [half_passes object_cap] in Half;
          rewrite Found in Half; unfold half_bound in Half; rewrite Life in Half; injection Half as <-; exact D.
      * destruct (half_check_correct cx u m b obj (ro b) Lower n r al H Found Width) as (answer & Pass & D).
        rewrite Half in Pass. now injection Pass as <-.
    + rewrite (empty_access _ _ _ _ _ _ _ _ Found (freed_end _ _ _ _ H Life) (proj1 (proj1 Width))) in Eq.
      injection Eq as <-. exact (dead_half _ _ _ _ _ _ _ _ _ H Life Test Width).
  - rewrite (empty_access _ _ _ _ _ _ _ _ Found End (proj1 (proj1 Width))).
    destruct Cases as [[-> Header]|[_ [Header _]]]; split; try (pose proof (lower_range _ _ _ _ Header); lia);
      exists false; split; [reflexivity| |reflexivity|].
    + exact (dead_half cx u _ _ _ side n r al (header_reloaded _ _ _ _ _ B M L Header) Dead Test Width).
    + exact (dead_half cx u _ _ _ side n r al (header_reloaded _ _ _ _ _ B M L Header) eq_refl Test Width).
Qed.
