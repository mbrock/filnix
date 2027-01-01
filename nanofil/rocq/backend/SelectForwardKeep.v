(** A successful [[check]] of a positive number of bytes rules out
    both null and freed objects. The caller therefore retains the
    object itself until a helper can collect it. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Amd64Word Amd64Machine Amd64NativeHeap Located LocatedAllocation LocatedNeed
  Gimso SelectRep SelectDriver SelectFragment SelectRetained SelectRuntime SelectFootprint
  SelectForwardWindow SelectForwardTrace.
Import ListNotations.
Local Open Scope Z_scope.

Lemma regions ge lo results l next : local_path ge lo results l next -> m_regions (lc_mem next) = m_regions (lc_mem l).
Proof. intro Path. induction Path as [x y (_ & _ & Same & _)|x|x y z _ A _ B]; congruence. Qed.

Lemma keep_body w md ge l next results (K : SelectFootprint.tracked) ro u (more : SelectFootprint.tracked) v :
  let pm := lo_place (layout_of md) (lf_fn (lc_frame l)) in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  body_history md l -> local_path ge (layout_of md) results l next ->
  (forall b, K b -> more b) ->
  demands w md K (lc_mem l) ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  forward_roots md K ro l u -> forward_homes md l ->
  (forall p ptr off, In (p,P) (function_temps (lf_fn (lc_frame l))) ->
    pm_lower pm p = HSlot off -> read_temp pm (lf_store (lc_frame next)) p P = Some (WPtr ptr) ->
    let b := word_at v (get_reg S64 RBP v - off) in
    (~ In p results /\ b = word_at u (get_reg S64 RBP u - off)) \/
    home_lower w more (lc_mem l) ro u b (ptr_cap ptr)) ->
  forward_roots md more ro next v /\ forward_homes md next.
Proof.
  intros pm V Plain Reads Env Reach Steps Grow Old Roots Homes New.
  destruct (carry_path_body _ _ _ _ _ V Plain Reads Env Reach Steps) as (_ & Fn & _).
  pose proof (regions _ _ _ _ _ Steps) as Mem.
  assert (Transfer : forall b cap, native_root (lc_mem l) ro b cap -> native_root (lc_mem next) ro b cap).
  { intros b cap [|d obj Found]; [constructor|eapply RegionRoot; rewrite Mem; exact Found]. }
  assert (Held : forward_homes md next).
  { intros p q ptr Win. cbn zeta. rewrite Fn.
    destruct (trace_body _ _ _ _ _ _ _ _ V Plain Reads Env Reach Steps Win) as [[Prev Same]|[_ Cell]]; [|exact Cell].
    unfold read_temp. rewrite !Same by (unfold occupies; auto). exact (Homes _ _ _ Prev). }
  split; [|exact Held]. intros p q ptr Win off Slot lw.
  pose proof (Held _ _ _ Win) as Cell. pose proof (proj1 (proj2 Win)) as Class.
  cbn zeta in Cell,Slot. rewrite Fn in Cell,Slot,Class.
  assert (Input : home_lower w more (lc_mem l) ro u lw (ptr_cap ptr) /\
    exists a n r al, 0 < n /\ access_res (lc_mem l) a (ptr_cap ptr) n r al = Some ok).
  { pose proof (New _ _ off Class Slot Cell) as Update.
    destruct (trace_body _ _ _ _ _ _ _ _ V Plain Reads Env Reach Steps Win)
      as [[Prev Same]|[[mid [Prefix [Need [Read (a & n & r & al & Pos & OK)]]]] _]].
    - destruct (Roots _ _ _ Prev off Slot) as (Ret & Native & Access). split; [|exact Access].
      destruct Update as [[_ Bits]|Home]; [|exact Home]. change (lw = word_at u (get_reg S64 RBP u - off)) in Bits. rewrite Bits.
      left. left. split; [exact Native|right; destruct Ret as (i & Eq & Keep); exists i; auto].
    - unfold access_res in OK. rewrite (regions _ _ _ _ _ Prefix) in OK.
      split; [|exists a,n,r,al; auto]. destruct Update as [[Other Bits]|Home]; [|exact Home].
      destruct (carry_path_body _ _ _ _ _ V Plain Reads Env Reach Prefix) as (_ & Eq & Carry).
      destruct (Carry _ Need ltac:(now rewrite Eq) Other off ltac:(now rewrite Eq)) as [Earlier Input].
      rewrite Input in Read. change (lw = word_at u (get_reg S64 RBP u - off)) in Bits. rewrite Bits.
      destruct (Old _ _ Class Earlier ltac:(simpl; tauto) Read _ Slot) as [[(Root & Ret)|Dead]|[Named|[Opaque|(k & i & SpecialCap & _) ]]].
      + left. left. split; [exact Root|]. destruct Ret as [Null|(i & Cap & Keep)]; [now left|right; exists i; auto].
      + left. now right.
      + right. now left.
      + right. right. now left.
      + rewrite SpecialCap in OK. discriminate. }
  destruct Input as [Home (a & n & r & al & Pos & OK)]. unfold access_res in OK.
  destruct Home as [[[Native Ret]|(b & obj & Found & _ & End & Cap & _)]|[(fn & Cap & _)|[(opaque & Cap & _)|(k & i & Cap & _)]]].
  - destruct Ret as [Null|Ret]; [rewrite Null in OK; discriminate|].
    split; [exact Ret|]. split; [now apply Transfer|]. exists a,n,r,al. unfold access_res. now rewrite Mem.
  - rewrite Cap in OK. pose proof (empty_access (lc_mem l) b obj (ro b) a n r al Found End Pos) as Bad.
    unfold access_res in Bad. congruence.
  - rewrite Cap in OK. discriminate.
  - rewrite Cap in OK. discriminate.
  - rewrite Cap in OK. discriminate.
Qed.

Lemma keep_member w md ge c l next results (K : SelectFootprint.tracked) ro u (more : SelectFootprint.tracked) v :
  let pm := lo_place (layout_of md) (lf_fn (lc_frame l)) in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  In (IFunc (call_function c)) md -> reached md ge c l -> local_path ge (layout_of md) results l next ->
  (forall b, K b -> more b) ->
  demands w md K (lc_mem l) ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  forward_roots md K ro l u -> forward_homes md l ->
  (forall p ptr off, In (p,P) (function_temps (lf_fn (lc_frame l))) ->
    pm_lower pm p = HSlot off -> read_temp pm (lf_store (lc_frame next)) p P = Some (WPtr ptr) ->
    let b := word_at v (get_reg S64 RBP v - off) in
    (~ In p results /\ b = word_at u (get_reg S64 RBP u - off)) \/
    home_lower w more (lc_mem l) ro u b (ptr_cap ptr)) ->
  forward_roots md more ro next v /\ forward_homes md next.
Proof.
  intros pm V P R G M Path.
  exact (keep_body w md ge l next results K ro u more v V P R G (reached_body _ _ _ _ V P R G M Path)).
Qed.

Lemma keep w md ge c l next results (K : SelectFootprint.tracked) ro u (more : SelectFootprint.tracked) v :
  let pm := lo_place (layout_of md) (lf_fn (lc_frame l)) in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> local_path ge (layout_of md) results l next ->
  (forall b, K b -> more b) ->
  demands w md K (lc_mem l) ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  forward_roots md K ro l u -> forward_homes md l ->
  (forall p ptr off, In (p,P) (function_temps (lf_fn (lc_frame l))) ->
    pm_lower pm p = HSlot off -> read_temp pm (lf_store (lc_frame next)) p P = Some (WPtr ptr) ->
    let b := word_at v (get_reg S64 RBP v - off) in
    (~ In p results /\ b = word_at u (get_reg S64 RBP u - off)) \/
    home_lower w more (lc_mem l) ro u b (ptr_cap ptr)) ->
  forward_roots md more ro next v /\ forward_homes md next.
Proof.
  intros pm V P R G Ready.
  exact (keep_member w md ge c l next results K ro u more v V P R G (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready)))).
Qed.

Lemma follow_body_member w md ge c l next K ro u :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  In (IFunc (call_function c)) md -> reached md ge c l -> local_path ge (layout_of md) [] l next ->
  body_demands w md l u K ro -> reached md ge c next /\ body_demands w md next u K ro.
Proof.
  intros V Plain Reads Env Ready Reach Steps (Old & Roots & Homes).
  destruct (carry_path_member _ _ _ _ _ _ V Plain Reads Env Ready Reach Steps) as (Later & Fn & Carry).
  split; [exact Later|]. split.
  - intros n ptr Class Need Not Read off Slot.
    destruct (Carry n Need Class Not off Slot) as [Before Same]. rewrite Same in Read. rewrite Fn in Slot,Class.
    eapply home_change; [exact (Old _ _ Class Before Not Read _ Slot)|exact (regions _ _ _ _ _ Steps)|auto|auto|auto|].
    intros y Meta. split; reflexivity.
  - eapply keep_member with (K:=K); [exact V|exact Plain|exact Reads|exact Env|exact Ready|exact Reach|exact Steps|auto|exact Old|exact Roots|exact Homes|].
    intros. left. split; [simpl; tauto|reflexivity].
Qed.

Lemma follow_body w md ge c l next K ro u :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> local_path ge (layout_of md) [] l next ->
  body_demands w md l u K ro -> reached md ge c next /\ body_demands w md next u K ro.
Proof.
  intros V P R G Ready.
  exact (follow_body_member w md ge c l next K ro u V P R G (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready)))).
Qed.

Lemma past_helper f D l lead i locs rest j :
  LocatedLive.ready f D (Exec l (lead ++ i :: locs ++ rest) j) ->
  LocatedAllocation.inst_call i <> Regs.RCallNone -> Fuse.prepared_insts locs = [] -> vacant f (Exec l rest j).
Proof.
  intros Ready Call Empty pm p q (blk & pre & B & Body & Check).
  inversion Ready as [| |b k ins Found Reach Suffix Bound Scope]; subst.
  rewrite B in Found. injection Found as <-.
  assert (Split : b_insts blk = firstn k (b_insts blk) ++ lead ++ i :: locs ++ rest) by now rewrite <- Suffix,firstn_skipn.
  assert (Prefix : pre = (firstn k (b_insts blk) ++ lead ++ [i]) ++ locs).
  { apply app_inv_tail with (l:=rest). rewrite <- !app_assoc. exact (eq_trans (eq_sym Body) Split). }
  rewrite Prefix,rev_app_distr,skip_markers in Check by assumption.
  rewrite !rev_app_distr in Check. cbn [rev app checked_since] in Check.
  apply Bool.orb_true_iff in Check as [Start|Keep].
  - exact (Call (seed_call _ _ _ Start)).
  - apply Bool.andb_true_iff in Keep as [Pass _]. unfold passes in Pass. apply Bool.andb_true_iff in Pass as [_ Bad].
    destruct (inst_call i); congruence.
Qed.
