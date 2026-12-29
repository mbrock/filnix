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

Lemma keep w md ge c l next results K ro u (more : Z -> Prop) :
  let pm := lo_place (layout_of md) (lf_fn (lc_frame l)) in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> local_path ge (layout_of md) results l next ->
  (forall b, K b -> more b) ->
  demands w md K (lc_mem l) ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  forward_roots md K ro l -> forward_homes md l ->
  (forall p ptr off, In p results -> In (p,P) (function_temps (lf_fn (lc_frame l))) ->
    pm_lower pm p = HSlot off -> read_temp pm (lf_store (lc_frame next)) p P = Some (WPtr ptr) ->
    ptr_cap ptr = CNone \/ exists lw, home_lower w more (lc_mem l) ro u lw (ptr_cap ptr)) ->
  forward_roots md more ro next /\ forward_homes md next.
Proof.
  intros pm V Plain Reads Env Ready Reach Steps Grow Old Roots Homes New.
  destruct (carry_path _ _ _ _ _ _ _ V Plain Reads Env Ready Reach Steps) as (_ & Fn & _).
  pose proof (regions _ _ _ _ _ Steps) as Mem.
  assert (Transfer : forall b cap, native_root (lc_mem l) ro b cap -> native_root (lc_mem next) ro b cap).
  { intros b cap [|d obj Found]; [constructor|eapply RegionRoot; rewrite Mem; exact Found]. }
  split; intros p q ptr Win; destruct (trace _ _ _ _ _ _ _ _ _ _ V Plain Reads Env Ready Reach Steps Win)
    as [[Prev Same]|[[mid [Prefix [Need [Read (a & n & r & al & Pos & OK)]]]] Cell]].
  - destruct (Roots _ _ _ Prev) as (b & Ret & Native). exists b. split; [auto|].
    now apply Transfer.
  - destruct Win as (_ & Class & _ & _ & [off Slot] & _). rewrite Fn in Class,Slot.
    unfold access_res in OK. rewrite (regions _ _ _ _ _ Prefix) in OK.
    assert (NonNull : ptr_cap ptr <> CNone) by (intro Null; rewrite Null in OK; discriminate).
    assert (Home : exists lw, home_lower w more (lc_mem l) ro u lw (ptr_cap ptr)).
    { destruct (in_dec same_name p results) as [Defined|Other].
      - destruct (New p ptr off Defined Class Slot Cell); [contradiction|assumption].
      - destruct (carry_path _ _ _ _ _ _ _ V Plain Reads Env Ready Reach Prefix) as (_ & Eq & Carry).
        destruct (Carry _ Need ltac:(now rewrite Eq) Other off ltac:(now rewrite Eq)) as [Earlier Input].
        rewrite Input in Read. eexists. eapply home_change; [exact (Old _ _ Class Earlier ltac:(simpl; tauto) Read _ Slot)|reflexivity|auto|auto|].
        intros y Meta. split; reflexivity. }
    destruct Home as [lw [[[Native Ret]|(b & obj & Found & _ & End & Cap & _)]|(fn & Cap & _)]].
    + exists lw. split; [tauto|now apply Transfer].
    + rewrite Cap in OK. pose proof (empty_access (lc_mem l) b obj (ro b) a n r al Found End Pos) as Bad.
      unfold access_res in Bad. congruence.
    + rewrite Cap in OK. discriminate.
  - rewrite Fn. rewrite Same by now left. exact (Homes _ _ _ Prev).
  - rewrite Fn. unfold read_temp in Cell. destruct (lf_store _ (pm_home _ _)) as [[x| |]| |]; try discriminate.
    destruct (lf_store _ (pm_lower _ _)); try discriminate. now injection Cell as <-.
Qed.

Lemma follow_body w md ge c l next K ro u :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> local_path ge (layout_of md) [] l next ->
  body_demands w md l u K ro -> reached md ge c next /\ body_demands w md next u K ro.
Proof.
  intros V Plain Reads Env Ready Reach Steps (Old & Roots & Homes).
  destruct (carry_path _ _ _ _ _ _ _ V Plain Reads Env Ready Reach Steps) as (Later & Fn & Carry).
  split; [exact Later|]. split.
  - intros n ptr Class Need Not Read off Slot.
    destruct (Carry n Need Class Not off Slot) as [Before Same]. rewrite Same in Read. rewrite Fn in Slot,Class.
    eapply home_change; [exact (Old _ _ Class Before Not Read _ Slot)|exact (regions _ _ _ _ _ Steps)|auto|auto|].
    intros y Meta. split; reflexivity.
  - exact (keep _ _ _ _ _ _ _ _ _ _ _ V Plain Reads Env Ready Reach Steps (fun _ H => H) Old Roots Homes ltac:(intros p ptr off [])).
Qed.

Lemma past_helper f D l lead i locs rest j :
  LocatedLive.ready f D (Exec l (lead ++ i :: locs ++ rest) j) ->
  LocatedAllocation.inst_call i <> Regs.RCallNone -> Fuse.prepared_insts locs = [] -> vacant f (Exec l rest j).
Proof.
  intros Ready Call Empty pm p q (lbl & tail & jump & blk & pre & Eq & B & Body & Check & _).
  injection Eq as <- <- <-. inversion Ready as [| |b k ins Found Reach Suffix Bound Scope]; subst.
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
