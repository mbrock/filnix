(** The register allocator proves its choices sound using a machine
    with one word per register or frame slot. The native execution
    model instead reads a word from eight bytes at an address.
    We show how to read the allocator's machine from the processor
    and how a load updates the same home in both models. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values.
From Nanofil Require Semantics.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Access Amd64AllocatedHome.
From Backend Require RegsProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Projecting the native state

    Each allocatable register supplies a full word. A frame offset
    denotes a word below the frame pointer. The allocator numbers
    temporaries, while the emitter looks them up by name. *)

Definition allocator_view s :=
  RegsProof.mkMach
    (fun r => get_reg S64 (home_register r) s)
    (fun off => read_at S64 (bytes s) (slot_address off s)).

Definition numbered_location rm (slot_of : nat -> Z) i :=
  match zmap_find_nat i rm with
  | Some r => PmReg r
  | None => PmSlot (slot_of i)
  end.

Lemma allocator_read rm slot_of s i :
  RegsProof.read_mach rm slot_of (allocator_view s) i =
  read_home s (numbered_location rm slot_of i).
Proof.
  unfold RegsProof.read_mach, numbered_location.
  destruct (zmap_find_nat i rm); reflexivity.
Qed.

Definition numbered_home rc rm slot_of i n :=
  key_pm_loc rc (KTmp n) = Some (numbered_location rm slot_of i).

Definition numbered_homes rc names rm slot_of live :=
  forall i, In i live ->
    exists n, nth_error names i = Some n /\ numbered_home rc rm slot_of i n.

(** The allocator's invariant gives the word in each live home.
    This includes pointer addresses. Their [[lower]] bounds must
    still be supplied separately from the root slots. *)
Lemma allocator_word rc rm slot_of s i n v :
  numbered_home rc rm slot_of i n ->
  (RegsProof.read_mach rm slot_of (allocator_view s) i = v <->
   allocated_word rc s n v).
Proof.
  intro H. rewrite allocator_read. split.
  - intro X. exists (numbered_location rm slot_of i). auto.
  - intros [l [Loc <-]]. unfold numbered_home in H. rewrite H in Loc. now injection Loc as <-.
Qed.

(** The live set used by the native proofs consists of the names
    at the allocator's live indices. *)
Definition live_names names live (n : name) :=
  exists i, In i live /\ nth_error names i = Some n.

Theorem allocator_represents rc names rm slot_of live tenv e s :
  numbered_homes rc names rm slot_of live ->
  RegsProof.state_agrees rm slot_of live tenv (allocator_view s) ->
  (forall i n v, In i live -> nth_error names i = Some n ->
    lookup n e = Some (WInt v) -> tenv i = wrap S64 v) ->
  allocated_represents rc (live_names names live) e s.
Proof.
  intros Homes Agree Values n v [i [Live Name]] Lookup.
  destruct (Homes i Live) as [n' [N H]]. rewrite Name in N. injection N as <-.
  apply (allocator_word _ _ _ _ _ _ _ H). rewrite (Agree i Live).
  exact (Values i n v Live Name Lookup).
Qed.

(** ## Updating a live set

    The allocator can reuse a register or a spill slot once its
    old value dies. When we observe a native write, the destination
    changes in both machines, as do reads through any alias. The
    allocator's collision condition rules out live aliases. *)

Lemma allocator_write_read rm slot_of s d v i :
  RegsProof.read_mach rm slot_of
    (RegsProof.write_mach rm slot_of (allocator_view s) d v) i =
  if pm_loc_eqb (numbered_location rm slot_of i) (numbered_location rm slot_of d)
  then v else read_home s (numbered_location rm slot_of i).
Proof.
  unfold RegsProof.read_mach, RegsProof.write_mach, numbered_location.
  destruct (zmap_find_nat d rm), (zmap_find_nat i rm); reflexivity.
Qed.

(** The destination may be dead immediately after the load. We
    still know its home, even when the new live set omits it. *)
Lemma allocator_written rc s t d n v rm slot_of i x :
  slots_laid_out (rc_cx rc) ->
  home_written rc s t n (numbered_location rm slot_of d) v ->
  numbered_home rc rm slot_of i x ->
  RegsProof.read_mach rm slot_of (allocator_view t) i =
    RegsProof.read_mach rm slot_of (RegsProof.write_mach rm slot_of (allocator_view s) d v) i.
Proof.
  intros L W H. rewrite allocator_write_read.
  destruct (pm_loc_eqb (numbered_location rm slot_of i) (numbered_location rm slot_of d))
    eqn:Same.
  - rewrite allocator_read, (proj1 (RegsProof.pm_loc_eqb_spec _ _) Same).
    exact (written_value _ _ _ _ _ _ W).
  - apply (allocator_word _ _ _ _ _ _ _ H).
    eapply home_written_other; [exact L|exact W| |].
    + unfold numbered_home in H. rewrite H, (written_location _ _ _ _ _ _ W).
      intro Eq. injection Eq as Eq. rewrite Eq, RegsProof.pm_loc_eqb_refl in Same.
      discriminate.
    + exists (numbered_location rm slot_of i). auto.
Qed.

(** A load with the native effect [home_written] implements the
    allocator's abstract write. We can therefore apply its proof
    that the write preserves agreement on the next live set. *)
Theorem allocator_load_agrees rc s t d n v rm slot_of names live tenv l :
  slots_laid_out (rc_cx rc) -> numbered_home rc rm slot_of d n ->
  numbered_homes rc names rm slot_of live ->
  home_written rc s t n l v ->
  RegsProof.dest_no_collision rm slot_of d live ->
  RegsProof.state_agrees rm slot_of (RegsProof.live_without d live) tenv (allocator_view s) ->
  RegsProof.state_agrees rm slot_of live (RegsProof.tenv_set tenv d v) (allocator_view t).
Proof.
  intros L D Homes W Apart Agree i Live.
  pose proof (written_location _ _ _ _ _ _ W) as Loc.
  unfold numbered_home in D. rewrite D in Loc. injection Loc as <-.
  destruct (Homes i Live) as [x [_ X]].
  rewrite (allocator_written _ _ _ _ _ _ _ _ _ _ L W X).
  exact (RegsProof.write_mach_step_sound _ _ _ _ _ _ _ Apart Agree i Live).
Qed.

(** An integer store leaves every live home untouched. The proof
    also applies on a rejected access, which writes no bytes. *)
Theorem allocator_store_agrees rc s t rm slot_of names live tenv :
  slots_laid_out (rc_cx rc) -> numbered_homes rc names rm slot_of live ->
  scratch_only s t ->
  (forall x, regs s RBP - cx_size (rc_cx rc) <= x < regs s RBP -> bytes t x = bytes s x) ->
  RegsProof.state_agrees rm slot_of live tenv (allocator_view s) ->
  RegsProof.state_agrees rm slot_of live tenv (allocator_view t).
Proof.
  intros L Homes [_ G] Frame Agree i Live.
  destruct (Homes i Live) as [n [_ N]]. apply (allocator_word _ _ _ _ _ _ _ N).
  eapply allocated_word_preserved; [exact L| | |exact Frame|].
  - apply G; discriminate.
  - intros r. apply G; destruct r; discriminate.
  - apply (allocator_word _ _ _ _ _ _ _ N). now apply Agree.
Qed.

(** ## The emitter's register map

    The validator indexes its assignment by the position of each
    temporary in the name list. The emitter turns this table into a
    map from names to registers. Distinct names ensure that later
    entries cannot overwrite an earlier assignment. *)

Local Lemma unchanged_name names idx rm acc n :
  ~ In n names ->
  nm_find n (build_name_reg_map names idx rm acc) = nm_find n acc.
Proof.
  revert idx acc. induction names as [|x xs IH]; intros idx acc Away; [reflexivity|].
  cbn [build_name_reg_map]. rewrite IH by (intro H; apply Away; now right).
  destruct (zmap_find_nat idx rm); [|reflexivity].
  rewrite nm_find_add. destruct (name_eqb n x) eqn:Eq; [|reflexivity].
  apply term_eqb_eq in Eq. exfalso. apply Away. left. now symmetry.
Qed.

Lemma register_assignment names idx rm acc i n :
  NoDup names -> nth_error names i = Some n -> nm_find n acc = None ->
  nm_find n (build_name_reg_map names idx rm acc) = zmap_find_nat (idx + i)%nat rm.
Proof.
  revert idx acc i. induction names as [|x xs IH]; intros idx acc [|i] Unique Name Absent;
    cbn [nth_error] in Name; try discriminate; inversion Unique as [|? ? Fresh Rest]; subst.
  - injection Name as ->. cbn [build_name_reg_map].
    rewrite unchanged_name by exact Fresh. rewrite Nat.add_0_r.
    destruct (zmap_find_nat idx rm); [rewrite nm_find_add, term_eqb_refl|]; auto.
  - cbn [build_name_reg_map]. rewrite Nat.add_succ_r.
    apply (IH (S idx) _ i Rest Name).
    destruct (zmap_find_nat idx rm); [|exact Absent].
    rewrite nm_find_add. destruct (name_eqb n x) eqn:Eq; [|exact Absent].
    apply term_eqb_eq in Eq. subst x. exfalso. apply Fresh. now apply nth_error_In in Name.
Qed.

Lemma build_rctx_regs p names cmap rm :
  rc_reg (build_rctx p names cmap rm) = build_name_reg_map names O rm nm_empty.
Proof.
  unfold build_rctx.
  destruct (fold_left plain_slot _ _) as [[slots locals] len].
  destruct (place_callee_saves _ _ _) as [saves plain].
  destruct (fold_left (lower_slot _) _ _). reflexivity.
Qed.

(** The validator also takes the offset of each spill as an input.
    We require the emitter's offset for a live spill and need no
    offset at all for a temporary assigned to a register. *)
Theorem build_numbered_homes p names cmap rm slot_of live :
  let rc := build_rctx p names cmap rm in
  NoDup names ->
  (forall i, In i live -> exists n, nth_error names i = Some n /\
    (zmap_find_nat i rm = None -> slot (rc_cx rc) (KTmp n) = Some (slot_of i))) ->
  numbered_homes rc names rm slot_of live.
Proof.
  intros rc Unique Spill i Live. destruct (Spill i Live) as [n [Name Offset]].
  exists n. split; [exact Name|].
  pose proof (build_rctx_regs p names cmap rm) as Reg. fold rc in Reg.
  unfold numbered_home, key_pm_loc, numbered_location. rewrite Reg.
  rewrite (register_assignment names O rm nm_empty i n Unique Name (nm_find_empty _ _)).
  cbn [Nat.add]. destruct (zmap_find_nat i rm); [reflexivity|].
  now rewrite Offset.
Qed.

(** ## Numbering a function

    The allocator assigns each new name the next available index.
    A later definition of the same name keeps its original index.
    The name list grows in reverse order during this pass. *)

Local Definition numbered (st : nmap nat * ZMap.t class * list name * nat) :=
  let '(tm, _, names, count) := st in
  List.length names = count /\ NoDup names /\
  forall i n, nth_error (rev names) i = Some n <-> nm_find n tm = Some i.

Local Lemma record_numbered st d k :
  numbered st -> numbered (record_temp_def st d k).
Proof.
  destruct st as [[[tm cm] names] count]. unfold record_temp_def.
  destruct (nm_mem d tm) eqn:Mem; [auto|].
  assert (Fresh : nm_find d tm = None).
  { unfold nm_mem in Mem. destruct (nm_find d tm); [discriminate|reflexivity]. }
  intros [<- [Unique Lookup]]. split; [reflexivity|]. split.
  - constructor; [|exact Unique]. intro H. apply in_rev in H.
    apply In_nth_error in H as [i H]. apply Lookup in H. congruence.
  - intros i n. cbn [rev]. rewrite nm_find_add.
    destruct (Nat.lt_ge_cases i (List.length (rev names))) as [Before|After].
    + rewrite nth_error_app1 by exact Before. rewrite Lookup.
      destruct (name_eqb n d) eqn:Eq; [|reflexivity].
      apply term_eqb_eq in Eq. subst n. rewrite Fresh.
      rewrite length_rev in Before. split; [discriminate|intro E; injection E; lia].
    + rewrite nth_error_app2 by exact After.
      assert (No : nth_error (rev names) i <> Some n).
      { rewrite (proj2 (nth_error_None _ _) After). discriminate. }
      rewrite length_rev in After |- *.
      destruct (name_eqb n d) eqn:Eq.
      * apply term_eqb_eq in Eq. subst n.
        destruct (i - List.length names)%nat as [|n0] eqn:Diff.
        -- assert (i = List.length names) by lia. now subst i.
        -- destruct n0; split; try discriminate; intro E; injection E; lia.
      * rewrite <- Lookup. destruct (i - List.length names)%nat as [|n0].
        -- cbn [nth_error]. split; [|contradiction].
           intro E. injection E as ->. now rewrite term_eqb_refl in Eq.
        -- destruct n0; (split; [discriminate|contradiction]).
Qed.

(** Looking up a numbered temporary by name recovers its register
    assignment. This correspondence holds before the validator
    makes any restrictions on the assignment. *)
Theorem function_numbered f :
  let '(tm, _, names, count) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  List.length names = count /\ NoDup (rev' names) /\
  (forall i n, nth_error (rev' names) i = Some n <-> nm_find n tm = Some i) /\
  (forall rm p r, nm_find p (build_name_reg_map (rev names) O rm nm_empty) = Some r ->
    exists i, nm_find p tm = Some i /\ zmap_find_nat i rm = Some r).
Proof.
  assert (Params : forall ps st, numbered st -> numbered (number_params ps st)).
  { induction ps as [|[k d] ps IH]; intros st N; [exact N|]. now apply IH, record_numbered. }
  assert (Phis : forall ph st, numbered st -> numbered (number_phis ph st)).
  { induction ph as [|[d k ps] ph IH]; intros st N; [exact N|]. now apply IH, record_numbered. }
  assert (Defs : forall ds st, numbered st -> numbered (number_inst_defs ds st)).
  { induction ds as [|[d k] ds IH]; intros st N; [exact N|]. now apply IH, record_numbered. }
  assert (Insts : forall ins st, numbered st -> numbered (number_block_insts ins st)).
  { induction ins as [|i ins IH]; intros st N; [exact N|]. now apply IH, Defs. }
  assert (Blocks : forall bs st, numbered st -> numbered (number_func_blocks bs st)).
  { induction bs as [|b bs IH]; intros st N; [exact N|]. now apply IH, Insts, Phis. }
  assert (Initial : numbered (nm_empty, ZMap.empty class, [], O)).
  { split; [reflexivity|]. split; [constructor|].
    intros [|i] n; rewrite nm_find_empty; split; discriminate. }
  pose proof (Blocks (fn_blocks f) _ (Params (body_params f) _ Initial)) as Result.
  destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  destruct Result as [Len [Unique Lookup]]. unfold rev'. rewrite <- rev_alt.
  split; [exact Len|]. split; [now apply NoDup_rev|]. split; [exact Lookup|].
  intros rm p r Reg.
  assert (Dec : forall x y : name, {x = y} + {x <> y}).
  { intros x y. destruct (name_eqb x y) eqn:Eq.
    - left. now apply term_eqb_eq.
    - right. intro E. subst y. now rewrite term_eqb_refl in Eq. }
  destruct (in_dec Dec p (rev names)) as [Present|Absent].
  - apply In_nth_error in Present as [i N].
    exists i. split; [now apply Lookup|].
    rewrite (register_assignment _ _ _ _ _ _ (NoDup_rev Unique) N
               (nm_find_empty _ _)) in Reg. exact Reg.
  - rewrite unchanged_name, nm_find_empty in Reg by exact Absent. discriminate.
Qed.
