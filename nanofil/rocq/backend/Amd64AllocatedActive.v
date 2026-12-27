(** A client can check a proposed live set against the compiler's
    list of touches. We check the classes and the touches before
    and after the instruction. A successful test rules out
    collisions between the spills without comparing their offsets. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate.
From Backend Require Import Plan Fuse Liveness FrameSlots Abi Regs RegsProof
  Amd64Layout Amd64Survives Amd64AllocatedState Amd64AllocatedSpill
  Amd64AllocatedChoice Amd64AllocatedTouches Amd64AllocatedCoverage.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Checking a point

    Each test looks for a definition or use on one side of the
    point. A definition or use at the point itself can satisfy
    both tests. *)

Definition seen_on (side : Z -> bool) n :=
  existsb (fun t =>
    match fst t with
    | TouchPlain ns => side (snd t) && existsb (name_eqb n) ns
    | _ => false
    end).

Local Lemma seen_on_sound side n ts :
  seen_on side n ts = true -> exists x, touched n x ts /\ side x = true.
Proof.
  intro Seen. apply existsb_exists in Seen as [[[ns|ns|ns] x] [Here Match]];
    try discriminate.
  apply andb_true_iff in Match as [Point Has].
  apply existsb_exists in Has as [m [Occurs Same]]. apply term_eqb_eq in Same. subst m.
  exists x. split; [exists ns; auto|exact Point].
Qed.

Definition point_test f names cm live x :=
  match fused_blocks (fn_params f) (fn_blocks f) with
  | Some bs =>
      match temp_liveness bs with
      | Some (lin,lout) =>
          let ts := touch_log (body_params f) bs lin lout in
          forallb (fun i =>
            match nth_error names i, zmap_find_nat i cm with
            | Some n, Some k =>
                negb (Validate.proof_class k) &&
                seen_on (fun a => a <=? x) n ts && seen_on (fun b => x <=? b) n ts
            | _, _ => false
            end) live
      | None => false
      end
  | None => false
  end.

Lemma point_test_sound f names cm live x :
  point_test f names cm live x = true ->
  (forall i, In i live -> value_index cm i) /\
  live_at f x (live_names names live).
Proof.
  unfold point_test.
  destruct (fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
  destruct (temp_liveness bs) as [[lin lout]|] eqn:Live; [|discriminate].
  intro Check. rewrite forallb_forall in Check. split.
  - intros i Here. specialize (Check i Here).
    destruct (nth_error names i); [|discriminate].
    destruct (zmap_find_nat i cm) as [k|] eqn:Class; [|discriminate].
    rewrite !andb_true_iff, negb_true_iff in Check. exists k. tauto.
  - intros blocks lin' lout' Eq Flow n [i [Here At]].
    rewrite Fused in Eq. injection Eq as <-. rewrite Live in Flow. injection Flow as <- <-.
    specialize (Check i Here). rewrite At in Check. destruct (zmap_find_nat i cm); [|discriminate].
    rewrite !andb_true_iff in Check. destruct Check as [[_ A] B].
    apply seen_on_sound in A as [a [Before Lo]].
    apply seen_on_sound in B as [b [After Hi]].
    exists a,b. split; [exact Before|]. split; [exact After|].
    split; now apply Z.leb_le.
Qed.

Definition active_at f live x :=
  let '(_,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  point_test f (rev' ns) cm live x.

(** ## Applying the result to an accepted function

    The live sets may differ between writes. A single assignment
    supplies all the spill offsets, and we can use it at any point
    that passes the test. *)

Theorem active_spills sy f plan code :
  lower_function sy f = Some plan -> function_code_allocated sy f plan = Some code ->
  locals_sized plan ->
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let names := rev' ns in
  exists rc rm pre post,
    code = pre ++ reblocks_lines_acc rc (allocated_blocks plan) [] ++ post /\
    accepted_map f plan tm cm rm /\ value_homes rc names cm rm /\
    forall ds after x, active_at f (ds ++ after) x = true ->
      unmapped_slot_ok rm (computed_slot_of rc names) ds after.
Proof.
  intros Lower Compiled Locals.
  destruct (allocated_body_choice _ _ _ _ Compiled)
    as [rc [pre [gap [post [Selected [Body _]]]]]].
  pose proof (live_spills _ _ _ _ Lower Locals Selected) as Spills.
  unfold active_at. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Spills as [rm [Map [Homes Safe]]].
  exists rc,rm,(pre ++ rentry_lines rc (entry_plan f plan)).
  eexists. split; [rewrite <- app_assoc; exact Body|]. split; [exact Map|].
  split; [exact Homes|]. intros ds after x Test.
  destruct (point_test_sound _ _ _ _ _ Test) as [Typed Active].
  exact (Safe ds after x Typed Active).
Qed.
