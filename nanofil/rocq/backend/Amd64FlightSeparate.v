(** The allocator can fuse a pointer calculation with a checked
    access only when the access makes no helper calls. Pointer
    stores and atomic pointer loads can call the runtime. In
    these cases the two instructions stay together in the block
    and the calculation writes the pointer to its own home. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Layout EmitInst Emit Regs Amd64Frame Amd64Layout
  Amd64Callee Amd64FlightAdd Amd64Survives.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Which accesses can fuse

    The selector checks the call status before it considers the
    number of uses of the computed address. We follow the selected
    instructions into the block, including its final comparison. *)

Local Lemma selected_flight reads i first j second ei :
  try_fuse_flight reads i first j second = Some ei ->
  exists d o args lower n rights al ac,
    first = PInst (FPlain (Flight d o args lower)) /\
    second = PInst (FFused (Check 0 n rights al) ac) /\
    ei = EFlightFused i j d o args lower (mkKind n (rights_write rights) al) ac /\
    access_call ac = RCallNone.
Proof.
  unfold try_fuse_flight.
  destruct first as [[ins| | |]|]; try discriminate.
  destruct ins; try discriminate.
  destruct second as [[|test ac| |]|]; try discriminate.
  destruct test; try discriminate.
  match goal with
  | |- (match ?z with 0 => _ | _ => _ end) = _ -> _ => destruct z; try discriminate
  end.
  destruct (_ && _) eqn:OK; [|discriminate].
  repeat rewrite andb_true_iff in OK. destruct OK as [[[ _ Call] _] _].
  intro H. injection H as <-. do 8 eexists. do 3 (split; [reflexivity|]).
  now destruct (access_call ac).
Qed.

Local Lemma built_flight reads idx ps acc i j d o args lower ck ac :
  let ei := EFlightFused i j d o args lower ck ac in
  In ei (build_einsts_rev reads idx ps acc) ->
  In ei acc \/ access_call ac = RCallNone.
Proof.
  intros ei. revert ps idx acc. fix IH 1.
  intros [|first tail] idx acc H; [now left|].
  destruct tail as [|second rest] eqn:Tail.
  - destruct H as [Eq|Seen]; [discriminate|now left].
  - cbn [build_einsts_rev] in H.
    destruct (try_fuse_flight _ _ _ _ _) as [found|] eqn:Fused.
    + destruct (IH _ _ _ H) as [[Eq|Seen]|Call]; [|now left|now right].
      destruct (selected_flight _ _ _ _ _ _ Fused)
        as (d' & o' & args' & lw & n & r & al & access & _ & _ & Code & Call).
      rewrite Code in Eq. unfold ei in Eq. right. congruence.
    + pose proof (IH tail (idx+1) (EPlain idx first :: acc)) as Next.
      rewrite Tail in Next. destruct (Next H) as [[Eq|Seen]|Call]; [discriminate|now left|now right].
Qed.

Theorem fused_flight_noncalling reads b i j d o args lower ck ac :
  In (EFlightFused i j d o args lower ck ac) (eb_insts (build_eblock reads b)) ->
  access_call ac = RCallNone.
Proof.
  pose proof (built_flight reads 0 (pb_insts b) [] i j d o args lower ck ac) as Built.
  unfold build_eblock. remember (build_einsts_rev reads 0 (pb_insts b) []) as eis.
  repeat match goal with
  | |- In _ (eb_insts (match ?x with _ => _ end)) -> _ => destruct x
  end.
  all: cbn [eb_insts]; unfold rev'; rewrite <- rev_alt, <- in_rev; intro Seen;
       destruct Built; cbn [In] in *; tauto.
Qed.

Lemma store_pointer_calls off v place effects :
  access_call (AStorePointer off v place effects) <> RCallNone.
Proof. discriminate. Qed.

Lemma atomic_read_calls dst off place :
  access_call (ALoadPointer dst off Validate.atomic_load_effects place) <> RCallNone.
Proof. discriminate. Qed.

(** ## Keeping both instructions

    A calling access cannot fuse with its left neighbor. The
    pointer calculation itself cannot be the second half of a
    fusion. We can therefore identify the adjacent pair in the
    selected block and keep both instruction indices. *)

Definition separate_add p d delta := PInst (FPlain (flight_add p d delta)).

Local Lemma built_suffix reads idx ps acc :
  exists lo, build_einsts_rev reads idx ps acc = lo ++ acc.
Proof.
  revert ps idx acc. fix IH 1.
  intros [|first tail] idx acc; [exists []; reflexivity|].
  destruct tail as [|second rest] eqn:Tail.
  - exists [EPlain idx first]. reflexivity.
  - cbn [build_einsts_rev].
    destruct (try_fuse_flight _ _ _ _ _) as [found|].
    + destruct (IH rest (idx+2) (found :: acc)) as [lo ->].
      exists (lo ++ [found]). now rewrite <- app_assoc.
    + destruct (IH tail (idx+1) (EPlain idx first :: acc)) as [lo H].
      rewrite Tail in H. exists (lo ++ [EPlain idx first]). rewrite <- app_assoc. exact H.
Qed.

Local Lemma calling_head reads idx test ac rest acc :
  let second := PInst (FFused test ac) in
  exists lo, build_einsts_rev reads idx (second :: rest) acc =
    lo ++ EPlain idx second :: acc.
Proof.
  intros second. destruct rest; [exists []; reflexivity|].
  exact (built_suffix reads (idx+1) (p :: rest) (EPlain idx second :: acc)).
Qed.

Local Lemma add_before_call reads idx p d delta test ac before after acc :
  access_call ac <> RCallNone ->
  let first := separate_add p d delta in
  let second := PInst (FFused test ac) in
  exists i lo hi, build_einsts_rev reads idx (before ++ first :: second :: after) acc =
    lo ++ EPlain (i+1) second :: EPlain i first :: hi.
Proof.
  intros Call first second. revert before idx acc. fix IH 1.
  intros [|pi rest] idx acc.
  - cbn [app build_einsts_rev].
    destruct (try_fuse_flight _ _ _ _ _) eqn:Select.
    + destruct (selected_flight _ _ _ _ _ _ Select)
        as (x & o & args & lw & n & r & al & access & _ & Eq & _ & None).
      unfold second in Eq. congruence.
    + destruct (calling_head reads (idx+1) test ac after (EPlain idx first :: acc))
        as [lo H]. now exists idx, lo, acc.
  - destruct rest as [|pj tail] eqn:Rest.
    + cbn [app build_einsts_rev].
      destruct (try_fuse_flight _ _ _ _ _) eqn:Select.
      * destruct (selected_flight _ _ _ _ _ _ Select)
          as (x & o & args & lw & n & r & al & access & _ & Eq & _).
        discriminate Eq.
      * pose proof (IH rest (idx+1) (EPlain idx pi :: acc)) as H.
        now rewrite Rest in H.
    + cbn [app build_einsts_rev].
      destruct (try_fuse_flight _ _ _ _ _) as [found|].
      * exact (IH tail (idx+2) (found :: acc)).
      * pose proof (IH rest (idx+1) (EPlain idx pi :: acc)) as H.
        now rewrite Rest in H.
Qed.

Local Lemma pair_after_let ls i d k o args j first test ac :
  let second := EPlain (j+1) (PInst (FFused test ac)) in
  let pair := fun xs => exists lo hi, xs = lo ++ second :: EPlain j first :: hi in
  pair (EPlain i (PInst (FPlain (Let d k o args))) :: ls) -> pair ls.
Proof.
  intros second pair [[|x lo] [hi H]]; [discriminate|].
  injection H as _ H. now exists lo, hi.
Qed.

Local Lemma reverse_pair xs i first second (lab : name) :
  (exists lo hi, xs = lo ++ EPlain (i+1) second :: EPlain i first :: hi) ->
  exists pre post, lab = lab /\ rev xs = pre ++ EPlain i first :: EPlain (i+1) second :: post.
Proof.
  intros [lo [hi ->]]. exists (rev hi), (rev lo).
  rewrite rev_app_distr. cbn [rev]. now rewrite <- !app_assoc.
Qed.

Theorem separate_call_selected reads b p d delta test ac before after :
  let first := separate_add p d delta in
  let second := PInst (FFused test ac) in
  let eb := build_eblock reads b in
  pb_insts b = before ++ first :: second :: after ->
  access_call ac <> RCallNone ->
  exists i pre post,
    eb_label eb = pb_label b /\
    eb_insts eb = pre ++ EPlain i first :: EPlain (i+1) second :: post.
Proof.
  intros first second eb Inst Call.
  destruct (add_before_call reads 0 p d delta test ac before after [] Call) as [i Pair].
  fold first second in Pair. rewrite <- Inst in Pair.
  exists i. unfold eb, build_eblock.
  remember (build_einsts_rev reads 0 (pb_insts b) []) as eis.
  repeat match goal with
  | |- context [eb_label (match ?x with _ => _ end)] => destruct x
  end.
  all: cbn [eb_label eb_insts]; unfold rev'; rewrite <- rev_alt; apply reverse_pair;
       first [exact Pair | apply pair_after_let in Pair; exact Pair |
         apply pair_after_let in Pair; apply pair_after_let in Pair; exact Pair].
Qed.

(** We locate both instructions in the same function and recover
    the call guarantees for that exact allocation. The emitter
    can still choose a register or a spill for the intermediate
    address. *)
Theorem separate_call_code sy f plan code b p d delta test ac before after :
  let first := separate_add p d delta in
  let second := PInst (FFused test ac) in
  function_code_allocated sy f plan = Some code -> In b (pl_blocks plan) ->
  pb_insts b = before ++ first :: second :: after ->
  access_call ac <> RCallNone ->
  exists rc i pre mid post,
    code = pre ++ rentry_lines rc (entry_plan f plan) ++ mid ++
           reinst_lines rc (pb_label b) (EPlain i first) ++
           reinst_lines rc (pb_label b) (EPlain (i+1) second) ++ post /\
    (locals_sized plan -> slots_laid_out (rc_cx rc) /\ origin_layout (rc_cx rc)) /\
    (access_call ac = RCallDuringReads ->
      forall x, In x (pinst_uses second) -> survives_call rc x) /\
    ((forall ctx, lines_reach_safepoint (reinst_lines ctx (pb_label b) (EPlain (i+1) second))
                    = true) -> rc_framed rc = true).
Proof.
  intros first second Run Block Inst Call.
  destruct (allocated_body_survives _ _ _ _ Run)
    as [rc [start [gap [end_ [-> [Layout [Reads Frame]]]]]]].
  set (reads := plan_read_counts_acc (pl_blocks plan) nm_empty).
  destruct (separate_call_selected reads b p d delta test ac before after Inst Call)
    as [i [left [right [Label Selected]]]].
  pose proof (selected_block_in plan b Block) as B. fold reads in B.
  set (pair := [EPlain i first; EPlain (i+1) second]).
  destruct (emitted_sequence rc _ [] _ left pair right B Selected) as [pre [post Body]].
  exists rc, i, start, pre, (post ++ gap ++
    flat_map (rcheck_fail_block rc) (access_check_kinds (pl_blocks plan)) ++ end_).
  split.
  - rewrite Label in Body. cbn [pair flat_map] in Body. rewrite app_nil_r in Body.
    rewrite Body. now rewrite !app_assoc.
  - split; [exact Layout|]. split.
    + intros During x Use. apply (Reads _ (EPlain (i+1) second) x B); [|exact During|exact Use].
      rewrite Selected. apply in_or_app. right. right. now left.
    + intro Calls. apply Frame. intro ctx.
      destruct (emitted_sequence ctx _ [] _ left pair right B Selected) as [l [r Eq]].
      rewrite Label in Eq. cbn [pair flat_map] in Eq. rewrite Eq.
      unfold lines_reach_safepoint in *. rewrite !existsb_app, Calls.
      now rewrite !orb_true_r.
Qed.
