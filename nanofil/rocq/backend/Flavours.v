(** A caller can keep a pointer in a local object while a library
    function returns another pointer to the same object. The two
    pointers must agree on the object's read-only flag. We show how
    to preserve this agreement across IR steps and [[external-call|library calls]]. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Dominance Walk Invariant Identity Steps ExternalCalls ExternalMachine Single.
From Backend Require Import Located LocatedAllocation LocatedMemory LocatedResult LocatedBindings LocatedSharedCaps LocatedLive LocatedCuts OpenIR.
From Backend Require SelectTyped Gimso SelectRuntime LocatedTyped.
From Backend Require Import InitialCaps InitialStep.
From Backend Require Marked.
Import ListNotations.

(** The library may choose flags for new objects. It must keep the
    flags of all previous objects, even those it frees. *)
Definition flavour_kept ge site xs m o t := forall flag, flavoured flag ge xs m ->
  exists flag' ys, result_packet (site_result site) o ys /\ flavoured flag' ge ys t /\
    forall i r, object_region i (m_regions m) = Some r -> flag' i = flag i.
Definition keeps_flavours (E : effect) := forall ge s xs m o t, E ge s xs m o t -> flavour_kept ge s xs m o t.
Definition flagged : effect := fun ge s xs m o t => E_safe ge s xs m o t /\ flavour_kept ge s xs m o t.
Theorem flagged_keeps : keeps_flavours flagged.
Proof. intros ge s xs m o t [_ H]. exact H. Qed.

Definition policy (track : bool) (flag : oid -> bool) i ro := track = true -> flag i = ro.
Definition sourced track ge c := canonical_environment ge /\ canonical_memory (c_mem c) /\
  state_form (ge_module ge) c /\ exists flag, Marked.safe_state (policy track flag) ge c.

Lemma split_cap track flag m k c : Marked.registered_cap (policy track flag) m k c <->
  InitialCaps.registered_cap m k c /\ (track = true -> flavour flag c).
Proof.
  destruct c; cbn [Marked.registered_cap InitialCaps.registered_cap flavour]; try tauto.
  all: split; [intros (r & F & K & R); split; [now exists r|exact R]|intros [(r & F & K) R]; exists r; auto].
Qed.

Lemma split_sources track flag ge xs m : Marked.sources_ok (policy track flag) ge xs m <->
  InitialCaps.sources_ok ge xs m /\ (track = true -> flavoured flag ge xs m).
Proof.
  split.
  - intros (G & A & X). split.
    + split; [intros p I; exact (proj1 (proj1 (split_cap _ _ _ _ _) (G p I)))|].
      split; [intro a; exact (proj1 (proj1 (split_cap _ _ _ _ _) (A a)))|].
      intros p I. exact (proj1 (proj1 (split_cap _ _ _ _ _) (X p I))).
    + intro T. split; [intros p I; exact (proj2 (proj1 (split_cap _ _ _ _ _) (G p I)) T)|].
      split; [intro a; exact (proj2 (proj1 (split_cap _ _ _ _ _) (A a)) T)|].
      intros p I. exact (proj2 (proj1 (split_cap _ _ _ _ _) (X p I)) T).
  - intros [(G & A & X) Flags]. split.
    + intros p I. apply split_cap. split; [auto|intro T; exact (proj1 (Flags T) p I)].
    + split.
      * intro a. apply split_cap. split; [exact (A a)|intro T; exact (proj1 (proj2 (Flags T)) a)].
      * intros p I. apply split_cap. split; [exact (X p I)|intro T; exact (proj2 (proj2 (Flags T)) p I)].
Qed.

(** We can change the flags of identities that have no region yet.
    No argument, saved caller or memory slot can name such an identity. *)
Lemma reflag track flag flag' ge c :
  (forall i r, object_region i (m_regions (c_mem c)) = Some r -> flag' i = flag i) ->
  Marked.safe_state (policy track flag) ge c -> Marked.safe_state (policy track flag') ge c.
Proof.
  intros Agree (((G & A & _) & (Env & Snap) & Stack) & Pts).
  assert (Move : forall k cap, Marked.registered_cap (policy track flag) (c_mem c) k cap ->
    Marked.registered_cap (policy track flag') (c_mem c) k cap).
  { intros k cap. destruct cap; try exact (fun x => x); intros (r & F & K & R); exists r.
    all: split; [exact F|].
    all: split; [exact K|unfold policy; rewrite (Agree _ _ F); exact R]. }
  assert (Save : forall f e, Marked.safe_env (policy track flag) f (c_mem c) e ->
    Marked.safe_env (policy track flag') f (c_mem c) e).
  { intros f e Old n p H. destruct (Old _ _ H); [now left|right; now apply Move]. }
  split; [|exact Pts]. split.
  - split; [intros p I; apply Move; auto|]. split; [intro a; exact (Move _ _ (A a))|contradiction].
  - split; [split; [auto|]|eapply Forall_impl; [|exact Stack]; intros [fr pd] X; now apply Save].
    destruct (fr_at (c_frame c)); try exact I. eapply Forall_impl; [|exact Snap].
    intros [n|p|a b] Good; [exact I|exact (Move _ _ Good)|exact I].
Qed.

Lemma provider track E ge site xs m o t flag ys :
  (track = true -> keeps_flavours E) -> E ge site xs m o t -> result_packet (site_result site) o ys ->
  (track = true -> flavoured flag ge xs m) -> exists flag',
  (forall i r, object_region i (m_regions m) = Some r -> flag' i = flag i) /\
  (track = true -> flavoured flag' ge ys t).
Proof.
  intros F H Packet Flags. destruct track.
  - destruct (F eq_refl _ _ _ _ _ _ H flag (Flags eq_refl)) as (flag' & zs & P & After & Agree).
    assert (zs = ys) by (destruct (site_result site),o; cbn in P,Packet; tauto || intuition congruence).
    subst zs. exists flag'. auto.
  - exists flag. split; [reflexivity|discriminate].
Qed.

(** ## From entry to an outside call

    We do not know which address the allocator will choose. We do know
    whether the next allocation will hold a read-only copy of the
    arguments or a writable object. We can therefore choose the same
    flag for every identity that the allocator might return. *)
Theorem run track E md ge c d : valid md = Some true -> ge_module ge = md -> Marked.deallocator ge ->
  keeps_sources E -> keeps_canonical E -> (track = true -> keeps_flavours E) ->
  open_reachable E ge c d -> sourced track ge c -> sourced track ge d.
Proof.
  intros V <- Free Keep Bytes Flags Run. induction Run as [c d Step|c|c u d L IH R IH']; [|auto|auto].
  intros (Env & Mem & Form & flag & Safe). split; [exact Env|]. destruct Step as [c d S|c site xs o t e Site X Effect Bind].
  - split; [exact (memory_step _ _ _ Env Mem S)|]. split; [exact (state_step _ _ _ _ V eq_refl Env Mem S Form)|].
    exists (fun i => match object_region i (m_regions (c_mem c)) with
      | Some _ => flag i | None => match fr_at (c_frame c) with Snapshot _ _ => true | _ => false end end).
    eapply Marked.clean_step; [exact V|exact Free|exact Mem| |exact Form| |exact S].
    + intros b _. now rewrite unused_id.
    + eapply reflag; [|exact Safe]. intros i r F. now rewrite F.
  - split; [exact (Bytes _ _ _ _ _ _ Effect)|].
    pose proof (Marked.site_sources _ _ _ _ _ _ V Form (proj1 Safe) Site X) as Good.
    apply split_sources in Good as [Sources Marks].
    destruct (Keep _ _ _ _ _ _ Effect Sources) as (Later & ys & Packet & Returned).
    split.
    + destruct Form as (Stack & M & B & D & R & Pr).
      destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind).
      split; [exact Stack|]. rewrite At in R.
      pose proof (route_ready _ _ _ _ _ _ V M R (instr _ _ i _ _)) as Next.
      assert (Defs : incl (inst_temp_defs i) (function_temps (fr_fn (c_frame c)))).
      { inversion R as [| |b k ins F Reach K Bound Scope]; subst.
        intros z Z. apply inventory_in. apply in_or_app. right. apply in_flat_map. exists b.
        split; [exact (proj1 (find_block_in _ _ _ F))|]. apply in_or_app. right. apply in_flat_map.
        exists i. split; [exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K)))|exact Z]. }
      destruct Kind as [->|[q ->]]; rewrite ?call_defs, ?raw_call_defs in Next;
        destruct (SelectTyped.import_form _ _ (site_result site) _ _ _ _ _ V M Defs B Pr Packet Bind) as [After Present];
        exact (conj M (conj After (ex_intro _ _ (conj Next Present)))).
    + destruct (provider _ _ _ _ _ _ _ _ _ _ Flags Effect Packet Marks) as (next & Agree & Final).
      destruct (proj2 (split_sources track next ge ys t) (conj Returned Final)) as (G & Aux & Results).
      exists next. destruct (reflag _ _ _ _ _ Agree Safe) as ((_ & (Old & _) & Stack) & Points). split; [|exact Points].
      split; [exact (conj G (conj Aux (fun _ H => False_rect _ H)))|]. split.
      * split; [|exact I]. eapply Marked.clean_result; [exact (Marked.safe_later _ _ _ _ _ Later Old)|exact Packet| |exact Bind].
        apply Forall_forall. intros [n|p|a b] Member; [exact I|now apply Results|exact I].
      * eapply Forall_impl; [|exact Stack]. intros [fr pd] S. exact (Marked.safe_later _ _ _ _ _ Later S).
Qed.

Theorem source_run E md ge c d : valid md = Some true -> ge_module ge = md -> Marked.deallocator ge ->
  keeps_sources E -> keeps_canonical E -> open_reachable E ge c d -> sourced false ge c -> sourced false ge d.
Proof. intros V G F K B. exact (run false E md ge c d V G F K B ltac:(discriminate)). Qed.

Theorem flagged_run E md ge c d : valid md = Some true -> ge_module ge = md -> Marked.deallocator ge ->
  keeps_sources E -> keeps_canonical E -> keeps_flavours E -> open_reachable E ge c d -> sourced true ge c -> sourced true ge d.
Proof. intros V G F K B H. exact (run true E md ge c d V G F K B (fun _ => H)). Qed.

(** The entry memory must list every data object that the global table
    names. The table must omit thread-local rows because the runtime
    creates those objects on demand. *)
Theorem source_entry w md ge c fr fuel : valid md = Some true -> Gimso.program_environment md ge ->
  SelectRuntime.ready w md c -> initially ge c ->
  call_frame (SelectTerms.call_function c) (SelectTerms.call_arguments c) = Some fr ->
  sourced true ge (mkConfig fr [] (SelectTerms.call_memory c) fuel).
Proof.
  intros V [<- Env] Ready (S & flag & Flav) Frame.
  pose proof (SelectRuntime.initial_bytes _ _ _ Ready) as Bytes.
  split; [exact Env|]. split; [exact Bytes|]. split.
  - destruct (SelectTyped.argument_bounds _ _ _ V Ready) as (M & Ptr & A).
    refine (LocatedTyped.bindings_run _ _ _ _ _ fuel _ V eq_refl M Env Bytes Ptr _ _ _ (rt_refl _ _ _)).
    + unfold LocatedTyped.canonical_args. pose proof (Forall2_length A) as Len. rewrite length_map in Len.
      rewrite firstn_all2; [exact A|now rewrite Len].
    + exists fr. auto.
  - destruct (proj2 (split_sources true flag _ _ _) (conj S (fun _ => Flav))) as (G & Aux & Args).
    exists flag. split; [|constructor]. split; [split; [exact G|split; [exact Aux|contradiction]]|].
    split; [|constructor]. assert (All : Forall (Marked.clean (policy true flag) (SelectTerms.call_memory c)) (SelectTerms.call_arguments c)).
    { apply Forall_forall. intros [n|p|a b] Member; [exact I|now apply Args|exact I]. }
    exact (Marked.clean_packet _ _ _ _ _ _ All All Frame).
Qed.

Theorem at_call ge c site xs : valid (ge_module ge) = Some true -> sourced true ge c -> open_site ge c site ->
  map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs ->
  sources_ok ge xs (c_mem c) /\ exists flag, flavoured flag ge xs (c_mem c).
Proof.
  intros V (_ & _ & Form & flag & Safe) Site X.
  pose proof (Marked.site_sources _ _ _ _ _ _ V Form (proj1 Safe) Site X) as Good.
  apply split_sources in Good as [S F]. split; [exact S|exists flag; auto].
Qed.
