(** The callee may have no name for a table that the caller reads.
    We keep its identity in the initial region list and transport the
    globals of each file as the program allocates and frees objects. *)
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate
  Cfg Dominance Sites Walk Invariant Identity Steps Evidence ExternalCalls ExternalMachine Single.
From Backend Require Import LocatedAllocation LocatedLive LocatedCuts LocatedSharedCaps LocatedBindings
  LocatedMemory LocatedResult OpenIR LinkedIR ColdContents ColdPermission.
From Backend Require Marked LinkedRows ColdAddress ColdCut ColdAtomic.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.
Variable p : Z.
Variable extra : list ptr.
Variable L : links.
Local Abbreviation tag := (mark p).

Definition catalog m :=
  (exists r, object_region (global_id p) (m_regions m) = Some r /\ r_kind r = GlobalData) /\
  forall ge n dst f, L ge n = Some (dst,f) -> forall q, In q (map snd (ge_globals dst)) ->
    Marked.registered_cap tag m (eq GlobalData) (ptr_cap q).

Lemma later m t : catalog m -> persists m t -> catalog t.
Proof.
  intros [(r & At & Kind) G] P. split.
  - destruct (P _ _ At) as [Same|Dead]; [now exists r|].
    exists (freed_region r). now split.
  - intros ge n dst f Link q I. exact (Marked.transport _ _ _ _ _ P (G _ _ _ _ Link _ I)).
Qed.

(** The call contract describes the output memory after cleanup. The
    caller can resume only with words and shadow entries that still
    respect the read-only mark. *)
Definition input ge s xs m := canonical_memory m /\ freed_empty (m_regions m) /\ catalog m /\
  Marked.sources_ok tag ge xs m /\ (forall q, In q extra -> Marked.ordinary tag m (ptr_cap q)) /\
  Forall2 form (map arg_class (site_args s)) xs /\ LocatedBindings.ordinary (site_result s).
Definition answer s m o t := canonical_memory t /\ LinkedRows.book m t [] /\ ColdContents.preserves p m t /\
  Marked.clean_aux tag t /\ Marked.good_out tag t o /\ response s o.
Definition handles (E : OpenIR.effect) := forall ge s xs m o t,
  E ge s xs m o t -> input ge s xs m -> answer s m o t.

Lemma leaf ge s xs m o t : E_roots extra ge s xs m o t -> ColdAtomic.frame extra ge xs m t ->
  input ge s xs m -> answer s m o t.
Proof.
  intros Eff Frame (Bytes & Empty & [(r & At & _) _] & Good & Roots & _).
  destruct (LinkedRows.leaves_roots extra _ _ _ _ _ _ Eff Bytes Empty) as [Canon Book].
  destruct (returned_at p _ _ _ _ _ _ _ (ex_intro _ r At) Good Roots Eff) as (_ & ys & Packet & Src).
  assert (Hidden : ~ supplied xs (extra ++ map snd (ge_globals ge)) m (Obj (global_id p))).
  { intro H. exact (denied _ _ _ _ (offered _ _ _ _ _ _ Good Roots H) eq_refl). }
  split; [exact Canon|]. split; [exact Book|]. split.
  - exact (ColdCut.imported _ _ _ _ _ _ _ _ Eff (conj Hidden (Frame p Hidden))).
  - exact (conj (proj1 (proj2 Src)) (conj (packet_out p _ s _ _ _ Packet Src) (or_introl (ex_intro _ ys Packet)))).
Qed.

Definition cursor ge m c := state p extra ge c /\ ColdAddress.safe p c /\
  LinkedRows.book m (c_mem c) (LinkedRows.frames c) /\ ColdContents.preserves p m (c_mem c).

Lemma arguments ge m c s xs : valid (ge_module ge) = Some true -> catalog m -> cursor ge m c ->
  open_site ge c s -> map_option (arg_x ge (fr_env (c_frame c))) (site_args s) = Some xs ->
  input ge s xs (c_mem c).
Proof.
  intros V G ((Canon & Form & [Safe _] & Roots) & _ & Book & _) Site X.
  split; [exact Canon|]. split; [exact (LinkedRows.empty_rows _ _ _ Book)|].
  split; [exact (later _ _ G (LinkedRows.kept_ids _ _ _ Book))|].
  split; [exact (Marked.site_sources _ _ _ _ _ _ V Form Safe Site X)|]. split; [exact Roots|].
  destruct Form as (_ & M & B & D & R & _). destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind). rewrite At in R.
  inversion R as [| |blk k ins Found Reach K Bound Scope]; subst.
  pose proof (proj1 (find_block_in _ _ _ Found)) as Block.
  pose proof (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K))) as I.
  pose proof (proj1 (proj2 (block_checks _ _ _ V M Block))) as U. apply forallb_forall with (x:=i) in U; auto.
  pose proof (proj1 (restrictions _ _ V M)) as P. apply andb_true_iff in P as [_ P].
  apply forallb_forall with (x:=blk) in P; auto. apply andb_true_iff in P as [_ P]. apply forallb_forall with (x:=i) in P; auto.
  destruct Kind as [->|[q ->]]; apply andb_true_iff in U as [_ Args]; split; try exact (arguments_form _ _ _ _ _ B Args X).
  all: destruct (site_result s); try exact Logic.I; apply andb_true_iff in P as [P _]; now apply andb_true_iff in P as [P _].
Qed.

(** A core step uses the stack ledger to exclude the global from the
    current frame's locals. A call returns its own closed ledger, so
    the caller can keep the same exclusion after it resumes. *)
Theorem path E ge m c d : valid (ge_module ge) = Some true -> ge_free ge = free_res ->
  canonical_environment ge -> handles E -> catalog m -> open_reachable E ge c d -> cursor ge m c -> cursor ge m d.
Proof.
  intros V Free Env Calls G Run. induction Run as [c d Step|c|c u d Lft IH R J]; [|auto|auto].
  intro Start. pose proof Start as (S & Addr & Book & Keep).
  destruct Step as [c d Step|c s xs o t e Site Args Eff Bind].
  - destruct G as [(r & At & Kind) _].
    assert (Global : r_kind r <> Heap) by congruence.
    destruct (LinkedRows.untouched _ _ _ Book _ _ At (or_introl Global)) as [Now No].
    split; [exact (core_at _ _ _ _ _ (ex_intro _ r Now) V Free Env S Step)|]. split.
    + refine (ColdAddress.advance p ge extra c d V S Addr _ (open_core _ _ _ _ Step)).
      intro Hit. apply No. exists (fr_locals (c_frame c)). split; [now left|exact Hit].
    + split; [exact (LinkedRows.core_book _ _ _ _ Free Book Step)|].
      exact (ColdContents.compose _ _ _ _ Keep (ColdContents.core _ _ _ _ Free
        (writers _ _ _ _ V S (ColdAddress.destinations _ _ _ _ S Addr)) Step)).
  - destruct (Calls _ _ _ _ _ _ Eff (arguments _ _ _ _ _ V G Start Site Args))
      as (Canon & New & Kept & Aux & Good & Result).
    split; [exact (ColdPermission.resume _ _ _ _ _ _ _ _ V S Site Bind (LinkedRows.kept_ids _ _ _ New) Canon Aux Good Result)|].
    split.
    + destruct S as (_ & (_ & M & _ & D & R & _) & _). destruct Addr as [Old Saved].
      destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind). rewrite At in R.
      split; [|exact Saved]. eapply ColdAddress.restore; [exact Old| |exact Bind].
      apply (ColdAddress.call_names _ _ _ (proj2 (ColdAddress.current _ _ _ _ _ _ _ V M R))).
      destruct Kind as [->|[q ->]]; eauto 6.
    + exact (conj (LinkedRows.append_book _ _ _ _ Book New) (ColdContents.compose _ _ _ _ Keep Kept)).
Qed.
End Walk.
