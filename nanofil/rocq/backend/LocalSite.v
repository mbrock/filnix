(** The machine reads some arguments from registers and others from
    stack slots. Liveness lets us recover the same arguments from the
    IR environment at the selected call. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Cfg Identity ExternalCalls ExternalMachine Steps Dominance Sites Walk Invariant Evidence Single.
From Backend Require Import LocatedAllocation LocatedSharedCaps LocatedLive LocatedCuts OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush LocalPath. Require Backend.LinkedExact.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin SelectTyped.
Import ListNotations.
From Backend Require Import Gimso SelectDriver Located SelectInv SelectImportLive OpenLocated LocalLinked.
From Backend Require LocatedTyped SelectLiveness.
Section Image.
Context {count:nat} (files:Fin.t count -> file) (L:LinkedIR.links).
(** An ordinary entry binds the supplied arguments without an adapter. *)
Lemma start w md ge c fr fuel : valid md = Some true -> Gimso.program_environment md ge ->
  SelectRuntime.ready w md c -> ImageExtended.identities files (call_memory c) -> sources_ok ge (call_arguments c) (call_memory c) ->
  call_frame (call_function c) (call_arguments c) = Some fr -> LocalPush.state files ge (call_memory c) (mkConfig fr [] (call_memory c) fuel).
Proof.
  intros V [<- Env] Ready G S Frame. pose proof (SelectRuntime.initial_bytes _ _ _ Ready) as Bytes.
  pose proof (proj2 (SelectRuntime.initial_regions _ _ _ Ready)) as Empty.
  split; [exact Bytes|]. split; [exact G|]. split.
  - destruct (SelectTyped.argument_bounds _ _ _ V Ready) as (M & Ptr & A).
    refine (LocatedTyped.bindings_run _ _ _ _ _ fuel _ V eq_refl M Env Bytes Ptr _ _ _ (rt_refl _ _ _)).
    + unfold LocatedTyped.canonical_args. pose proof (Forall2_length A) as Len. rewrite length_map in Len.
      rewrite firstn_all2; [exact A|now rewrite Len].
    + exists fr. auto.
  - pose proof (source_words _ _ _ S) as X. split.
    + split; [|constructor]. split; [apply LocalPath.initial; exact (conj (proj1 S) (conj (proj1 (proj2 S)) (fun _ H => False_rect _ H)))|].
      split; [exact (Marked.clean_packet _ _ _ _ _ _ X X Frame)|constructor].
    + split.
      * eapply (LinkedRows.enter_book _ _ [] (call_function c) (call_arguments c,call_arguments c) fr);
          [apply LinkedRows.begin_book; [exact Empty|intros b (? & [] & _)]|exact Frame].
      * split; [apply SelectRetained.same_rows|]. intros b r At K _. split; [|constructor].
        exact (packet_away _ _ _ (call_function c) _ _ _ At K X Frame).
Qed.
(** The located read must agree with the IR read on every live argument. *)
Lemma call_sources w md ge c l site xs :
  program_ok md ge -> SelectRuntime.ready w md c -> targets files L -> ge_free ge = free_res ->
  ImageExtended.identities files (call_memory c) -> sources_ok ge (call_arguments c) (call_memory c) ->
  open_reached (E_link L) md ge c l -> open_site ge (config_of (layout_of md) l) site ->
  map_option (arg_x ge (view (lo_place (layout_of md) (lf_fn (lc_frame l))) (lf_store (lc_frame l))))
    (site_args site) = Some xs -> LocalNested.input files ge site xs (lc_mem l).
Proof.
  intros (V & Plain & Reads & Env) Ready T Free G S (fuel & start0 & first & Neg & Start & Path) Site Args.
  destruct (open_allocated_run _ _ V Plain Reads _ _ _ _ _ _ _ (proj1 Env)
    (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start _ Path) as (state & Run & Inv).
  destruct Start as (fr & st & Frame & Load & -> & _).
  pose proof (source_site _ _ _ _ _ V Plain Reads Inv Site) as Actual.
  destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind).
  destruct Inv as [f e store ls why pt cs ds m fuel' D M Stack R Cov A].
  cbn [config_of frame_of c_frame fr_at lc_frame lf_at] in At. subst pt.
  refine (LocalLinked.reached files L _ _ _ _ site xs T ltac:(rewrite (proj1 Env); exact V) Free (proj2 Env) G
    (start _ _ _ _ _ _ V Env Ready G S Frame) Run Actual _).
  rewrite <- Args.
  pose proof (SelectLiveness.needed_layout md V Plain Reads) as Layout.
  destruct Kind as [->|[q ->]].
  - apply (LocatedLive.arguments _ _ _ (Global (site_name site))).
    intros n U. apply A. split; [exact (operands _ _ _ _ V M R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ M R) n U)].
  - apply (LocatedLive.arguments _ _ _ (Tmp q)).
    intros n U. apply A. split; [exact (operands _ _ _ _ V M R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ M R) n U)].
Qed.
End Image.
