(** The IR executes free in the calling frame. If the caller asked
    for a value, the adapter supplies zero in its result class. We
    account for that write and the caller's lost scratch registers. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine Runtime Identity.
From Backend Require Import Asm Plan Regs Amd64Machine Amd64Flow Located LocatedAllocation Gimso SelectRep
  SelectDriver SelectStack SelectImport SelectImportResult SelectAdapterStep SelectAdapterCopy SelectFreeIndirect
  SelectFreeHeap SelectInv SelectLiveness LocatedLive LocatedNeed OpenIR OpenLocated OpenReplay SelectImportRoots.
Import ListNotations.

Section Step.
Context (md : Syntax.module) (ge : genv) (l : lconfig) (site : ExternalMachine.call_site) (xs : list Values.word) (p : ptr)
  (words : option (list class * list class)).
Let lo := layout_of md.
Let lf := lc_frame l.
Let pm := lo_place lo (lf_fn lf).
Let old := view pm (lf_store lf).
Let n := site_name site.
Let r := site_result site.
Let args := site_args site.
Hypothesis Site : indirect_site ge (config_of lo l) site.
Hypothesis Args : map_option (arg_x ge old) args = Some xs.
Hypothesis Free : is_free_name n = true.
Hypothesis External : external_target ge n = true.
Hypothesis Convert : indirect_call_conv (free_signature n) r args xs = Some (Converted [WPtr p] words).
Hypothesis Linked : ge_free ge (WPtr p) (lc_mem l) = free_res (WPtr p) (lc_mem l).

Lemma failed why : free_res (WPtr p) (lc_mem l) = Some (RTrap why,lc_mem l) -> lfinal ge lo l (Trap why).
Proof.
  intros TrapAt. destruct Site as (Doom & q & b & At & Target & _ & Check & Find).
  pose proof (refused ge (frame_of lo lf) (lc_mem l) q n b r args xs Target Args Check Find Free External p words Convert Linked why TrapAt) as Run.
  exists (lf_store lf). split; [apply loses_same|]. change (final ge (config_of lo l) (Trap why)).
  unfold final,step. rewrite At,Doom. change (frame_of lo lf) with (c_frame (config_of lo l)) in Run.
  change (lc_mem l) with (c_mem (config_of lo l)) in Run. unfold r,args in Run. rewrite Run. reflexivity.
Qed.

Lemma resumed m v out : free_res (WPtr p) (lc_mem l) = Some (ok,m) ->
  copied pm (lf_store lf) v 0 CNone r out -> lstep ge lo l (resume_at l site m out).
Proof.
  intros Success Copy. destruct Site as (Doom & q & b & At & Target & _ & Check & Find).
  assert (Bind : exists e, inst_step ge (frame_of lo lf) (lc_mem l) (RawCall r (Tmp q) args) =
    Some (IContinue e (lf_locals lf) m) /\
    Located.writes pm (result_names r) old e (refresh (lf_store lf) v) out).
  { pose proof (continued ge (frame_of lo lf) (lc_mem l) q n b r args xs Target Args Check Find Free External p words Convert Linked m) as Step.
    destruct r as [|d k|ds]; [| |contradiction].
    - exists old. split; [exact (Step RetVoid old Success eq_refl eq_refl)|].
      split; [intros a t InT [Bad|Bad]; easy|now rewrite Copy].
    - destruct Copy as (Kind & Temp & Only & Read & Other). exists (put d (receive k 0 CNone) old). split.
      + apply (Step (Ret (receive k 0 CNone)) _ Success); destruct Kind as [<-|[<-|[<-|[<-|[]]]]]; reflexivity.
      + split; [|intros h Clear; apply Other; exact (Clear d k Temp (or_introl (or_introl eq_refl)))].
        intros a t InT Write. rewrite lookup_put_name in *.
        destruct (name_eqb a d) eqn:Eq.
        * apply name_eqb_true in Eq. subst a. now rewrite (Only t InT).
        * apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence. }
  destruct Bind as (e & Run & Write). set (next := resume_external (config_of lo l) site e m).
  change (lf_doomed lf = None) in Doom.
  change (lf_at lf = Exec (site_label site) (RawCall r (Tmp q) args :: site_rest site) (site_jump site)) in At.
  destruct l as [fr cs mem fuel].
  eapply lstep_local with (s0:=lf_store lf) (s1:=refresh (lf_store lf) v) (s2:=out) (c':=next);
    [apply loses_same| |reflexivity| | |apply loses_same].
  - apply step_next. change (step ge (config_of lo (mkLConfig lf cs mem fuel)) = Next next).
    unfold step. cbn [config_of c_frame c_mem lc_frame lc_mem fr_at fr_doomed frame_of].
    rewrite At,Doom. change (lc_mem (mkLConfig fr cs mem fuel)) with mem in Run. rewrite Run.
    cbn [doomed_result frame_of fr_doomed]. now rewrite Doom.
  - intros h Keep. apply (refresh_loses (Abi.module_symbols md) (lf_fn lf)). intro Lost.
    apply Keep. change (lost_during lo (lf_fn lf) (lf_at lf) h). rewrite At. split; [discriminate|exact Lost].
  - change (Located.writes pm (point_defs (lf_fn lf) (lf_at lf)) old e (refresh (lf_store lf) v) out).
    rewrite At. destruct r; exact Write.
Qed.
End Step.

Lemma invocation ge lo l site : indirect_site ge (config_of lo l) site -> invocation_at l site.
Proof. intros (_ & q & b & At & _). eexists. split; [exact At|right; now exists q]. Qed.

(** A successful free changes the region table in the current frame.
    The proof uses a core step, so it needs no outside effect for free. *)
Definition success ge l site xs m :=
  let n := site_name site in
  is_free_name n = true /\ external_target ge n = true /\
  (exists p words, indirect_call_conv (free_signature n) (site_result site) (site_args site) xs =
    Some (Converted [WPtr p] words) /\ ge_free ge (WPtr p) (lc_mem l) = free_res (WPtr p) (lc_mem l) /\
    free_res (WPtr p) (lc_mem l) = Some (ok,m)) /\ objects_fit (m_regions m) /\ freed_empty (m_regions m).

Lemma replay {E : OpenIR.effect} w md ge c l site xs m v out :
  let lo := layout_of md in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let next := resume_at l site m out in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l ->
  open_replay LinkedIR.E_boundary md ge c l -> indirect_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> success ge l site xs m ->
  copied pm (lf_store lf) v 0 CNone (site_result site) out ->
  open_lstep E ge lo l next /\ open_lstep LinkedIR.E_boundary ge lo l next /\
  open_replay LinkedIR.E_boundary md ge c next /\
  forall n, needed f (lf_at (lc_frame next)) n -> In (n,P) (function_temps f) ->
    ~ In n (result_names (site_result site)) -> needed f (lf_at lf) n /\
    read_temp pm out n P = read_temp pm (lf_store lf) n P.
Proof.
  intros lo lf f pm next (V & Normal & Reads & Env) Ready Reach Replay Site Args
    (Free & External & (p & words & Convert & Linked & Success) & Fit & Empty) Copy.
  pose proof (resumed md ge l site xs p words Site Args Free External Convert Linked m v out Success Copy) as Step.
  fold next in Step. pose proof (located_core LinkedIR.E_boundary _ _ _ _ Step) as Open.
  split; [now apply located_core|]. split; [exact Open|]. split.
  - refine (open_replay_step _ _ _ _ _ _ _ V Normal Reads Env Ready Replay Open _ Fit Empty).
    apply lifetime_ids_persists; [exact (free_res_lifetime _ _ _ _ Success)|].
    intros b obj Found. destruct (region_after _ _ _ _ _ Success Found) as [Same|(_ & _ & Same)]; eexists; exact Same.
  - intros n Need Class Other. apply (proj2 (carry_pointer w md ge c l next V Normal Reads Env Ready Reach Step eq_refl) n Need Class).
    destruct Site as (_ & q & b & At & _). change (lf_at lf = Exec (site_label site)
      (RawCall (site_result site) (Tmp q) (site_args site) :: site_rest site) (site_jump site)) in At.
    fold lf. rewrite At. destruct (site_result site); exact Other.
Qed.
