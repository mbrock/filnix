(** The IR executes free in the calling frame. If the caller asked
    for a value, the adapter supplies zero in its result class. We
    account for that write and the caller's lost scratch registers. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine Runtime Identity.
From Backend Require Import Asm Plan Regs Amd64Machine Amd64Flow Located LocatedAllocation Gimso SelectRep
  SelectDriver SelectStack SelectImport SelectImportResult SelectAdapterStep SelectAdapterCopy SelectFreeIndirect
  SelectFreeHeap SelectInv SelectLiveness LocatedLive LocatedNeed OpenIR OpenLocated OpenReplay SelectImportRoots.
Import ListNotations.
From Backend Require SelectFreeLocated.
Lemma replay {E : OpenIR.effect} md ge c l site xs m v out :
  let lo := layout_of md in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place lo f in
  let next := resume_at l site m out in
  program_ok md ge -> In (IFunc (call_function c)) md -> open_reached LinkedIR.E_boundary md ge c l ->
  open_replay LinkedIR.E_boundary md ge c l -> indirect_site ge (config_of lo l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> SelectFreeLocated.success ge l site xs m ->
  copied pm (lf_store lf) v 0 CNone (site_result site) out ->
  open_lstep E ge lo l next /\ open_lstep LinkedIR.E_boundary ge lo l next /\
  open_replay LinkedIR.E_boundary md ge c next /\
  forall n, needed f (lf_at (lc_frame next)) n -> In (n,P) (function_temps f) ->
    ~ In n (result_names (site_result site)) -> needed f (lf_at lf) n /\
    read_temp pm out n P = read_temp pm (lf_store lf) n P.
Proof.
  intros lo lf f pm next (V & Normal & Reads & Env) Ready Reach Replay Site Args
    (Free & External & (p & words & Convert & Linked & Success) & Fit & Empty) Copy.
  pose proof (SelectFreeLocated.resumed md ge l site xs p words Site Args Free External Convert Linked m v out Success Copy) as Step.
  fold next in Step. pose proof (located_core LinkedIR.E_boundary _ _ _ _ Step) as Open.
  split; [now apply located_core|]. split; [exact Open|]. split.
  - refine (open_replay_member _ _ _ _ _ _ V Normal Reads Env Ready Replay Open _ Fit Empty).
    apply lifetime_ids_persists; [exact (free_res_lifetime _ _ _ _ Success)|].
    intros b obj Found. destruct (region_after _ _ _ _ _ Success Found) as [Same|(_ & _ & Same)]; eexists; exact Same.
  - intros n Need Class Other. apply (proj2 (carry_pointer_member md ge c l next V Normal Reads Env Ready Reach Step eq_refl) n Need Class).
    destruct Site as (_ & q & b & At & _). change (lf_at lf = Exec (site_label site)
      (RawCall (site_result site) (Tmp q) (site_args site) :: site_rest site) (site_jump site)) in At.
    fold lf. rewrite At. destruct (site_result site); exact Other.
Qed.
