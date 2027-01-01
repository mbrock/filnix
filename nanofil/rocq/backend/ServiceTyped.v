(** An unnamed service must return a value that the next instruction
    can read at the declared width. Its actual return contract already
    supplies canonical bytes and a typed packet. Named calls still need
    the boundary that ordinary operand proofs use. *)
From Stdlib Require Import List Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine Steps Single Walk Invariant.
From Backend Require Import Located LocatedAllocation LocatedLive LocatedNeed LocatedTyped LocatedBindings
  OpenIR OpenLocated Gimso SelectRep SelectDriver SelectLiveness SelectTyped OpaqueService.
From Backend Require LocatedSharedCaps ServiceLink ServiceReplay SelectRuntime SelectInv.

Section Typed.
Variable extra : list Values.ptr.
Variable svc : service.

Lemma service_form md ge c x e : validated md -> state_form md c -> returns extra svc ge c x e ->
  canonical_memory (after x) /\ state_form md (resume_ir c x e).
Proof.
  intros V (Stack & M & B & D & R & Pr) ((_ & At & _) & _ & _ & Bound & Bind).
  destruct (Bound (mkCallSite (label x) (dest x) (fn_name (fr_fn (c_frame c))) (args x) (rest x) (branch x)) eq_refl)
    as (born & extended & src & wr & rel & ys & _ & _ & _ & _ & Mem & Packet & _).
  split; [exact Mem|]. split; [exact Stack|]. rewrite At in R. unfold source in R.
  pose proof (LocatedSharedCaps.route_ready _ _ _ _ _ _ V M R (instr _ _ (code x) _ _)) as Next.
  assert (Defs : incl (Validate.inst_temp_defs (code x)) (function_temps (fr_fn (c_frame c)))).
  { inversion R as [| |b k ins F Reach K Limit Scope]; subst.
    intros z Z. apply inventory_in. apply in_or_app. right. apply in_flat_map. exists b.
    split; [exact (proj1 (find_block_in _ _ _ F))|]. apply in_or_app. right. apply in_flat_map.
    exists (code x). split; [exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K)))|exact Z]. }
  unfold code in Next. rewrite raw_call_defs in Next.
  destruct (import_form _ _ (dest x) _ _ _ _ _ V M Defs B Pr Packet Bind) as [Form Present].
  exact (conj M (conj Form (ex_intro _ _ (conj Next Present)))).
Qed.

Variable R : ServiceLink.named.
Hypothesis Named : LinkedIR.includes (ServiceLink.forget R) LinkedIR.E_boundary.

Lemma bindings md ge log c d : validated md -> program_environment md ge ->
  ServiceLink.path extra svc R ge log c d -> canonical_memory (c_mem c) -> state_form md c ->
  canonical_memory (c_mem d) /\ state_form md d.
Proof.
  intros V [G Env] Run. induction Run as [log c d Edge|c|a b c d z Left IH Right More]; intros Bytes Old.
  - destruct Edge as [c d Core|c s xs o t e log Site Args Eff Bind|c x e Return].
    + exact (import_step _ _ _ _ V G Env Bytes Old (open_core _ _ _ _ Core)).
    + exact (import_step _ _ _ _ V G Env Bytes Old (open_return _ _ _ _ _ _ _ _ Site Args
        (Named _ _ _ _ _ _ (ex_intro _ log Eff)) Bind)).
    + exact (service_form _ _ _ _ _ V Old Return).
  - now split.
  - destruct (IH Bytes Old). now apply More.
Qed.

Definition reached md ge := reached_by (ServiceReplay.located_run extra svc R ge (layout_of md)) md.

Theorem operands md ge c l : SelectInv.program_ok md ge -> inputs_ok md c -> reached md ge c l ->
  located_operands (layout_of md) l /\ forall n, In (n,P) (function_temps (lf_fn (lc_frame l))) ->
    needed (lf_fn (lc_frame l)) (lf_at (lc_frame l)) n ->
    exists p, read_temp (lo_place (layout_of md) (lf_fn (lc_frame l))) (lf_store (lc_frame l)) n P = Some (WPtr p).
Proof.
  intros (V & Plain & Reads & Env) Input (fuel & init & first & Neg & Start & Path).
  destruct (ServiceReplay.allocated extra svc R md V Plain Reads _ _ _ _ _ _ _ (proj1 Env) (proj1 Input) Start l Path)
    as (state & log & Run & Track & Inv & _).
  pose proof (bindings_inputs md V ge c fuel init first Env Input Start init (rt_refl _ _ _)) as Initial.
  assert (Bytes : canonical_memory (c_mem init)).
  { destruct Start as (fr & st & _ & _ & -> & _). exact (proj1 (proj2 Input)). }
  destruct (bindings _ _ _ _ _ V Env Run Bytes Initial) as [_ Form]. split.
  - destruct Env as [<- _]. destruct (observe needed _ ge _ _ (needed_layout _ V Plain Reads) V Inv) as [Match _].
    exact (matched_operands _ _ _ V Match (state_operands _ _ V Form)).
  - intro n. exact (needed_pointer_form md l state n V Plain Form Inv).
Qed.

Corollary typed w md ge : SelectInv.program_ok md ge -> forall c l,
  SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l.
Proof.
  intros Ok c l Ready Path. exact (proj1 (operands _ _ _ _ Ok (fixed_inputs w md c (proj1 Ok) Ready) Path)).
Qed.
End Typed.

(** A named receipt proves the boundary in addition to the linked
    execution. Keeping both on that edge lets the caller use the same
    path for typing and delivery. An unnamed edge is unchanged. *)
Definition checked extra svc L : ServiceLink.named := fun log ge s xs m o t =>
  ServiceLink.linked extra svc L log ge s xs m o t /\ LinkedIR.boundary s m o t.

Lemma checked_boundary extra svc L :
  LinkedIR.includes (ServiceLink.forget (checked extra svc L)) LinkedIR.E_boundary.
Proof. intros ge s xs m o t (log & _ & Bound). exact Bound. Qed.

Lemma from_receipt extra svc L ge s xs m o t : regions_ok m ->
  LinkedIR.accepted (ServiceLink.forget (ServiceLink.linked extra svc L)) ge s xs m o t ->
  ServiceLink.forget (checked extra svc L) ge s xs m o t.
Proof. intros Ok [[log Run] Bound]. exists log. split; [exact Run|exact (Bound Ok)]. Qed.

Lemma linked_reach extra svc L md ge c l : reached extra svc (checked extra svc L) md ge c l ->
  reached extra svc (ServiceLink.linked extra svc L) md ge c l.
Proof.
  intros (fuel & init & first & Neg & Start & Path).
  exists fuel,init,first. split; [exact Neg|]. split; [exact Start|]. clear Start.
  induction Path as [a b [ev Move]|a|a b d Left IH Right More].
  - apply rt_step. exists ev. destruct ev; [exact Move|].
    destruct Move as [l next Step|l s xs o t e s0 s1 s2 lf pm ir Lose Site Args [log [Run _]] Bind During Write].
    + now apply located_core.
    + exact (located_import _ _ _ _ _ _ _ _ _ _ _ _ Lose Site Args (ex_intro _ log Run) Bind During Write).
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.
