(** The service sees the caller after the allocator's early register
    losses. The result copy replaces only the destination and scratch
    registers. It cannot choose a different service reply. *)
From Stdlib Require Import List Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Regs Located LocatedAllocation LocatedLive LocatedNeed LocatedSharedCaps
  Gimso SelectDriver SelectLiveness SelectStack SelectAdapterStep SelectImportResult SelectImportRoots
  SelectTerms SelectInv OpaqueService.
From Backend Require ServiceReach ServiceLink ServiceReplay ServiceTyped SelectTyped SelectForwardWindow
  SelectRuntime IndirectCopy OpaqueSite.
Import ListNotations.

(** The saved frame uses the caller's name only to package the continuation.
    No lookup by name occurs on this path. *)
Definition continuation l x := mkCallSite (label x) (dest x) (fn_name (lf_fn (lc_frame l)))
  (args x) (rest x) (branch x).

Lemma invocation extra svc ge lo l ir x e : OpaqueSite.early lo l ir -> returns extra svc ge ir x e ->
  lf_at (lc_frame l) = source x /\ invocation_at l (continuation l x) /\ c_mem ir = lc_mem l.
Proof.
  intros (s & _ & ->) ((_ & At & _) & _). split; [exact At|]. split; [|reflexivity].
  exists (code x). split; [exact At|right; now exists (operand x)].
Qed.

Lemma copy extra svc E md ge l ir x e v z cap out :
  let lo := layout_of md in let lf := lc_frame l in let pm := lo_place lo (lf_fn lf) in
  OpaqueSite.early lo l ir -> returns extra svc ge ir x e ->
  (match dest x with CVoid => answer x = RetVoid | CResult _ k => answer x = Ret (receive k z cap) | _ => False end) ->
  IndirectCopy.copied pm (lf_store lf) v z cap (dest x) out ->
  lstep_with extra E svc ge lo (Some x) l (resume_at l (continuation l x) (after x) out).
Proof.
  intros lo lf pm (s & Loss & ->) Reply Result Copy.
  exists s,(refresh (lf_store lf) v),out,e. split; [exact Loss|]. split; [exact Reply|].
  destruct Reply as ((_ & At & _) & _ & _ & Bound & Bind).
  change (lf_at (lc_frame l) = source x) in At.
  split.
  - intros h Keep. rewrite At in Keep. rewrite (refresh_loses (Abi.module_symbols md) (lf_fn lf))
      by (intro Lost; apply Keep; split; [discriminate|exact Lost]).
    symmetry. apply Loss. rewrite At. intros [_ Scratch]. apply Keep. split; [discriminate|exact Scratch].
  - split; [|reflexivity].
    destruct (Bound (continuation l x) eq_refl) as (born & extended & src & wr & rel & ys & _ & _ & _ & _ & _ & Packet & _).
    change (OpenIR.result_packet (dest x) (answer x) ys) in Packet.
    destruct (dest x) as [|d k|ds]; try contradiction; rewrite Result in Bind,Packet.
    + injection Bind as <-. unfold IndirectCopy.copied in Copy. subst out.
      split; [intros n t C [Bad|Bad]; easy|auto].
    + destruct Copy as (Kind & Temp & Only & Read & Other).
      pose proof (LocatedTyped.canonical_at_class _ _ (proj1 (proj2 Packet))) as Cast.
      cbn -[word_at_class] in Bind. rewrite Cast in Bind. injection Bind as <-.
      split; [|intros h Free; apply Other; exact (Free d k Temp (or_introl (or_introl eq_refl)))].
      intros n t InT Write. rewrite lookup_put_name in *.
      destruct (name_eqb n d) eqn:Eq.
      * apply name_eqb_true in Eq. subst n. now rewrite (Only t InT).
      * apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; exfalso; auto.
Qed.

(** The allocated execution gives both the old and the new store a
    common IR interpretation. The service changes only its result names. *)
Lemma saved extra svc R E md ge c l x out :
  let lo := layout_of md in let f := lf_fn (lc_frame l) in let pm := lo_place lo f in
  let next := resume_at l (continuation l x) (after x) out in
  program_ok md ge -> In (IFunc (call_function c)) md -> ServiceTyped.reached extra svc R md ge c l ->
  lf_at (lc_frame l) = source x -> lstep_with extra E svc ge lo (Some x) l next ->
  SelectForwardWindow.vacant f (target x) /\
  forall n, needed f (target x) n -> In (n,P) (function_temps f) -> ~ In n (result_names (dest x)) ->
    read_temp pm out n P = read_temp pm (lf_store (lc_frame l)) n P.
Proof.
  intros lo f pm next (V & Plain & Reads & [G _]) Member (fuel & init & first & _ & Start & Run) At Move.
  subst md. destruct (ServiceReplay.allocated extra svc R _ V Plain Reads _ _ _ _ _ _ _ eq_refl Member Start l Run)
    as (state & log & _ & Track & Inv & _).
  destruct (simulate_cut extra E svc ge (Some x) state l next V Plain Reads Track Inv Move)
    as (d & (e & (_ & _ & _ & _ & Bind) & ->) & _ & New & _).
  subst next pm f lo. destruct Inv as [g old st ls why pt cs ds m t D M Stack Scope Cov A].
  cbn [lc_frame lf_at] in At. subst pt. unfold resume_ir in New.
  inversion New as [g' e' st' ls' why' pt' cs' ds' m' t' D' M' Stack' Scope' Cov' B]; subst.
  cbn [lc_frame lf_fn lf_store c_frame fr_env] in *. split.
  - eapply SelectForwardWindow.helper_cut; [exact Scope|discriminate].
  - intros n Live Class Other. assert (Prev : needed g (source x) n).
    { eapply LocatedNeed.carry; [exact Scope|apply LocatedLive.instr|exact Live|unfold code; now rewrite raw_call_defs]. }
    rewrite <- (pointer_view _ _ out n V M Class), <- (pointer_view _ _ st n V M Class).
    exact (eq_trans (eq_sym (B n (conj (needed_ready _ _ _ _ V M (Plain g M) Live _ Scope') Live)))
      (eq_trans (returned_env_other _ _ _ _ _ Bind Other)
        (A n (conj (needed_ready _ _ _ _ V M (Plain g M) Prev _ Scope) Prev)))).
Qed.
