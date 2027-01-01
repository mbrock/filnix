(** A caller may execute several instructions between a named call and
    its first service request. We follow the IR steps of each machine
    segment so the caller keeps the receipts from that same execution. *)
From Stdlib Require Import List Relations.
From Nanofil Require Import Syntax Values Memory Runtime Semantics Machine Steps Identity.
From Backend Require Import Amd64Machine Amd64Flow Amd64File Amd64Compiled Amd64Labels Amd64AuditCompiler
  Located LocatedAllocation LocatedTyped Gimso SelectTerms SelectRep SelectDriver SelectRouting SelectInv
  OpenIR OpenLocated.
From Backend Require Dispatch Lift ReturnCut SelectRun SelectRuntime ServiceCallerCuts ServicePrefix SelectFamilies SelectTyped.
Import ListNotations.

(** A segment may allocate an object but cannot both allocate and free
    it. Every freed [[identity]] at the end was present at the start. *)
Definition old_frees (m t : Memory.mem) := forall b r, object_region b (m_regions t) = Some r ->
  r_life r = Freed -> exists s, object_region b (m_regions m) = Some s.

Lemma grant m q base : old_frees m (allocated m q base).
Proof.
  intros b r Found Dead. cbn [allocated m_regions object_region r_id] in Found.
  destruct (oid_eqb (new_id m base) b); [injection Found as <-; discriminate|].
  rewrite lookup_retire in Found. destruct (object_region b (m_regions m)); [eauto|discriminate].
Qed.

(** At an intermediate point, an object either still has its original
    bounds or already has its final bounds. In particular, when a free
    shrinks the bounds, the final size alone cannot justify an earlier read. *)
Lemma between m u t : regions_ok m -> regions_ok t -> old_frees m t ->
  persists m u -> persists u t -> regions_ok u.
Proof.
  intros [Fit Empty] [Fit' Empty'] Old Left Right.
  assert (Either : forall b r, object_region b (m_regions u) = Some r ->
    object_region b (m_regions m) = Some r \/ object_region b (m_regions t) = Some r).
  { intros b r Here. destruct (Right _ _ Here) as [Same|Gone]; [now right|].
    destruct (Old _ _ Gone eq_refl) as [s Was]. destruct (Left _ _ Was) as [Same|FreedAt].
    - rewrite Here in Same. injection Same as <-. now left.
    - rewrite Here in FreedAt. injection FreedAt as ->. right. exact Gone. }
  split; intros b r Here; destruct (Either _ _ Here) as [Was|Now]; eauto.
Qed.

Lemma lasting ge lo l last : ge_free ge = free_res -> lreachable ge lo l last -> persists (lc_mem l) (lc_mem last).
Proof.
  intros Free Path. induction Path as [x y Step|x|x y z _ A _ B];
    [|apply persists_refl|eapply persists_trans; eassumption].
  destruct (lstep_underneath _ _ _ _ Step) as (st & d & _ & Move & Memory & _).
  rewrite Memory. enough (Law : forall c t, step_rel ge c t -> persists (c_mem c) (c_mem t)) by exact (Law _ _ Move).
  intros c t Law. destruct Law as [c t S|c req k b S B].
  - apply kept_ids_persists.
    + eapply step_next_kept; [rewrite Free; exact InterpIdentity.RM.free_kept|exact S].
    + eapply step_next_ids; [rewrite Free; exact InterpIdentity.R_free_ids|exact S].
  - eapply persists_trans; [exact (allocated_persists _ req b)|].
    apply persists_same. exact (step_fresh_regions _ _ _ _ S b).
Qed.

Section Caller.
Variable extra : list Values.ptr.
Variable L : LinkedIR.links.
Variable md : Syntax.module.
Variable ge : genv.
Local Abbreviation E := (LinkedIR.E_link_roots extra L).
Local Abbreviation lo := (layout_of md).
Local Abbreviation paid := (ServicePrefix.prefix extra L md ge).
Hypothesis Free : ge_free ge = free_res.

Lemma follow c l last : program_ok md ge -> In (IFunc (call_function c)) md ->
  paid c l -> lreachable ge lo l last -> old_frees (lc_mem l) (lc_mem last) ->
  regions_ok (lc_mem last) -> paid c last.
Proof.
  intros Program Member Before Path Old End.
  assert (Start : regions_ok (lc_mem l)) by exact (conj (proj1 (proj2 Before)) (proj1 (proj2 (proj2 Before)))).
  assert (Walk : forall x y, lreachable ge lo x y -> persists (lc_mem l) (lc_mem x) ->
    persists (lc_mem y) (lc_mem last) -> paid c x -> paid c y).
  { intros x y Run. induction Run as [x y Step|x|x y z A IH B J]; intros Left Right At.
    - pose proof (lasting _ _ _ _ Free (rt_step _ _ _ _ Step)) as Keep.
      refine (proj1 (ServicePrefix.advance_prefix extra L md ge c x y Program Member At
        (conj (located_core _ _ _ _ _ Step) (fun _ => conj Keep _)))).
      exact (between _ _ _ Start End Old (persists_trans _ _ _ Left Keep) Right).
    - exact At.
    - apply J; [exact (persists_trans _ _ _ Left (lasting _ _ _ _ Free A))|exact Right|].
      exact (IH Left (persists_trans _ _ _ (lasting _ _ _ _ Free B) Right) At). }
  exact (Walk l last Path (persists_refl _) (persists_refl _) Before).
Qed.

Variable w : SelectRuntime.world.
Variable os : list (list (list Asm.line)).
Context {rt} (a : addresses rt (output_lines os)) (mode : routing a).
Let state := ServiceCallerCuts.cut extra L w md os a ge mode [].
Let result := ReturnCut.result (extra:=extra) L w ge.
Let point := rep os md (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode)).

(** The instruction proofs work even when no import can return. We can
    therefore follow a closed IR path along each branch of the machine
    segment. The routing policy, including its image history, stays fixed. *)
Lemma segment c l stop here pc u : program_ok md ge -> In (IFunc (call_function c)) md -> paid c l ->
  run_by mode (OutsideStep:=no_import) FileCall.owned result ge lo (cuts os md)
    (fun k r j v => old_frees (lc_mem l) (lc_mem r) /\ point k r j v) c stop here pc u ->
  lreachable ge lo l here ->
  run_by mode (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) (rep os md state) c stop here pc u.
Proof.
  intros Program Member Before Run Path. apply as_tree in Run. apply as_tree.
  revert stop here pc u Run Path. fix IH 5. intros stop here pc u Run Path.
  destruct Run as [here pc u [Old [Site [Trace Inv]]]|here next pc u name At Moves Tail|
    here pc u op suf args x At Permit Stay Next Halt Progress|
    here pc u op suf args accept x At Permit Away Ask Resume].
  - pose proof Inv as [_ _ _ _ Replay _ _ _ _ _ _]. apply SelectRun.leaf.
    split; [exact Site|]. split; [split; [exact Trace|]|exact Inv].
    exact (follow c l here Program Member Before Path Old (conj (proj1 Replay) (proj1 (proj2 Replay)))).
  - eapply SelectRun.label_step; [exact At|exact Moves|]. apply (IH _ _ _ _ Tail). eapply rt_trans; eassumption.
  - eapply SelectRun.local_step; [exact At|exact Permit|exact Stay| |exact Halt|exact Progress].
    intros h j v Choice Go. destruct (Next h j v Choice Go) as (next & Moves & Tail).
    apply closed_lreachable in Moves. exists next. split; [now apply lift_run|].
    apply (IH _ _ _ _ Tail). eapply rt_trans; eassumption.
  - eapply SelectRun.transfer; [exact At|exact Permit|exact Away|exact Ask|].
    intros v Accepted Reach. destruct (Resume v Accepted Reach) as (next & Moves & Tail).
    apply closed_lreachable in Moves. exists next. split; [now apply lift_run|].
    apply (IH _ _ _ _ Tail). eapply rt_trans; eassumption.
Qed.

Lemma operands : program_ok md ge -> forall k r, SelectRuntime.ready w md k ->
  SelectLiveness.reached md ge k r -> located_operands lo r.
Proof.
  intros (V & Plain & Reads & Env) k r Ready (fuel & init & first & Neg & Start & Path).
  exact (SelectTyped.open_operands md ge _ _ _ _ _ _ V Plain Reads (proj1 Env)
    (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start
    (SelectTyped.typed_call w md V ge k fuel init first Env Ready Neg Start) r Path).
Qed.

(** The next cut carries the same evidence that a named return supplies.
    The caller can repeat this rule until it reaches the service guard. *)
Theorem row x c l pc u : force_pieces (Regs.module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> SelectRuntime.honest w rt ->
  Dispatch.handles md x = true -> site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
  state c l pc u -> run_by mode (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) (rep os md state) c false l pc u.
Proof.
  intros Built Unique Honest Test Site Cut Reach [[Trace Before] Inv].
  pose proof Inv as [Ready _ _ _ _ _ _ _ Program _ _]. pose proof Program as (Valid & Plain & Reads & Env).
  refine (segment c l false l pc u Program (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Before _ (rt_refl _ _ _)).
  refine (Dispatch.dispatch_by (extra:=extra) (F:=no_import) L w md os a ge mode true (LinkedIR.E_link_roots extra L) Valid Plain Reads Built Unique Honest (operands Program)
    Env x c l pc u (old_frees (lc_mem l)) _ (grant _) Test Site Cut Reach (conj Trace Inv)).
  intros t Same b r Found _. rewrite Same in Found. now exists r.
Qed.

(** A copy can share its source register and emit no machine code.
    After either kind of segment, we follow these copies at the same
    address until we find the next instruction that emits code. *)
Definition active c l pc u := state c l pc u /\ exists x, site os md x l pc /\ SelectFamilies.fam_silent x = false.

Lemma settle c l pc u : force_pieces (Regs.module_code_allocated md) = Some os ->
  SelectRuntime.origin_links w rt -> rep os md state c l pc u ->
  exists next, lreachable ge lo l next /\ active c next pc u.
Proof.
  intros Built Origins [[x Site] Start].
  assert (Advance : forall y t, site os md y t pc -> state c t pc u -> SelectFamilies.fam_silent y <> false ->
    exists z last, lreachable ge lo t last /\ site os md z last pc /\ state c last pc u /\
      SelectFamilies.remaining last < SelectFamilies.remaining t).
  { intros y t At [[Trace Before] Inv] Silent. pose proof Inv as [Ready _ _ _ _ _ _ _ Program _ _].
    destruct (SelectFamilies.silent_preserving w md os a ge true Built (operands Program) (proj1 Program)
      (services mode w md) Origins y c t pc u At Inv (Bool.not_false_is_true _ Silent))
      as (z & last & Steps & End & Now & Same & Less).
    exists z,last. split; [exact Steps|]. split; [exact End|]. split; [|exact Less].
    split; [split; [now rewrite Same|]|exact Now].
    refine (follow c t last Program (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Before Steps _ _);
      rewrite Same.
    + intros b r Found _. now exists r.
    + exact (conj (proj1 (proj2 Before)) (proj1 (proj2 (proj2 Before)))). }
  destruct (normalize_until os md ge lo pc (fun r => state c r pc u) SelectFamilies.remaining
    (fun y => SelectFamilies.fam_silent y = false)
    ltac:(intro y; destruct (Bool.bool_dec (SelectFamilies.fam_silent y) false); auto)
    Advance x l Site Start) as (y & next & Path & At & After & Done).
  exists next. split; [exact Path|]. split; [exact After|now exists y].
Qed.

Theorem next_cut c l pc u : force_pieces (Regs.module_code_allocated md) = Some os ->
  SelectRuntime.honest w rt -> reaches mode c pc u ->
  run_by mode (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) (rep os md state) c false l pc u ->
  run_by mode (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)
    (fun k r j v => (cuts os md j = true /\ active k r j v) /\ reaches mode k j v) c false l pc u.
Proof.
  intros Built Honest Reach Run. apply SelectRouting.reached_by; [|exact Reach].
  eapply settle_by; [|exact Run]. intros last j v Cut Point.
  destruct (settle c last j v Built (SelectRuntime.linked_origins _ _ Honest) Point) as (next & Path & Active).
  exists next. exact (conj Path (conj Cut Active)).
Qed.
End Caller.
