(** Each family proves one part of the same simulation. A call starts
    before the prologue saves any words. A return reaches the caller
    before the result moves from RDX to its assigned home. The program
    counter distinguishes these states from ordinary instructions. *)

From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Plan Regs Amd64Word Amd64Machine Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64File Located LocatedAllocation Gimso
  SelectLayout SelectFile SelectRep SelectFragment SelectEntry SelectCall SelectDriver
  SelectStack SelectReturn SelectMoves.
From Backend Require SelectRuntime SelectHomes SelectInstall SelectRetained.
Import ListNotations.
Local Open Scope nat_scope.

Section File.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).
Let lo := layout_of md.

(** A pending result needs at least one more line in the call item.
    A return directly to the next item must already supply its homes. *)
Definition resume_suffix pc := exists x, In x (items md) /\ In pc (resumes outputs md x) /\
  pc < start outputs x + List.length (emitted x).

(** A located run remembers its start so that an instruction can use
    typing facts about reachable operands. A suspended caller must
    have a continuation in the file. *)
Definition reached c l := exists fuel initial first,
  (fuel < 0)%Z /\ starts lo (call_function c) (call_arguments c) (call_memory c) fuel initial first /\
  lreachable ge lo first l.

(** A prologue or jump takes the located block entry step before
    handing control to the next item. Negative fuel stays negative
    when the step subtracts one. *)
Definition frame_ready l :=
  let fr := lc_frame l in let f := lf_fn fr in
  lf_doomed fr = None /\ (local_objects f = [] -> lf_locals fr = []) /\
  lc_callers l = [] /\
  (lc_fuel l < 0)%Z /\ (forall name pred, lf_at fr <> Enter name pred).

Inductive phase c : lconfig -> nat -> machine -> Prop :=
| arriving fr st pc u : call_frame (call_function c) (call_arguments c) = Some fr ->
    loaded (lo_place lo (call_function c)) (fr_env fr) st ->
    st = SelectHomes.initial_store rt (Abi.module_symbols md) c (fr_env fr) ->
    (exists x, In x (items md) /\ pc = start outputs x /\
      match action x with
      | Entry => u = call_machine c
      | PrivateEntry => exists rs, SelectInstall.shim_regs (fn x) SelectInstall.Original
          (shim (fn x) (lowered x) (context x)) = Some rs /\ SelectInstall.before_setup rt c rs u
      | _ => False end) ->
    phase c (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc u
| running l pc u : frame_ready l -> represents md (call_machine c) l u -> phase c l pc u
| resuming l pc u rc d : resume_suffix pc -> pending_register md c rc d l u ->
    (forall name pred, lf_at (lc_frame l) <> Enter name pred) -> phase c l pc u.

Record inv c l pc u : Prop := {
  prepared : SelectRuntime.ready w md c;
  external : returns_outside a c;
  origin : exists entry, label_pc (output_lines outputs) (call_label c) = Some entry;
  path : reached c l;
  mapping : backed c u;
  state : phase c l pc u;
  roots : SelectRetained.resident w md c l u
}.

(** A private write leaves the heap and the suspended frames alone.
    For the active frame we trace each remaining lower to a home
    that already supplied it before the fragment ran. *)
Lemma private_roots c l u next v : SelectRuntime.ready w md c ->
  SelectRetained.resident w md c l u -> private_effect (call_machine c) l u next v ->
  SelectRetained.resident w md c next v.
Proof.
  intros Ready (K & ro & arrays & Old & Cells) (Mem & Callers & Origin & Map & Private).
  destruct (SelectRetained.retained_change _ _ _ _ _ _ _ _ _ Ready Old Map Private)
    as [Hist Locks Caches Heap Data Meta Demand].
  assert (All : SelectRetained.lowers K (lc_mem next) ro (lf_store (lc_frame next))).
  { intros h cap At. rewrite Mem. destruct (Origin _ _ At) as [q Q]. exact (Cells _ _ Q). }
  exists K,ro,arrays. split; [constructor; try rewrite Mem; try assumption|exact All].
  intros fr [<-|Caller] n p Need Read.
  - exact (SelectRetained.lower_read _ _ _ _ _ _ _ All Read).
  - rewrite Callers in Caller. rewrite Mem. exact (Demand fr (or_intror Caller) n p Need Read).
Qed.

(** The first cut precedes the prologue. The entry item executes
    [SelectEntry.prologue] and establishes the first running frame. *)
Lemma seed_at c pc fr st x : SelectRuntime.ready w md c -> returns_outside a c ->
  label_pc (output_lines outputs) (call_label c) = Some pc ->
  call_frame (call_function c) (call_arguments c) = Some fr ->
  loaded (lo_place lo (call_function c)) (fr_env fr) st ->
  st = SelectHomes.initial_store rt (Abi.module_symbols md) c (fr_env fr) ->
  action x = Entry -> pc = start outputs x -> site outputs md x (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc ->
  cuts outputs md pc = true /\ rep outputs md inv c (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc (call_machine c).
Proof.
  intros Ready Outside At Frame Load Seed Kind Start Site. split.
  - apply existsb_exists. exists x. split; [exact (proj1 Site)|]. apply existsb_exists. exists pc.
    split; [now left|apply Nat.eqb_refl].
  - split; [now exists x|]. constructor; try assumption.
    + now exists pc.
    + exists (-1)%Z, (mkConfig fr [] (call_memory c) (-1)), (mkLConfig (placed fr st) [] (call_memory c) (-1)).
      split; [lia|]. split; [exists fr,st; auto|apply rt_refl].
    + intros p _. reflexivity.
    + apply arriving; try assumption. exists x. split; [exact (proj1 Site)|]. split; [assumption|now rewrite Kind].
    + apply SelectRetained.retained_entry; try assumption.
      rewrite Seed. unfold SelectHomes.initial_store,lo,layout_of. cbn [allocated_layout lo_place].
      unfold function_placement. destruct (Abi.lower_function _ _) as [pl|]; [|discriminate].
      destruct (allocated_context _ _ _) as [rc|]; [|discriminate].
      destruct (SelectHomes.final_image _ _ _); [apply SelectHomes.unbound|discriminate].
Qed.

Section Families.
Context (hs : nat -> nat -> havoc).

(** At a numeric return the IR has already assigned the result, but
    the machine still holds it in RDX. The caller's saved store supplies
    every lower that survives the assignment. The remaining callers
    keep their demands on the same retained objects. *)
Lemma resume_segment c pc u line tail resume fr lf pd cs m fuel caller d K ro arrays :
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  SelectRuntime.ready w md c -> returns_outside a c ->
  (exists entry, label_pc (output_lines outputs) (call_label c) = Some entry) ->
  reached c l -> backed c u -> SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRetained.lowers K m ro (lf_store lf) -> resume_suffix resume ->
  (forall name pred, lf_at lf <> Enter name pred) ->
  (exists x, site outputs md x (mkLConfig lf cs m fuel) resume) ->
  Amd64LoopGuard.placed_at (output_lines outputs) pc (line :: tail) ->
  (forall j, pc < j < pc + List.length (line :: tail) -> cuts outputs md j = false) ->
  fragment a c ge lo (fun dst next v => dst = Some (Resume resume) /\
    (exists st', next = mkLConfig (with_store lf st') cs m fuel /\ inherits (lf_store lf) st') /\
    mapped v = mapped u /\ private_change (call_machine c) u v /\ pending_register md c caller d next v)
    (line :: tail) pc l u ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.
Proof.
  intros l Ready External Origin (n & init & first & Neg & Start & Path) Map Roots Cells Suffix Point
    (x & Site) Here Interior Run.
  refine (placed_segment FileCall.owned FileCall.result a hs c ge lo (cuts outputs md) (rep outputs md inv)
    _ _ l _ _ _ _ _ (rt_refl _ _ _) Here eq_refl Interior Run).
  intros dst next v j Reach (-> & (st' & -> & Inherit) & Same & Private & Pending) Dst.
  change (j = resume) in Dst. subst j. split.
  - destruct Suffix as (y & Y & InR & _). apply existsb_exists. exists y. split; [exact Y|].
    apply existsb_exists. exists resume. split; [now right|apply Nat.eqb_refl].
  - split; [now exists x|]. constructor; try assumption.
    + exists n,init,first. split; [exact Neg|]. split; [exact Start|eapply rt_trans; eassumption].
    + unfold backed. now rewrite Same.
    + exact (resuming c _ _ _ caller d Suffix Pending Point).
    + destruct (SelectRetained.retained_change _ _ _ _ _ _ _ _ _ Ready Roots Same Private)
        as [Hist Locks Caches Heap Data Meta Demand].
      assert (All : SelectRetained.lowers K m ro st').
      { intros h cap At. destruct (Inherit _ _ At) as [q Q]. exact (Cells _ _ Q). }
      exists K,ro,arrays. split; [constructor; try assumption|exact All].
      intros f [<-|Parent] n' p Need Read.
      * exact (SelectRetained.lower_read _ _ _ _ _ _ _ All Read).
      * exact (Demand f (or_intror (or_intror Parent)) n' p Need Read).
Qed.

(** The call instruction determines the return address and the home
    of the result. The caller's store supplies the [[lower]] words
    that must still name retained objects when execution resumes. *)
Definition saved_continuation inner lf cs m fuel caller d resume K ro :=
  let sy := Abi.module_symbols md in let s := call_machine inner in
  let pm := lo_place lo (lf_fn lf) in let k := if temp_is_w caller d then W else L in
  resume_suffix resume /\ (exists x, site outputs md x (mkLConfig lf cs m fuel) resume) /\
  (forall name pred, lf_at lf <> Enter name pred) /\
  SelectRetained.lowers K m ro (lf_store lf) /\
  resume < List.length (output_lines outputs) /\ caller_pc s = address_of a resume /\
  wrap S64 (stack s + 8) = (get_reg S64 RBP s - depth caller)%Z /\
  exists pl r, Abi.lower_function sy (lf_fn lf) = Some pl /\ allocated_context sy (lf_fn lf) pl = Some caller /\
    nm_find d (rc_reg caller) = Some r /\ pm_home pm d = HReg r /\
    In (d,k) (pm_temps pm) /\ (forall t, In (d,t) (pm_temps pm) -> t = k) /\
    (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves caller)).

(** The callee pops the numeric address and takes the IR return step
    at the same time. The next cut belongs to the caller, although
    the machine has yet to move RDX into the result's home. *)
Theorem nested_return c inner pc u resume f st b src lf cs m fuel caller d rc links x K ro arrays :
  let s := call_machine inner in let half := temp_is_w caller d in let k := if half then W else L in
  let pd := mkPending (CResult d k) None in let fr := mkLFrame f st [] None (Exec b [] (JRet src)) in
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  let lines := rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Plan.Registers)) in
  SelectRuntime.ready w md c -> returns_outside a c ->
  (exists entry, label_pc (output_lines outputs) (call_label c) = Some entry) ->
  reached c l -> backed c u -> SelectRetained.retained_on w md c l u K ro arrays ->
  saved_continuation inner lf cs m fuel caller d resume K ro ->
  chain md (call_machine c) ((lf,pd)::cs) s u links -> borrowed c inner ->
  frame rc s u -> exit_area rc s u -> (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  fn_ret f = RClass k -> input_word half rc s u (view (lo_place lo f) st) src x ->
  Amd64LoopGuard.placed_at (output_lines outputs) pc lines ->
  (forall j, pc < j < pc + List.length lines -> cuts outputs md j = false) ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.
Proof.
  intros s half k pd fr l lines Ready External Origin Path Map Roots
    (Suffix & Site & Point & Cells & Bound & Address & Stack & pl & r & Plan & Ctx & Dest & Home & Member & Unique & Saved)
    Chain Borrow Frame Area Apart Ret Input Here Interior.
  pose proof (return_register md c a inner ge pc resume f st [] b src lf cs m m fuel rc u links x pl caller d r
    Chain Frame Area Apart Ret Input Bound Address Stack Plan Ctx eq_refl Dest Home Member Unique Saved) as Run.
  pose proof (nested_fragment md c inner _ _ _ a ge lo _ lines pc l u resume Chain Borrow
    ltac:(apply (resolve _ _ a); auto) Run) as Whole.
  assert (Nonempty : lines <> []).
  { unfold lines,k,half. destruct (temp_is_w _ _); cbn [rejump_lines rpjump_lines rret_value];
      intro Empty; apply app_eq_nil in Empty as [_ Empty]; apply app_eq_nil in Empty as [_ Empty]; discriminate. }
  destruct lines; [contradiction|].
  exact (resume_segment c pc u _ _ resume fr lf pd cs m fuel caller d K ro arrays Ready External Origin Path
    Map Roots Cells Suffix Point Site Here Interior Whole).
Qed.

(** The caller tests the exception flag and copies RDX into the
    result register. The IR took its return step at the preceding
    cut, so the three instructions leave the located frame alone. *)
Lemma finish_register c l pc u rc d :
  let lines := rfast_result rc Plan.Registers (ChSlots [KTmp d]) in
  let last := pc + List.length lines in
  inv c l pc u -> pending_register md c rc d l u -> frame_ready l ->
  Amd64LoopGuard.placed_at (output_lines outputs) pc lines ->
  (forall j, pc < j < last -> cuts outputs md j = false) ->
  cuts outputs md last = true -> (exists x, site outputs md x l last) ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.
Proof.
  intros lines last [Ready External Origin Path Map _ Roots] Pending Frame Here Interior Cut Site.
  pose proof (resume_register md a c ge lo pc u rc d l Pending) as Run.
  refine (placed_segment FileCall.owned FileCall.result a hs c ge lo (cuts outputs md) (rep outputs md inv)
    _ last l _ lines pc l u (rt_refl _ _ _) Here eq_refl Interior Run).
  intros dst next v j _ (-> & -> & Body & Effect) Dst. change (j = last) in Dst. subst j.
  split; [exact Cut|]. split; [exact Site|]. constructor; try assumption.
  - unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Map.
  - now apply running.
  - eapply private_roots; eassumption.
Qed.

Definition run_family (fam : plan_item -> bool) := forall x c l pc u,
  fam x = true -> site outputs md x l pc -> cuts outputs md pc = true -> amd64_reaches a c pc u -> inv c l pc u ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.

(** A local proof supplies the successor point and its position.
    The bridge carries reachability and the caller's mappings across
    all the lines, including the last jump. *)
Lemma run_position x c l pc u lines successor :
  site outputs md x l pc -> inv c l pc u ->
  position outputs (index x) (fn x) (lowered x) (context x) (lf_at (lc_frame l)) pc lines ->
  lines <> [] -> represents md (call_machine c) l u ->
  private_impl md c a ge lo lines l u successor ->
  (forall j, pc < j < pc + List.length lines -> cuts outputs md j = false) ->
  (forall dst next j, lreachable ge lo l next -> successor dst next ->
    destination (output_lines outputs) (pc + List.length lines) dst j ->
    cuts outputs md j = true /\ (exists y, site outputs md y next j) /\ frame_ready next) ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.
Proof.
  intros (_ & _ & Listing & _) [Ready Outside Origin (fuel & initial & first & Neg & Start & Path) Map _ Roots]
    Pos Nonempty State Impl Interior Exit.
  pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  specialize (Impl Map State). destruct lines as [|line lines]; [contradiction|].
  refine (placed_segment FileCall.owned FileCall.result a hs c ge lo (cuts outputs md) (rep outputs md inv)
    _ _ l _ _ _ _ _ (rt_refl _ _ _) Here eq_refl Interior (Impl pc Here)).
  intros dst next v j Reach [[Next Rep] Effect] Dst.
  destruct (Exit dst next j Reach Next Dst) as (Cut & Site & Frame).
  split; [exact Cut|]. split; [exact Site|]. constructor; try assumption.
  - exists fuel,initial,first. split; [exact Neg|]. split; [exact Start|eapply rt_trans; eassumption].
  - unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Map.
  - now apply running.
  - eapply private_roots; eassumption.
Qed.
End Families.
End File.

(** The outermost function determines how much stack the caller
    supplied at entry. Calls put a frame in front of that function,
    and returns remove only the front frame. *)
Definition outer_function c := fold_left (fun _ fp => fr_fn (fst fp)) (c_callers c) (fr_fn (c_frame c)).

Lemma outer_step ge c t : step_rel ge c t -> outer_function t = outer_function c.
Proof.
  unfold outer_function. intro Step. destruct Step as [c t H|c q k base H _];
    destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:E.
  - destruct (step_snapshot _ _ _ _ _ E H) as [-> [-> _]]. reflexivity.
  - destruct (step_enter _ _ _ _ _ E H) as (b & e & _ & _ & ->). reflexivity.
  - unfold step in H. rewrite E in H. unfold jump_step,edge_step in H. cases H; unstuck H.
    all: try (injection H as H); try (subst t; reflexivity).
    all: destruct (return_step_next _ _ _ H) as (fr & pd & cs & e & m & -> & ->); reflexivity.
  - destruct (step_exec_cons _ _ _ _ _ _ _ E H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & _ & _ & Next).
    destruct (inst_next_next _ _ _ _ _ _ _ Next) as [(e & ls & m & _ & ->)|(f & xs & pd & fr & _ & _ & ->)]; reflexivity.
  - destruct (step_snapshot_fresh _ _ _ _ _ _ E H base) as [-> [-> _]]. reflexivity.
  - now elim (step_enter_fresh _ _ _ _ _ _ E H).
  - unfold step in H. rewrite E in H. now elim (jump_step_not_fresh _ _ _ _ _ _ H).
  - destruct (step_exec_cons _ _ _ _ _ _ _ E H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & _ & _ & Next).
    destruct (inst_next_fresh _ _ _ _ _ _ _ _ Next) as (k0 & _ & K). rewrite K. destruct (k0 base) as [[e ls] m]. reflexivity.
Qed.

Lemma outer_reachable ge lo l t : lreachable ge lo l t ->
  outer_function (config_of lo t) = outer_function (config_of lo l).
Proof.
  induction 1 as [l t Step| |l t u _ IH _ IH']; [|reflexivity|now rewrite IH', IH].
  destruct Step; match goal with S : step_rel _ _ _, E : c_callers _ = _ |- _ =>
    pose proof (outer_step _ _ _ S) as Eq; unfold outer_function in *; rewrite E in Eq; exact Eq end.
Qed.

Theorem outer_active ge lo f xs m fuel init first l : starts lo f xs m fuel init first ->
  lreachable ge lo first l -> lc_callers l = [] -> lf_fn (lc_frame l) = f.
Proof.
  intros (fr & st & Frame & _ & _ & ->) Run Empty. pose proof (outer_reachable _ _ _ _ Run) as Eq.
  unfold outer_function,config_of in Eq. rewrite Empty in Eq. unfold call_frame in Frame.
  destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks f); [discriminate|]. injection Frame as <-. exact Eq.
Qed.
