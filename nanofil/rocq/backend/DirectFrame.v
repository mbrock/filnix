(** A file can call another file without pushing a second IR frame
    in its own module. We check that no instruction calls a local body.
    This lets the return proof use the current frame as the file's entry
    frame even after a nested call into another file. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Machine Steps Single Walk ExternalMachine.
From Backend Require Import Located LocatedAllocation Gimso OpenLocated SelectDriver SelectWindows.
From Backend Require OpenIR LocatedSharedCaps.
Import ListNotations.

From Backend Require Import SelectScope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition flat md (s : func -> bool) :=
  forallb (fun it => match it with
    | IFunc f => negb (s f) || forallb (fun b => forallb (stays md (fun _ => false)) (b_insts b)) (fn_blocks f)
    | _ => true end) md.
Section Run.
Context (ge : genv) (s : func -> bool).
Let md := ge_module ge.
Hypothesis Closed : flat md s = true.

(** A frame resumes at the tail of its current block. We remember
    the check on that tail so that a return needs no new search for
    the instruction that made the call. *)
Definition selected f pt := In (IFunc f) md /\ s f = true /\
  match pt with Exec _ xs _ => forallb (stays md (fun _ => false)) xs = true | _ => True end.
Definition stack c := selected (fr_fn (c_frame c)) (fr_at (c_frame c)) /\
  c_callers c = [].

Lemma packet f args fr : In (IFunc f) md -> s f = true -> packet_frame f args = Some fr ->
  selected (fr_fn fr) (fr_at fr).
Proof.
  intros Member Active. destruct args as [xs words]. unfold packet_frame.
  destruct (Nat.ltb _ _); [discriminate|]. destruct (fn_blocks f); [discriminate|].
  intro Frame. injection Frame as <-. unfold selected. cbn. destruct (variadic_func f); auto.
Qed.

Lemma core c next : step_rel ge c next -> stack c -> stack next.
Proof.
  intros Step [[Member [Active Rest]] Callers]. unfold stack, selected in *.
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i tail] j] eqn:At.
  - destruct Step as [c next H|c q k base H Fresh].
    1: destruct (step_snapshot _ _ _ _ _ At H) as (Cs & Fn & _ & _ & Pt).
    2: destruct (step_snapshot_fresh _ _ _ _ _ _ At H base) as (Cs & Fn & _ & _ & Pt).
    all: rewrite Cs,Pt,Fn; auto.
  - destruct Step as [c next H|c q k base H Fresh].
    + destruct (step_enter _ _ _ _ _ At H) as (b & e & Found & _ & ->).
      pose proof (proj1 (forallb_forall _ _) Closed _ Member) as All.
      cbn in All. rewrite Active in All. cbn in All.
      split; [split; [exact Member|split; [exact Active|]]|exact Callers].
      exact (proj1 (forallb_forall _ _) All _ (proj1 (find_block_in _ _ _ Found))).
    + exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At H)).
  - destruct Step as [c next H|c q k base H Fresh]; unfold Semantics.step in H; rewrite At in H.
    + destruct (InterpSingle.I.jump_step_next _ _ _ _ _ H) as [(t & _ & ->)|(_ & o & Ret)].
      * split; [split; [exact Member|now split]|exact Callers].
      * destruct (return_step_next _ _ _ Ret) as (fr & pd & cs & e & m & Cs & ->).
        rewrite Cs in Callers. discriminate.
    + exact (False_rect _ (jump_step_not_fresh _ _ _ _ _ _ H)).
  - apply andb_true_iff in Rest as [Head Tail].
    destruct Step as [c next H|c q k base H Fresh];
      destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & X & Doom & Next).
    + destruct (inst_next_next _ _ _ _ _ _ _ Next) as [(e & ls & m & _ & ->)|(g & ys & pd & callee & Eq & Frame & ->)].
      * exact (conj (conj Member (conj Active Tail)) Callers).
      * destruct (LocatedSharedCaps.continued _ _ _ _ _ _ Doom) as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence.
        rewrite Eq in X. destruct (destination ge (fun _ => false) _ _ _ _ _ _ Head X) as [_ G]. discriminate.
    + destruct (inst_next_fresh _ _ _ _ _ _ _ _ Next) as (h & _ & Eq).
      rewrite Eq. destruct (h base) as [[e ls] m]. exact (conj (conj Member (conj Active Tail)) Callers).
Qed.

(** Registers and spills change the values in a frame, but leave
    its function and program point intact. An import advances past
    the call without pushing a local frame. *)
Lemma advance E lo l next : open_lstep E ge lo l next -> stack (config_of lo l) -> stack (config_of lo next).
Proof.
  intro Move. destruct Move as [l next Step|l site xs o m' e s0 s1 s2 lf pm c _ Site Args Effect Result During Writes]; intro Before.
  - destruct Step as [lf cs m fuel s0 d s1 s2 s3 f pm Loss Move Cs During Write After
      |lf cs m fuel s0 d suspended pd st f Loss Move Cs Load
      |lf caller pd cs m fuel d s1 s2 pm Move Cs Loss Write];
      destruct (core _ _ Move Before) as [Now Rest]; rewrite Cs in Rest; split; try exact Now; try exact Rest.
    discriminate Rest.
  - destruct Before as [[Member [Active Tail]] Rest].
    destruct (OpenIR.site_instruction _ _ _ Site) as [_ [i [At _]]].
    change (fr_at (c_frame (config_of lo l)) = Exec (site_label site) (i :: site_rest site) (site_jump site)) in At.
    rewrite At in Tail.
    apply andb_true_iff in Tail as [_ Remaining]. exact (conj (conj Member (conj Active Remaining)) Rest).
Qed.
End Run.
Theorem reached_inside E md ge (allowed : function_call -> Prop) s :
  ge_module ge = md -> flat md s = true ->
  (forall c, allowed c -> In (IFunc (call_function c)) md /\ s (call_function c) = true) ->
  forall c l, allowed c -> open_reached E md ge c l -> s (lf_fn (lc_frame l)) = true /\ lc_callers l = [].
Proof.
  intros <- Closed Entries c l Allowed (fuel & init & first & _ & (fr & st & Frame & _ & _ & ->) & Path).
  destruct (Entries c Allowed) as [Member Active].
  assert (Last : stack ge s (config_of (layout_of (ge_module ge)) l)).
  { assert (Start : stack ge s (config_of (layout_of (ge_module ge))
      (mkLConfig (placed fr st) [] (call_memory c) fuel))).
    { split; [exact (packet ge s _ (call_arguments c,call_arguments c) _ Member Active Frame)|constructor]. }
    revert Start. induction Path; eauto using advance. }
  destruct Last as [[_ [Here _]] Rest]. split; [exact Here|].
  cbn [config_of c_callers] in Rest. unfold callers_of in Rest.
  now destruct (lc_callers l).
Qed.

From Stdlib Require Import List Relations.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64File Amd64Compiled Amd64Labels
  Amd64AuditCompiler Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectTerms SelectRouting SelectInv
  SelectDriver SelectFamilies Layout SelectTrack SelectFileExit OpenLocated Regs Amd64StaticUsesLines.
From Backend Require LinkedIR LinkedRows SelectRuntime SelectScope.
From Backend Require Lift ReturnCut Dispatch.
Import ListNotations.
(** The ordinary instruction rules advance the IR state. We carry the
    allocation history through those same steps so that a later return
    can account for every allocation since entry. *)
Section Check.
Variable L : LinkedIR.links.
Variable w : SelectRuntime.world.
Variable md : Syntax.module.
Variable os : list (list (list line)).
Context {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a).
Let E := LinkedIR.E_link_roots extra L.
Let result := ReturnCut.result (extra:=extra) L w ge.
Let state := inv_by w md os a ge true mode.
Let tracked := tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L state).

(** Several IR instructions can share a machine address. We follow
    the copies that emit no code until we find the instruction that
    runs there. Each copy leaves the allocation history intact. *)
Lemma settle (Built : force_pieces (module_code_allocated md) = Some os)
    (Typed : forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l)
    (Valid : validated md) (Origins : SelectRuntime.origin_links w rt) c l pc u :
  rep os md tracked c l pc u -> exists next, lreachable ge (layout_of md) l next /\
    tracked c next pc u /\ exists y, site os md y next pc /\ fam_silent y = false.
Proof.
  intros [[x Site] Before].
  assert (Advance : forall y t, site os md y t pc -> tracked c t pc u -> fam_silent y <> false ->
    exists z last, lreachable ge (layout_of md) t last /\ site os md z last pc /\ tracked c last pc u /\
      (remaining last < remaining t)%nat).
  { intros y t At [[History Inv] [Allowed Actual]] Silent.
    destruct (silent_preserving w md os a ge true Built Typed Valid (services mode w md) Origins
      y c t pc u At Inv (Bool.not_false_is_true _ Silent)) as (z & last & Steps & End & Now & Same & Less).
    exists z,last. split; [exact Steps|]. split; [exact End|]. split; [|exact Less].
    split; [split; [now rewrite Same|exact Now]|]. split; [exact Allowed|].
    eapply extend_run; [exact Actual|now apply OpenLocated.lift_run]. }
  destruct (normalize_until os md ge (layout_of md) pc (fun t => tracked c t pc u) remaining
    (fun y => fam_silent y = false) ltac:(intro y; destruct (Bool.bool_dec (fam_silent y) false); auto)
    Advance x l Site Before) as (y & next & Path & At & After & Done).
  exists next. split; [exact Path|]. split; [exact After|now exists y].
Qed.

Lemma entry c fr st fuel x pc : call_frame (call_function c) (call_arguments c) = Some fr ->
  site os md x (mkLConfig (placed fr st) [] (call_memory c) fuel) pc -> fam_silent x = false.
Proof.
  intros Frame (_ & _ & _ & At). unfold call_frame in Frame.
  destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
  injection Frame as <-. unfold matches in At. cbn [lc_frame placed lf_at fr_at] in At.
  unfold fam_silent. destruct (action x); try reflexivity. now destruct (variadic_func _).
Qed.

Theorem seeded s enabled : validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  SelectRuntime.honest w rt ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  SelectScope.all_on (family_with true enabled) md s = true -> program_environment md ge ->
  family_by (OutsideStep:=E) Dispatch.handles (fun prog c => SelectRuntime.ready w prog c /\ s (call_function c) = true)
    FileCall.owned result md os a mode (services mode w md) ge tracked.
Proof.
  intros V P K B U H T S Env.
  destruct (Dispatch.seeded (extra:=extra) L w md os a ge mode true V P K B U H T s enabled S Env) as [Seed Run].
  constructor.
  - intros c pc R O At. destruct (Seed c pc R O At) as (fr & st & fuel & F & N & Load & Cut & Site & Inv).
    exists fr,st,fuel. split; [exact F|]. split; [exact N|]. split; [exact Load|]. split; [exact Cut|].
    split; [exact Site|]. split; [exact Inv|]. split; [exact I|].
    exists fuel,(mkConfig fr [] (call_memory c) fuel),(mkLConfig (placed fr st) [] (call_memory c) fuel).
    split; [exact N|]. split; [exists fr,st; auto|apply rt_refl].
  - intros x c l pc u Ok Site Cut Reach [Inv [_ Actual]].
    exact (track_by a mode ge (fun _ => True) _ _ _ _ _ _ result result (fun _ _ _ _ _ h => h)
      (Run x c l pc u Ok Site Cut Reach Inv) I Actual).
Qed.
End Check.
End PrivateRoots.
