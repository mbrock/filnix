(** A caller can use one function in a file without ever reaching
    its neighbours. We check a set of functions that contains the
    admitted entries and every local callee they can reach. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Machine Steps Single Walk ExternalMachine.
From Backend Require Import Located LocatedAllocation Gimso OpenLocated SelectDriver SelectWindows.
From Backend Require OpenIR LocatedSharedCaps.
Import ListNotations.

(** Direct calls follow the same single alias as the interpreter.
    [find_fn] reads only the module. A [RawCall] can enter a local
    function through a pointer, so we include every local definition
    whenever a selected function contains one. *)
Definition includes (s : func -> bool) (it : item) :=
  match it with IFunc f => s f | _ => true end.

Definition stays md (s : func -> bool) (i : inst) :=
  match i with
  | Call _ (Global n) _ =>
      match find_fn (mkGenv md [] (fun _ _ => None)) n with
      | Some (Semantics.Defined g) => s g
      | _ => true
      end
  | RawCall _ _ _ => forallb (includes s) md
  | _ => true
  end.

Definition closed_calls md (s : func -> bool) :=
  forallb (fun it => match it with
    | IFunc f => negb (s f) || forallb (fun b => forallb (stays md s) (b_insts b)) (fn_blocks f)
    | _ => true end) md.

Lemma find_fn_module ge ge' n : ge_module ge = ge_module ge' -> find_fn ge n = find_fn ge' n.
Proof. intro Same. unfold find_fn. now rewrite Same. Qed.

(** Before the caller can pass its arguments, we need to know that
    we checked the destination. We find the call in the caller's
    block and read the check for that instruction. *)
Definition outgoing md s f := forall b i, In b (fn_blocks f) -> In i (b_insts b) -> stays md s i = true.

Lemma outgoing_at md s x : closed_calls md s = true -> In x (items md) -> s (fn x) = true ->
  outgoing md s (fn x).
Proof.
  intros Closed Item Active b i B I0.
  pose proof (nth_error_In _ _ (proj1 (item_facts _ _ Item))) as Member.
  pose proof (proj1 (forallb_forall _ _) Closed _ Member) as All.
  cbn in All. rewrite Active in All. cbn in All.
  exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) All _ B) _ I0).
Qed.

Lemma direct md s f b r n args g : outgoing md s f -> In b (fn_blocks f) ->
  In (Call r (Global n) args) (b_insts b) -> find_direct n md = Some (Semantics.Defined g) -> s g = true.
Proof.
  intros Calls B I0 Find. specialize (Calls _ _ B I0). cbn [stays find_fn ge_module] in Calls.
  unfold find_fn in Calls. cbn [ge_module] in Calls. now rewrite Find in Calls.
Qed.

Lemma indirect md s f b r v args y : outgoing md s f -> In b (fn_blocks f) ->
  In (RawCall r v args) (b_insts b) -> In y (items md) -> s (fn y) = true.
Proof.
  intros Calls B I0 Item. pose proof (nth_error_In _ _ (proj1 (item_facts _ _ Item))) as Member.
  exact (proj1 (forallb_forall (includes s) md) (Calls _ _ B I0) _ Member).
Qed.

Section Run.
Context (ge : genv) (s : func -> bool).
Let md := ge_module ge.
Hypothesis Closed : closed_calls md s = true.

(** A frame resumes at the tail of its current block. We remember
    the check on that tail so that a return needs no new search for
    the instruction that made the call. *)
Definition selected f pt := In (IFunc f) md /\ s f = true /\
  match pt with Exec _ xs _ => forallb (stays md s) xs = true | _ => True end.
Definition stack c := selected (fr_fn (c_frame c)) (fr_at (c_frame c)) /\
  Forall (fun p => selected (fr_fn (fst p)) (fr_at (fst p))) (c_callers c).

Lemma packet f args fr : In (IFunc f) md -> s f = true -> packet_frame f args = Some fr ->
  selected (fr_fn fr) (fr_at fr).
Proof.
  intros Member Active. destruct args as [xs words]. unfold packet_frame.
  destruct (Nat.ltb _ _); [discriminate|]. destruct (fn_blocks f); [discriminate|].
  intro Frame. injection Frame as <-. unfold selected. cbn. destruct (variadic_func f); auto.
Qed.

Lemma destination fr m i f args pd : stays md s i = true -> inst_step ge fr m i = Some (ICall f args pd) ->
  In (IFunc f) md /\ s f = true.
Proof.
  intros Check Step. destruct (inst_step_call_shape _ _ _ _ _ _ _ Step) as [Member Form].
  split; [exact Member|]. destruct Form as [(r & v & xs & ->)|(r & v & xs & ->)].
  - destruct v as [| |n]; try discriminate Step. cbn [inst_step] in Step.
    destruct (map_option _ _); [|discriminate].
    destruct (find_fn ge n) as [[g|outside]|] eqn:Found; [|discriminate|unfold external_call in Step; cases Step; discriminate].
    injection Step as -> _ _. cbn [stays] in Check.
    rewrite (find_fn_module (mkGenv md [] (fun _ _ => None)) ge n eq_refl), Found in Check. exact Check.
  - exact (proj1 (forallb_forall (includes s) md) Check _ Member).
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
        rewrite Cs in Callers. inversion Callers. now split.
    + exact (False_rect _ (jump_step_not_fresh _ _ _ _ _ _ H)).
  - apply andb_true_iff in Rest as [Head Tail].
    destruct Step as [c next H|c q k base H Fresh];
      destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & X & Doom & Next).
    + destruct (inst_next_next _ _ _ _ _ _ _ Next) as [(e & ls & m & _ & ->)|(g & ys & pd & callee & Eq & Frame & ->)].
      * exact (conj (conj Member (conj Active Tail)) Callers).
      * destruct (LocatedSharedCaps.continued _ _ _ _ _ _ Doom) as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence.
        rewrite Eq in X. destruct (destination _ _ _ _ _ _ Head X) as [InG G].
        split; [exact (packet _ _ _ InG G Frame)|]. constructor; [exact (conj Member (conj Active Tail))|exact Callers].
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
    inversion Rest. now constructor.
  - destruct Before as [[Member [Active Tail]] Rest].
    destruct (OpenIR.site_instruction _ _ _ Site) as [_ [i [At _]]].
    change (fr_at (c_frame (config_of lo l)) = Exec (site_label site) (i :: site_rest site) (site_jump site)) in At.
    rewrite At in Tail.
    apply andb_true_iff in Tail as [_ Remaining]. exact (conj (conj Member (conj Active Remaining)) Rest).
Qed.
End Run.

(** An import resumes the same frame. A local return can restore
    any caller that a previous call suspended. We therefore keep the
    membership of every frame, even when the current function recurses. *)
Definition inside (s : func -> bool) l := s (lf_fn (lc_frame l)) = true /\
  Forall (fun p => s (lf_fn (fst p)) = true) (lc_callers l).

Definition confined E md ge (allowed : function_call -> Prop) s :=
  forall c l, allowed c -> open_reached E md ge c l -> inside s l.

Theorem reached_inside E md ge (allowed : function_call -> Prop) s :
  ge_module ge = md -> closed_calls md s = true ->
  (forall c, allowed c -> In (IFunc (call_function c)) md /\ s (call_function c) = true) ->
  confined E md ge allowed s.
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
  rewrite Forall_map in Rest. eapply Forall_impl; [|exact Rest]. intros p [_ [Ok _]]. exact Ok.
Qed.

(** We keep the original index and symbol table. Filtering the module
    before numbering would change the emitted labels. A missing piece
    fails the check for a selected function even if it has no items. *)
Definition all_on (accept : Syntax.module -> plan_item -> bool) md s :=
  forallb (fun ok => ok) (numbered (fun i it =>
    if includes s it then [match items_of (Abi.module_symbols md) i it with
      | Some xs => forallb (accept md) xs | None => false end] else []) 0 md).

(** Allocation still checks [plain_module] and [no_dropped_reads]
    across the whole module. Only selection uses the smaller set.
    A function that calls [setjmp] passes both allocation checks, so
    it does not exclude its neighbours. It cannot join the set itself.
    [items_of] returns [None] for it, and then [all_on] fails. *)
Definition covered_on accept md s := plain_module md /\ no_dropped_reads md /\
  closed_calls md s = true /\ all_on accept md s = true.

Lemma all_functions accept md : all_on accept md (fun _ => true) = all_in_family accept md.
Proof.
  unfold all_on,all_in_family,pieces. generalize (Abi.module_symbols md), (accept md), 0%nat.
  intros sy test. induction md as [|it xs IH]; intro k; [reflexivity|].
  cbn [numbered]. destruct it; cbn [includes app forallb]; now rewrite IH.
Qed.

Theorem whole accept md : covered_on accept md (fun _ => true) <-> covered accept md.
Proof.
  unfold covered_on,covered. rewrite all_functions. assert (Closed : closed_calls md (fun _ => true) = true).
  { unfold closed_calls. apply forallb_forall. intros [f| | |] _; try reflexivity.
    cbn. apply forallb_forall. intros b _. apply forallb_forall. intros i _.
    destruct i; try reflexivity.
    - match goal with v : value |- _ => destruct v end; try reflexivity.
      cbn [stays]. destruct (find_fn _ _) as [[|]|]; reflexivity.
    - apply forallb_forall. intros [| | |] _; reflexivity. }
  tauto.
Qed.

Lemma selected_piece family md s i f : all_on family md s = true -> nth_error md i = Some (IFunc f) ->
  s f = true -> exists xs, items_of (Abi.module_symbols md) i (IFunc f) = Some xs /\ forallb (family md) xs = true.
Proof.
  intros All Index Active. unfold all_on in All. rewrite forallb_forall in All.
  specialize (All (match items_of (Abi.module_symbols md) i (IFunc f) with
    | Some xs => forallb (family md) xs | None => false end)).
  specialize (All ltac:(apply numbered_in; exists i,(IFunc f); split; [exact Index|cbn [includes Nat.add]; rewrite Active; now left])).
  destruct (items_of _ _ _); [eauto|discriminate].
Qed.

Lemma checked_on family md s x : all_on family md s = true -> In x (items md) -> s (fn x) = true -> family md x = true.
Proof.
  intros All Item Active. destruct (item_facts _ _ Item) as (Index & Plain & Plan & Context & Here).
  destruct (selected_piece _ _ _ _ _ All Index Active) as (xs & Piece & Tests).
  cbn [items_of] in Piece. rewrite Plain,Plan,Context in Piece. injection Piece as <-.
  exact (proj1 (forallb_forall _ _) Tests _ Here).
Qed.
