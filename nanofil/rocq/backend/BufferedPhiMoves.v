(** A [[phi]] can move both words of a pointer between stack slots.
    The public path identifies the incoming value. The private frame
    and the physical loan justify each access in the move schedule. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Walk.
From Backend Require Import Asm Plan Layout Regs Amd64Machine Amd64StaticUsesLines Amd64File Amd64AuditCompiler
  Located LocatedAllocation LocatedCuts LocatedNeed LocatedLive Gimso SelectRep SelectCopy SelectJump SelectFragment SelectDriver
  SelectInv SelectLiveness SelectPhi SelectPhiBindings SelectSpill SelectPhiLiteral SelectMemoryALU SelectFlightInputs
  SelectWindows SelectMoveSchedule SelectMoveCells SelectMoveBindings SelectPhiMoves.
From Backend Require Import BufferedPhiInput.
From Backend Require PacketTransfer.
Import ListNotations.

(** The move schedule leaves the target block's inputs in their allocated homes. *)
Theorem edge_moves_by w md os rt (a : addresses rt (output_lines os)) ge c inner s x st locals cs p dst m fuel target u point lines source :
  let lo := layout_of md in let f := fn x in let pm := allocated_placement f (lowered x) (context x) in
  let curr := mkLConfig (mkLFrame f st locals None point) cs m fuel in
  let entry := enter_at f st locals cs p (To dst) m fuel in let ps := b_phis target in
  program_ok md ge -> In x (items md) -> find_block dst (fn_blocks f) = Some target ->
  (forall d k pairs n, In (Phi d k pairs) ps -> lookup p pairs = Some (Tmp n) ->
    exists x, lookup n (view (lo_place lo f) st) = Some x /\ forall j, In (n,j) (function_temps f) -> word_at_class j x = Some x) ->
  body_history md curr -> local_path ge lo [] curr entry -> active_frame w md os a inner s curr u ->
  within (PacketTransfer.physical c) s ->
  edge_ok pm (context x) p ps lines = true ->
  exists post, trace a (PacketTransfer.physical c) lo source lines u post /\ forall v, post v -> exists last e,
    body pm (context x) s last v /\ Amd64Machine.mapped v = Amd64Machine.mapped u /\ local_bytes s u v /\ inherits st last /\
    slot_flow lo s curr u last v (pointers ps) /\ phis_env ge ps (Some p) (view pm st) = Some e /\
    writes pm (map Single.phi_name ps) (view pm st) e st last /\ untouched_words pm s u v.
Proof.
  intros lo f pm curr entry ps (Valid & Plain & Reads & Env) X Found ReadInput Path Jump State Bounds Check.
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At. fold f in Plan,Ctx,At.
  assert (Place : lo_place lo f = pm).
  { unfold lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Decl : NoDup (map fst (pm_temps pm))) by (apply (valid_function_temps md _ Valid At)).
  assert (Rep : body pm (context x) s st u).
  { destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc & P0 & C0 & Body). cbn [curr lc_frame lf_fn lf_store] in P0,C0,Body.
    rewrite Plan in P0. injection P0 as <-. rewrite Ctx in C0. injection C0 as <-. now rewrite <- Place. }
  assert (Free : frame_slots pm (context x) s u).
  { intros d k off T H. exact (slots _ _ _ _ _ _ _ _ State _ _ d k off Plan Ctx T H). }
  apply orb_true_iff in Check as [Lit|Mixed].
  - unfold literal_edge in Lit. cbn zeta in Lit. rewrite !andb_true_iff in Lit. destruct Lit as [[All Sep] Eq].
    destruct (same_lines _ _) as [Code|]; [subst lines|discriminate].
    eexists. split; [exact (literals a _ lo source pm (context x) s Bounds _ st u Rep
      (proj1 (separate_ok _ Sep)) (literal_homes _ _ _ All _ _ _ _ _ _ Ctx eq_refl Free Sep))|].
    intros v (last & Frame & Mapped & Private & Done).
    destruct (constant_flow _ _ _ All lo s curr st last u v Place Done) as [Keep Flow].
    destruct (constant_writes _ _ _ All ge s st last u v Decl Done) as (e & Phis & Writes).
    exists last,e. repeat first [assumption | split].
    intros d Al FreeD. refine (proj2 (proj2 Done (HSlot d) _) d Al eq_refl).
    intro Used. destruct (owner _ _ _ All _ Used) as (n & k & _ & T & AtHome). exact (FreeD n k T AtHome).
  - apply andb_true_iff in Mixed as [All Schedule].
    destruct (carry_path_body md ge curr entry [] Valid Plain Reads Env Path Jump) as (_ & _ & Carry).
    assert (Inputs : forall d k pairs n j, In (Phi d k pairs) ps -> lookup p pairs = Some (Tmp n) ->
      In (n,j) (pm_temps pm) -> exists x, read_temp pm st n j = Some x /\ lookup n (view pm st) = Some x /\ word_at_class j x = Some x).
    { intros d k pairs n kind Member E T.
      destruct (ReadInput d k pairs n Member E)
        as (word & Read & Class). fold lo in Read. rewrite Place in Read. exists word. split.
      - rewrite <- Read. symmetry. apply view_read; [exact (in_map fst _ _ T)|].
        intros j J. now rewrite (unique_class _ _ _ _ Decl J T).
      - exact (conj Read (Class _ T)). }
    eexists. split; [exact (scheduled a _ lo source _ _ _ _ _ _ _ _ Ctx Bounds (body_frame _ _ _ _ _ Rep) Free Schedule)|].
    intros v (Frame & Map & Private & Bits).
    assert (Sep : separate (map fst (operations pm p ps)) = true).
    { unfold schedule in Schedule. cbn zeta in Schedule. rewrite !andb_true_iff in Schedule. tauto. }
    destruct (install st _ (proj1 (separate_ok _ Sep))) as (last & Cells).
    destruct (simultaneous pm p ps All ge st Decl Inputs _ s u Rep last Cells) as (e & Phis & Writes).
    assert (Good : forall h o, In (h,o) (operations pm p ps) -> licensed pm curr s st u o).
    { apply (licensed_inputs pm p ps All st Inputs _ s u Rep curr).
      intros d pairs n off Member E T L. assert (Slot : pm_lower (lo_place lo f) n = HSlot off) by now rewrite Place.
      exact (proj1 (Carry n (LocatedNeed.source _ _ _ _ _ _ _ _ Found Member E) T ltac:(tauto) off Slot)). }
    destruct (finish_cells pm lo curr (context x) s st last u v _ (pointers ps) Place eq_refl Rep Frame Cells Bits
      Good (pointer_results pm p ps All) (request_target pm p ps All st Inputs)) as (Body & Keep & Flow).
    exists last,e. repeat first [assumption | split].
    intros off Al FreeD. refine (proj2 Bits (HSlot off) _ Al).
    intro Used. apply in_map_iff in Used as ([h o] & Eq & I). cbn [fst] in Eq. subst h.
    apply request_in in I as ([d k pairs] & Member & I).
    pose proof (proj1 (forallb_forall _ _) All _ Member) as Ok.
    unfold supports in Ok. rewrite !andb_true_iff in Ok.
    apply (FreeD d k (SelectPhi.member_class _ _ _ (proj1 (proj1 Ok)))).
    unfold requests in I. destruct (lookup p pairs) as [[n|z|]|]; try contradiction.
    all: destruct I as [A|A]; [injection A as <- <-;now left|destruct k;try contradiction;destruct A as [A|[]]; injection A as <- <-;now right].
Qed.

(** Ordinary calls obtain the incoming values from the public execution. *)
Theorem edge_moves w md os rt (a : addresses rt (output_lines os)) ge c inner s x st locals cs p dst m fuel target u point lines :
  let lo := layout_of md in let f := fn x in let pm := allocated_placement f (lowered x) (context x) in
  let curr := mkLConfig (mkLFrame f st locals None point) cs m fuel in
  let entry := enter_at f st locals cs p (To dst) m fuel in let ps := b_phis target in
  program_ok md ge -> SelectTyped.inputs_ok md c -> In x (items md) -> find_block dst (fn_blocks f) = Some target ->
  reached md ge c curr -> local_path ge lo [] curr entry -> active_frame w md os a inner s curr u ->
  within (PacketTransfer.physical c) s ->
  edge_ok pm (context x) p ps lines = true ->
  exists post, trace a (PacketTransfer.physical c) lo curr lines u post /\ forall v, post v -> exists last e,
    body pm (context x) s last v /\ Amd64Machine.mapped v = Amd64Machine.mapped u /\ local_bytes s u v /\ inherits st last /\
    slot_flow lo s curr u last v (pointers ps) /\ phis_env ge ps (Some p) (view pm st) = Some e /\
    writes pm (map Single.phi_name ps) (view pm st) e st last /\ untouched_words pm s u v.
Proof.
  intros lo f pm curr entry ps Program Ready X Found Path Jump.
  pose proof Program as (V & Plain & Reads & Env).
  refine (edge_moves_by w md os rt a ge c inner s x st locals cs p dst m fuel target u point lines curr Program X Found _
    (reached_body _ _ _ _ V Plain Reads Env (proj1 Ready) Path) Jump).
  destruct (carry_path_member md ge c curr entry [] V Plain Reads Env (proj1 Ready) Path Jump) as (Reach & _).
  intros d k pairs n. exact (phi_read md ge c f st locals cs dst p m fuel target d k pairs n V Plain Reads Env Ready Reach Found).
Qed.
