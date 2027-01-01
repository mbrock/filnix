(** A direct edge installs the destination's scalar [[phi]] inputs.
    The same register moves work in the converted function and in
    its child. Each caller supplies its own rule for the next cut. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Flow Amd64ProcedureLoop Amd64Labels Amd64AuditCompiler Amd64StaticUsesLines Amd64Compiled Amd64File
  Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout SelectEdges SelectFragment
  SelectCopy SelectMoves SelectJump SelectReturn SelectDriver SelectInv SelectWindows SelectFamilies SelectRouting
  SelectTerms SelectPhiBindings SelectLiveness Amd64Step Amd64Asm Amd64Procedure Amd64LoopGuard Amd64AuditDecode
  Amd64Survives SelectIdentity.
From Backend Require SelectLocalPrefix SelectRuntime RootRoutes BufferEntry ConvertedDelivery RemoteReplay MissEntry
  SelectRun SelectPhi SelectGoto RootPhi SelectEdgeState LinkedIR RemotePoll ConvertedLive SelectLocalState SelectLocalJump.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition direct x eb t tag :=
  match t, find_block (edge_label t) (fn_blocks (fn x)) with
  | To _, Some b => match pointers (b_phis b) with
    | [] => let pm := placement_of x in let rc := context x in let p := eb_label eb in
        simple_edge x eb t tag ||
        (SelectPhi.complete pm rc p (b_phis b) &&
         SelectGoto.checked_moves (SelectPhi.moves_for pm rc p (b_phis b)) (redge_moves rc p t tag))
    | _ => false end
  | _,_ => false end.

Section Branch.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : call_site) (K : SelectFootprint.tracked).
Let lo := layout_of md.
Variable initial : function_call -> lconfig -> nat -> machine -> Prop.
Let result := ConvertedDelivery.returned E w ge call.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Program : program_ok md ge.

(** The replay identifies the source jump. When the function has local
    objects, its live [[frame]] guarantees that only the first block
    declares them and that no jump can return there. *)
Lemma successors ro words rc f st locals cs label ins j m fuel u :
  let l := at_inst f st locals cs label ins j m fuel in
  MissEntry.entry w md c K ro call ys words rc -> RemoteReplay.replay LinkedIR.E_boundary md ge c ys l ->
  SelectLocalState.live w md c l u -> forall t, In t (jump_targets j) ->
  forall b, find_block (edge_label t) (fn_blocks f) = Some b -> SelectLocalPrefix.declarations (b_insts b) = [].
Proof.
  intros l Entry Replay Live t Edge b Found.
  destruct (local_objects f) as [|obj rest] eqn:Objects.
  - destruct (SelectLocalPrefix.declarations (b_insts b)) as [|o tail] eqn:Decl; [reflexivity|].
    assert (In o (local_objects f)).
    { apply in_flat_map. exists b. split; [exact (proj1 (Walk.find_block_in _ _ _ Found))|].
      change (In o (SelectLocalPrefix.declarations (b_insts b))). rewrite Decl. now left. }
    now rewrite Objects in H.
  - destruct (proj2 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as [D Ready].
    destruct (Live ltac:(change (local_objects f <> []); rewrite Objects; discriminate)) as (_ & _ & Once & _).
    exact (SelectLocalJump.destination f D label ins j t Ready Edge Once b Found).
Qed.

Lemma arm ro words rc x eb t tag base stop next s curr u :
  MissEntry.entry w md c K ro call ys words rc -> In x (items md) ->
  listing os (index x) (fn x) (lowered x) (context x) -> direct x eb t tag = true ->
  (forall b, find_block (edge_label t) (fn_blocks (fn x)) = Some b -> SelectLocalPrefix.declarations (b_insts b) = []) ->
  RemoteReplay.replay LinkedIR.E_boundary md ge c ys curr ->
  (forall l j y, (exists i, site os md i l j) -> item_start os md j -> frame_ready l ->
    active md s l y -> private_step ge lo s curr u l y -> initial c l j y) ->
  (forall j, (base < j < stop)%nat -> cuts os md j = false) ->
  (forall j, label_pc (output_lines os) (edge_name (context x) t) = Some j -> to_next t next = true ->
    cuts os md stop = false /\ nth_error (output_lines os) stop = Some (label (edge_name (context x) t)) /\ j = S stop) ->
  exists j, label_pc (output_lines os) (edge_name (context x) t) = Some j /\
    forall st locals cs m fuel v, let mid := enter_at (fn x) st locals cs (eb_label eb) t m fuel in
    fuel < 0 -> (local_objects (fn x) = [] -> locals = []) -> local_path ge lo [] curr mid ->
    bytes v = bytes u -> locals = lf_locals (lc_frame curr) -> pending_locals curr = [] ->
    active md s mid v -> private_effect s curr u mid v ->
    RootRoutes.arm_by (OutsideStep:=E) (result:=result) a mode ge lo (cuts os md) initial c mid base stop v
      (redge_moves (context x) (eb_label eb) t tag) (edge_name (context x) t) j (to_next t next).
Proof.
  intros Entry X Listed Ok Clear Replay Advance Inside Fall. unfold direct in Ok.
  destruct t as [dst|]; [|discriminate]. cbn [edge_label] in Ok.
  destruct (find_block _ _) as [b|] eqn:Found; [|discriminate].
  destruct (pointers (b_phis b)) eqn:Scalar; [|discriminate].
  destruct (SelectPhi.target_site os md Unique x _ b X Listed Found) as (j & locs & rest & Label & [Cut Begin] & Insts & Empty & Site).
  exists j. split; [exact Label|]. intros st locals cs m fuel v mid Neg Objects Local Bytes Same Pending Mid Eff.
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  set (pm := placement_of x).
  assert (Home : lo_place lo (fn x) = pm).
  { change (function_placement (Abi.module_symbols md) (fn x) = pm). unfold function_placement. now rewrite Plan,Ctx. }
  assert (UniqueNames : NoDup (map fst (pm_temps pm))) by exact (valid_function_temps _ _ (proj1 Program) At).
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program (proj1 (proj1 Entry)) Replay Local) as Enter.
  pose proof (fun d k pairs n => RemotePoll.incoming E w md os a mode ge c ys call K Built Program
    _ _ _ _ _ _ _ _ _ _ _ _ d k pairs n Entry Enter Found) as Read.
  fold lo in Read. rewrite Home in Read.
  set (out := fun last => at_inst (fn x) last locals cs dst rest (b_jump b) m (fuel-1)).
  assert (Finish : forall y last e, bytes y = bytes v -> mapped y = mapped v -> inherits st last ->
    active md s (out last) y -> phis_env ge (b_phis b) (Some (eb_label eb)) (view pm st) = Some e ->
    Located.writes pm (map Single.phi_name (b_phis b)) (view pm st) e st last ->
    exists next, lreachable ge lo mid next /\ run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo
      (cuts os md) initial c (cuts os md j) next j y).
  { intros y last e Byte MapY Keep After Phis Writes. rewrite <- Home in Phis,Writes.
    pose proof (SelectEdgeState.enter_written md ge (fn x) st locals cs (eb_label eb) dst m fuel b last last e
      Neg Found Phis Writes (loses_same _ _)) as Step.
    pose proof (RootPhi.written _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Program) At Found Step) as Entered.
    rewrite Scalar in Entered.
    assert (Land : local_path ge lo [] mid (out last)).
    { eapply rt_trans; [exact Entered|]. rewrite Insts. now apply local_locations. }
    rewrite Bytes in Byte.
    exists (out last). split; [exact (local_run _ _ _ _ _ Land)|]. rewrite Cut. apply as_tree,SelectRun.leaf.
    refine (Advance _ _ _ (Site _ _ _ _ _) Begin _ After _).
    + split; [reflexivity|]. split; [exact Objects|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
    + destruct Eff as (Mem & CS & Store & Map & Fn & _).
      * split; [split; [exact Mem|]; split; [exact CS|]; split; [|split; [now rewrite MapY|]; split; [exact Fn|intros p _;now rewrite Byte]]|].
        { intros h cap Cell Live. destruct (Keep h cap Cell Live) as [src Saved]. exact (Store src cap Saved Live). }
        exists []. split; [eapply rt_trans; eassumption|]. split; [|now apply fixed_slots].
        split; [exact Same|]. split; [|now apply unchanged_words]. rewrite Pending.
        change (SelectLocalPrefix.declarations rest = []).
        rewrite <- (skip_declarations locs rest Empty),<- Insts.
        exact (Clear b eq_refl). }
  apply orb_true_iff in Ok as [Silent|Moves].
  - unfold simple_edge in Silent. cbn [edge_label] in Silent. rewrite Found in Silent.
    destruct (redge_moves _ _ _ _); [|discriminate].
    eapply RootRoutes.scheduled_arm_by with (post:=fun y => y = v); [exact Label|exact Inside|apply Fall; exact Label|auto| |].
    + intros k _ _ End. rewrite Nat.add_0_r in End. now apply End.
    + intros y ->. destruct (RemotePoll.silent E w md os a mode ge c ys call pm st (eb_label eb) b
        UniqueNames Read Silent) as (e & Phis & Writes).
      refine (Finish v st e eq_refl eq_refl _ Mid Phis Writes). intros h cap Cell _. now exists h.
  - apply andb_true_iff in Moves as [Complete Check].
    eapply RootRoutes.move_arm_by; [exact Label|exact Check|exact Inside|apply Fall; exact Label|].
    intros y Change Sim. unfold SelectGoto.checked_moves in Check. rewrite !andb_true_iff in Check.
    destruct Mid as (pl & ctx & P0 & C0 & Body). cbn [mid enter_at lc_frame lf_fn lf_store] in P0,C0,Body.
    rewrite Plan in P0. injection P0 as <-. rewrite Ctx in C0. injection C0 as <-.
    change (body (lo_place lo (fn x)) (context x) s st v) in Body. rewrite Home in Body.
    destruct (SelectPhi.phi_writes ge pm (context x) s st v (eb_label eb) (b_phis b) UniqueNames
      (body_homes _ _ _ _ _ Body) Complete (proj1 (proj1 Check))) as (e & Phis & Writes).
    + intros d k pairs n Member Pair. destruct (Read d k pairs n Member Pair) as (val & Get & _). congruence.
    + refine (Finish y _ e (proj1 Change) (proj1 (proj2 Change)) _ _ Phis Writes).
      * intros h cap Cell _. exists h. unfold SelectPhi.after_moves in Cell. destruct h; try assumption.
        destruct (RegsProof.find_pmove_dst _ _) as [mv|]; [destruct (pmv_half mv);discriminate|assumption].
      * exists (lowered x),(context x). split; [exact Plan|]. split; [exact Ctx|].
        change (body (lo_place lo (fn x)) (context x) s
          (SelectPhi.after_moves st v (SelectPhi.moves_for pm (context x) (eb_label eb) (b_phis b))) y).
        rewrite Home. exact (SelectPhi.phi_body pm _ _ _ _ (eb_label eb) (b_phis b) _ Body Change Sim).
Qed.
End Branch.

Arguments successors {w md ge c ys call K} _ {ro words rc f st locals cs label ins j m fuel u} _ _ _ t _ b _.
