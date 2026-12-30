(** When a jump takes a program to a block with a [[phi]], the
    processor must put the selected value where the block expects
    it. We check the copies before the jump, including jumps that
    fall through to the next block. *)

From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Machine Amd64AllocatedHome
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64AuditCompiler Amd64Survives
  Amd64StaticUsesLines Amd64Compiled Amd64File Located LocatedAllocation LocatedTyped LocatedCuts LocatedNeed
  Gimso SelectRep SelectFile SelectLayout SelectFragment SelectCopy SelectMoves SelectJump SelectDriver SelectInv
  SelectWindows SelectLiveness SelectRouting.
From Backend Require SelectPollRun.
From Backend Require SelectPhi SelectFused SelectPair SelectPhiMoves SelectEdgeState SelectForwardKeep SelectMoveExamples SelectLocalJump.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition goto_edge x p dst target :=
  let pm := allocated_placement (fn x) (lowered x) (context x) in
  SelectPhiMoves.edge_ok pm (context x) p (b_phis target) (redge_moves (context x) p (To dst) "j") &&
    match emitted x with [] => false | _ => SelectFused.no_calls x end.

Definition fam_goto_phi x := match action x with
  | Terminator _ eb => match eb_jump eb with
    | EJumpPlain (PJump (JGoto (To dst))) => match find_block dst (fn_blocks (fn x)) with
      | Some target => match b_phis target with [] => false | _ => goto_edge x (eb_label eb) dst target end
      | None => false end
    | _ => false end
  | _ => false end.

Section Edge.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line))) {rt : linkage}
  (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).
Let lo := layout_of md.

(** The dispatcher identifies the jump at the current cut. It also
    supplies the located step to the point where the block reads
    its incoming values. Neither fact depends on the move schedule. *)
Hypothesis jump_start : forall x c l pc u n eb j, action x = Terminator n eb -> eb_jump eb = EJumpPlain (PJump j) ->
  (match j with JGoto _ | JBranch _ _ _ => True | _ => False end) ->
  site os md x l pc -> inv_by w md os a ge allow_locals route c l pc u ->
  exists s0 st locals cs xs m fuel b gs, pc = start os x /\
    l = at_inst (fn x) st locals cs (eb_label eb) xs j m fuel /\
    fuel < 0 /\ (local_objects (fn x) = [] -> locals = []) /\
    active_frame w md os a c s0 l u /\ prepared_insts xs = [] /\
    nth_error (allocated_blocks (lowered x)) n = Some eb /\ aligned (lowered x) b eb gs /\
    placed_at (output_lines os) pc (emitted x).
Hypothesis goto_local : forall f st locals cs b xs t m fuel, prepared_insts xs = [] ->
  local_path ge lo [] (at_inst f st locals cs b xs (JGoto t) m fuel) (enter_at f st locals cs b t m fuel).

Theorem run_goto_phi_by {result : FileCall.exit_contract} : validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  unique_labels (output_lines os) = true -> force_pieces (module_code_allocated md) = Some os ->
  linked_preserving_by w md os a ge allow_locals route (result:=result) fam_goto_phi.
Proof.
  intros Valid Plain Reads Env Unique Built Origins x c l pc u Ok Site Cut Machine Inv. pose proof Site as (X & _ & Listed & _).
  unfold fam_goto_phi in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [[dst|]| | | | |] end; try discriminate.
  destruct (find_block _ _) as [target|] eqn:Found; [|discriminate].
  destruct (b_phis target) eqn:Ps; [discriminate|]. unfold goto_edge in Ok. apply andb_true_iff in Ok as [Moves Lines].
  assert (Nonempty : emitted x <> []) by (destruct (emitted x);discriminate).
  assert (No : resumes os md x = []) by (apply SelectFused.no_returns; destruct (emitted x); [contradiction|exact Lines]).
  destruct (jump_start x c l pc u n eb (JGoto (To dst)) Act Jump I Site Inv)
    as (s0 & st & locals & cs & xs & m & fuel & b & gs & -> & -> & Neg & Locals & CurrentFrame & Empty & E & Aligned & Here).
  destruct (SelectPhi.target_site os md Unique x dst target X Listed Found)
    as (j & locs & rest & Label & [Boundary StartItem] & Insts & Skip & Next).
  pose proof Inv as [Ready Outside Origin Path Replay Map _ Roots Program LocalState].
  set (curr := at_inst (fn x) st locals cs (eb_label eb) xs (JGoto (To dst)) m fuel).
  pose proof (goto_local (fn x) st locals cs (eb_label eb) xs (To dst) m fuel Empty) as Goto.
  pose proof (replay_local _ _ _ _ _ _ _ Program Ready Replay Goto) as AtReplay.
  destruct (SelectEdgeState.edge_trace w md os rt a ge c s0 x st locals cs (eb_label eb) dst m fuel target u
    (Exec (eb_label eb) xs (JGoto (To dst))) _ Origins Program Ready X Found Neg ltac:(discriminate) Path Goto
    CurrentFrame Roots Map LocalState Moves) as (post & Run & End).
  refine (SelectPhi.edge_prefix_by os md Unique a ge route Built x n eb b gs dst j c curr u _ _
    X Listed Act Jump E Aligned Here No Nonempty
    (SelectPair.run_trace_by a route ge lo (cuts os md) _ c curr (start os x) u _ _
      (SelectPollRun.edge_stays os a route _ _ _ _) Run) Label _).
  intros v Done. destruct (End v Done) as (last & Mapped & Frame & Live & Words & Step).
  set (first := at_inst (fn x) last locals cs dst (b_insts target) (b_jump target) m (fuel-1)).
  set (out := at_inst (fn x) last locals cs dst rest (b_jump target) m (fuel-1)).
  pose proof (Step last (loses_same _ _)) as One.
  assert (EnterStep : lreachable ge lo curr first).
  { eapply rt_trans; [exact (local_run _ _ _ _ _ Goto)|now apply rt_step]. }
  assert (Reached : reached md ge c first).
  { destruct Path as (z & init & start & N & S & Steps). exists z,init,start. split; [exact N|]. split; [exact S|].
    eapply append_core; eassumption. }
  assert (Strip : local_path ge lo [] first out) by (unfold first;rewrite Insts;now apply local_locations).
  destruct Live as (K & ro & arrays & Kept & Exclude & Active & Parents & Scanned & Free).
  pose proof (local_run _ _ _ _ _ Strip) as Steps.
  destruct (SelectForwardKeep.follow_body w md ge c first out K ro v Valid Plain Reads Env Ready Reached Strip Active)
    as (Final & Last).
  exists out. split; [eapply rt_trans; eassumption|]. rewrite Boundary. apply local_leaf. split; [reflexivity|]. split; [now apply Next|].
  constructor; try assumption.
  - exact (replay_local _ _ _ _ _ _ _ Program Ready (replay_one _ _ _ _ _ _ Program Ready AtReplay One eq_refl) Strip).
  - apply running; [|exists s0;destruct Frame;now constructor|exact StartItem].
    split; [reflexivity|]. split; [exact Locals|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
  - exists K,ro,arrays. split; [destruct Kept; now constructor|]. split; [exact Exclude|]. split; [|exact (conj Parents (conj Scanned Free))].
    exact Last.
  - eapply SelectLocalJump.by_moves; [exact CurrentFrame|exact LocalState|discriminate|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| |exact Words|exact (here _ _ _ _ _ _ _ _ Frame)].
    intro Once. pose proof (SelectLocalJump.target_of _ _ _ _ _ _ _ _ _ _ _ _ _ (To dst) Program Ready Path (or_introl eq_refl) Once target Found) as NoneLeft.
    rewrite Insts,(skip_declarations _ _ Skip) in NoneLeft.
    change (SelectLocalPrefix.declarations rest = SelectLocalPrefix.declarations xs).
    rewrite NoneLeft,(SelectLocalJump.prepared xs),Empty. reflexivity.
Qed.
End Edge.

End CallerMode.

Definition run_goto_phi {allow_locals : bool} {OutsideStep : OpenIR.effect} w md os {rt : linkage} (a : addresses rt (output_lines os)) ge hs start goto {result : FileCall.exit_contract} :=
  @run_goto_phi_by allow_locals OutsideStep w md os rt a ge (FileRun a hs) start goto result.

Module ConstantEdges.
Import IRNotation.

(** The flag selects either zero or an address too large for 32 bits.
    Both paths must clear the pointer's lower word before returning. *)
Definition diamond := [IFunc ir_fn{ "export" "choose"(W %"flag") -> (RClass P) {
  @"start": => br %"flag" ? "yes" : "no";
  @"yes": => goto "join";
  @"no": => goto "join";
  @"join" [%"x" : P = phi("yes" => #0, "no" => #4294967297)]: => ret %"x"
} }].

(** Eight live results cannot all fit in the seven registers. Each
    constant needs more than 32 bits, so the spill uses RAX. *)
Definition pressure := [IFunc ir_fn{ "export" "sum"() -> (RClass L) {
  @"start": => goto "join";
  @"join" [%"a" : L = phi("start" => #4294967297); %"b" : L = phi("start" => #4294967298);
           %"c" : L = phi("start" => #4294967299); %"d" : L = phi("start" => #4294967300);
           %"e" : L = phi("start" => #4294967301); %"f" : L = phi("start" => #4294967302);
           %"g" : L = phi("start" => #4294967303); %"h" : L = phi("start" => #4294967304)]:
    %"i" : L = Add %"a", %"b"; %"j" : L = Add %"i", %"c";
    %"k" : L = Add %"j", %"d"; %"l" : L = Add %"k", %"e";
    %"m" : L = Add %"l", %"f"; %"n" : L = Add %"m", %"g";
    %"r" : L = Add %"n", %"h" => ret %"r"
} }].

End ConstantEdges.

Example selected_constants : validated ConstantEdges.diamond /\ validated ConstantEdges.pressure /\
  match force_pieces (module_code_allocated ConstantEdges.diamond), force_pieces (module_code_allocated ConstantEdges.pressure) with
  | Some _,Some _ => List.length (filter fam_goto_phi (items ConstantEdges.diamond)) = 2%nat /\
                     List.length (filter fam_goto_phi (items ConstantEdges.pressure)) = 1%nat /\
                     List.length (filter fam_goto_phi (items SelectMoveExamples.MoveExamples.donor)) = 2%nat
  | _,_ => False end.
Proof. vm_compute. repeat split. Qed.
