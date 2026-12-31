(** A packet can enter the function at the prologue or at a shim that
    moves arguments. The shim ends at a cut before the first IR step.
    We keep the prologue proof there and use the body rule at later cuts. *)
From Backend Require FixedAnchor FixedSender BufferedOrigin BufferedFast BufferedInitial BufferEntry
  BufferedBase BufferedSegment SelectRun OpenIR SelectScope.
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64Compiled Amd64AuditCompiler
  Located LocatedAllocation Gimso SelectTerms SelectRuntime SelectRep SelectDriver SelectInv SelectFamilies
  SelectCrossEdge FunctionImage SelectRouting Amd64Labels SelectFile Amd64ProcedureLoop.
Import ListNotations.
Section Entry.
Variable E : OpenIR.effect.
Variable result : FileCall.exit_contract.
Variable w : world.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Variable inner : function_call.
Variable pc : nat.
Definition started A (m:routing (addr A)) := let md := program A in let lo := layout_of md in
  exists cut rep fr st, let run := run_by m (OutsideStep:=E) BufferEntry.owned result (env A) lo cut rep c in
  (forall l p u, reaches m c p u -> run (cut p) l p u -> run false l p u) /\
  BufferedOrigin.entry_frame how (call_function c) (call_arguments c) = Some fr /\
  loaded (lo_place lo (call_function c)) (fr_env fr) st /\
  run false (mkLConfig (Located.placed fr st) [] (call_memory c) (-1)) pc (call_machine inner).

Lemma begin_run A (mode:routing (addr A)) os K ro : let md := program A in
  code A = output_lines os -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  SelectScope.all_on (family_with true false) md (fun _ => true) = true -> program_ok md (env A) ->
  honest w (rt A) -> ready w md inner -> FixedSender.ready w md c how ->
  BufferedOrigin.fixed_buffer c = true -> BufferedInitial.packet w c inner K ro ->
  returns_outside (addr A) c -> sites_for_by (service_prefix mode w c)
    (match mode with FileRun _ _ => fun x => line_at (addr A) x = None | ImageRun _ _ away _ _ _ => away end)
    w md (BufferedOrigin.lender c) (addr A) ->
  (exists p, label_pc (code A) (call_label c) = Some p) -> label_pc (code A) (call_label inner) = Some pc ->
  result c = BufferedBase.result E w (env A) c ->
  forall (a:addresses (rt A) (output_lines os)), A = File md (output_lines os) (rt A) a (env A) (table A) ->
  FixedAnchor.anchor w md os a how c inner (call_machine inner) ->
  (forall (b:addresses (rt A) (output_lines os)) (m:routing b),
    A = File md (output_lines os) (rt A) b (env A) (table A) -> policy_of m = policy_of mode ->
    exists rep, (forall l p u, cuts os md p = true -> BufferedBase.either w md os b how E (env A) m c c l p u ->
      exists next, lreachable (env A) (layout_of md) l next /\ rep c next p u) /\
    forall l p u, reaches m c p u -> rep c l p u -> run_by m (OutsideStep:=E) BufferEntry.owned
      result (env A) (layout_of md) (cuts os md) rep c false l p u) -> started A mode.
Proof.
  destruct A as [md lines rt b ge tbl]. cbn [code program addr env table SelectCrossEdge.rt]. intros -> Built Unique Checks Program Honest Private Facts Fixed Packet Outside Sites Origin At Same a Eq Anchor Restart.
  assert (Addr : address_of a = address_of b) by (exact (f_equal (fun A => address_of (addr A)) (eq_sym Eq))).
  assert (Line : line_at a = line_at b) by (exact (f_equal (fun A => line_at (addr A)) (eq_sym Eq))).
  unfold FixedAnchor.anchor,FixedAnchor.tail in Anchor. rewrite Addr,Line in Anchor.
  destruct (Restart b mode eq_refl eq_refl) as (rep & Advance & Again).
  destruct (BufferedFast.fast (OutsideStep:=E) w md os b ge mode c inner K ro pc Built Unique Checks Program Honest Private Facts Fixed Anchor Packet (conj Outside Sites) Origin At)
    as (fr & st & Frame & Load & First).
  set (cut := cuts os md). set (lo := layout_of md).
  set (run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut).
  set (both := fun d l p u => rep d l p u \/ run rep d false l p u).
  assert (Lift : forall l p u, run rep c false l p u -> run both c false l p u).
  { intros l p u Tree. apply as_tree in Tree. apply as_tree.
    exact (SelectRun.carry_path b E E _ _ result result ge lo c cut rep both l false l p u
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => or_introl h) (fun _ _ _ _ _ h => h) Tree (rt_refl _ _ _)). }
  exists cut,both,fr,st. split.
  - intros l p u Prefix Tree. destruct (cut p) eqn:Cut; [|exact Tree]. apply as_tree in Tree.
    inversion Tree as [l' p' u' State| | |]; subst. apply Lift. destruct State as [Body|Prologue]; [now apply Again|exact Prologue].
  - split; [exact Frame|]. split; [exact Load|].
    refine (settle_by mode BufferEntry.owned result ge lo cut c (BufferedFast.early (how:=how) (OutsideStep:=E) w md os b ge mode c) both _ _ _ _ _).
    + intros l p u Cut [Body|Prologue].
      * destruct (Advance l p u Cut Body) as (next & Path & Done). exists next. split; [exact Path|now left].
      * exists l. split; [apply rt_refl|]. right.
        refine (settle_by mode BufferEntry.owned result ge lo cut c _ rep _ _ _ Advance _).
        apply BufferedSegment.provider in Prologue. apply as_tree in Prologue. apply as_tree.
        refine (SelectRun.carry_path b E E _ _ _ result ge lo c cut _ _ l _ _ _ _ _ _ _ Prologue (rt_refl _ _ _)); auto. now rewrite Same.
    + apply BufferedSegment.provider in First. apply as_tree in First. apply as_tree.
      refine (SelectRun.carry_path b E E _ _ _ result ge lo c cut _ _ _ _ _ _ _ _ _ _ First (rt_refl _ _ _)); auto. now rewrite Same.
Qed.
End Entry.
