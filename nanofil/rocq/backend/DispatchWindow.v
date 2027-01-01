(** The caller saves the suffix immediately after the raw call. The
    return address also names the point after the source marks. Only
    the result moves need the second point. *)
From Stdlib Require Import String List ZArith.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Fuse Regs Amd64ProcedureLoop Amd64LoopGuard
  Amd64AuditCompiler Amd64Compiled Amd64Survives Located SelectDriver SelectLayout SelectWindows SelectAccessSource
  SelectDirect SelectReservation SelectInv SelectInvoke SelectImportLane.
From Backend Require DispatchLocations.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** Scalar and pointer returns can cross source marks before copying
    the result. Other channels need an exact window. The source group
    can place marks on either side of its boundary in both cases. *)
Theorem caller os md x n eb b pre g post off op d invoke extra st locals cs pop q p args raw :
  let pc := start os x in let resume := pc + length invoke in
  let last := resume + length (release pop ++ rfast_result (context x) Registers (channels_of d)) in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  listing os (index x) (fn x) (lowered x) (context x) -> action x = Instruction n eb off op ->
  nth_error (fn_blocks (fn x)) n = Some b -> nth_error (allocated_blocks (lowered x)) n = Some eb ->
  aligned (lowered x) b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [op] -> source_count op = 2 ->
  call_suffix b eb off = Let q F CheckFunction [Tmp p] :: RawCall (binding_of (context x) d) (Tmp q) args :: raw ->
  (real_head raw \/ exists dest, d = General dest) ->
  emitted x = invoke ++ (release pop ++ rfast_result (context x) Registers (channels_of d)) ++ extra ->
  (extra = [] \/ exists name tail, extra = ins0 "jmp" [sym name] :: tail /\
    label_pc (output_lines os) name = Some (last + length extra)) ->
  In resume (resumes os md x) -> (forall k, In k (resumes os md x) -> k = resume \/ last < k) ->
  placed_at (output_lines os) pc (emitted x) ->
  placed_at (output_lines os) pc invoke /\ (forall k, pc < k < resume -> cuts os md k = false) /\
  resume_suffix md os resume /\
  caller_window md os (fn x) st locals (b_label b) raw (b_jump b) cs (context x) d pop resume /\
  forall m fuel, site os md x (mkLConfig (mkLFrame (fn x) st locals None (Exec (b_label b) raw (b_jump b))) cs m fuel) resume.
Proof.
  intros pc resume last Built X Listed Act B E Align Prefix Pick Count Tail Allowed Code Exit Return Returns Here.
  destruct (DispatchLocations.resume os md x n eb b pre g post off op q p _ args raw X Listed Act B E Align Prefix Pick Count Tail)
    as (marks & rest & h & after & Split & Empty & Head & Next & Chosen & Rest & Cut & Sites).
  destruct (call_window os md x n eb b pre h after off op d invoke extra st locals cs pop
    Built X Listed Act B E Next Prefix Chosen ltac:(now rewrite Rest) Code Exit Return Returns Here)
    as (Placed & Quiet & Suffix & Window & Site).
  rewrite Rest in Window,Site. split; [exact Placed|]. split; [exact Quiet|]. split; [exact Suffix|]. split.
  - destruct Allowed as [Real|[dest ->]].
    + rewrite Split in Real. apply no_prefix in Real; [subst marks; left; now rewrite Split|exact Empty].
    + right. exists dest,marks,rest. split; [reflexivity|]. split; [exact Split|]. split; [exact Empty|].
      split; [exact Window|]. intros m fuel. exists x. exact (Site m fuel).
  - intros m fuel. destruct (Sites (mkGenv md [] (fun _ _ => None)) (layout_of md) st locals cs m fuel) as (_ & _ & Both & _).
    exact (proj1 (Both resume Return)).
Qed.
