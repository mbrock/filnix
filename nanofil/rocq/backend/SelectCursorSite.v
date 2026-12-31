(** A cursor operation starts and ends inside one basic block. The
    processor can stop at a helper, but it cannot resume in the middle
    of the operation. We identify the next cut before following either
    the address calculation or the helper call. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require SelectForwardKeep.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AllocatedHome Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectFragment Emit Amd64Compiled
  Amd64StaticUsesLines Amd64EmitListing SelectLayout SelectDriver Amd64AuditCompiler Amd64AuditEffect
  Amd64Survives SelectMoves SelectLoadForm SelectRoutes SelectWindows SelectLoad SelectLet SelectCompare
  SelectInv LocatedNeed SelectTyped SelectTerms SelectAllocForm SelectLiveness SelectPointerFrame
  SelectSpill SelectFlightInputs SelectALU SelectExternal SelectCursorForm SelectRouting.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Section File.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a).
Let lo := layout_of md.
Let rel := inv_by w md os a ge allow_locals mode.
Let run initial := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) (region_post initial (rep os md rel)).

(** Both calling conventions use the same instruction boundaries. The
    next cut starts at a real item even when the allocator erased some
    locations on either side of the instruction. *)
Lemma cursor_window x c l pc u ord eb off idx actions i (P : Prop) :
  force_pieces (module_code_allocated md) = Some os ->
  action x = Instruction ord eb off (EPlain idx (PAbi actions)) -> cursor_op actions = Some i ->
  forallb (uninterrupted runtime_name) (emitted x) = true ->
  site os md x l pc -> phase w md os a c l pc u ->
  (forall s st locals cs b lead trail rest j m fuel,
    l = cursor (fn x) st locals cs b (lead ++ i :: trail ++ rest) j m fuel ->
    prepared_insts lead = [] -> prepared_insts trail = [] ->
    frame_ready l -> active_frame w md os a c s l u ->
    placed_at (output_lines os) pc (emitted x) ->
    (forall h, (pc < h < pc + List.length (emitted x))%nat -> cuts os md h = false) ->
    ordinary_cut os md (pc + List.length (emitted x))%nat ->
    (forall out next, let last := cursor (fn x) out locals cs b rest j next fuel in
      frame_ready last /\ exists y, site os md y last (pc + List.length (emitted x))%nat) -> P) -> P.
Proof.
  intros Built Act Op No (X & Fn & Listing & Match) Phase Body.
  assert (Empty : resumes os md x = []).
  { apply no_resumes. apply Forall_forall. intros line InL. apply forallb_forall with (x:=line) in No; [|exact InL].
    exact (uninterrupted_outside _ _ _ (fun name => runtime_external _ _ name Built) No). }
  unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off (EPlain idx (PAbi actions)) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  destruct Phase as [inner fr st cs fuel pc u Frame Load Seed Incoming Before|l pc u Control [entry Active] _|l pc u r' z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    pose proof Aligned as (_ & _ & _ & _ & _ & _ & Groups). apply Forall_app in Groups as [_ Groups].
    apply Forall_cons_iff in Groups as [One _].
    destruct (original _ _ _ _ Op One Pick) as (lead & trail & Code & Lead & Trail).
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    subst pt.
    assert (End : (start os x + List.length (emitted x))%nat =
      (S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    refine (Body entry st locals cs (b_label b) lead (trail ++ extra) rest (b_jump b) m fuel _ Lead _ Control Active Placed _ _ _).
    + unfold cursor. now rewrite <- !app_assoc.
    + unfold prepared_insts in *. now rewrite flat_map_app,Trail,Extra.
    + intros h Range. apply (window_interior os md x (start os x) h Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. cbn [skipn find]. lia.
    + rewrite End. now split.
    + intros out next last. split; [|rewrite End; now apply Site'].
      split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

(** A fixed caller restarts with the same reservation at the next cut. *)
Lemma window_at x c l pc u ord eb off idx actions i :
  force_pieces (module_code_allocated md) = Some os ->
  action x = Instruction ord eb off (EPlain idx (PAbi actions)) -> cursor_op actions = Some i ->
  forallb (uninterrupted runtime_name) (emitted x) = true ->
  site os md x l pc -> rel c l pc u ->
  (forall s st locals cs b lead trail rest j m fuel,
    l = cursor (fn x) st locals cs b (lead ++ i :: trail ++ rest) j m fuel ->
    prepared_insts lead = [] -> prepared_insts trail = [] ->
    frame_ready l -> active_frame w md os a c s l u ->
    placed_at (output_lines os) pc (emitted x) ->
    (forall h, (pc < h < pc + List.length (emitted x))%nat -> cuts os md h = false) ->
    (forall out v next, let last := cursor (fn x) out locals cs b rest j next fuel in
      local_path ge lo (map fst (Validate.inst_temp_defs i)) l last -> active_frame w md os a c s last v ->
      backed c v -> SelectLocalState.live w md c last v -> resident w md c last v -> run m c (cuts os md (pc + List.length (emitted x))%nat)
        last (pc + List.length (emitted x))%nat v) -> run (lc_mem l) c false l pc u) -> run (lc_mem l) c false l pc u.
Proof.
  intros Built Act Op No Site Inv Body.
  pose proof Inv as [Ready Outside Origin Path Replay Map Phase Roots Program _ Reserved].
  refine (cursor_window x c l pc u ord eb off idx actions i _ Built Act Op No Site Phase _).
  intros entry st locals cs b lead trail rest j m fuel Eq Lead Trail Control Active Placed Open [Cut Begin] Site'.
  subst l. refine (Body entry st locals cs b lead trail rest j m fuel eq_refl Lead Trail Control Active Placed Open _).
    + intros out v next last Steps Frame Back Alive Resident. rewrite Cut. apply as_tree. apply SelectRun.leaf. split; [exact (SelectForwardKeep.regions _ _ _ _ _ Steps)|]. split; [exact (proj2 (Site' out next))|].
      constructor; try assumption.
      * destruct Program as (V & Plain & Reads & Env). exact (proj1 (carry_path _ _ _ _ _ _ _ V Plain Reads Env Ready Path Steps)).
      * exact (replay_local _ _ _ _ _ _ _ Program Ready Replay Steps).
      * apply running; [exact (proj1 (Site' out next))|now exists entry|exact Begin].
      * unfold balance,SelectBank.spare,SelectBank.base_spare,SelectBank.reserved in *. rewrite (SelectForwardKeep.regions _ _ _ _ _ Steps). exact Reserved.
Qed.
End File.
End CallerMode.
