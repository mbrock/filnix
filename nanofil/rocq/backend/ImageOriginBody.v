(** When a function takes a variable number of arguments, the machine
    makes two calls where the IR makes one. The adapter collects the
    arguments and calls the function body. We must keep both return
    addresses intact. No image row uses these definitions yet. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow
  Amd64File Amd64AuditCompiler Amd64ProcedureLoop Located Gimso SelectTerms SelectRep
  SelectRuntime SelectContext SelectDriver SelectRouting.
From Backend Require SelectCrossMap SelectMap SelectRetained SelectInv SelectGenericSend
  SelectBank SelectLocalState SelectStack SelectHomes SelectVariadicStep PacketRoot PacketBodyCut
  OpenLocated LocatedReplay SelectLiveness OpenIR.
From Backend Require Import ImageOrigin.
Import ListNotations.
Local Open Scope Z_scope.

Section Body.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a).

(** When the body returns, the adapter needs the registers it saved
    before calling the body. We keep those bytes intact and record the
    instruction where the adapter will resume. *)
Definition anchor o inner v := if PacketRoot.adapter o then
  let s := call_machine o in let f := call_function o in let u := call_machine inner in
  let xs := call_arguments o in let m := call_memory o in
  exists pl b pc, Abi.lower_function (Abi.module_symbols md) f = Some pl /\
    (xs = [] -> b = 0) /\ (xs <> [] -> fresh m (SelectVariadicStep.packet_request xs) b /\
      b + req_extent (SelectVariadicStep.packet_request xs) <= 2^48) /\
    inner = mkFunctionCall (impl_symbol (pl_sig pl) (name_text (fn_name f))) (SelectHomes.private_body f)
      (firstn (List.length (fn_params f)) xs ++ [SelectVariadicStep.hidden m xs b])
      (SelectVariadicStep.promoted m xs b) u /\
    PacketBodyCut.resume_at a o u pc /\ SelectStack.borrowed o inner /\
    backed o u /\ SelectRetained.surviving s u /\ metadata_kept w s u /\
    SelectInv.callers_linked w s u u /\
    (forall x, stack u <= x < stack s+8 -> bytes v x = bytes u x)
  else inner = o.

(** A function can call another function before returning to its
    adapter. We track both callers until the body has copied the result
    from its register. The public caller still owns the heap and roots. *)
Record current o inner l pc v : Prop := {
  ready : facts w md o;
  outside : returns_outside a o /\ services mode w md o;
  label : exists p, label_pc (output_lines os) (call_label o) = Some p;
  program : SelectInv.program_ok md ge;
  path : SelectLiveness.reached md ge o l;
  replay : LocatedReplay.replay md ge o l;
  mapping : backed o v;
  base : anchor o inner v;
  body : PacketRoot.adapter o = true -> lc_callers l = [] -> SelectInv.frame_ready l;
  phase : SelectInv.phase w md os a inner l pc v;
  roots : SelectRetained.resident w md o l v;
  locals : SelectLocalState.live w md o l v;
  bank : SelectInv.balance w false o (lc_frame l) (lc_callers l) (lc_mem l)
}.

(** The same anchor must survive the call. Permissions, reachability
    and the eventual return belong to the original entry. *)
Definition row o test := forall x inner l pc v,
  OpenLocated.open_reached E md ge o l -> test x = true ->
  site os md x l pc -> cuts os md pc = true -> reaches mode o pc v ->
  current o inner l pc v ->
  run_by mode (OutsideStep:=E) PacketRoot.image_owned (PacketRoot.result E w ge) ge (layout_of md)
    (cuts os md) (rep os md (fun c => current c inner)) o false l pc v.
End Body.

From Nanofil Require Import Runtime ExternalMachine.
From Backend Require Import SelectFootprint SelectBank SelectCrossEdge.
From Backend Require SelectBankGrow FunctionImage.

(** The helper copies the arguments to the heap before the body runs.
    Its allocation leaves the space for local objects available. *)
Lemma after_promotion w md o K ro arrays v t fr :
  let m := call_memory o in let xs := call_arguments o in
  let next := SelectVariadicStep.promoted m xs (reg64_at t RAX) in
  PacketRoot.Generic.ready w md o -> reg64_at v RSI = 8 * Z.of_nat (List.length xs) ->
  forallb snapshot_word xs = true ->
  (forall i x, nth_error xs i = Some x -> packet_word K m ro v i x) -> packet_roots w K v m xs ->
  represents_memory w v m -> heap_on K m ro arrays v -> promote w v t ->
  spare w o [] next /\ SelectInv.balance w false o fr [] next.
Proof.
  intros m xs next Ready Size Words Cells Roots History Heap Effect.
  pose proof (proj2 (PacketRoot.Generic.initial_regions _ _ _ Ready)) as Empty.
  assert (Bank : spare w o [] next).
  { intros High Stable lo n Start N Room. apply initially.
    exact (SelectBankGrow.promote_room w K m ro arrays v t xs lo _ n Stable Start eq_refl Room Empty
      Size Words Cells Roots History Heap Effect). }
  split; [exact Bank|]. split; [constructor|]. intros High Stable n N Room.
  rewrite (surjective_pairing (local_space w)) in Room.
  destruct (Bank High Stable _ n (Z.le_refl _) N Room) as (Pos & Align & End & Bound & No).
  repeat split; try assumption. intros x X i r At Life. destruct (No x X i r At Life) as [Bad|Out]; [contradiction|now right].
Qed.

(** A fixed caller still presents the same evidence when it calls
    a compiled function in another file. *)
Lemma direct_fixed w A o site b xs m p u F thread D name : PacketRoot.adapter o = false ->
  ImageOrigin.direct_ask w A o site b xs m p u F thread D name <-> FunctionImage.direct_ask w A o site b xs m p u F thread D name.
Proof. intro H. unfold ImageOrigin.direct_ask,FunctionImage.direct_ask. cbn zeta. rewrite fast_fixed by assumption. reflexivity. Qed.

(** A function with a fixed number of arguments starts directly in its
    body. We can reuse the existing proof if we also show that the
    stack has room and the caller can read the arguments there. *)
Lemma current_fixed w md os rt (a : addresses rt (output_lines os)) ge (mode : routing a) o l pc v :
  PacketRoot.adapter o = false ->
  current w md os a ge mode o o l pc v <-> SelectInv.inv_by w md os a ge false mode o l pc v /\
    PacketRoot.stack_space w o /\ PacketRoot.overflow_backed w o.
Proof.
  intro Fixed. split.
  - intros [[Start Space Overflow] Outside Label Program Path Replay Back Base Body Phase Roots Locals Bank].
    unfold source in Start. unfold backed,lent in Back. rewrite Fixed in Start,Back.
    split; [constructor; assumption|now split].
  - intros [[Start Outside Label Path Replay Back Phase Roots Program Locals Bank] [Space Overflow]].
    constructor; try assumption.
    + constructor; [unfold source; now rewrite Fixed|exact Space|exact Overflow].
    + unfold backed,lent. rewrite Fixed. exact Back.
    + unfold anchor. now rewrite Fixed.
    + congruence.
Qed.
