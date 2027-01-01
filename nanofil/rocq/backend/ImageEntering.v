(** The first instruction of a variadic function body has a machine
    caller that the IR does not record. The adapter has already saved
    the arguments, but the body has yet to build its [[frame]]. We
    describe that instant separately from the rest of the run. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine Amd64Flow Amd64File
  Amd64AuditCompiler Located SelectTerms SelectRep SelectStack SelectRuntime SelectDriver
  PacketRoot PacketBodyCut SelectRouting.
From Backend Require Amd64Compiled SelectInv SelectRetained SelectHomes SelectVariadicStep
  SelectCall OpenLocated ImageOriginBody SelectLocalStart SelectInvoke SelectLocalInit.
Import ListNotations Semantics.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Entry.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).

(** The adapter passes the named arguments and a pointer to their
    saved copy. The IR already holds the snapshot, but its local names
    remain pending. The prologue must clear the slots before the first
    instruction can use the local layout. *)
Definition entering c inner next pc v := let g := call_function c in
  let s := call_machine c in let xs := call_arguments c in let m := call_memory c in
  exists x first bs st fuel b resume im,
    let after := SelectVariadicStep.promoted m xs b in let ys := firstn (List.length (fn_params g)) xs ++ [SelectVariadicStep.hidden m xs b] in
    let body := SelectHomes.private_body g in let pl := SelectDriver.lowered x in
    let src := SelectRetained.body_sources g in let place := lo_place (SelectDriver.layout_of md) g in
    next = mkLConfig (mkLFrame g st (SelectLocalStart.pending g) None (Enter (b_label first) None)) [] after fuel /\
    inner = mkFunctionCall (impl_symbol (pl_sig pl) (name_text (fn_name g))) body ys after v /\
    Amd64Compiled.force_pieces (Regs.module_code_allocated md) = Some os /\
    In x (SelectDriver.items md) /\ SelectDriver.fn x = g /\ SelectDriver.action x = SelectDriver.Entry /\
    pc = SelectDriver.start os x /\ fn_blocks g = first::bs /\ fuel < 0 /\
    (SelectInvoke.no_local_objects g || SelectLocalInit.locals_ok g pl (SelectDriver.context x))%bool = true /\
    (xs = [] -> b = 0) /\ (xs <> [] -> fresh m (SelectVariadicStep.packet_request xs) b /\
      b + req_extent (SelectVariadicStep.packet_request xs) <= 2^48) /\
    OpenLocated.open_reached E md ge c next /\
    SelectHomes.body_image g pl (SelectDriver.context x) = Some im /\
    st = SelectHomes.seed rt inner im place src (bindings body ys) /\
    loaded place (bindings body ys) st /\
    Forall2 (fun p z => word_at_class (fst p) z = Some z) (Abi.body_params g) ys /\
    SelectCall.packet_at body ys src v /\ SelectStack.borrowed c inner /\
    (forall i, In (LocStack i) (inputs body) -> 0 <= i) /\
    body_resident w md c next v /\ SelectInv.callers_linked w s v v /\
    backed c v /\ resume_at a c v resume /\ stack v mod 16 = 8 /\
    SelectRep.depth (SelectDriver.context x) + 8 <= stack v /\
    limit s - stack_slack + 8 + Z.max 0 (SelectRep.depth (SelectDriver.context x)) <= stack v.

Definition state (mode : routing a) o inner l pc v :=
  ImageOriginBody.current w md os a ge mode o inner l pc v \/ entering o inner l pc v.

Lemma entry_only c inner l pc v : entering c inner l pc v ->
  adapter c = true /\ lc_callers l = [] /\ call_machine inner = v /\
  exists resume, resume_at a c v resume.
Proof.
  intros (x & first & bs & st & fuel & b & resume & im & -> & -> & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Resume & _).
  split; [exact (proj1 Resume)|]. split; [reflexivity|]. split; [reflexivity|now exists resume].
Qed.

(** A fixed entry cannot take the extra step through an adapter.
    Its proof still uses the same active and suspended frames. *)
Lemma state_fixed mode c l pc v : adapter c = false ->
  state mode c c l pc v <-> SelectInv.inv_by w md os a ge false mode c l pc v /\
    stack_space w c /\ overflow_backed w c.
Proof.
  intro Fixed. rewrite <- (ImageOriginBody.current_fixed w md os rt a ge mode c l pc v Fixed).
  split; [intros [Now|Start]; [exact Now|]|now left].
  pose proof (proj1 (entry_only _ _ _ _ _ Start)). congruence.
Qed.
End Entry.
