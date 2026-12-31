(** The [[thunk]] loads the generic address from the second word of
    the function object. We follow the copies up to that instruction
    before deciding whether the call leaves the image. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AuditDecode Located Gimso SelectRep
  SelectRuntime SelectFile SelectFragment SelectInv SelectRouting SelectSpill SelectRoutes SelectImport
  SelectStubPrefix SelectPacket SelectGenericSetup SelectNamedSend SelectIndirectLink SelectLibraryMachine SelectTerms.
From Backend Require SelectThunkPacket SelectLibrary SelectLibrarySpan ImageLibraryLines ImagePolicy UniqueCheck.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma here {count} (files : Fin.t count -> SelectCrossEdge.file) locate i relocate u dst :
  word_at u (effective_address (mkAddress RSI 8) u) = dst -> locate dst = None ->
  ImagePolicy.leaves files locate relocate i generic_line u = false.
Proof.
  intros Word Out. unfold ImagePolicy.leaves. destruct (FunctionImage.foreign _ _ _ _ _ _) as [[j q]|] eqn:Away; [|reflexivity].
  destruct (UniqueCheck.named_or_indirect files locate relocate i _ _ _ _ Away)
    as [(a & Dec & Hit)|(s & x & Call & _)]; [|discriminate].
  change (Some (Extra (Indirect (mkAddress RSI 8))) = Some (Extra (Indirect a))) in Dec.
  injection Dec as <-. subst dst. now rewrite Out in Hit.
Qed.

Lemma copies args : (List.length args <= 32)%nat -> ImageLibraryLines.ordinary (SelectThunkPacket.setup args) = true.
Proof.
  intro Count. unfold SelectThunkPacket.setup,SelectThunkPacket.send. apply ImageLibraryLines.append. split; [|reflexivity].
  enough (All : forall ks i j, i + Z.of_nat (List.length ks) <= 32 ->
    ImageLibraryLines.ordinary (EmitThunk.saved_generic (Abi.thunk_cells ks i j)) = true) by (apply All; rewrite length_map; lia).
  intros ks. induction ks as [|k ks IH]; intros i j Bound; [reflexivity|]. cbn [List.length] in Bound.
  assert (Inline : (i <? EmitInst.inline_cells) = true) by (apply Z.ltb_lt; unfold EmitInst.inline_cells; lia).
  destruct k; cbn [Abi.thunk_cells EmitThunk.saved_generic flat_map]; apply ImageLibraryLines.append.
  all: split; [cbn [EmitThunk.saved_generic_cell EmitThunk.saved_operand]; now rewrite Inline|apply IH; lia].
Qed.

Section Packet.
Context {E : OpenIR.effect} {result : FileCall.exit_contract} (w : world) (md : Syntax.module) {rt code}
  (a : addresses rt code) (mode : routing a) (c : function_call) (ge : genv) (lo : layout) (l : lconfig)
  (cut : nat -> bool) (inv : function_call -> lconfig -> nat -> machine -> Prop).
Let s := call_machine c.
Let run := run_by mode (OutsideStep:=E) FileCall.owned result ge lo cut inv c.

(** The argument copies finish before the machine pushes a return
    address. Both a library call and a call into another compiled file
    need the packet and a mapped word for that push. *)
Theorem copies_to_call pc entry alloc rc parent before e R packet xs zs n base v :
  let sp := stack entry in let bottom := sp-24-alloc in
  let last := (pc + List.length (SelectNamedSend.lines packet))%nat in
  SelectRuntime.ready w md c -> function_lower w n = Some base -> (last < List.length code)%nat ->
  guarded w s entry bottom (lc_mem l) n zs v -> backed c entry ->
  8 + 8*Z.of_nat (List.length zs) <= alloc <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 -> sp+8 <= stack s ->
  packed rc parent before e R packet xs zs -> (List.length packet <= 32)%nat ->
  placed_at code pc (SelectNamedSend.lines packet) -> (forall j, (pc <= j < last)%nat -> cut j = false) ->
  (forall u, let mid := push_address u (address_of a last) in
    stack u = bottom -> represents_memory w u (lc_mem l) -> get_reg S64 RSI u = base ->
    get_reg S64 RDX u = 8 * Z.of_nat (List.length packet) -> tls u = tls s ->
    sent c entry alloc R packet xs (address_of a last) mid ->
    accessible S64 (stack u-8) u = true ->
    run false l (pc + List.length (SelectThunkPacket.setup packet))%nat u) ->
  run (cut pc) l pc v.
Proof.
  intros sp bottom last Ready Pin Resume Guard Back Fit Low Floor Top Pack Count At Quiet Reply.
  set (prefix := SelectThunkPacket.setup packet).
  set (p := (pc + List.length prefix)%nat).
  assert (End : last = S p) by (unfold last,p,prefix,SelectNamedSend.lines; rewrite length_app; cbn [List.length]; lia).
  assert (NE : prefix <> []) by (unfold prefix,SelectThunkPacket.setup; intro Bad; apply app_eq_nil in Bad; discriminate || intuition discriminate).
  destruct (placed_split _ _ _ _ At) as [Setup _].
  replace (cut pc) with (match prefix with [] => cut pc | _ => false end)
    by (destruct prefix; [contradiction|symmetry; apply Quiet; unfold p in End; lia]).
  refine (placed_local mode c ge lo cut inv (fun d next t => d = None /\ next = l /\ run (cut p) l p t)
    p l _ prefix pc l v (ImageLibraryLines.plain mode _ (copies packet Count)) (rt_refl _ _ _) Setup eq_refl _ _).
  - intros d next t j _ (-> & -> & Done) To. change (j = p) in To. now subst j.
  - intros. apply Quiet. lia.
  - refine (trace_fragment a c lo l ge pc prefix v (fun t => run (cut p) l p t) _ NE _ _).
    2: { intros t Done. exists l. split; [apply rt_refl|auto]. }
    refine (SelectLibraryMachine.packet_trace w md a c lo l pc entry alloc rc parent before e R packet xs zs n base v _
      Ready Pin Resume Guard Back Fit Low Floor Top Pack Count _).
    intros u mid SU History Base Size TLS Sent. rewrite Quiet by (unfold p in *; lia).
    apply (Reply u SU History Base Size TLS Sent).
    pose proof Sent as (_ & _ & _ & Map & _).
    change (mapped u = mapped entry) in Map. unfold accessible. rewrite Map.
    apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold s; lia.
Qed.

(** A library call stays in the file machine. The helper either
    returns at the next instruction or stops with an exception. *)
Theorem send pc entry alloc rc parent before e R packet xs zs n base dest logical v :
  let sp := stack entry in let bottom := sp-24-alloc in
  let last := (pc + List.length (SelectNamedSend.lines packet))%nat in
  honest w rt -> SelectRuntime.ready w md c -> function_lower w n = Some base ->
  generic_header w base dest -> entry_for a dest logical -> (last < List.length code)%nat ->
  guarded w s entry bottom (lc_mem l) n zs v -> backed c entry ->
  8 + 8*Z.of_nat (List.length zs) <= alloc <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 -> sp+8 <= stack s ->
  packed rc parent before e R packet xs zs -> (List.length packet <= 32)%nat ->
  placed_at code pc (SelectNamedSend.lines packet) -> (forall j, (pc <= j < last)%nat -> cut j = false) ->
  (forall u, word_at u (effective_address (mkAddress RSI 8) u) = dest -> stays mode generic_line u) ->
  (forall u, let mid := push_address u (address_of a last) in
    stack u = bottom -> represents_memory w u (lc_mem l) -> get_reg S64 RSI u = base ->
    get_reg S64 RDX u = 8 * Z.of_nat (List.length packet) -> tls u = tls s ->
    sent c entry alloc R packet xs (address_of a last) mid ->
    match call_helper rt logical u with
    | Some t => run (cut last) l last t
    | None => exists why, helper_stop rt logical u = Some why /\ runtime_exception (RuntimeStop logical why) u end) ->
  run (cut pc) l pc v.
Proof.
  intros sp bottom last H Ready Pin [Max Read] Addr Resume Guard Back Fit Low Floor Top Pack Count At Quiet Local Reply.
  refine (copies_to_call pc entry alloc rc parent before e R packet xs zs n base v Ready Pin Resume Guard Back
    Fit Low Floor Top Pack Count At Quiet _).
  set (p := (pc + List.length (SelectThunkPacket.setup packet))%nat).
  assert (End : last = S p) by (unfold last,p,SelectNamedSend.lines; rewrite length_app; cbn [List.length]; lia).
  pose proof (proj1 (placed_cons _ _ _ _ (proj2 (placed_split _ _ _ _ At)))) as Call.
  intros u mid SU History Base Size TLS Sent _. destruct (Read _ _ History) as (_ & _ & Access & Word).
  assert (Stay : stays mode generic_line u).
  { apply Local. unfold effective_address. cbn [address_base address_displacement]. rewrite Base,wrap_small; [exact Word|].
    pose proof (get_reg_range S64 RSI u). lia. }
  fold sp bottom in SU. fold p in Call.
  destruct (SelectLibraryMachine.outside (result:=result) w a c ge lo l p u n base logical (fun t => run (cut last) l last t)
    H Pin Base Max Access ltac:(rewrite Word; exact Addr) ltac:(fold s; lia) ltac:(fold s; lia) (Reply u SU History Base Size TLS Sent)) as [Safe Step].
  eapply routed_line; [exact Call|exact Stay|exact Safe|].
  intro h. specialize (Step h).
  destruct (file_step a h p generic_line u) as [[[j|why] t]|] eqn:Go; unfold generic_line,ins in Go; rewrite Go; try exact Step.
  destruct Step as (next & Path & [[-> (_ & -> & Done)]|(dst & _ & Bad & _)]); [|discriminate].
  exists l. split; [exact Path|now rewrite End in Done].
Qed.
End Packet.
