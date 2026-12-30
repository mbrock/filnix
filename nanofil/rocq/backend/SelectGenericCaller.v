(** Nested calls share one buffer per thread. We show that the caller
    can read its own arguments and write them into that buffer even
    when an earlier call has yet to return. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditCompiler Amd64File
  Amd64StaticUsesLines Amd64LoopGuard Located LocatedAllocation Gimso SelectRep SelectStack SelectCall
  SelectReturn SelectDriver SelectInv SelectLocal SelectFragment SelectFile SelectInvoke SelectPacket
  SelectSpill SelectGenericSend SelectGenericSetup SelectAdapterCall SelectRoutes.
From Backend Require SelectRuntime SelectRetained SelectImportRun ImageLibraryLines.
From Backend Require Import SelectRouting EmitInst.
From Backend Require Import SelectImport.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma same_setup rc args : setup rc (buffer_args args) = setup rc args.
Proof.
  unfold setup,buffer_args,Abi.generic_args. rewrite length_map. f_equal.
  generalize 0. induction args as [|[k src] args IH]; intro i; [reflexivity|].
  destruct k; cbn [map Abi.indexed flat_map]; now rewrite IH.
Qed.

Lemma setup_segment_by {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result) {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) c s u l pc pl rc off base e R args xs zs
    (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let outer := call_machine c in let lo := layout_of md in let f := lf_fn (lc_frame l) in
  let sy := Abi.module_symbols md in let lines := setup rc args in let last := (pc + length lines)%nat in
  SelectRuntime.ready w md c -> backed c u -> SelectRetained.resident w md c l u -> active_frame w md os a c s l u ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents s u off = base -> wrap S64 base = base ->
  packed rc s u e R (buffer_args args) xs zs -> (length args <= 32)%nat -> placed_at (output_lines os) pc (lines ++ [generic_line]) ->
  (forall i, (pc < i <= last)%nat -> cuts os md i = false) ->
  reaches mode c pc u ->
  (forall v, reaches mode c last v -> prepared s u v base args -> packet_at c R v 0 (buffer_args args) xs -> backed c v ->
    SelectRuntime.represents_memory w v (lc_mem l) -> nth_error (output_lines os) last = Some generic_line ->
    run_by mode FileCall.owned result ge lo (cuts os md) after c false l last v) ->
  run_by mode FileCall.owned result ge lo (cuts os md) after c false l pc u.
Proof.
  intros outer lo f sy lines last Ready Back Roots State Plan Ctx Framed Aux Range Word Small Given Size Here Inside Reach Next.
  destruct (placed_split _ _ _ _ Here) as [Start Call]. destruct (placed_cons _ _ _ _ Call) as [Line _].
  pose proof State as [(p & z & P0 & A & Body) _ Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function sy f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context sy f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Same & TLS).
  destruct (exit_link _ _ _ Area Framed) as (_ & d & Slot & Bound).
  destruct (current_call w md os a c s f (lc_callers l) Cont) as (parent & Eq & Borrow).
  assert (Nonempty : lines <> []).
  { unfold lines,setup. intro E. repeat apply app_eq_nil in E as [_ E]. discriminate. }
  assert (Len : length (buffer_args args) = length args) by (unfold buffer_args; apply length_map).
  set (post := fun (dst : option target) cfg v => dst = None /\ cfg = l /\ prepared s u v base args /\ packet_at c R v 0 (buffer_args args) xs).
  assert (Run : fragment result a parent ge lo post lines pc l u).
  { pose proof (run_setup a parent lo l rc u d off base e R (buffer_args args) xs zs c) as Send. cbn zeta in Send. rewrite <- Eq in Send.
    specialize (Send Area Frame Framed (conj High Same) TLS (SelectRuntime.initial_cc _ _ _ Ready) Back Slot Bound Aux Range Word Small Given ltac:(lia)).
    unfold prepared in Send. rewrite same_setup,Len in Send.
    eapply trace_fragment; [exact Nonempty|exact Send|]. intros v [Prep Packet]. exists l. split; [apply rt_refl|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Prep|].
    eapply move_packet with (c:=parent) (u:=v); [now rewrite <- Eq|intros; reflexivity|lia|lia|exact Packet]. }
  assert (Outer : fragment result a c ge lo post lines pc l u).
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  assert (Open : cuts os md last = false) by (apply Inside; unfold last; destruct lines; [contradiction|cbn [length]; lia]).
  assert (Stay : stays_on mode lines).
  { apply ImageLibraryLines.plain. unfold lines,setup. rewrite !ImageLibraryLines.append.
    split.
    - clear -rc args. induction (Abi.generic_args args) as [|[i k [v|j] low] cells IH]; [reflexivity| |].
      all: cbn [flat_map]; apply ImageLibraryLines.append; split; [|exact IH].
      + unfold rgeneric_call_arg. rewrite !ImageLibraryLines.append. split; [apply ImageLibraryLines.load_value|].
        split; [destruct low as [[p|p]|]; try reflexivity; unfold rlower_load,lower_load,slot_load,with_slot; destruct p; try reflexivity; destruct (slot _ _); reflexivity|].
        split; [unfold slot_load,with_slot; destruct (slot _ _); reflexivity|unfold cell_stores; destruct (i <? inline_cells); reflexivity].
      + reflexivity.
    - unfold slot_load,with_slot. destruct (slot (rc_cx rc) KThread), (slot (rc_cx rc) KAux); repeat split. }
  destruct lines; [contradiction|].
  refine (placed_local mode c ge lo (cuts os md) after _ last l _ _ _ _ _
    Stay (rt_refl _ _ _) Start eq_refl ltac:(intros; apply Inside; lia)
    (SelectImportRun.follows_by md os a ge c (result:=result) mode post _ _ _ _ _ Stay Start eq_refl Reach Outer)).
  intros dst cfg v i _ [(-> & -> & Prep & Packet) Follow] To. change (i = last) in To. rewrite To,Open.
  specialize (Follow last eq_refl).
  pose proof Prep as [Map [_ [_ [_ [Bytes _]]]]]. apply Next; try assumption.
  - unfold backed. now rewrite Map.
  - destruct Roots as (K & ro & arrays & Heap & _).
    refine (proj1 (SelectRuntime.private_stable _ _ _ Ready _ v _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap) _)).
    intros x Away. split; [apply Bytes; unfold cc; rewrite TLS; intro Hit; apply Away; right; now right|now rewrite Map].
Qed.
Lemma setup_segment {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result) {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs c s u l pc pl rc off base e R args xs zs
    (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let outer := call_machine c in let lo := layout_of md in let f := lf_fn (lc_frame l) in
  let sy := Abi.module_symbols md in let lines := setup rc args in let last := (pc + length lines)%nat in
  SelectRuntime.ready w md c -> backed c u -> SelectRetained.resident w md c l u -> active_frame w md os a c s l u ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents s u off = base -> wrap S64 base = base ->
  packed rc s u e R (buffer_args args) xs zs -> (length args <= 32)%nat -> placed_at (output_lines os) pc (lines ++ [generic_line]) ->
  (forall i, (pc < i <= last)%nat -> cuts os md i = false) ->
  amd64_reaches a c pc u ->
  (forall v, amd64_reaches a c last v -> prepared s u v base args -> packet_at c R v 0 (buffer_args args) xs -> backed c v ->
    SelectRuntime.represents_memory w v (lc_mem l) -> nth_error (output_lines os) last = Some generic_line ->
    segment FileCall.owned result a hs ge lo (cuts os md) after c false l last v) ->
  segment FileCall.owned result a hs ge lo (cuts os md) after c false l pc u.
Proof. exact (setup_segment_by LocalExit w md os a ge (FileRun a hs) c s u l pc pl rc off base e R args xs zs after). Qed.
