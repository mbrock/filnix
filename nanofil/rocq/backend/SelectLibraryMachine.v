(** The caller has to save its arguments before it asks the [[getter]]
    where to send them. If the function has no fast entry, the caller
    copies the saved words into the thread buffer and calls the generic entry. *)
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditDecode Amd64AuditRegisters
  Amd64AuditTransfer Located Gimso SelectRep SelectRuntime SelectFile SelectFragment SelectStack
  SelectReturn SelectStubGetter SelectStubGuard SelectMismatch SelectSpanGuard SelectImport
  SelectStubPrefix SelectSpill SelectPacket SelectWire SelectReservation SelectMixed SelectMixedWire
  SelectStubReload SelectGenericSend SelectGenericSetup SelectThunkPacket SelectNamedSend SelectIndirectLink.
From Backend Require SelectTrace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Thunk.
Context {result : FileCall.exit_contract} (w : world) (md : Syntax.module) {rt code}
  (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig).
Let s := call_machine c.

(** A call whose arguments have no numeric signature skips the
    comparison. Its next instruction starts the transfer to the
    thread buffer. A numeric call reaches that code by a jump. *)
Definition adapter_prefix ws alloc n fail tag generic :=
  prepare ws alloc ++ [ins0 "call" [plt (getter_symbol (name_text n))]] ++ save_object fail ++
    match tag with SigNumber sig => SelectFastGuard.compare_lines sig generic | SigNever _ _ => [] end.

Definition transfer tag generic := match tag with
  | SigNumber _ => Some (Named generic) | SigNever _ _ => None end.

Theorem branch pc ws alloc n fail tag generic dst base target zs entry :
  let sp := stack entry in let pop := reservation ws in let bottom := sp-24-alloc in
  honest w rt -> SelectRuntime.ready w md c -> imported w n = true -> function_lower w n = Some base ->
  label_pc code (getter_symbol (name_text n)) = None -> generic_header w base target ->
  (match tag with SigNumber sig => 0 < sig < size_modulus S64 /\ label_pc code generic = Some dst
   | SigNever _ _ => True end) ->
  represents_memory w entry (lc_mem l) -> tls entry = tls s -> limit entry = limit s ->
  (stack s + 8 <= tls s \/ tls s + 24 <= limit s - stack_slack) ->
  Forall2 fits_word ws zs -> SelectMixedWire.packet ws zs entry (sp+8) -> sp+8+pop <= stack s ->
  8 + 8*Z.of_nat (List.length zs) <= alloc -> pop + alloc + 24 <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 -> bottom mod 16 = 0 ->
  (forall p, bottom-8 <= p -> p+8 <= stack s+8 -> accessible S64 p entry = true) ->
  fragment result a c ge lo (fun d next v => d = transfer tag generic /\ next = l /\
    guarded w s entry bottom (lc_mem l) n zs v) (adapter_prefix ws alloc n fail tag generic) pc l entry.
Proof.
  intros sp pop bottom H R Outside Pin Label [_ Object] Route Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Align Map.
  assert (Pos : 0 <= pop) by exact (proj1 (proj2 (proj2 (proj2 (wire_layout ws))))).
  unfold adapter_prefix. eapply prefix_trace;
    [exact (prepare_run w md a c lo l ws alloc n zs entry _ R Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Map)|].
  intros x (Sx & Mx & Lx & HistX & Next). fold bottom in Sx. fold s in Lx.
  eapply prefix_trace; [eapply (resolve_getter w md a c lo l n x _ H R (conj Outside (ex_intro _ base Pin)) Label HistX);
    [now rewrite Sx|lia| |exact Lx|lia|fold s; lia]|].
  { unfold accessible. rewrite Mx. apply Map; lia. }
  intros y (My & By & Ry & HistY & b & Row & A & D). rewrite Pin in Row. injection Row as <-.
  destruct (Next y base My By Ry Pin A) as [BP Done]. fold sp in BP.
  destruct (linked_functions _ _ H n base Pin) as [Link Header].
  eapply prefix_trace; [eapply (save_checked w md a c lo l n y _ base fail H R Pin HistY A D); fold s; try lia|].
  { unfold accessible. rewrite My,Mx. apply Map; lia. }
  intros z (Mz & Bytes & Keep & New & C). destruct tag as [sig|r args].
  2: { split; [reflexivity|]. split; [reflexivity|]. now apply Done. }
  destruct Route as [Fits Send]. destruct (Object z _ New) as (Mapped & Word & _).
  eapply dispatch; [exact Link|exact (proj1 (Header _ _ HistY))|exact C|exact Mapped|exact Word| |apply rt_refl|].
  - intros _. split; [lia|exact Send].
  - intros t Same. rewrite (proj2 (Z.eqb_neq 0 sig) ltac:(lia)). pose proof (SelectStubGuard.preserved _ _ Same) as Reg.
    destruct Same as (B & M & _). split; [reflexivity|]. split; [reflexivity|].
    apply Done; [exact (eq_trans M Mz)|exact (eq_trans B Bytes)| |].
    + intros r Other. now rewrite Reg,Keep by assumption.
    + refine (proj1 (private_stable _ _ _ R z t _ New _)). intros q _. now rewrite B,M.
Qed.

(** The file runner handles the call without changing the IR frame.
    The address may name a different symbol with the same behavior.
    The caller checks both returns and stops under the logical name. *)
Lemma outside pc u n b logical (accept : machine -> Prop) :
  honest w rt -> function_lower w n = Some b -> get_reg S64 RSI u = b ->
  b+24 <= size_modulus S64 -> accessible S64 (b+8) u = true ->
  entry_for a (word_at u (b+8)) logical ->
  8 <= stack u <= stack s -> limit s - stack_slack <= stack u-8 ->
  (match call_helper rt logical u with
   | Some v => accept v
   | None => exists why, helper_stop rt logical u = Some why /\ runtime_exception (RuntimeStop logical why) u end) ->
  fragment result a c ge lo (fun d next v => d = None /\ next = l /\ accept v) [generic_line] pc l u.
Proof.
  intros H Pin Base Max Map (Outside & key & Link & Reporter & NotCheck & Same) Range Floor Reply.
  pose proof (proj1 (linked_functions _ _ H _ _ Pin)) as Object.
  assert (Addr : effective_address (mkAddress RSI 8) u = b+8).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Base. apply wrap_small.
    pose proof (get_reg_range S64 RSI u). lia. }
  assert (Decode : file_decode code generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
  assert (Push : wrap S64 (stack u-8) = stack u-8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  split.
  { eexists. split; [exact Decode|]. intros p z r [Read|[_ Write]].
    - injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists n,(b-16). split; [exact Object|]. cbn [access_address]. rewrite Addr. intuition lia.
    - change (Some (wrap S64 (stack u-8),8,Syntax.Write) = Some (p,z,r)) in Write.
      rewrite Push in Write. injection Write as <- <- <-. left. left. fold s. intuition lia. }
  intro h. rewrite (indirect_external a h pc _ _ u key Decode ltac:(now rewrite Addr)
    ltac:(now rewrite Addr) ltac:(now rewrite Addr)),Reporter. apply String.eqb_neq in NotCheck. rewrite NotCheck.
  unfold helper_result. rewrite (proj1 (Same u)). destruct (call_helper rt logical u) as [v|].
  - exists l. split; [apply rt_refl|]. left. do 3 (split; [reflexivity|]). exact Reply.
  - destruct Reply as (why & Stop & Allowed). unfold without_return,runtime_stop. rewrite (proj2 (Same u)),Stop. now left.
Qed.

(** The library needs to know which arguments the caller sent. We
    check the byte count and both arrays, then show what the library
    would see if the processor pushed the return address. *)
Theorem packet_trace pc entry alloc rc parent before e R packet xs zs n base v (accept : machine -> Prop) :
  let sp := stack entry in let bottom := sp-24-alloc in
  let last := (pc + List.length (SelectNamedSend.lines packet))%nat in
  SelectRuntime.ready w md c -> function_lower w n = Some base -> (last < List.length code)%nat ->
  guarded w s entry bottom (lc_mem l) n zs v -> backed c entry ->
  8 + 8*Z.of_nat (List.length zs) <= alloc <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 -> sp+8 <= stack s ->
  packed rc parent before e R packet xs zs -> (List.length packet <= 32)%nat ->
  (forall u, let mid := push_address u (address_of a last) in
    stack u = bottom -> represents_memory w u (lc_mem l) -> get_reg S64 RSI u = base ->
    get_reg S64 RDX u = 8 * Z.of_nat (List.length packet) -> tls u = tls s ->
    sent c entry alloc R packet xs (address_of a last) mid -> accept u) ->
  trace a c lo l (SelectThunkPacket.setup packet) v accept.
Proof.
  intros sp bottom last Ready Pin Resume Guard Back Fit Low Floor Top Pack Count Reply.
  pose proof Guard as (Saved & SP & M & Bytes & BX & Reg & Hist & (b & Row & Obj) & Words).
  rewrite Pin in Row. injection Row as <-.
  pose proof (proj1 Saved) as BP. fold sp in BP. assert (Map : backed c v) by (unfold backed; now rewrite M).
  assert (All : saved c v 0 0 zs).
  { intros i z N. specialize (Words i z N). assert (I : (i < List.length zs)%nat) by (apply nth_error_Some; congruence).
    unfold cell. rewrite Z.add_0_l. cbn zeta. repeat split; fold s; try lia. apply (SelectTrace.stack_word _ _ _ _ _ Ready Map); fold s; lia. }
  assert (Object : cell c v 0 (-1) base).
  { unfold cell. replace (get_reg S64 RBP v - 32 - 8 * -1) with (get_reg S64 RBP v - 24) by lia.
    cbn zeta. repeat split; fold s; try lia. apply (SelectTrace.stack_word _ _ _ _ _ Ready Map); fold s; lia. }
  rewrite <- (app_nil_r (SelectThunkPacket.setup packet)). eapply trace_app.
  { exact (SelectThunkPacket.setup_run a c lo l (initial_cc _ _ _ Ready) _ _ _ _ _ _ _ _ v base Pack Count Map BX All Object). }
  intros u [Prep Packet]. pose proof Prep as (Mu & TLS & Base & Size & Same & G).
  assert (SU : stack u = bottom) by (unfold stack; rewrite G by (simpl; auto); exact SP).
  assert (History : represents_memory w u (lc_mem l)).
  { refine (proj1 (private_stable _ _ _ Ready v u _ Hist _)). intros p Away. split; [apply Same; tauto|now rewrite Mu]. }
  apply (Reply u SU History Base Size TLS).
  eapply SelectNamedSend.pushed; [exact (initial_cc _ _ _ Ready)|..]; try eassumption; try lia.
  apply wrap_small. now apply address_word.
Qed.

(** In one file the processor always calls the runtime here. The image
    proof checks the destination after the packet trace instead. *)
Theorem send pc entry alloc rc parent before e R args packet xs zs n base dest logical v (accept : machine -> Prop) :
  let sp := stack entry in let bottom := sp-24-alloc in
  let last := (pc + List.length (SelectNamedSend.lines args))%nat in
  honest w rt -> SelectRuntime.ready w md c -> function_lower w n = Some base ->
  generic_header w base dest -> entry_for a dest logical -> (last < List.length code)%nat ->
  guarded w s entry bottom (lc_mem l) n zs v -> backed c entry ->
  8 + 8*Z.of_nat (List.length zs) <= alloc <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 -> sp+8 <= stack s ->
  SelectNamedSend.lines packet = SelectNamedSend.lines args ->
  packed rc parent before e R packet xs zs -> (List.length packet <= 32)%nat ->
  (forall u, let mid := push_address u (address_of a last) in
    stack u = bottom -> represents_memory w u (lc_mem l) -> get_reg S64 RSI u = base ->
    get_reg S64 RDX u = 8 * Z.of_nat (List.length packet) -> tls u = tls s ->
    sent c entry alloc R packet xs (address_of a last) mid ->
    match call_helper rt logical u with
    | Some t => accept t
    | None => exists why, helper_stop rt logical u = Some why /\ runtime_exception (RuntimeStop logical why) u end) ->
  fragment result a c ge lo (fun d next t => d = None /\ next = l /\ accept t) (SelectNamedSend.lines args) pc l v.
Proof.
  intros sp bottom last H Ready Pin [Max Read] Addr Resume Guard Back Fit Low Floor Top Lines Pack Count Reply.
  unfold last in *. rewrite <- Lines in Resume,Reply |- *. unfold SelectNamedSend.lines.
  eapply prefix_trace with (mid:=fun u => fragment result a c ge lo
    (fun d next t => d = None /\ next = l /\ accept t) [generic_line] (pc + List.length (SelectThunkPacket.setup packet))%nat l u).
  - refine (packet_trace pc entry alloc rc parent before e R packet xs zs n base v _ Ready Pin Resume Guard Back Fit Low Floor Top Pack Count _).
    intros u mid SU History Base Size TLS Sent. destruct (Read _ _ History) as (_ & _ & Access & Word).
    eapply outside with (logical:=logical); [exact H|exact Pin|exact Base|exact Max|exact Access|rewrite Word; exact Addr|lia|lia|].
    exact (Reply u SU History Base Size TLS Sent).
  - auto.
Qed.
End Thunk.
