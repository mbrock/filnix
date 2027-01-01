(** The [[thunk]] saves the arguments before it calls a [[getter]] in
    another file. The private frame holds those copies while the public
    adapter accounts for the call. We follow the branch that sends the
    saved arguments through the thread buffer. *)
From Backend Require BufferedBase BufferedSegment BufferedLibraryPrefix ImageLibraryLines PacketVisit
  RootSegment BufferEntry SelectCall.
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditDecode Amd64AuditRegisters
  Amd64AuditTransfer Located Gimso SelectRep SelectRuntime SelectFile SelectFragment SelectStack
  SelectReturn SelectStubGetter SelectStubGuard SelectMismatch SelectSpanGuard SelectImport
  SelectStubPrefix SelectSpill SelectPacket SelectWire SelectReservation SelectMixed SelectMixedWire
  SelectInv SelectRouting SelectRoutes SelectLibraryMachine Amd64LoopGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Guard.
Context {E : OpenIR.effect} {result : FileCall.exit_contract} (w : world) (md : Syntax.module) {rt code}
  (a : addresses rt code) (mode : routing a) (c : function_call) (ge : genv) (lo : layout) (l : lconfig)
  (cut : nat -> bool) (inv : function_call -> lconfig -> nat -> machine -> Prop).
Let s := call_machine c.
Context (public : function_call) (apc : nat) (LocalExit : SelectCall.local_exit result).
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut inv public.

Theorem branch pc ws alloc n fail tag generic dst base target zs entry :
  let sp := stack entry in let pop := reservation ws in let bottom := sp-24-alloc in
  let p := (pc + List.length (prepare ws alloc))%nat in
  let lines := adapter_prefix ws alloc n fail tag generic in
  honest w rt -> BufferedBase.setup w md public c -> line_at a (caller_pc s) = Some apc -> function_lower w n = Some base ->
  generic_header w base target ->
  (match tag with SigNumber sig => 0 < sig < size_modulus S64 | SigNever _ _ => True end) ->
  (match tag with SigNumber _ => label_pc code generic | SigNever _ _ => Some (pc + List.length lines)%nat end) = Some dst ->
  represents_memory w entry (lc_mem l) -> tls entry = tls s -> limit entry = limit s ->
  (stack s + 8 <= tls s \/ tls s + 24 <= limit s - stack_slack) ->
  Forall2 fits_word ws zs -> SelectMixedWire.packet ws zs entry (sp+8) -> sp+8+pop <= stack s ->
  8 + 8*Z.of_nat (List.length zs) <= alloc -> pop + alloc + 24 <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 ->
  (forall q, bottom-8 <= q -> q+8 <= stack s+8 -> accessible S64 q entry = true) ->
  placed_at code pc lines -> (forall j, (pc <= j < pc + List.length lines)%nat -> cut j = false) ->
  (forall x, nth_error code p = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
    (S p < List.length code)%nat -> cut (S p) = false -> stack x = bottom -> limit x = limit s -> represents_memory w x (lc_mem l) ->
    accessible S64 (stack x-8) x = true -> 8 <= stack x <= stack s -> limit s - stack_slack <= stack x-8 ->
    (forall y, PacketVisit.pair x base y -> run false l (S p) y) -> run false l p x) ->
  (forall v, guarded w s entry bottom (lc_mem l) n zs v -> run (cut dst) l dst v) -> run false l pc entry.
Proof.
  intros sp pop bottom p lines H R Lookup Pin [_ Object] Fits Send Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Map At Quiet Getter Resume.
  pose proof (BufferedAccess.prepared _ _ _ _ R) as Access.
  assert (Pos : 0 <= pop) by exact (proj1 (proj2 (proj2 (proj2 (wire_layout ws))))).
  destruct (placed_split _ _ _ _ At) as [Init Rest]. fold p in Rest. apply placed_cons in Rest as [Call Tail].
  set (tail := save_object fail ++ match tag with SigNumber sig => SelectFastGuard.compare_lines sig generic | SigNever _ _ => [] end).
  set (last := (S p + List.length tail)%nat).
  assert (End : (pc + List.length lines)%nat = last).
  { unfold lines,adapter_prefix,last,p,tail. rewrite !length_app. cbn [List.length]. lia. }
  rewrite End in Quiet.
  refine (RootSegment.placed_local mode public ge lo cut inv (fun d next x => d = None /\ next = l /\ SelectStubPrefix.prepared w s entry bottom (lc_mem l) n zs x)
    p l _ _ pc l entry _ (rt_refl _ _ _) Init eq_refl _ _).
  2: { apply ImageLibraryLines.plain. unfold prepare. rewrite !ImageLibraryLines.append.
    repeat split. exact (proj1 (ImageLibraryLines.saved _ _ _ "")). }
  2: { intros. apply Quiet. unfold last. lia. }
  2: { apply (BufferedSegment.adapter_fragment LocalExit public c a ge lo _ _ _ _ _ apc (BufferedBase.private_root _ _ _ _ R) Lookup).
    eapply trace_fragment; [discriminate|exact (BufferedLibraryPrefix.prepare_run w md public a c lo l ws alloc n zs entry _ Access Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Map)|].
    intros x State. exists l. split; [apply rt_refl|auto]. }
  intros d next x j _ (-> & -> & Sx & Mx & Lx & HistX & Next) To.
  change (j = p) in To. subst j. rewrite Quiet by (unfold last,p; lia).
  assert (Bound : (S p < List.length code)%nat).
  { apply nth_error_Some. rewrite (proj1 (placed_cons _ _ _ _ Tail)). discriminate. }
  assert (Clear : cut (S p) = false).
  { apply Quiet. split; [unfold p; lia|apply Nat.lt_add_pos_r; apply Nat.lt_0_succ]. }
  apply (Getter x Call Bound Clear Sx Lx HistX); [unfold accessible; rewrite Mx,Sx; apply Map; lia|lia|lia|].
  intros y (My & By & Ry & A & D).
  assert (HistY : represents_memory w y (lc_mem l)).
  { apply (proj1 (BufferedLibraryPrefix.stable _ _ _ _ Access x y _ HistX ltac:(intros q Away; split; [apply By; fold s in Away; lia|now rewrite My]))). }
  destruct (Next y base My By Ry Pin A) as [BP Done]. fold sp in BP.
  destruct (linked_functions _ _ H n base Pin) as [Link Header].
  destruct tag as [sig|r k].
  2: { change (Some (pc + List.length lines)%nat = Some dst) in Send.
    rewrite End in Send. injection Send as <-.
    refine (RootSegment.placed_local mode public ge lo cut inv (fun d next v => d = None /\ next = l /\ guarded w s entry bottom (lc_mem l) n zs v)
      last l _ tail (S p) l y (ImageLibraryLines.plain mode tail eq_refl) (rt_refl _ _ _) Tail eq_refl _ _).
    - intros d next v j _ (-> & -> & Guard) To. change (j = last) in To. subst j. now apply Resume.
    - intros. apply Quiet. unfold p in *. lia.
    - apply (BufferedSegment.adapter_fragment LocalExit public c a ge lo _ _ _ _ _ apc (BufferedBase.private_root _ _ _ _ R) Lookup).
      unfold tail. eapply prefix_trace; [eapply (BufferedLibraryPrefix.save_checked w md public a c lo l n y _ base fail H Access Pin HistY A D); fold s; try lia|].
      { unfold accessible. rewrite My,Mx. apply Map; lia. }
      intros z (Mz & Bytes & Keep & New & C). split; [reflexivity|]. split; [reflexivity|]. now apply Done. }
  refine (RootSegment.placed_local mode public ge lo cut inv (fun d next v => d = Some (Named generic) /\ next = l /\ guarded w s entry bottom (lc_mem l) n zs v)
    last l _ (checks fail sig generic) (S p) l y (ImageLibraryLines.plain mode (checks fail sig generic) eq_refl) (rt_refl _ _ _) Tail eq_refl _ _).
  - intros d next v j _ (-> & -> & Guard) To. change (label_pc code generic = Some j) in To.
    rewrite Send in To. injection To as <-. now apply Resume.
  - intros. apply Quiet. unfold p in *. lia.
  - apply (BufferedSegment.adapter_fragment LocalExit public c a ge lo _ _ _ _ _ apc (BufferedBase.private_root _ _ _ _ R) Lookup).
    unfold checks. eapply prefix_trace; [eapply (BufferedLibraryPrefix.save_checked w md public a c lo l n y _ base fail H Access Pin HistY A D); fold s; try lia|].
    { unfold accessible. rewrite My,Mx. apply Map; lia. }
    intros z (Mz & Bytes & Keep & New & C). destruct (Object z _ New) as (Mapped & Word & _).
    eapply dispatch; [exact Link|exact (proj1 (Header _ _ HistY))|exact C|exact Mapped|exact Word| |apply rt_refl|].
    + intros _. split; [lia|exact Send].
    + intros t Same. rewrite (proj2 (Z.eqb_neq 0 sig) ltac:(lia)). pose proof (SelectStubGuard.preserved _ _ Same) as Reg.
      destruct Same as (B & M & _). split; [reflexivity|]. split; [reflexivity|].
      apply Done; [exact (eq_trans M Mz)|exact (eq_trans B Bytes)| |].
      * intros r Other. now rewrite Reg,Keep by assumption.
      * refine (proj1 (BufferedLibraryPrefix.stable _ _ _ _ Access z t _ New _)). intros q _. now rewrite B,M.
Qed.
End Guard.
