(** A fixed adapter tests the size of the packet before loading any
    arguments. The caller supplies enough words, so the short branch
    falls through. We follow the actual loads up to the fast call. *)
From Backend Require BufferEntry FixedRead FixedScan FixedSender FixedActivation SelectHomes
  ImageLibraryLines.
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditDecodeProof Amd64File Located Gimso SelectRep SelectFile SelectFragment SelectMoves
  SelectPacket SelectSpill SelectStubFrame SelectGenericWords SelectGenericRead SelectGenericEntry
  SelectImport SelectRuntime SelectGenericLines BufferedOrigin Amd64StaticUsesLines SelectTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition prefix name need ws pop := start (name ++ ".short")%string need ++
  [ins "mov" "q" [reg "rdi";reg "rbx"]] ++ reserve_stack pop ++ loads name ws.

Lemma ordinary name need ks pop : let ws := Abi.generic_params ks in
  ImageLibraryLines.ordinary (prefix name need ws pop) = true.
Proof.
  intro ws. unfold prefix,loads. rewrite !ImageLibraryLines.append. split; [reflexivity|]. split; [reflexivity|].
  split; [unfold reserve_stack; destruct (pop >? 0); reflexivity|].
  assert (Cells : Forall (fun w => match w with Wf _ src => exists i, channel_offset src = Some i end) ws).
  { unfold ws,Abi.generic_params. induction (Abi.indexed 0 ks) as [|[i k] rest IH]; [constructor|].
    destruct k; cbn; repeat (constructor; [eexists;reflexivity|]); exact IH. }
  generalize (fst (fst (typed_locations ws Plan.Registers))).
  clearbody ws. induction Cells as [|[k src] ws [i Off] Tail IH]; intros [|loc ls]; try (split; reflexivity).
  destruct (IH ls) as [S R]. cbn [map adapter_word adapter_operand_of adapter_stack adapter_registers].
  rewrite Off,!ImageLibraryLines.append.
  destruct loc,k; repeat split; assumption.
Qed.

Lemma read {rt code} (a : addresses rt code) lo l w md c how site xs words K ro pl rc :
  let s := call_machine c in let f := call_function c in let ps := fn_params f in
  let ws := Abi.generic_params (map fst ps) in let need := 8 * Z.of_nat (List.length ps) in
  let pop := stack_bytes (SelectHomes.stack_words f) in let name := call_label c in
  let R := home_lower w K (call_memory c) ro s in
  fixed_ready w md c how -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc ->
  BufferEntry.cells w (with_arguments c xs) K ro site (call_arguments c) words ->
  trace a (lender c) lo l (prefix name need ws pop) s
    (fun t => exists h zs, receipt R ps (call_arguments c) zs t /\ installed (ready_bank c s need h) t pop).
Proof.
  intros s f ps ws need pop name R Ready Plan Ctx Cells.
  pose proof (FixedRead.convert_cells _ _ _ _ _ _ _ Cells) as Conv.
  destruct Cells as (Test & Enough & _ & Size & Sent & _).
  unfold BufferEntry.check in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[[[Len _] Types] _] _]. apply Nat.leb_le in Len.
  cbn [with_arguments call_function call_machine call_arguments] in Types,Enough,Conv,Size.
  fold f ps in Types,Enough,Conv. fold s in Size.
  pose proof (proj2 (proj1 Ready) pl rc Plan Ctx) as Bound. fold f s pop in Bound.
  pose proof (FixedActivation.pop_bound f ltac:(fold ps;lia)) as Pos. fold pop in Pos.
  destruct (FixedSender.bounds _ _ _ _ Ready) as (_ & Space & Low & _). fold s in Low.
  assert (Own : call_machine (lender c) = s) by (unfold lender; destruct (buffered c); reflexivity).
  assert (Push : accessible S64 (stack s - 8) s = true).
  { apply (FixedScan.stack_word w md c how _ _ Ready (fun _ _ => eq_refl)); fold s;lia. }
  assert (Save : trace a (lender c) lo l [ins "push" "q" [reg "rbx"]] s (eq (saved s))).
  { eapply trace_move with (v:=saved s); [apply push with (r:=RBX); rewrite ?Own; try reflexivity; try lia; exact Push|reflexivity]. }
  unfold prefix,start. eapply trace_app with (prefix:=[ins "push" "q" [reg "rbx"]])
    (tail:=[ins "cmp" "q" [imm need;reg "rdx"];ins0 "jb" [sym (name ++ ".short")%string]] ++
      [ins "mov" "q" [reg "rdi";reg "rbx"]] ++ reserve_stack pop ++ loads name ws); [exact Save|].
  intros t <-. assert (Fits : fits_signed S32 need = true) by
    (apply fits_signed_iff; change (-2147483648 <= need < 2147483648); unfold need;lia).
  assert (Decode : audit_decode (ins "cmp" "q" [imm need;reg "rdx"]) = Some (Ordinary (IBinary BCmp S64 (SImm need) RDX))).
  { clearbody need. lazy -[fits_signed]. now rewrite Fits. }
  split.
  { exists (Basic (Ordinary (IBinary BCmp S64 (SImm need) RDX))). split.
    - clearbody need. lazy -[fits_signed]. now rewrite Fits.
    - intros p z r E. rewrite file_attempted_basic in E. discriminate. }
  intros h pc. exists (compared s need h). split.
  { unfold file_step. cbn [ins local_call extra_decode helper_form is_ret].
    rewrite (audit_decode_sound rt h _ _ _ Decode). cbn [audit_step Amd64Step.step source_value].
    rewrite (wrap_small S64 need ltac:(change (0 <= need < 2^64);unfold need;lia)). reflexivity. }
  split.
  { exists (Basic (Jump (Some CondB) (name ++ ".short")%string)). split; [reflexivity|].
    intros p z r E. rewrite file_attempted_basic in E. discriminate. }
  intros tick j. exists (compared s need h). split.
  { change (option_map (fun q => (Go q,compared s need h)) (resume_pc code (S j)
      (if get_reg S64 RDX s <? need then Some (name ++ ".short")%string else None)) = Some (Go (S j),compared s need h)).
    now rewrite (proj2 (Z.ltb_ge (get_reg S64 RDX s) need) ltac:(rewrite Size;unfold need;lia)). }
  set (u := ready_bank c s need h).
  assert (Move : moves a (lender c) lo l (compared s need h) [ins "mov" "q" [reg "rdi";reg "rbx"]] u).
  { eapply decoded_move with (i:=IMov S64 (SReg RDI) RBX); [auto|reflexivity|intros; discriminate|reflexivity]. }
  assert (BX : get_reg S64 RBX u = tls s).
  { unfold u,ready_bank. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
  assert (Same : forall x, cc s x -> bytes u x = bytes s x).
  { intros x X. pose proof (proj2 (proj2 Space x X)) as Away. fold s in Away.
    change (write_bytes 8 (bytes s) (stack s-8) (get_reg S64 RBX s) x = bytes s x).
    apply write_bytes_outside. lia. }
  assert (SP : stack u = stack s-8).
  { change (wrap S64 (wrap S64 (stack s - 8)) = stack s - 8).
    rewrite wrap_wrap. apply wrap_small. pose proof (get_reg_range S64 RSP s). unfold stack in *. lia. }
  assert (Kinds : Forall (fun p => In (fst p) [W;L;P;Double]) ps).
  { apply Forall_forall. intros p H. apply forallb_forall with (x:=fst p) in Types; [|now apply in_map].
    destruct (fst p); cbn in Types |- *; intuition discriminate. }
  assert (Zero : R 0 CNone) by (left;left;split;[constructor|now left]).
  destruct (FixedRead.read_packet a lo l w md c how u R (buffer_args (site_args site)) xs name Ready Zero Kinds
    ltac:(unfold buffer_args;rewrite length_map;fold f ps;lia) ltac:(fold s f pop;lia) ltac:(fold s f pop;lia)
    Sent (fun _ _ => eq_refl) BX Same) as (ys & zs & Eq & _ & Run).
  fold f ps in Eq. rewrite Conv in Eq. injection Eq as <-.
  eapply trace_app with (prefix:=[ins "mov" "q" [reg "rdi";reg "rbx"]]) (tail:=reserve_stack pop ++ loads name ws)
    (mid:=eq u); [eapply trace_move with (v:=u); [exact Move|reflexivity]|]. intros v <-.
  rewrite <- (app_nil_r (reserve_stack pop ++ loads name ws)).
  eapply trace_app; [exact Run|]. intros v H. now exists h,zs.
Qed.
