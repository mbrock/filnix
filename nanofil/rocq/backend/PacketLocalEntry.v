(** The adapter saves RBX before checking the packet size. The unsigned
    comparison rejects short packets before the first argument load.
    Otherwise the adapter copies the thread address to RBX and reads
    the prefix that the body expects. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditDecodeProof Amd64File Located Gimso SelectRep SelectFile SelectFragment SelectMoves
  SelectPacket SelectSpill SelectSpanGuard SelectStubFrame SelectGenericWords SelectGenericRead.
From Backend Require Import SelectGenericEntry.
From Backend Require PacketLocalRead BufferedBase.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Adapter.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig).
Let s := call_machine c.
Theorem adapter_prefix {result : FileCall.exit_contract} public w md u pc name dst f args xs R tail post :
  let ps := fn_params f in let ws := Abi.generic_params (map fst ps) in
  let need := 8 * Z.of_nat (List.length ps) in let ts := map (adapter_word false) ws in
  let ls := fst (fst (typed_locations ws Plan.Registers)) in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  let loads := reserve_stack pop ++ adapter_stack ts ls name ++ adapter_registers ts ls name in
  let short := (name ++ ".short")%string in
  R 0 CNone -> Forall (fun p => In (fst p) [W;L;P;Double]) ps ->
  (List.length ps <= List.length args <= 32)%nat -> BufferedBase.setup w md public c ->
  inline_space c -> backed c u -> SelectGenericSend.packet_at c R u 0 args xs ->
  tls u = tls s -> get_reg S64 RDX u = 8 * Z.of_nat (List.length args) ->
  0 <= pop -> pop + 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - pop - 8 ->
  accessible S64 (stack u - 8) u = true -> label_pc code short = Some dst ->
  (forall h ys zs t, convert ps args xs = Some ys -> List.length ys = List.length ps ->
    receipt R ps ys zs t -> installed (ready_bank c u need h) t pop ->
    fragment result a c ge lo post tail (pc + 4 + List.length loads)%nat l t) ->
  fragment result a c ge lo post
    (start short need ++ ins "mov" "q" [reg "rdi";reg "rbx"] :: loads ++ tail) pc l u.
Proof.
  intros ps ws need ts ls pop loads short Zero Types Len Ready Space Back Sent Thread Size Pos Bound Floor Map Label Next.
  eapply size_test; [unfold need; lia|fold s; lia|fold s; lia|exact Map|exact Label|].
  intro h. rewrite (proj2 (Z.ltb_ge (get_reg S64 RDX u) need) ltac:(unfold need; lia)).
  set (t := ready_bank c u need h).
  assert (Move : moves a c lo l (compared u need h) [ins "mov" "q" [reg "rdi";reg "rbx"]] t).
  { eapply decoded_move with (i:=IMov S64 (SReg RDI) RBX); [auto|reflexivity|intros; discriminate|].
    intro tick. unfold t,ready_bank. fold s. rewrite <- Thread. reflexivity. }
  assert (BX : get_reg S64 RBX t = tls s).
  { unfold t,ready_bank. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
  assert (Same : forall x, cc s x -> bytes t x = bytes u x).
  { intros x X. pose proof (proj2 (proj2 Space x X)) as Away. fold s in Away.
    change (write_bytes 8 (bytes u) (stack u-8) (get_reg S64 RBX u) x = bytes u x).
    apply write_bytes_outside. lia. }
  assert (SP : stack t = stack u-8).
  { change (wrap S64 (wrap S64 (stack u - 8)) = stack u - 8).
    rewrite wrap_wrap. apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  eapply prefix_trace with (lines:=[ins "mov" "q" [reg "rdi";reg "rbx"]]) (tail:=loads ++ tail)
    (mid:=eq t); [eapply trace_move; [exact Move|reflexivity]|]. intros v <-.
  cbn [List.length]. replace (S (S (S pc)) + 1)%nat with (pc+4)%nat by lia.
  destruct (PacketLocalRead.read_packet a c lo l Space public w md u t R f args xs name Zero Types Len Ready
    ltac:(fold s pop; lia) ltac:(fold s pop; lia) Sent Back BX Same) as (ys & zs & Eq & Count & Run).
  eapply prefix_trace; [exact Run|]. intros v [Given Init]. exact (Next h ys zs v Eq Count Given Init).
Qed.
End Adapter.
