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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Adapter.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig).
Let s := call_machine c.

Definition saved u := pushed u (stack u - 8) (get_reg S64 RBX u).
Definition compared u need h := set_flags h (binary_flags BCmp S64 (get_reg S64 RDX u) need) (saved u).
Definition start short need := [ins "push" "q" [reg "rbx"];ins "cmp" "q" [imm need;reg "rdx"];ins0 "jb" [sym short]].

Lemma compare_size {result : FileCall.exit_contract} u pc short dst need tail post :
  0 <= need < 2147483648 -> label_pc code short = Some dst ->
  (forall h, let v := set_flags h (binary_flags BCmp S64 (get_reg S64 RDX u) need) u in
    if get_reg S64 RDX u <? need then post (Some (Named short)) l v
    else fragment result a c ge lo post tail (S (S pc)) l v) ->
  fragment result a c ge lo post (ins "cmp" "q" [imm need;reg "rdx"]::ins0 "jb" [sym short]::tail) pc l u.
Proof.
  intros Range Label Next.
  assert (Fits : fits_signed S32 need = true) by (apply fits_signed_iff; change (-2147483648 <= need < 2147483648); lia).
  assert (Decode : audit_decode (ins "cmp" "q" [imm need;reg "rdx"]) = Some (Ordinary (IBinary BCmp S64 (SImm need) RDX))).
  { lazy -[fits_signed]. now rewrite Fits. }
  eapply branch_test with (dst:=dst) (cc:=CondB) (effect:=binary_flags BCmp S64 (get_reg S64 RDX u) need);
    [exact Label| | |reflexivity|reflexivity|exact Next].
  - exists (Basic (Ordinary (IBinary BCmp S64 (SImm need) RDX))). split.
    + lazy -[fits_signed]. now rewrite Fits.
    + intros p z r E. rewrite file_attempted_basic in E. discriminate.
  - intro h. unfold file_step. cbn [ins local_call extra_decode helper_form is_ret].
    rewrite (audit_decode_sound rt h _ _ _ Decode). cbn [audit_step Amd64Step.step source_value].
    now rewrite (wrap_small S64 need ltac:(change (0 <= need < 2^64); lia)).
Qed.

Lemma size_test {result : FileCall.exit_contract} u pc short dst need tail post :
  0 <= need < 2147483648 -> 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 ->
  accessible S64 (stack u - 8) u = true -> label_pc code short = Some dst ->
  (forall h, if get_reg S64 RDX u <? need then post (Some (Named short)) l (compared u need h)
    else fragment result a c ge lo post tail (S (S (S pc))) l (compared u need h)) ->
  fragment result a c ge lo post (start short need ++ tail) pc l u.
Proof.
  intros Range Space Floor Map Label Next.
  assert (Save : trace a c lo l [ins "push" "q" [reg "rbx"]] u (eq (saved u))).
  { eapply trace_move with (v:=saved u); [apply push with (r:=RBX); [reflexivity|lia|reflexivity|lia|exact Floor|fold s; lia|exact Map]|reflexivity]. }
  eapply prefix_trace with (lines:=[ins "push" "q" [reg "rbx"]])
    (tail:=ins "cmp" "q" [imm need;reg "rdx"]::ins0 "jb" [sym short]::tail); [exact Save|].
  intros t <-. cbn [List.length]. rewrite Nat.add_1_r. eapply compare_size; [exact Range|exact Label|exact Next].
Qed.

Definition ready_bank u need h := set_reg S64 RBX (tls s) (compared u need h).

Theorem adapter_prefix {result : FileCall.exit_contract} w md u pc name dst f args xs R tail post :
  let ps := fn_params f in let ws := Abi.generic_params (map fst ps) in
  let need := 8 * Z.of_nat (List.length ps) in let ts := map (adapter_word false) ws in
  let ls := fst (fst (typed_locations ws Plan.Registers)) in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  let loads := reserve_stack pop ++ adapter_stack ts ls name ++ adapter_registers ts ls name in
  let short := (name ++ ".short")%string in
  R 0 CNone -> (Forall (fun p => In (fst p) [W;L;P]) ps \/ map fst ps = [P;Double]) ->
  (List.length ps <= List.length args <= 32)%nat -> SelectRuntime.ready w md c ->
  inline_space c -> backed c u -> SelectGenericSend.packet_at c R u 0 args xs ->
  tls u = tls s -> get_reg S64 RDX u = 8 * Z.of_nat (List.length args) ->
  0 <= pop -> pop + 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - pop - 8 ->
  accessible S64 (stack u - 8) u = true -> label_pc code short = Some dst ->
  (forall h ys zs t, convert ps args xs = Some ys -> List.length ys = List.length ps ->
    receipt c R u ps ys zs t -> installed (ready_bank u need h) t pop zs ->
    fragment result a c ge lo post tail (pc + 4 + List.length loads)%nat l (place bank zs t)) ->
  fragment result a c ge lo post
    (start short need ++ ins "mov" "q" [reg "rdi";reg "rbx"] :: loads ++ tail) pc l u.
Proof.
  intros ps ws need ts ls pop loads short Zero Types Len Ready Space Back Sent Thread Size Pos Bound Floor Map Label Next.
  eapply size_test; [unfold need; lia|lia|lia|exact Map|exact Label|].
  intro h. rewrite (proj2 (Z.ltb_ge (get_reg S64 RDX u) need) ltac:(unfold need; lia)).
  set (t := ready_bank u need h).
  assert (Move : moves a c lo l (compared u need h) [ins "mov" "q" [reg "rdi";reg "rbx"]] t).
  { eapply decoded_move with (i:=IMov S64 (SReg RDI) RBX); [auto|reflexivity|intros; discriminate|].
    intro tick. unfold t,ready_bank. rewrite <- Thread. reflexivity. }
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
  destruct Types as [Types|Shape].
  - destruct (read_packet a c lo l Space w md u t R f args xs name Zero Types Len Ready
      ltac:(fold s pop; lia) ltac:(fold s pop; lia) Sent Back BX Same) as (ys & zs & Eq & Given & Fetch & Run).
    eapply prefix_trace; [exact Run|]. intros v (b & Init & ->).
    exact (Next h ys zs b Eq (proj1 (locations _ _ _ _ Given)) (or_introl (conj Given Fetch)) Init).
  - destruct (read_mixed a c lo l Space u t R ps args xs name Zero Shape (proj1 Len) Sent Back BX Same) as (ys & Eq & Run).
    assert (Drop : pop = 0).
    { unfold pop,SelectHomes.stack_words,Abi.fast_params. unfold ps in Shape.
      destruct (fn_params f) as [|[k p] [|[j d] [|q rest]]]; try discriminate. injection Shape as -> ->. reflexivity. }
    unfold loads in *. rewrite Drop in *. cbn [reserve_stack app].
    eapply prefix_trace; [exact Run|]. intros v [Mixed Init].
    refine (Next h ys [] v Eq _ (or_intror (conj eq_refl Mixed)) Init).
    destruct Mixed as (p & d & z & lw & cap & bits & -> & -> & _). reflexivity.
Qed.
End Adapter.
