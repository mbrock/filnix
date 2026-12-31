(** The caller sets aside space for a local before the function requests
    a heap object. The allocator leaves that space available. The machine
    initializes the local in its [[frame]] and takes a slow [[poll]]. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditTable Amd64File Amd64Poll Amd64Compiled Amd64AuditCompiler Amd64AuditInterface
  Amd64AuditWorld SelectTerms SelectRep Gimso SelectRuntime SelectLocalSpace.
From Backend Require SelectGetterExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Loop.
Import IRNotation.
Definition spin := ir_fn{ "export" "spin"() -> (RClass L) {
  @"entry": %"p" : P = (Alloc 8) #16; alloca "cell" 8 => goto poll "exit";
  @"exit": => ret #2
} }.
End Loop.
Import Loop.
Definition program := [IFunc spin].
Definition output := Eval vm_compute in
  match force_pieces (module_code_allocated program) with Some os => os | None => [] end.
Definition code := output_lines output.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols program) spin) in
  lazymatch value with Some ?x => exact x end.
Defined.
(** Both origins count two roots, one of which holds the local object.
    The thread requests a handshake before the function starts. *)
Definition s := set_bytes (fun x => if (x =? 136) || (x =? 25616) || (x =? 29456) then 2 else
  if (x =? 25640) || (x =? 29480) then 1 else bytes ArenaEntry.s x) ArenaEntry.s.
Definition c := mkFunctionCall (symbol spec) spin [] ArenaEntry.m s.

Example validated : Validate.valid program = Some true.
Proof. vm_compute. reflexivity. Qed.

Lemma compiled : compiles_to_amd64 program code.
Proof. exists output. vm_compute. easy. Qed.

(** ## The two runtime calls

    The caller lends its frame to any honest implementation. The
    allocator and the poll must preserve the return address and the
    saved thread pointer, so neither can send us into the adapter. *)
Definition inside pc := (5 <= pc <= 50)%nat.
Section Path.
Context {rt} (a : addresses rt code).
Local Abbreviation path := (SelectGetterExample.follows a inside 50 50 0).

Lemma instruction n pc v op suf args : inside pc -> Nat.eqb pc 50 = false ->
  nth_error code pc = Some (Ins op suf args) ->
  (forall h, match file_step a h pc (Ins op suf args) v with
    | Some (Go j,t) => path n j t | Some (Halt (Escaped _),_) => False | _ => True end) -> path (S n) pc v.
Proof. intros I N At Step. split; [exact I|]. now rewrite N,At. Qed.

Local Ltac advance :=
  eapply instruction; [unfold inside; lia|reflexivity|reflexivity|intro];
  match goal with |- context [file_step _ _ _ _ ?v] => let u := fresh "u" in set (u := v) end.

Local Ltac load_symbol E :=
  cbn [file_step local_call helper_form extra_decode is_ret procedure_step];
  match goal with |- context [flow_step ?r _ (Ins _ _ [ORip (ELit (LSym ?name)); OReg ?dst]) ?u] =>
    change (flow_step r _ _ u) with (symbolic_address r name dst u) end;
  unfold symbolic_address; rewrite E.

Local Ltac memory_step :=
  cbn [file_step local_call helper_form extra_decode is_ret];
  match goal with |- context [procedure_step _ _ ?l _] =>
    let decoded := eval vm_compute in (audit_decode l) in
    lazymatch decoded with Some ?op =>
      rewrite (audit_decode_sound _ _ l op _ eq_refl); unfold procedure_failure;
      replace (audit_decode l) with (Some op) by reflexivity end end;
  cbn [audit_step step effective_address address_base address_displacement];
  destruct (accessible _ _ _); [|exact I].

Lemma label n pc v name : inside pc -> Nat.eqb pc 50 = false ->
  nth_error code pc = Some (Label name) -> path n (S pc) v -> path (S n) pc v.
Proof. intros I Ne Here Rest. split; [exact I|]. now rewrite Ne,Here. Qed.

Lemma finish t extra : get_reg S64 RBP t = 131392 -> word_at t 131384 = 128 -> word_at t 131400 = 0 -> path (8+extra) 43 t.
Proof.
  intros BP Thread Return. eapply label; [unfold inside; lia|reflexivity|reflexivity|].
  do 2 advance. memory_step. advance. memory_step. advance. memory_step.
  assert (TLS : get_reg S64 RSI u2 = 128).
  { unfold u2,u1. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by easy.
    unfold effective_address. cbn [address_base address_displacement].
    assert (B : get_reg S64 RBP u0 = 131392) by exact BP.
    rewrite B. unfold word_at in Thread. change (wrap S64 (read_at S64 (bytes t) 131384) = 128). now rewrite Thread. }
  advance. advance. memory_step. split; [unfold inside; lia|].
  cbn [advance_file next_pc Nat.eqb].
  unfold word_at,stack. rewrite get_set_reg_same by easy.
  assert (B : get_reg S64 RBP u4 = 131392) by exact BP. rewrite B.
  unfold u4,u3. cbn [binary_writes bytes set_flags set_reg set_bytes]. unfold effective_address.
  cbn [address_base address_displacement]. rewrite TLS. rewrite read_write_at_apart by (right; vm_compute; easy).
  exact Return.
Qed.

Lemma restore t : get_reg S64 RBP t = 131392 -> word_at t 131384 = 128 -> word_at t 131400 = 0 -> path 11 40 t.
Proof.
  intros BP Thread Last. pose proof (linked _ _ a ".Lspin..origin_c" 118 eq_refl) as Origin.
  advance. load_symbol Origin. advance. memory_step. eapply label; [unfold inside; lia|reflexivity|reflexivity|].
  apply (finish _ 0); [exact BP| |];
    unfold word_at; cbn [bytes set_bytes]; unfold effective_address; cbn [address_base address_displacement];
    assert (B : get_reg S64 RBP u0 = 131392) by exact BP; rewrite B;
    rewrite read_write_at_apart by (right; vm_compute; easy); assumption || exact Thread || exact Last.
Qed.

Definition saved v := reg64_at v RSP = 131296 /\ reg64_at v RBP = 131392 /\
  word_at v 131384 = 128 /\ word_at v 131400 = 0 /\ word_at v 144 = 131304.

Lemma handshake v : honest arena_world rt -> saved v -> reg64_at v RDI = 128 -> path 12 39 v.
Proof.
  intros H (SP & BP & Thread & Return & Top) TLS. eapply instruction; [unfold inside; lia|reflexivity|reflexivity|].
  intro h. change (Ins "call" None [OPlt (LSym "filc_pollcheck_slow")]) with (ins0 "call" [plt poll_helper]).
  rewrite (external_plt a h 39 poll_helper v eq_refl ltac:(discriminate) ltac:(discriminate)).
  unfold helper_result. destruct (call_helper rt poll_helper v) as [t|] eqn:Call.
  2: { unfold without_return,runtime_stop. rewrite (helpers_stay _ _ H) by (right; right; simpl; tauto). destruct (helper_stop _ _ _); exact I. }
  destruct (poll_ok _ _ H (SelectFootprint.plain (fun _ => False)) v t (or_introl eq_refl) Call) as [[Conv _] _].
  assert (T : top v = 131304) by (unfold top; rewrite TLS; exact Top).
  apply restore; [rewrite <- BP; apply (registers_kept _ _ _ _ Conv); vm_compute; intuition discriminate| |].
  - rewrite <- Thread. apply (stack_kept _ _ _ _ Conv). unfold stack_word. rewrite SP,BP,T. split; [lia|]. split; [lia|right; lia].
  - rewrite <- Return. apply (stack_kept _ _ _ _ Conv). unfold stack_word. rewrite SP,BP,T. split; [lia|]. split; [lia|right; lia].
Qed.

Lemma test_poll t : honest arena_world rt -> saved t -> path 16 35 t.
Proof.
  intros H Save. destruct Save as (SP & BP & Thread & Return & Top).
  advance. memory_step. advance. memory_step. advance.
  cbn [file_step local_call helper_form extra_decode is_ret].
  match goal with |- context [procedure_step _ _ ?l _] =>
    rewrite (audit_decode_sound _ _ l (Jump (Some CondE) ".Lspin.entry..j.poll") _ eq_refl) end.
  cbn [audit_step]. destruct (condition_holds CondE (flags u1)).
  - apply (finish _ 5); [exact BP|exact Thread|exact Return].
  - pose proof (linked _ _ a ".Lspin..origin_n" 133 eq_refl) as Origin.
    advance. load_symbol Origin. apply handshake; [exact H|exact (conj SP (conj BP (conj Thread (conj Return Top))))|].
    unfold reg64_at. cbn [advance_file next_pc]. rewrite get_set_reg_other by discriminate.
    change (get_reg S64 RDI u0 = 128). unfold u0. rewrite get_set_reg_same by easy.
    change (wrap S64 (read_at S64 (bytes t) (wrap S64 (reg64_at t RBP + -8))) = 128).
    rewrite BP. unfold word_at in Thread. change (wrap S64 (read_at S64 (bytes t) 131384) = 128). now rewrite Thread.
Qed.

Lemma save_word t off x : saved t -> -72 <= off <= -16 ->
  saved (set_bytes (write_at S64 (bytes t) (effective_address (mkAddress RBP off) t) x) t).
Proof.
  intros (SP & BP & Thread & Last & Top) Range. split; [exact SP|]. split; [exact BP|].
  unfold word_at, effective_address. cbn [bytes set_bytes address_base address_displacement].
  unfold reg64_at in BP. rewrite BP. rewrite wrap_small by (change (0 <= 131392 + off < 18446744073709551616); lia).
  repeat rewrite read_write_at_apart by (change (Z.of_nat (size_bytes S64)) with 8; lia).
  exact (conj Thread (conj Last Top)).
Qed.

Lemma initialize t : honest arena_world rt -> saved t -> path 27 24 t.
Proof.
  intros H Save. do 3 advance. do 6 (advance; memory_step). advance. advance. memory_step.
  apply test_poll; [exact H|]. cbn [advance_file next_pc].
  apply save_word; [|lia]. change (saved u8). unfold u8,u7,u6,u5,u4,u3.
  do 6 (apply save_word; [|lia]). exact Save.
Qed.

Lemma reserve v : honest arena_world rt -> saved v -> reg64_at v RDI = 128 -> path 28 23 v.
Proof.
  intros H (SP & BP & Thread & Last & Top) TLS. eapply instruction; [unfold inside; lia|reflexivity|reflexivity|].
  intro h. change (Ins "call" None [OPlt (LSym "filc_allocate")]) with (ins0 "call" [plt "filc_allocate"]).
  rewrite (external_plt a h 23 "filc_allocate" v eq_refl ltac:(discriminate) ltac:(discriminate)).
  unfold helper_result. destruct (call_helper rt "filc_allocate" v) as [t|] eqn:Call.
  2: { unfold without_return,runtime_stop. rewrite (helpers_stay _ _ H) by (right; right; simpl; tauto). destruct (helper_stop _ _ _); exact I. }
  destruct (allocate_ok _ _ H (SelectFootprint.plain (fun _ => False)) v t (or_intror (or_introl eq_refl)) Call) as [[Conv Link] _].
  apply initialize; [exact H|].
  split; [rewrite <- SP; apply (registers_kept _ _ _ _ Conv); vm_compute; intuition discriminate|].
  split; [rewrite <- BP; apply (registers_kept _ _ _ _ Conv); vm_compute; intuition discriminate|].
  split; [rewrite <- Thread; apply (stack_kept _ _ _ _ Conv); unfold stack_word; rewrite SP,BP; auto with zarith|].
  split; [rewrite <- Last; apply (stack_kept _ _ _ _ Conv); unfold stack_word; rewrite SP,BP; auto with zarith|].
  unfold top in Link. rewrite TLS in Link. now rewrite <- Top.
Qed.

Lemma bounded pc v : honest arena_world rt -> returns_outside a c -> amd64_reaches a c pc v -> inside pc.
Proof.
  intro H. eapply (SelectGetterExample.getter_only a inside 50 50 c 46 pc v);
    [reflexivity|reflexivity|reflexivity|].
  change (path 46 5 s).
  assert (Origin : symbol_address rt ".Lspin..origin_c" = Some 28416).
  { exact (proj1 (linked_origins _ _ H "spin" "c" 28416 25600
      (or_intror (or_intror (or_intror (or_introl eq_refl)))))). }
  do 12 advance. load_symbol Origin. do 3 advance. eapply label; [unfold inside; lia|reflexivity|reflexivity|].
  do 2 advance. apply reserve; [exact H|repeat split; vm_compute; reflexivity|vm_compute; reflexivity].
Qed.
End Path.
