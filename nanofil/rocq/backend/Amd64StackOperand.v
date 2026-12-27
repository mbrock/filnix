(** A function with a nonlocal return uses the stack emitter.
    Every attempt to reach an integer operand still has to pass
    the preceding [[check]]. We identify the effective address of
    that operand even if the instruction itself faults. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Guarded Amd64ReusedCheck Amd64Procedure
  Amd64RawLoad Amd64RawStore Amd64CmpXchg Amd64LoopGuard Amd64LoopOperand
  Amd64LoopOperandStep Amd64LoopAttempt Amd64LoopAttemptOperand Amd64LoopAccess
  Amd64NativePolicy Amd64NativeOperand Amd64NativeCompilation Amd64StackAtomic.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The instructions before the access

    A load reads the object immediately. A store first loads
    its source, even if the source is a constant. A [[cas]]
    saves the address and loads both operands. *)

Definition stack_payload_offset ac :=
  match ac with
  | AStore _ _ _ _ => 1
  | ACas _ _ _ _ _ _ _ => 3
  | _ => 0
  end.

Local Lemma one_move cx v k dst :
  List.length (load cx v k dst) = 1.
Proof.
  destruct v, k; try reflexivity; cbn [load class_half]; unfold with_slot;
    destruct (slot _ _); reflexivity.
Qed.

Local Lemma stack_store_route cx w v z :
  integer_store_size w = Some z ->
  payload_route_memory z 1 RAX (raw_store cx w v).
Proof.
  intro Width.
  assert (Source : exists k, (k = W \/ k = L) /\ width_value_class w = Some k).
  { destruct w; try discriminate Width; (eexists; split; [|reflexivity]; auto). }
  destruct Source as (k & K & Class).
  destruct (stack_load_path_memory cx v k "d" RDX RAX [] RAX K eq_refl eq_refl
    ltac:(discriminate) (path_nil RAX)) as [Path Keep].
  rewrite app_nil_r in Path.
  exists (load cx v k "d").
  destruct w; try discriminate Width; injection Width as <-; injection Class as <-;
    eexists _, _, _, _; repeat split; first [apply one_move|exact Path|exact Keep|reflexivity].
Qed.

Definition stack_cas_setup cx k e n :=
  [ins "mov" "q" [reg "rax"; reg "rdx"]] ++ load cx e k "a" ++ load cx n k "c".

Local Lemma stack_cas_path cx k e n :
  (k = W \/ k = L) -> address_path RAX (stack_cas_setup cx k e n) RDX /\
    memory_path (stack_cas_setup cx k e n).
Proof.
  intro K. unfold stack_cas_setup. cbn [app].
  destruct (stack_load_path_memory cx n k "c" RCX RDX [] RDX K eq_refl eq_refl
    ltac:(discriminate) (path_nil RDX)) as [LoadC KeepC].
  rewrite app_nil_r in LoadC.
  destruct (stack_load_path_memory cx e k "a" RAX RDX _ RDX K eq_refl eq_refl
    ltac:(discriminate) LoadC) as [LoadA KeepA].
  split.
  - eapply path_move; [|exact LoadA].
    intros rt h s u Step. injection Step as <-. rewrite get_set_reg_same by lia.
    apply wrap_small, get_reg_range.
  - constructor.
    + intros rt h s u Step. injection Step as <-. now split.
    + apply Forall_app. auto.
Qed.

Local Lemma stack_cas_route cx t k d e n z :
  integer_cas t k = Some z ->
  payload_route_memory z 3 RDX (raw_cas cx t k d e n).
Proof.
  intro Width. assert (K : k = W \/ k = L).
  { destruct t as [| |[]], k; try discriminate Width; auto. }
  destruct (stack_cas_path cx k e n K) as [Path Keep].
  assert (Len : List.length (stack_cas_setup cx k e n) = 3).
  { unfold stack_cas_setup. rewrite !length_app, !one_move. reflexivity. }
  exists (stack_cas_setup cx k e n).
  destruct t as [| |[]], k; cbn [integer_cas integer_load] in Width;
    try discriminate; injection Width as <-;
    eexists _, _, _, _; split.
  all: first [unfold raw_cas, stack_cas_setup; rewrite <- !app_assoc; reflexivity
             |repeat split; first [exact Len|exact Path|exact Keep|reflexivity]].
Qed.

Lemma stack_payload_layout cx b index ac z :
  integer_payload ac = Some z ->
  payload_route_memory z (stack_payload_offset ac) (payload_register ac)
    (EmitInst.raw_access cx b index ac).
Proof.
  destruct ac as [d k t off p| | | | |]; try discriminate.
  - intro Width. exists [].
    destruct t as [| | | |[]], k; try discriminate Width; injection Width as <-;
      eexists _, _, _, _; repeat split; constructor.
  - apply stack_store_route.
  - apply stack_cas_route.
Qed.

(** ## The address at the attempted instruction

    The entries in a loop trace count completed instructions.
    We use the number of moves to count backwards from an attempt
    to the state in which the [[check]] succeeded. *)

Definition routed_integer rt hs entry code s first side x need ac off :=
  let pc := first + off in
  let addr := mkAddress (payload_register ac) 0 in
  forall z n v,
    integer_payload ac = Some z ->
    arrives rt hs entry code s n pc v ->
    off <= n /\ exists u op suffix args,
      arrives rt hs entry code s (n-off) first u /\
      nth_error code pc = Some (Ins op suffix args) /\
      decoded_payload (Ins op suffix args) = Some (z,addr) /\
      effective_address addr v = get_reg S64 RAX u /\
      bytes v = bytes u /\ mapped v = mapped u /\
      native_policy u side (Z.of_nat (size_bytes z)) need (snd (Validate.access_size_align x)) /\
      (accessible z (effective_address addr v) v = false ->
        procedure_step rt (hs n pc) (Ins op suffix args) v = None).

Lemma routed_attempt rt hs entry code s first side x need body off ac raw q v :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  (forall z, integer_payload ac = Some z ->
    payload_route_memory z off (payload_register ac) body) ->
  placed_at code first body ->
  tested_entry rt hs entry code s first side x need ->
  routed_integer rt hs entry code s first side x need ac off.
Proof.
  intros Selected Raw Route Body Entry z n t Width Seen.
  destruct (arrival_route_memory _ _ _ _ _ _ _ _ _ _ _ _
    (Route z Width) Body Seen)
    as (Count & (op & suffix & args & Line & Decoded) & u & Start & Address & Bytes & Mapped).
  split; [exact Count|]. exists u,op,suffix,args.
  split; [exact Start|]. split; [exact Line|]. split; [exact Decoded|].
  split; [exact Address|]. split; [exact Bytes|]. split; [exact Mapped|]. split.
  - pose proof (selected_kind _ _ _ _ _ _ _ _ Selected Raw Width) as Kind.
    rewrite <- (payload_width _ _ _ _ Kind Width). exact (Entry _ _ Start).
  - intro Unmapped.
    destruct (procedure_step rt (hs n (first + off)) (Ins op suffix args) t)
      as [[action u']|] eqn:Step; [|reflexivity].
    pose proof (decoded_payload_accessible _ _ _ _ _ _ _ _ Step Decoded) as Access.
    congruence.
Qed.

Definition stack_tested_integer rt hs entry code s first side x need ac :=
  routed_integer rt hs entry code s first side x need ac (stack_payload_offset ac).

Theorem stack_integer_attempt rt hs entry code s first side x need cx b index ac raw q v :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  placed_at code first (EmitInst.raw_access cx b index ac) ->
  tested_entry rt hs entry code s first side x need ->
  stack_tested_integer rt hs entry code s first side x need ac.
Proof.
  intros Selected Raw Body Entry.
  eapply routed_attempt; [exact Selected|exact Raw|apply stack_payload_layout|exact Body|exact Entry].
Qed.

(** ## The guard and its operand

    All entries into the raw code inherit the tests performed by
    the guard. We carry those tests to attempted integer operands
    and to the arguments at each atomic pointer call. *)

Definition stack_tested_site code (pre : list line) cx ac side size r al x need :=
  let first := List.length pre + List.length (guard_lines cx side size r al) in
  forall rt hs entry s,
    tested_entry rt hs entry code s first side x need /\
    stack_tested_integer rt hs entry code s first side x need ac /\
    stack_tested_atomic rt hs entry code s first side x need cx ac.

Theorem stack_tested_lines code pre cx b index ac post side size r al x need raw q v :
  let prefix := guard_lines cx side size r al in
  let body := EmitInst.raw_access cx b index ac in
  supported_check size al -> covers_operand x need size r al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  code = pre ++ prefix ++ body ++ post ->
  stack_tested_site code pre cx ac side size r al x need.
Proof.
  intros prefix body Span Covers Selected Raw Code rt hs entry s.
  set (first := List.length pre + List.length prefix).
  assert (Guard : placed_at code (List.length pre) prefix).
  { rewrite Code. apply placed_in_piece. }
  assert (Body : placed_at code first body).
  { unfold first. rewrite Code, app_assoc, <- List.length_app. apply placed_in_piece. }
  assert (Entry : tested_entry rt hs entry code s first side x need).
  { intros k u At. eapply native_policy_covers; [exact Covers|].
    exact (arrival_native _ _ _ _ _ _ _ _ _ _ _ _ _ Span Guard At). }
  split; [exact Entry|]. split.
  - exact (stack_integer_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Selected Raw Body Entry).
  - exact (stack_atomic_calls _ _ _ _ _ _ _ _ _ _ _ _ _ Body Entry).
Qed.
