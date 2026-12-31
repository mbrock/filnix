(** We take an arbitrary machine execution of a function
    produced by the allocating compiler. Every visit to a
    paired heap access must pass the emitted tests. The
    machine may fault on the access itself, and we need
    no IR execution to apply this result.

    We determine the tests from the final IR at compile
    time. Deciding that a [[lower]] word belongs to a real
    object and justifying a comparison omitted by a half
    check still require the IR correspondence. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Walk.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout Regs Checks Compile Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64ReusedCheck Amd64Guarded
  Amd64Compiled Amd64CompiledSetup Amd64CompiledAccess Amd64CompiledTrace
  Amd64Procedure Amd64ProcedureLoop Amd64LoopTrace Amd64LoopGuard Amd64LoopOperand
  Amd64LoopAccess Amd64NativePolicy Amd64NativeOperand Amd64NativeSite
  Amd64LoopAttempt Amd64LoopAttemptOperand Amd64LoopPointerTransfer Amd64LoopPointerAtomic.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## What the processor checks

    At any arrival we recover the guard on this visit. We
    relate the actual integer operand to the checked address
    before asking whether that operand was mapped. For atomic
    pointers we relate both arguments of the helper call to
    the two words at the check. *)

Definition tested_entry rt hs entry code s first side x need :=
  forall k u, arrives rt hs entry code s k first u ->
    operand_tests u side x need.

Definition tested_integer rt hs entry code s first side x need rc ac :=
  let pc := first + payload_offset rc ac in
  let addr := mkAddress (payload_register ac) 0 in
  forall z n v,
    integer_payload ac = Some z ->
    arrives rt hs entry code s n pc v ->
    exists u op suffix args,
      arrives rt hs entry code s (operand_tick n rc ac) first u /\
      nth_error code pc = Some (Ins op suffix args) /\
      decoded_payload (Ins op suffix args) = Some (z,addr) /\
      effective_address addr v = get_reg S64 RAX u /\
      native_policy u side (Z.of_nat (size_bytes z)) need (snd (Validate.access_size_align x)) /\
      (accessible z (effective_address addr v) v = false ->
        procedure_step rt (hs n pc) (Ins op suffix args) v = None).

Definition tested_atomic rt hs entry code s first side x need rc b index ac :=
  forall tr off op name addr lower n out,
    transfer_at rc b index ac off op ->
    atomic_arguments op = Some (name,addr,lower) ->
    loop_trace rt hs entry code s tr ->
    nth_error tr n = Some (Z.of_nat (first + off),out) ->
    let u := at_event s tr (n-off) in
    let call := at_event s tr n in
    n = n-off+off /\ operand_tests u side x need /\
    call_helper rt name call = Some out /\
    get_reg S64 addr call = get_reg S64 RAX u /\
    get_reg S64 lower call = get_reg S64 RCX u.

Definition tested_site code (pre : list line) rc b index ac side size r al x need :=
  let first := List.length pre + List.length (guard_lines (rc_cx rc) side size r al) in
  forall rt hs entry s,
    tested_entry rt hs entry code s first side x need /\
    tested_integer rt hs entry code s first side x need rc ac /\
    tested_atomic rt hs entry code s first side x need rc b index ac.

Lemma tested_lines code pre rc b index ac post side size r al x need raw q v :
  let prefix := guard_lines (rc_cx rc) side size r al in
  let body := rraw_access rc b index ac in
  supported_check size al -> covers_operand x need size r al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  code = pre ++ prefix ++ body ++ post ->
  tested_site code pre rc b index ac side size r al x need.
Proof.
  intros prefix body Span Covers Selected Raw Code rt hs entry s.
  set (first := List.length pre + List.length prefix).
  assert (Cut : code = (pre ++ prefix) ++ body ++ post) by now rewrite <- app_assoc.
  assert (Guard : placed_at code (List.length pre) prefix).
  { rewrite Code. apply placed_in_piece. }
  assert (Body : placed_at code first body).
  { unfold first. fold prefix. rewrite Cut, <- List.length_app. apply placed_in_piece. }
  assert (Entry : tested_entry rt hs entry code s first side x need).
  { intros k u At. eapply native_policy_covers; [exact Covers|].
    exact (arrival_native _ _ _ _ _ _ _ _ _ _ _ _ _ Span Guard At). }
  split; [exact Entry|]. split.
  - intros z n u Width At.
    pose proof (selected_kind _ _ _ _ _ _ _ _ Selected Raw Width) as Kind.
    destruct (attempted_integer_access rt hs entry code s (List.length pre) rc b index ac z
      n u side size r al x need Width Kind Span Covers Guard Body At)
      as (Count & (op & suffix & args & Line & Decoded & Fault) &
         before & start & GuardPC & Path & First & Address & Tests & Auth).
    exists start,op,suffix,args.
    split; [exact First|]. split; [exact Line|]. split; [exact Decoded|].
    split; [exact Address|]. exact (conj Tests Fault).
  - intros tr off op name addr lower n out Site Args Run Seen u call.
    assert (At : nth_error tr n = Some (Z.of_nat (List.length (pre ++ prefix) + off),out))
      by (rewrite List.length_app; exact Seen).
    pose proof Run as Trace. rewrite Cut in Trace.
    destruct (atomic_entry rt hs entry (pre ++ prefix) rc b index ac off op name addr lower
      post s tr n out Site Args Trace At)
      as (Count & (init & Start) & Helper & Address & Base).
    rewrite List.length_app in Start. split; [exact Count|]. split.
    + exact (Entry (n-off) u (visit_arrives _ _ _ _ _ _ _ _ _ Run Start)).
    + exact (conj Helper (conj Address Base)).
Qed.

(** ## Compiling a module

    The result applies to both compiler entry points and
    every check optimization. It includes a static guarantee
    for every paired full, half or scheduled heap check in
    the final IR. A function that calls [setjmp] uses the same
    register emitter with no register assigned. *)

Definition native_sites md outputs :=
  forall ordinal f,
    let sy := module_symbols md in
    nth_error md ordinal = Some (IFunc f) -> setjmp_func f = false ->
    exists pl code,
      nth_error outputs ordinal = Some [code] /\
      lower_function sy f = Some pl /\ function_code_allocated sy f pl = Some code /\
      forall b k test raw rest q v side n r al x off need,
        In b (fn_blocks f) -> skipn k (b_insts b) = test :: raw :: rest ->
        heap_test q v n r al side test -> Validate.raw_access raw = Some (q,x,off,need) ->
        off = 0%Z /\ supported_check n al /\ covers_operand x need n r al /\
        exists ac pre rc i post,
          let index := decimal i in
          Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac /\
          code = pre ++ guard_lines (rc_cx rc) side n r al ++
            rraw_access rc (b_label b) index ac ++ post /\
          tested_site code pre rc (b_label b) index ac side n r al x need.

Lemma validated_native_sites md outputs :
  Validate.valid md = Some true ->
  force_pieces (module_code_allocated md) = Some outputs ->
  native_sites md outputs.
Proof.
  intros Valid Forced ordinal f sy Item Allocated.
  destruct (function_piece _ _ _ _ Forced Item Allocated)
    as (pl & code & Lower & Emit & Piece).
  exists pl,code. split; [exact Piece|]. split; [exact Lower|]. split; [exact Emit|].
  intros b k test raw rest q v side n r al x off need Block Here Check Raw.
  destruct (emitted_heap_site sy md f pl code b k test raw rest q v side n r al x off need
    Valid (nth_error_In _ _ Item) Block Here Check Raw Lower Emit)
    as (-> & Size & Covers & ac & pre & rc & i & post & Homes & Selected & Code).
  split; [reflexivity|]. split; [exact Size|]. split; [exact Covers|].
  exists ac,pre,rc,i,post. intros index. split; [exact Selected|]. split; [exact Code|].
  exact (tested_lines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Size Covers Selected Raw Code).
Qed.

Theorem compiled_native_sites mode source ps outputs :
  (compile_allocated_checks mode source = Pieces ps \/
    cc_allocated_checks mode source = Pieces ps) ->
  force_pieces ps = Some outputs ->
  exists md, final_module mode source = Some md /\
    Validate.valid md = Some true /\ ps = module_code_allocated md /\
    safe_runs md outputs /\ setup_runs md outputs /\ authorized_runs md outputs /\
    trace_runs md outputs /\ native_sites md outputs.
Proof.
  intros Build Forced.
  destruct (compiled_traces _ _ _ _ Build Forced)
    as (md & Final & Valid & Same & Safe & Setup & Authority & Traces).
  exists md. split; [exact Final|]. split; [exact Valid|]. split; [exact Same|].
  split; [exact Safe|]. split; [exact Setup|]. split; [exact Authority|].
  split; [exact Traces|]. apply validated_native_sites; [exact Valid|].
  now rewrite <- Same.
Qed.
