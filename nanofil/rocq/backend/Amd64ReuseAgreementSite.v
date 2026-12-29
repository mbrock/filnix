(** Whenever the store in [read_byte] succeeds, the
    interpreter reaches the later load in the second block.
    We recover the argument and its [[proof]] at this point.
    The same emitted piece supplies the selected instruction
    and the native trace. *)

From Stdlib Require Import String ZArith List Bool Lia Relations.Relation_Operators.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Walk Runtime Chain.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Abi Regs Checks Compile Amd64IR Amd64Word
  Amd64Compiled Amd64HalfReachExamples Amd64Survives Amd64AllocatedChoice
  Amd64ReusePosition Amd64ReusedEvidence Amd64RawAuthority Amd64RawAuthorityExamples
  Amd64ReuseAgreement Amd64RawStore Amd64IntegerPair Amd64FlightAdd
  Amd64Reused Amd64RawLoad.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Reaching the byte load

    We allow arbitrary initial bytes in the object. Its
    address range and the runtime's allocation cursor are
    the same as in the two-load example. *)

Local Lemma heap_ready data : InterpRuntime.ready 16384 (byte_heap data).
Proof.
  destruct half_memory_ready as [Cursor [Objects _]].
  split; [exact Cursor|]. split; [exact Objects|].
  intros a Above. cbn [m_bytes m_aux byte_heap]. unfold object_byte.
  rewrite (proj2 (Z.ltb_ge a 8208) (ltac:(lia))), andb_false_r. now split.
Qed.

Definition byte_pending data p :=
  let env := put (TAtom "a") (half_pointer (p+3))
    (put (TAtom "chk0") (half_pointer p) [(TAtom "p",half_pointer p)]) in
  let cfg := mkConfig (c_frame (byte_call data p)) [] (byte_written data p) 0 in
  at_code cfg (TAtom "next") [load_byte] (b_jump byte_block) env (byte_written data p).

Lemma reached_reused_byte data p :
  8192 <= p <= 8200 ->
  mreachable byte_ge (byte_call data p,16384) (byte_pending data p,16384).
Proof.
  intro Range.
  set (cfg := mkConfig (c_frame (byte_call data p)) [] (byte_heap data) 1).
  set (e := [(TAtom "p",half_pointer p)]).
  set (j := b_jump write_block).
  set (entry := TAtom "entry").
  set (x := TAtom "p"). set (q := TAtom "chk0").
  assert (Address : raw_address p 0 = p).
  { unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. lia. }
  assert (Entry : step byte_ge (byte_call data p) =
    Next (at_code cfg entry [word_check;write_word] j e (byte_heap data))) by reflexivity.
  destruct (Amd64ReuseAgreement.ir_success data p Range) as (_ & _ & Permit & _).
  pose proof (test_step byte_ge cfg entry [write_word] j e (byte_heap data)
    x q q None p (Obj (global_id 8192)) 8 Write 1 _ (conj eq_refl I) Address eq_refl I Permit) as Check.
  pose proof (integer_store_result Wl S64 _ _ _ 305419896 _ eq_refl Permit) as Written.
  pose proof (store_integer_step byte_ge cfg entry [] j e (byte_heap data) q
    p (Obj (global_id 8192)) Wl L (Const 305419896) 305419896 (byte_written data p)
    Address eq_refl Written eq_refl) as Store.
  set (next := mkConfig (c_frame (byte_call data p)) [] (byte_written data p) 0).
  pose proof (flight_add_step byte_ge next (TAtom "next") [load_byte] (b_jump byte_block)
    (put q (half_pointer p) e) (byte_written data p) x (TAtom "a") 3 p (Obj (global_id 8192)) eq_refl) as Shift.
  assert (Delta : raw_address p 3 = p+3) by (apply Z.mod_small; lia).
  rewrite Delta in Shift.
  eapply rt_trans; [eapply rt_step, mstep_next; exact Entry|].
  eapply rt_trans; [eapply rt_step, mstep_next; exact Check|].
  eapply rt_trans; [eapply rt_step, mstep_next; exact Store|].
  do 2 (eapply rt_trans; [eapply rt_step, mstep_next; reflexivity|]).
  apply rt_step, mstep_next. exact Shift.
Qed.

(** ## Which proof and which instruction

    The second block has no pending check at this position.
    We follow the surviving fact back to the argument. Its
    address is the start of the store, while the actual read
    uses the offset three. *)

Definition recovered_site pl data p :=
  let m := byte_written data p in
  let cfg := byte_pending data p in
  let q := TAtom "chk0" in
  let x := Tmp (TAtom "p") in
  let ptr := mkPtr p (Obj (global_id 8192)) in
  mreachable byte_ge (byte_call data p,16384) (cfg,16384) /\
  pending_check (b_insts byte_block) 1 = None /\
  raw_permission byte_ge (c_frame cfg) m q (Validate.XLoad (LdNarrow Ub)) 3 Read x ptr /\
  reuse_evidence m ptr load_byte q /\
  access_res m (p+3) (Obj (global_id 8192)) 1 Read 1 = Some ok /\
  inst_step byte_ge (c_frame cfg) m load_byte =
    Some (IContinue (put (TAtom "y") (WInt 18) (fr_env (c_frame cfg))) [] m) /\
  reuse_plan_at pl byte_block load_byte q x /\
  reused_lines checked_byte pl emitted_byte_code byte_block load_byte q x /\
  exists eb rc pre post,
    In eb (allocated_blocks pl) /\ eb_label eb = TAtom "next" /\
    In chosen_load (eb_insts eb) /\ accepted_homes checked_byte pl rc /\
    emitted_byte_code = pre ++ reinst_lines rc (TAtom "next") chosen_load ++ post.

Local Opaque emitted_byte_code lower_function function_code_allocated.

Lemma recover_reused_byte pl data p :
  Validate.valid byte_module = Some true ->
  lower_function byte_symbols checked_byte = Some pl ->
  function_code_allocated byte_symbols checked_byte pl = Some emitted_byte_code ->
  8192 <= p <= 8200 -> recovered_site pl data p.
Proof.
  intros Valid Lower Emit Range.
  pose proof (reached_reused_byte data p Range) as Run.
  destruct (reached_raw_permission byte_module [] checked_byte [half_pointer p]
    (c_frame (byte_call data p)) (byte_heap data) 2 16384
    (byte_pending data p) 16384 (TAtom "next") load_byte [] (b_jump byte_block)
    (TAtom "chk0") (Validate.XLoad (LdNarrow Ub)) 3 Read Valid
    (or_introl eq_refl) eq_refl (heap_ready data) Run eq_refl eq_refl eq_refl)
    as (_ & _ & b & k & Block & Label & At & _ & v & pp & Permit & Selected).
  change (In b [write_block;byte_block]) in Block.
  destruct Block as [<-|[<-|[]]]; [discriminate Label|].
  destruct k as [|[|[|k]]]; try discriminate At.
  pose proof (proj1 Permit) as Found.
  change (Some (half_pointer p) = Some (WPtr pp)) in Found.
  unfold half_pointer in Found. injection Found as <-.
  destruct Selected as [Evidence [Placement Lines]].
  specialize (Lines byte_symbols pl emitted_byte_code Lower Emit).
  destruct (Amd64RawAuthorityExamples.identify_operand pl emitted_byte_code v Lower Lines)
    as [-> Selection].
  pose proof (mreachable_objects_fit byte_ge _ _ eq_refl Run (heap_ready data)) as Fit.
  destruct (reused_load_step byte_ge (c_frame (byte_pending data p)) (byte_written data p)
    (mkPtr p (Obj (global_id 8192))) (TAtom "chk0") (TAtom "y") W (LdNarrow Ub) 3 S8
    eq_refl (proj1 Permit) Evidence Fit) as [Access Load].
  assert (Delta : raw_address p 3 = p+3) by (apply Z.mod_small; lia).
  cbn [ptr_addr] in Access, Load. rewrite Delta in Access, Load.
  assert (Byte : load_bytes (byte_written data p) (p+3) 1 = 18).
  { change (m_bytes (byte_written data p) (p+3+0) = 18).
    cbn [byte_written store_bytes m_bytes].
    assert (Inside : (p <=? p+3+0) && (p+3+0 <? p+8) = true)
      by (rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; lia).
    rewrite Inside. replace (p+3+0-p) with 3 by lia. reflexivity. }
  change (Z.of_nat (Amd64Memory.size_bytes S8)) with 1 in Load. rewrite Byte in Load.
  split; [exact Run|]. split; [reflexivity|]. split; [exact Permit|].
  split; [exact Evidence|]. split; [exact Access|]. split; [exact Load|].
  split; [exact (Placement byte_symbols pl Lower)|].
  exact (conj Lines Selection).
Qed.

(** The same allocated piece runs for every input. An
    out-of-bounds store prevents the interpreter and the
    native code from reaching the load. Otherwise we recover
    its permission and identify the emitted instruction. *)
Theorem compiled_reused_site :
  exists ps outputs pl,
    compile_allocated_checks CMCombined unchecked_byte = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [emitted_byte_code] /\
    final_module CMCombined unchecked_byte = Some byte_module /\
    lower_function byte_symbols checked_byte = Some pl /\
    function_code_allocated byte_symbols checked_byte pl = Some emitted_byte_code /\
    forall hs data p, 0 <= p < size_modulus S64 ->
      byte_agrees hs data p /\ (8192 <= p <= 8200 -> recovered_site pl data p).
Proof.
  destruct compiled_reuse_agreement as
    (ps & outputs & pl & Entry & All & First & Final & Lower & Emit & _ & _ & Agreement).
  destruct (compiled_guards _ _ _ _ (or_introl Entry) All) as (md & Chosen & Valid & _).
  rewrite Final in Chosen. injection Chosen as <-.
  exists ps,outputs,pl. split; [exact Entry|]. split; [exact All|]. split; [exact First|].
  split; [exact Final|]. split; [exact Lower|]. split; [exact Emit|].
  intros hs data p Word. split; [exact (Agreement hs data p Word)|].
  exact (recover_reused_byte pl data p Valid Lower Emit).
Qed.
