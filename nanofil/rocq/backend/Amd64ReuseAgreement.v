(** The compiled [read_byte] function stores a word and
    then loads its fourth byte in another block. The second
    access has no check of its own. We follow the instructions
    from the entry label for every argument address, every
    choice of bytes in the sixteen-byte object and every
    choice of undefined flags. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Runtime Run.
From Nanofil Require Transport.
From Backend Require Import Asm Plan Layout Abi Emit Regs Checks Compile Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Access Amd64IR Amd64Compiled
  Amd64HalfReachExamples Amd64Procedure Amd64ProcedureExamples Amd64ProcedureAgreement
  Amd64RawAuthorityExamples Amd64ReuseAgreementPath.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The object and the call

    The [[lower]] word identifies the sixteen-byte object at
    8192. We vary the address independently of that word.
    The rest of the caller state, including the thread's
    stack limit, is the one used for [read_back]. *)

Definition object_byte a := (8192 <=? a) && (a <? 8208).
Definition byte_heap (data : byte_map) :=
  mkMem (fun a => if object_byte a then data a else 0)
    [mkRegion (global_id 8192) 8208 Heap Live] (fun _ => CNone).

Definition snapshot (b : byte_map) :=
  map (fun i => b (8192 + Z.of_nat i)) (seq 0 16).

Definition byte_entry := "pizlonatedFIP1066_read_byte".
Definition byte_kind := mkKind 8 true 1.
Definition byte_linkage :=
  mkLinkage (fun name =>
    if String.eqb name ".Lread_byte..origin_c" then Some 12288
    else if String.eqb name ".Lread_byte..chk.8.1.1" then Some 12352
    else None) (fun _ _ => None) no_stops.

Definition byte_machine data p :=
  let s := read_back_machine p 2048 in
  mkMachine (regs s) (flags s)
    (fun a => if object_byte a then data a else bytes s a) (mapped s).

Definition run_byte hs data p :=
  run_procedure byte_linkage hs byte_entry emitted_byte_code (byte_machine data p).

Definition byte_trace := projected emitted_byte_code through_rax RAX.
Definition payload_store := ins "mov" "q" [OImm (ELit (LInt 305419896));mem 0 "rax"].
Definition payload_load := ins "movzb" "l" [mem 0 "rax";reg "r10d"].

Example byte_instructions :
  filter through_rax emitted_byte_code = [payload_store;payload_load] /\
  exists prefix, emitted_byte_code = prefix ++ check_origin "read_byte" byte_kind.
Proof.
  split; [vm_compute; reflexivity|].
  exists (firstn (List.length emitted_byte_code - List.length (check_origin "read_byte" byte_kind))
    emitted_byte_code). vm_compute. reflexivity.
Qed.

(** ## The rejected store

    The reporter receives the address, the lower bound and
    a descriptor for an eight-byte write. The procedure can
    write its stack frame and link it to the thread. It must
    leave the object alone and skip both payload instructions. *)

Local Definition rejected data p (why : procedure_exit) t (trace : list (line * Z)) :=
  why = AccessFailure /\ trace = [] /\ snapshot (bytes t) = snapshot data /\
  regs t RDI = p /\ get_reg S64 RSI t = 8192 /\ get_reg S64 RDX t = 12352 /\
  read_at S64 (bytes t) 6160 = 4048 /\ read_at S64 (bytes t) 4048 = 4624 /\
  read_at S64 (bytes t) 4056 = 12288 /\ read_at S64 (bytes t) 4064 = 8192.

Local Definition failure := Some ".Lread_byte..fail.8.1.1".
Local Definition start := Some byte_entry.
Local Opaque emitted_byte_code.

Local Lemma arg_move hs s p :
  regs s RDX = p -> 0 <= p < size_modulus S64 ->
  quiet_step emitted_byte_code through_rax byte_linkage hs 11 None s =
    Some (None,raw_reg R10 p s).
Proof.
  intros Reg Word. unfold quiet_step.
  assert (Line : nth_error emitted_byte_code 11 =
    Some (ins "mov" "q" [reg "rdx";reg "r10"])) by (vm_compute; reflexivity).
  rewrite Line.
  change (Some ((None : option string),set_reg S64 R10 (get_reg S64 RDX s) s)
    = Some (None,raw_reg R10 p s)).
  now rewrite (move_raw _ _ _ _ Reg Word).
Qed.

Local Lemma address_move hs s p :
  regs s R10 = p -> 0 <= p < size_modulus S64 ->
  quiet_step emitted_byte_code through_rax byte_linkage hs 14 None s =
    Some (None,raw_reg RAX p s).
Proof.
  intros Reg Word. unfold quiet_step.
  assert (Line : nth_error emitted_byte_code 14 =
    Some (ins "mov" "q" [reg "r10";reg "rax"])) by (vm_compute; reflexivity).
  rewrite Line.
  change (Some ((None : option string),set_reg S64 RAX (get_reg S64 R10 s) s)
    = Some (None,raw_reg RAX p s)).
  now rewrite (move_raw _ _ _ _ Reg Word).
Qed.

Local Lemma report_move hs s p :
  regs s RAX = p -> 0 <= p < size_modulus S64 ->
  quiet_step emitted_byte_code through_rax byte_linkage hs 48 None s =
    Some (None,raw_reg RDI p s).
Proof.
  intros Reg Word. unfold quiet_step.
  assert (Line : nth_error emitted_byte_code 48 =
    Some (ins "mov" "q" [reg "rax";reg "rdi"])) by (vm_compute; reflexivity).
  rewrite Line.
  change (Some ((None : option string),set_reg S64 RDI (get_reg S64 RAX s) s)
    = Some (None,raw_reg RDI p s)).
  now rewrite (move_raw _ _ _ _ Reg Word).
Qed.

Local Definition compared hs i q n s :=
  set_flags (from_line hs i O) (binary_flags BCmp S64 q n) s.

Local Lemma compare_low hs s q :
  regs s RAX = q -> regs s RCX = 8192 -> 0 <= q < size_modulus S64 ->
  segment emitted_byte_code through_rax byte_linkage hs 2 18 None s =
    Some ((if q <? 8192 then failure else None), compared hs 18 q 8192 s).
Proof.
  intros Reg Base Word. cbn [segment]. unfold quiet_step.
  assert (Cmp : nth_error emitted_byte_code 18 =
    Some (ins "cmp" "q" [reg "rcx";reg "rax"])) by (vm_compute; reflexivity).
  assert (Jump : nth_error emitted_byte_code 19 =
    Some (ins0 "jb" [sym ".Lread_byte..fail.8.1.1"])) by (vm_compute; reflexivity).
  rewrite Cmp, Jump.
  change (Some ((if get_reg S64 RAX s <? get_reg S64 RCX s then failure else None),
    compared hs 18 (get_reg S64 RAX s) (get_reg S64 RCX s) s) =
    Some ((if q <? 8192 then failure else None), compared hs 18 q 8192 s)).
  unfold get_reg. rewrite Reg, Base, (wrap_small _ _ Word). reflexivity.
Qed.

Local Lemma compare_high hs s q :
  regs s RAX = q -> regs s RDX = 8200 -> 0 <= q < size_modulus S64 ->
  segment emitted_byte_code through_rax byte_linkage hs 2 23 None s =
    Some ((if negb (q <=? 8200) then failure else None), compared hs 23 q 8200 s).
Proof.
  intros Reg Top Word. cbn [segment]. unfold quiet_step.
  assert (Cmp : nth_error emitted_byte_code 23 =
    Some (ins "cmp" "q" [reg "rdx";reg "rax"])) by (vm_compute; reflexivity).
  assert (Jump : nth_error emitted_byte_code 24 =
    Some (ins0 "ja" [sym ".Lread_byte..fail.8.1.1"])) by (vm_compute; reflexivity).
  rewrite Cmp, Jump.
  set (x := get_reg S64 RAX s). set (y := get_reg S64 RDX s).
  change (Some ((if negb ((x <? y) || (wrap S64 (x - y) =? 0)) then failure else None),
    compared hs 23 x y s) =
    Some ((if negb (q <=? 8200) then failure else None), compared hs 23 q 8200 s)).
  rewrite Amd64Checks.unsigned_above by apply wrap_range.
  unfold x, y, get_reg. rewrite Reg, Top, (wrap_small _ _ Word). reflexivity.
Qed.

(** The conditional branches use the unsigned address in
    RAX. The first jump tests the lower bound. If it falls
    through, the second tests the last address that leaves
    room for the entire word. *)

Local Definition incoming hs data p :=
  after emitted_byte_code through_rax byte_linkage hs 11 0 start (byte_machine data p).
Local Definition before_address hs data p :=
  after emitted_byte_code through_rax byte_linkage hs 2 12 None
    (raw_reg R10 p (incoming hs data p)).
Local Definition before_low hs data p :=
  after emitted_byte_code through_rax byte_linkage hs 3 15 None
    (raw_reg RAX p (before_address hs data p)).
Local Definition after_low hs data p :=
  compared hs 18 p 8192 (before_low hs data p).
Local Definition before_high hs data p :=
  after emitted_byte_code through_rax byte_linkage hs 3 20 None (after_low hs data p).
Local Definition after_high hs data p :=
  compared hs 23 p 8200 (before_high hs data p).

Local Lemma entry_check hs data p :
  0 <= p < size_modulus S64 ->
  observed emitted_byte_code through_rax RAX (rejected data p) (after_low hs data p)
    (tail_run emitted_byte_code byte_linkage hs 20
      (if p <? 8192 then failure else None) (after_low hs data p)) ->
  observed emitted_byte_code through_rax RAX (rejected data p)
    (byte_machine data p) (run_byte hs data p).
Proof.
  intros Word Rest.
  change (observed emitted_byte_code through_rax RAX (rejected data p)
    (byte_machine data p)
    (tail_run emitted_byte_code byte_linkage hs 0 start (byte_machine data p))).
  apply (arrive _ _ _ _ _ hs 11 0 start _ None); [vm_compute; reflexivity|].
  fold (incoming hs data p).
  eapply quiet_step_ok; [apply (arg_move hs _ p); [vm_compute; reflexivity|exact Word]|].
  apply (arrive _ _ _ _ _ hs 2 12 None _ None); [vm_compute; reflexivity|].
  fold (before_address hs data p).
  eapply quiet_step_ok; [apply (address_move hs _ p); [vm_compute; reflexivity|exact Word]|].
  apply (arrive _ _ _ _ _ hs 3 15 None _ None); [vm_compute; reflexivity|].
  fold (before_low hs data p).
  eapply (through _ _ _ _ _ hs 2 18).
  { apply (compare_low hs _ p); [vm_compute; reflexivity|vm_compute; reflexivity|exact Word]. }
  exact Rest.
Qed.
Local Lemma native_failure hs data p :
  0 <= p < size_modulus S64 -> p < 8192 \/ 8200 < p ->
  observed emitted_byte_code through_rax RAX (rejected data p)
    (byte_machine data p) (run_byte hs data p).
Proof.
  intros Word Outside. apply entry_check; [exact Word|].
  destruct (p <? 8192) eqn:Low.
  - apply (arrive _ _ _ _ _ hs 28 20 failure _ None); [vm_compute; reflexivity|].
    eapply quiet_step_ok; [apply (report_move hs _ p); [vm_compute; reflexivity|exact Word]|].
    vm_compute. repeat split.
  - assert (High : (p <=? 8200) = false) by (apply Z.leb_gt; apply Z.ltb_ge in Low; lia).
    apply (arrive _ _ _ _ _ hs 3 20 None _ None); [vm_compute; reflexivity|].
    fold (before_high hs data p).
    eapply (through _ _ _ _ _ hs 2 23).
    { apply (compare_high hs _ p); [vm_compute; reflexivity|vm_compute; reflexivity|exact Word]. }
    rewrite High. fold (after_high hs data p).
    apply (arrive _ _ _ _ _ hs 23 25 failure _ None); [vm_compute; reflexivity|].
    eapply quiet_step_ok; [apply (report_move hs _ p); [vm_compute; reflexivity|exact Word]|].
    vm_compute. repeat split.
Qed.

(** ## The successful store

    Nine addresses leave room for the eight-byte store.
    All of them permit the later one-byte load with byte
    alignment. We compare all sixteen bytes of the final
    object with the result of the IR store. *)

Definition byte_written data p := store_bytes (byte_heap data) p 8 305419896.
Definition byte_success data p (why : procedure_exit) t trace :=
  why = Returned 16384 /\
  trace = [(payload_store,p);(payload_load,p+3)] /\
  get_reg S64 RAX t = 0 /\ get_reg S64 RDX t = 18 /\
  snapshot (bytes t) = snapshot (m_bytes (byte_written data p)) /\
  read_at S64 (bytes t) p = 305419896 /\ read_at S8 (bytes t) (p+3) = 18 /\
  get_reg S64 RBP t = 4608 /\ get_reg S64 RSP t = 4112 /\
  read_at S64 (bytes t) 6160 = 4624.

Local Lemma native_success hs data p :
  8192 <= p <= 8200 ->
  observed emitted_byte_code through_rax RAX (byte_success data p)
    (byte_machine data p) (run_byte hs data p).
Proof.
  intro Range.
  assert (Cases : p = 8192 \/ p = 8193 \/ p = 8194 \/ p = 8195 \/ p = 8196 \/
                  p = 8197 \/ p = 8198 \/ p = 8199 \/ p = 8200) by lia.
  destruct Cases as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]];
    vm_compute; repeat split.
Qed.

(** ## Running the final IR

    Seven interpreter steps take a successful call to its
    return instruction. At that point we inspect the entire
    object in memory. An invalid argument instead traps at
    the first check, before either memory operation. *)

Definition read_byte_ir data p :=
  match final_module CMCombined unchecked_byte with
  | Some md =>
      let ge := mkGenv md [] InterpRuntime.free in
      match find_fn ge (TAtom "read_byte") with
      | Some (Semantics.Defined f) =>
          match call_frame f [half_pointer p] with
          | Some fr =>
              match Transport.Model.run_steps ge 8%positive
                (mkConfig fr [] (byte_heap data) 2,16384) with
              | inr (Finished result) => Some result
              | _ => None
              end
          | None => None
          end
      | _ => None
      end
  | None => None
  end.

Definition byte_call data p :=
  let fr := Semantics.mkFrame checked_byte [(TAtom "p",half_pointer p)] []
    None (Enter (TAtom "entry") None) in
  mkConfig fr [] (byte_heap data) 2.

Definition ir_stored data p :=
  match Transport.Model.run_steps byte_ge 7%positive (byte_call data p,16384) with
  | inl (cfg,_) =>
      snapshot (m_bytes (c_mem cfg)) = snapshot (m_bytes (byte_written data p)) /\
      Semantics.step byte_ge cfg = Done (Ret (WInt 18))
  | _ => False
  end.

Local Lemma ir_success data p :
  8192 <= p <= 8200 ->
  read_byte_ir data p = Some (Ret (WInt 18)) /\ ir_stored data p /\
  access_res (byte_heap data) p (Obj (global_id 8192)) 8 Write 1 = Some ok /\
  access_res (byte_written data p) (p+3) (Obj (global_id 8192)) 1 Read 1 = Some ok.
Proof.
  intro Range.
  assert (Cases : p = 8192 \/ p = 8193 \/ p = 8194 \/ p = 8195 \/ p = 8196 \/
                  p = 8197 \/ p = 8198 \/ p = 8199 \/ p = 8200) by lia.
  destruct Cases as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]];
    vm_compute; repeat split.
Qed.

Local Lemma ir_failure data p :
  0 <= p < size_modulus S64 -> p < 8192 \/ 8200 < p ->
  read_byte_ir data p = Some (Trap OutOfBounds) /\
  access_res (byte_heap data) p (Obj (global_id 8192)) 8 Write 1 = Some (RTrap OutOfBounds).
Proof.
  intros Word Outside.
  assert (Deny : access_res (byte_heap data) p (Obj (global_id 8192)) 8 Write 1 =
    Some (RTrap OutOfBounds)).
  { change (Some (if (8192 <=? p) && (p + 8 <=? 8208) then aligned_res p 1
        else RTrap OutOfBounds) = Some (RTrap OutOfBounds)).
    assert (Bounds : (8192 <=? p) && (p + 8 <=? 8208) = false).
    { apply andb_false_iff. rewrite !Z.leb_gt. lia. }
    now rewrite Bounds. }
  split; [|exact Deny].
  set (cfg := mkConfig (c_frame (byte_call data p)) [] (byte_heap data) 1).
  set (e := [(TAtom "p",half_pointer p)]).
  assert (Entry : Semantics.step byte_ge (byte_call data p) =
    Semantics.Next (at_code cfg (TAtom "entry") [word_check;write_word]
      (b_jump write_block) e (byte_heap data))) by reflexivity.
  assert (Addr : raw_address p 0 = p).
  { unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. exact Word. }
  pose proof (test_step byte_ge cfg (TAtom "entry") [write_word] (b_jump write_block)
    e (byte_heap data) (TAtom "p") (TAtom "chk0") (TAtom "chk0") None p (Obj (global_id 8192))
    8 Write 1 _ (conj eq_refl I) Addr eq_refl I Deny) as Rejected.
  change (Semantics.step byte_ge (at_code cfg (TAtom "entry") [word_check;write_word]
    (b_jump write_block) e (byte_heap data)) = Done (Trap OutOfBounds)) in Rejected.
  unfold read_byte_ir. rewrite Amd64RawAuthorityExamples.final_byte.
  change (match Transport.Model.run_steps byte_ge 8%positive (byte_call data p,16384) with
    | inr (Finished result) => Some result | _ => None end = Some (Trap OutOfBounds)).
  cbn [Transport.Model.run_steps Transport.Model.run_step].
  rewrite Entry. cbn [Transport.Model.run_step]. now rewrite Rejected.
Qed.

(** ## Agreement on the emitted piece

    The successful trace has exactly two operands through
    RAX, first the store and then the load. The rejected trace
    has none. We also check the call arguments against the
    descriptor in the emitted piece. *)

Definition byte_agrees hs data p :=
  match run_byte hs data p with
  | Some (why,t,trace) =>
      let accesses := byte_trace (byte_machine data p) trace in
      if (8192 <=? p) && (p + 8 <=? 8208) then
        byte_success data p why t accesses /\
        access_res (byte_heap data) p (Obj (global_id 8192)) 8 Write 1 = Some ok /\
        access_res (byte_written data p) (p+3) (Obj (global_id 8192)) 1 Read 1 = Some ok /\
        ir_stored data p /\
        read_byte_ir data p = Some (Ret (WInt (get_reg S64 RDX t)))
      else
        why = AccessFailure /\ accesses = [] /\ snapshot (bytes t) = snapshot data /\
        get_reg S64 RDI t = p /\ get_reg S64 RSI t = 8192 /\
        symbol_address byte_linkage (check_origin_label "read_byte" byte_kind) =
          Some (get_reg S64 RDX t) /\
        access_res (byte_heap data) (get_reg S64 RDI t) (Obj (global_id (get_reg S64 RSI t))) 8 Write 1 =
          Some (RTrap OutOfBounds) /\
        read_byte_ir data p = Some (Trap OutOfBounds)
  | None => False
  end.

Local Opaque run_byte read_byte_ir.

Theorem reused_byte_agreement hs data p :
  0 <= p < size_modulus S64 -> byte_agrees hs data p.
Proof.
  intro Word. unfold byte_agrees.
  destruct ((8192 <=? p) && (p + 8 <=? 8208)) eqn:Bounds.
  - rewrite andb_true_iff, !Z.leb_le in Bounds.
    assert (Range : 8192 <= p <= 8200) by lia.
    pose proof (native_success hs data p Range) as Run.
    destruct (ir_success data p Range) as (Result & Written & Store & Load).
    destruct (run_byte hs data p) as [[[why t] trace]|]; [|contradiction].
    change (byte_success data p why t (byte_trace (byte_machine data p) trace)) in Run.
    split; [exact Run|]. split; [exact Store|]. split; [exact Load|]. split; [exact Written|].
    destruct Run as (_ & _ & _ & Value & _). now rewrite Value.
  - rewrite andb_false_iff, !Z.leb_gt in Bounds.
    assert (Outside : p < 8192 \/ 8200 < p) by lia.
    pose proof (native_failure hs data p Word Outside) as Run.
    destruct (ir_failure data p Word Outside) as [Result Deny].
    destruct (run_byte hs data p) as [[[why t] trace]|]; [|contradiction].
    destruct Run as (Exit & Empty & Unchanged & Arg & Base & Origin & _).
    assert (Address : get_reg S64 RDI t = p).
    { unfold get_reg. rewrite Arg. apply wrap_small. exact Word. }
    split; [exact Exit|]. split; [exact Empty|]. split; [exact Unchanged|].
    rewrite Address, Base, Origin. repeat split; assumption.
Qed.

Theorem compiled_reuse_agreement :
  exists ps outputs pl,
    compile_allocated_checks CMCombined unchecked_byte = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [emitted_byte_code] /\
    final_module CMCombined unchecked_byte = Some byte_module /\
    lower_function byte_symbols checked_byte = Some pl /\
    function_code_allocated byte_symbols checked_byte pl = Some emitted_byte_code /\
    filter through_rax emitted_byte_code = [payload_store;payload_load] /\
    (exists prefix, emitted_byte_code = prefix ++ check_origin "read_byte" byte_kind) /\
    forall hs data p, 0 <= p < size_modulus S64 -> byte_agrees hs data p.
Proof.
  destruct byte_piece as (ps & outputs & pl & code & Entry & All & First &
    Final & _ & Lower & Emit).
  pose proof (Amd64RawAuthorityExamples.concrete_piece _ _ Lower Emit) as Code. subst code.
  exists ps,outputs,pl. split; [exact Entry|]. split; [exact All|]. split; [exact First|].
  split; [exact Final|]. split; [exact Lower|]. split; [exact Emit|].
  exact (conj (proj1 byte_instructions) (conj (proj2 byte_instructions) reused_byte_agreement)).
Qed.
