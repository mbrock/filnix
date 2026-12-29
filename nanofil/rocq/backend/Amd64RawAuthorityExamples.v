(** The source stores eight bytes and then jumps to a
    second block that loads one of them. The compiler
    removes the second check. We follow the interpreter
    to the byte load and recover its [[proof]], its offset
    and its place in the emitted code. *)

From Stdlib Require Import String ZArith List Bool Relations.Relation_Operators.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Walk Runtime Chain.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Abi Regs Checks Compile PizlonateEvidenceProof
  Amd64IR Amd64Compiled Amd64CompiledExamples Amd64HalfReachExamples
  Amd64Survives Amd64AllocatedChoice Amd64ReusePosition
  Amd64ReusedEvidence Amd64RawAuthority Amd64Machine Amd64Flow Amd64Word
  Amd64Memory Amd64Procedure Amd64ProcedureExamples.
From Backend Require PizlonateProof.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition unchecked_byte :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "read_byte") (TAtom "export") (RClass W) [(P,TAtom "p")]
      [mkUBlock (TAtom "entry") []
        [UStore Wl (Const 305419896) (Tmp (TAtom "p"))]
        (JGoto (To (TAtom "next")));
       mkUBlock (TAtom "next") []
        [UCore (Let (TAtom "a") P Add [Tmp (TAtom "p"); Const 3]);
         ULoad (TAtom "y") W (LdNarrow Ub) (Tmp (TAtom "a"))]
        (JRet (Tmp (TAtom "y")))])].

Definition word_check :=
  Let (TAtom "chk0") A (Check 0 8 Write 1) [Tmp (TAtom "p")].
Definition write_word :=
  RawStore Wl 0 (Const 305419896) (Tmp (TAtom "chk0")).
Definition shift_three :=
  Flight (TAtom "a") Add [FAddress (Tmp (TAtom "p")); FValue (Const 3)]
    (LowerOf (Tmp (TAtom "p"))).
Definition load_byte :=
  Let (TAtom "y") W (RawLoad (LdNarrow Ub) 3) [Tmp (TAtom "chk0")].
Definition write_block :=
  mkBlock (TAtom "entry") [] [word_check;write_word] (JGoto (To (TAtom "next"))).
Definition byte_block :=
  mkBlock (TAtom "next") [] [shift_three;load_byte] (JRet (Tmp (TAtom "y"))).
Definition checked_byte :=
  mkFunc (TAtom "read_byte") (TAtom "export") (RClass W) [(P,TAtom "p")]
    [write_block;byte_block].
Definition byte_module := [IFunc checked_byte].
Definition byte_symbols := module_symbols byte_module.

Local Lemma final_byte :
  final_module CMCombined unchecked_byte = Some byte_module.
Proof. vm_compute. reflexivity. Qed.

(** The combined pipeline accepts the source. It validates
    the rewritten module and emits both blocks in the first
    piece of the allocated output. *)
Example byte_piece :
  exists ps outputs pl code,
    compile_allocated_checks CMCombined unchecked_byte = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [code] /\
    final_module CMCombined unchecked_byte = Some byte_module /\
    Validate.valid byte_module = Some true /\
    lower_function byte_symbols checked_byte = Some pl /\
    function_code_allocated byte_symbols checked_byte pl = Some code.
Proof.
  assert (Build : Amd64CompiledExamples.complete
    (compile_allocated_checks CMCombined unchecked_byte)) by (vm_compute; exact I).
  destruct (Amd64CompiledExamples.complete_pieces _ Build) as (ps & outputs & Entry & All).
  destruct (compiled_guards _ _ _ _ (or_introl Entry) All) as (md & Final & Valid & Pieces & _).
  rewrite final_byte in Final. injection Final as <-.
  pose proof All as Forced. rewrite Pieces in Forced.
  destruct (function_piece byte_module outputs checked_byte O Forced eq_refl eq_refl)
    as (pl & code & Lower & Emit & First).
  exists ps,outputs,pl,code.
  exact (conj Entry (conj All (conj First (conj final_byte (conj Valid (conj Lower Emit)))))).
Qed.

(** ## The two access sites

    We start with the argument at the base of a sixteen-byte
    object. The first store writes the bytes 120, 86, 52 and
    18, followed by four zero bytes. The next block computes a
    pointer to the fourth byte. *)

Definition byte_ge := mkGenv byte_module [] InterpRuntime.free.
Definition byte_initial :=
  Semantics.mkFrame checked_byte (half_input true) [] None (Enter (TAtom "entry") None).
Definition byte_start := mkConfig byte_initial [] half_memory 2.
Definition checked_env := put (TAtom "chk0") (half_pointer 8192) (half_input true).
Definition byte_env := put (TAtom "a") (half_pointer 8195) checked_env.
Definition written := store_bytes half_memory 8192 8 305419896.
Definition pending_write :=
  at_code (mkConfig byte_initial [] half_memory 1) (TAtom "entry")
    [write_word] (b_jump write_block) checked_env half_memory.
Definition pending_byte :=
  at_code (mkConfig byte_initial [] written 0) (TAtom "next")
    [load_byte] (b_jump byte_block) byte_env written.
Definition loaded_byte :=
  at_code pending_byte (TAtom "next") [] (b_jump byte_block)
    (put (TAtom "y") (WInt 18) byte_env) written.

Local Lemma reached_write :
  mreachable byte_ge (byte_start,16384) (pending_write,16384).
Proof.
  eapply rt_trans; [eapply rt_step, mstep_next; reflexivity|].
  apply rt_step, mstep_next. vm_compute. reflexivity.
Qed.

Local Lemma reached_byte :
  mreachable byte_ge (byte_start,16384) (pending_byte,16384).
Proof.
  eapply rt_trans; [exact reached_write|].
  do 3 (eapply rt_trans; [eapply rt_step, mstep_next; reflexivity|]).
  apply rt_step, mstep_next. reflexivity.
Qed.

Local Lemma reads_eighteen :
  step byte_ge pending_byte = Next loaded_byte.
Proof. reflexivity. Qed.

(** In the entry block the raw store has a pending check.
    The permission covers the entire eight-byte store with
    write rights. *)
Example paired_word :
  mreachable byte_ge (byte_start,16384) (pending_write,16384) /\
  pending_check (b_insts write_block) 1 = Some word_check /\
  access_res half_memory 8192 (Obj (global_id 8192)) 8 Write 1 = Some ok /\
  exists live, position_facts byte_module checked_byte write_block 1 = Some (live,Some word_check).
Proof.
  destruct byte_piece as (ps & outputs & pl & code & _ & _ & _ & _ & Valid & _).
  destruct (reached_raw_permission byte_module [] checked_byte [half_pointer 8192]
    byte_initial half_memory 2 16384 pending_write 16384 (TAtom "entry") write_word []
    (b_jump write_block) (TAtom "chk0") (Validate.XWidth Wl) 0 Write Valid
    (or_introl eq_refl) eq_refl half_memory_ready reached_write eq_refl eq_refl eq_refl)
    as (_ & _ & b & k & Block & Label & At & _ & v & pp & [Found [_ Permit]] & Paired).
  change (In b [write_block;byte_block]) in Block.
  destruct Block as [<-|[<-|[]]]; [|discriminate Label].
  destruct k as [|[|[|k]]]; try discriminate At.
  change (Some (half_pointer 8192) = Some (WPtr pp)) in Found.
  unfold half_pointer in Found. injection Found as <-.
  destruct Paired as (live & after & rest & Facts & _).
  split; [exact reached_write|]. split; [reflexivity|].
  split; [exact Permit|]. exists live. exact Facts.
Qed.

Local Lemma byte_authority :
  Validate.valid byte_module = Some true ->
  exists v,
    raw_permission byte_ge (c_frame pending_byte) written (TAtom "chk0")
      (Validate.XLoad (LdNarrow Ub)) 3 Read v (mkPtr 8192 (Obj (global_id 8192))) /\
    reuse_evidence written (mkPtr 8192 (Obj (global_id 8192))) load_byte (TAtom "chk0") /\
    (forall pl, lower_function byte_symbols checked_byte = Some pl ->
      reuse_plan_at pl byte_block load_byte (TAtom "chk0") v) /\
    forall pl code, lower_function byte_symbols checked_byte = Some pl ->
      function_code_allocated byte_symbols checked_byte pl = Some code ->
      reused_lines checked_byte pl code byte_block load_byte (TAtom "chk0") v.
Proof.
  intro Valid.
  destruct (reached_raw_permission byte_module [] checked_byte [half_pointer 8192]
    byte_initial half_memory 2 16384 pending_byte 16384 (TAtom "next") load_byte []
    (b_jump byte_block) (TAtom "chk0") (Validate.XLoad (LdNarrow Ub)) 3 Read Valid
    (or_introl eq_refl) eq_refl half_memory_ready reached_byte eq_refl eq_refl eq_refl)
    as (_ & _ & b & k & Block & Label & At & _ & v & pp & Permit & Selected).
  change (In b [write_block;byte_block]) in Block.
  destruct Block as [<-|[<-|[]]]; [discriminate Label|].
  destruct k as [|[|[|k]]]; try discriminate At.
  pose proof (proj1 Permit) as Found.
  change (Some (half_pointer 8192) = Some (WPtr pp)) in Found.
  unfold half_pointer in Found. injection Found as <-.
  destruct Selected as [Evidence [Placement Lines]]. exists v. split; [exact Permit|].
  split; [exact Evidence|]. split; [exact (Placement byte_symbols)|exact (Lines byte_symbols)].
Qed.

(** ## Recovering the argument

    The environment contains several pointer values, including
    the checked pointer and the address computed in the second
    block. Only one selected instruction reuses a proof. Its
    operand identifies the argument and its offset identifies
    the fourth byte. *)

Definition chosen_store := EPlain 0 (PInst (FFused (Check 0 8 Write 1)
  (AStore Wl 0 (Const 305419896) (AtValue (Tmp (TAtom "p")))))).
Definition chosen_load := EPlain 1 (PInst (FReused
  (ALoad (TAtom "y") W (LdNarrow Ub) 3 (AtValue (Tmp (TAtom "p")))))).

Local Lemma selected_byte pl :
  lower_function byte_symbols checked_byte = Some pl ->
  map eb_insts (allocated_blocks pl) =
    [[chosen_store];[EPlain 0 (PInst (FPlain shift_three));chosen_load]].
Proof.
  assert (Selected : match lower_function byte_symbols checked_byte with
    | Some plan => map eb_insts (allocated_blocks plan)
    | None => [] end =
    [[chosen_store];[EPlain 0 (PInst (FPlain shift_three));chosen_load]])
    by (vm_compute; reflexivity).
  intro Lower. rewrite Lower in Selected. exact Selected.
Qed.

Local Lemma identify_operand pl code v :
  lower_function byte_symbols checked_byte = Some pl ->
  reused_lines checked_byte pl code byte_block load_byte (TAtom "chk0") v ->
  v = Tmp (TAtom "p") /\
  exists eb rc pre post,
    In eb (allocated_blocks pl) /\ eb_label eb = TAtom "next" /\
    In chosen_load (eb_insts eb) /\ accepted_homes checked_byte pl rc /\
    code = pre ++ reinst_lines rc (TAtom "next") chosen_load ++ post.
Proof.
  intros Lower (eb & idx & ac & rc & pre & post & Block & Name & InBlock & Select & Homes & Lines).
  pose proof (in_map eb_insts _ _ Block) as List.
  rewrite (selected_byte _ Lower) in List.
  change (Some (ALoad (TAtom "y") W (LdNarrow Ub) 3 (AtValue v)) = Some ac) in Select.
  injection Select as <-. pose proof InBlock as Match.
  destruct List as [Store|[Read|[]]].
  - rewrite <- Store in Match. destruct Match as [Same|[]]. discriminate Same.
  - rewrite <- Read in Match.
    destruct Match as [Same|[Same|[]]]; [discriminate Same|].
    unfold chosen_load in Same. injection Same as <- <-.
    split; [reflexivity|]. exists eb,rc,pre,post.
    exact (conj Block (conj Name (conj InBlock (conj Homes Lines)))).
Qed.

Definition emitted_byte_code :=
  match lower_function byte_symbols checked_byte with
  | Some pl =>
      match function_code_allocated byte_symbols checked_byte pl with
      | Some code => code
      | None => []
      end
  | None => []
  end.

Local Lemma concrete_piece pl code :
  lower_function byte_symbols checked_byte = Some pl ->
  function_code_allocated byte_symbols checked_byte pl = Some code ->
  code = emitted_byte_code.
Proof. intros Lower Emit. unfold emitted_byte_code. rewrite Lower, Emit. reflexivity. Qed.

(** The address calculation on line 30 supplies the operand
    for the byte load on line 31. We start at the function
    label with the same stack, thread and heap as the two-load
    example. The procedure must return without calling a helper. *)
Definition byte_executes hs code :=
  let entry := "pizlonatedFIP1066_read_byte" in
  let rt := no_helpers in
  let start := read_back_machine 8192 2048 in
  nth_error code 27 = Some (ins "mov" "q" [OImm (ELit (LInt 305419896));mem 0 "rax"]) /\
  nth_error code 30 = Some (ins "lea" "q" [mem 3 "r10";reg "rax"]) /\
  nth_error code 31 = Some (ins "movzb" "l" [mem 0 "rax";reg "r10d"]) /\
  match run_procedure rt hs entry code start with
  | Some (Returned address,t,trace) =>
      let seen := fun i r => match find (fun event => fst event =? i) trace with
        | Some (_,u) => Some (get_reg S64 r u)
        | None => None end in
      seen 26 RAX = Some 8192 /\ seen 30 RAX = Some 8195 /\ seen 31 R10 = Some 18 /\
      address = 16384 /\ get_reg S64 RAX t = 0 /\ get_reg S64 RDX t = 18 /\
      read_at S64 (bytes t) 8192 = 305419896
  | _ => False
  end.

Example byte_returns hs : byte_executes hs emitted_byte_code.
Proof. vm_compute. repeat split. Qed.

(** ## From source to the returned byte

    Neither the compiler result nor the execution requires a
    hypothesis about which proof the optimizer chose. We
    recover the original pointer at 8192 and permission to
    read one byte at 8195. The IR binds 18 and the generated
    function returns it to its caller. *)

Example compiled_reused_byte hs :
  exists ps outputs pl code,
    compile_allocated_checks CMCombined unchecked_byte = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [code] /\
    final_module CMCombined unchecked_byte = Some byte_module /\
    lower_function byte_symbols checked_byte = Some pl /\
    function_code_allocated byte_symbols checked_byte pl = Some code /\
    mreachable byte_ge (byte_start,16384) (pending_byte,16384) /\
    pending_check (b_insts byte_block) 1 = None /\
    lookup (TAtom "chk0") (fr_env (c_frame pending_byte)) = Some (half_pointer 8192) /\
    value_x byte_ge (fr_env (c_frame pending_byte)) P (Tmp (TAtom "p")) =
      Some (half_pointer 8192) /\
    access_res written 8195 (Obj (global_id 8192)) 1 Read 1 = Some ok /\
    reuse_evidence written (mkPtr 8192 (Obj (global_id 8192))) load_byte (TAtom "chk0") /\
    reuse_plan_at pl byte_block load_byte (TAtom "chk0") (Tmp (TAtom "p")) /\
    reused_lines checked_byte pl code byte_block load_byte (TAtom "chk0") (Tmp (TAtom "p")) /\
    step byte_ge pending_byte = Next loaded_byte /\
    step byte_ge loaded_byte = Done (Ret (WInt 18)) /\
    byte_executes hs code /\
    exists eb rc pre post,
      In eb (allocated_blocks pl) /\ eb_label eb = TAtom "next" /\
      In chosen_load (eb_insts eb) /\ accepted_homes checked_byte pl rc /\
      code = pre ++ reinst_lines rc (TAtom "next") chosen_load ++ post.
Proof.
  destruct byte_piece as (ps & outputs & pl & code & Entry & All & First & Final &
    Valid & Lower & Emit).
  destruct (byte_authority Valid) as (v & [Found [Pointer Permit]] & Evidence & Plan & Lines).
  specialize (Lines pl code Lower Emit).
  destruct (identify_operand pl code v Lower Lines) as [-> Selection].
  exists ps,outputs,pl,code.
  split; [exact Entry|]. split; [exact All|]. split; [exact First|]. split; [exact Final|].
  split; [exact Lower|]. split; [exact Emit|]. split; [exact reached_byte|].
  split; [reflexivity|]. split; [exact Found|]. split; [exact Pointer|].
  split; [exact Permit|]. split; [exact Evidence|]. split; [exact (Plan pl Lower)|].
  split; [exact Lines|]. split; [exact reads_eighteen|]. split; [reflexivity|].
  split; [|exact Selection].
  rewrite (concrete_piece pl code Lower Emit). exact (byte_returns hs).
Qed.
