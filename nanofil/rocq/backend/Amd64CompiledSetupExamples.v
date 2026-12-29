(** The function tries to read memory twice. Before the second
    read, the machine takes the address from R10 and its [[lower]]
    bound from the stack frame. It checks the remaining bound
    and either reads the object's first word or skips the load.

    We follow IR executions in the interpreter's runtime, which never
    reuses an address. The [GIMSO] theorem in Gimso.v allows the heap
    allocator to reuse addresses. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Walk Runtime Chain.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout Regs Checks Compile Amd64Word
  Amd64Memory Amd64Machine Amd64Frame Amd64Checks Amd64Flow Amd64IR Amd64Access
  Amd64Guarded Amd64AllocatedHome Amd64AllocatedLoad Amd64SelectedAccess
  Amd64Survives Amd64FlightGuard Amd64Compiled Amd64CompiledSetup
  Amd64HalfReachExamples Amd64GimsoExamples Amd64CompiledExamples.
Import CompiledIR ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The first load leaves different values in R11, but the
    second load needs neither value. It uses only the original
    pointer and its root. *)
Definition reads_machine (inside : bool) :=
  set_reg S64 R11 (if inside then 95 else 37) (half_state inside).

Local Lemma ready_home inside : Amd64HalfReachExamples.after_first inside (reads_machine inside).
Proof. destruct inside; repeat split. Qed.

Local Lemma allocated_reads pl rc :
  lower_function (module_symbols reads_module) checked_reads = Some pl ->
  context_selection (module_symbols reads_module) checked_reads pl rc -> back_layout rc.
Proof.
  assert (Layout : match lower_function (module_symbols reads_module) checked_reads with
    | Some plan => Amd64HalfReachExamples.computed_layout checked_reads plan
    | None => False end) by (vm_compute; repeat split).
  intro Lower. rewrite Lower in Layout.
  exact (Amd64HalfReachExamples.built_layout (module_symbols reads_module)
    checked_reads pl rc Layout).
Qed.

Definition emitted_move rc index :=
  rraw_access rc (TAtom "entry") index
    (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "p")))).

(** Only the successful path needs a readable payload. The
    other path leaves R10 untouched and skips the load. *)
Local Lemma finish_read inside rt hs rc index prefix :
  let failure := failure_label_aligned (rc_cx rc) 8 Read 1 in
  let u := reads_machine inside in
  let move := emitted_move rc index in
  back_layout rc ->
  guarded rt hs u prefix move failure half_memory (back_address inside) 8192
    (Obj (Oid 8192 O)) 8 Read 1 (Validate.XLoad LdL) Read ->
  exists t,
    run_flow rt hs (prefix ++ move) u =
      Some ((if inside then None else Some failure),t,[]) /\
    bytes t = half_bytes /\ mapped t = half_map /\
    get_reg S64 R10 t = (if inside then 37 else 8184) /\
    get_reg S64 R11 t = (if inside then 95 else 37).
Proof.
  intros failure u move [_ [_ [_ [_ [_ [Dest _]]]]]]
    [t [[Map Keep] [Bytes [Address [_ Guard]]]]].
  destruct inside.
  - destruct Guard as [_ [_ Continue]].
    change (get_reg S64 RAX t = 8192) in Address.
    assert (Mapped : Amd64Step.accessible S64 (get_reg S64 RAX t) t = true).
    { unfold Amd64Step.accessible. rewrite Address, Map. reflexivity. }
    pose proof (Amd64AllocatedLoad.direct_load rc (advance hs prefix)
      (TAtom "y") LdL L S64 HR10 t eq_refl Dest Mapped) as Load.
    cbv zeta in Load. rewrite Address, Bytes in Load.
    change (run_check (advance hs prefix) move t =
      Some (None,set_reg S64 R10 37 t)) in Load.
    exists (set_reg S64 R10 37 t). split.
    + rewrite Continue. exact (checked_flow _ _ _ _ _ Load).
    + split; [exact Bytes|]. split; [exact Map|]. split; [reflexivity|].
      change (wrap S64 (regs t R11) = 95).
      rewrite Keep by (intro H; discriminate H). reflexivity.
  - destruct Guard as [_ [_ Jump]]. exists t.
    split; [exact Jump|]. split; [exact Bytes|]. split; [exact Map|].
    split; unfold get_reg; rewrite Keep by (intro H; discriminate H); reflexivity.
Qed.

Definition reads_result (inside : bool) :=
  if inside then
    Next (at_code (reads_pending true) (TAtom "entry") [] (JRet (Tmp (TAtom "y")))
      (put (TAtom "y") (WInt 37)
        (put (TAtom "chk1") (half_pointer 8192) (reads_env true))) half_memory)
  else Done (Trap OutOfBounds).

Local Opaque lower_function function_code_allocated.

(** The two runs reach the same half check in the final IR.
    On a successful check, the native load overwrites the
    pointer in R10 with the value 37. When the check fails,
    the processor branches with the address 8184 still in R10. *)
Example generated_load (inside : bool) rt hs :
  exists ps outputs code pre setup post rc t,
    let prefix := setup ++ guard_lines (rc_cx rc) (Some Lower) 8 Read 1 in
    let lines := prefix ++ back_move in
    let failure := failure_label_aligned (rc_cx rc) 8 Read 1 in
    compile_allocated_checks CMCombined unchecked_reads = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [code] /\
    code = pre ++ lines ++ post /\
    mreachable reads_ge (reads_start inside,16384) (reads_pending inside,16384) /\
    two_steps reads_ge (reads_pending inside) = reads_result inside /\
    run_flow rt hs lines (reads_machine inside) =
      Some ((if inside then None else Some failure),t,[]) /\
    bytes t = half_bytes /\ mapped t = half_map /\
    get_reg S64 R10 t = (if inside then 37 else 8184) /\
    get_reg S64 R11 t = (if inside then 95 else 37).
Proof.
  destruct combined_reads as (ps & outputs & Build & All & Expected & _ & _).
  destruct (compiled_guards_and_setup _ _ _ _ (or_introl Build) All)
    as (md & Final & _ & _ & _ & Setup).
  rewrite Expected in Final. injection Final as <-.
  pose proof (Amd64CompiledExamples.reads_reached inside) as Reached.
  destruct (Setup [] checked_reads [half_pointer (back_address inside)] (reads_initial inside)
    half_memory 1 16384 (reads_pending inside) 16384
    (or_introl eq_refl) eq_refl half_memory_ready Reached
    (TAtom "entry") [] (JRet (Tmp (TAtom "y"))) (TAtom "p")
    (TAtom "chk1") (TAtom "chk0") (Some Lower) 8 Read 1 reads_raw (Validate.XLoad LdL)
    Read eq_refl eq_refl eq_refl eq_refl)
    as (index & pl & code & ac & b & Item & Output & Lowered & _ & Select & _ & Label & Site).
  destruct index as [|[|index]]; try discriminate Item.
  change (Some (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "p")))) = Some ac) in Select.
  injection Select as <-.
  destruct Site as (pb & ei & rc & pre & post & _ & _ & _ & _ &
    Choice & Context & _ & Lines & _ & setup & i & Split & Execute).
  assert (Half : Some Lower <> None) by (intro H; discriminate H).
  destruct (separate_choice _ _ (TAtom "p") (Some Lower) 8 Read 1
    (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "p")))) ei
    eq_refl (or_introl Half) Choice) as [idx ->].
  pose proof (allocated_reads pl rc Lowered Context) as Layout.
  destruct (Amd64HalfReachExamples.back_inputs inside (reads_machine inside) rc
    (ready_home inside) Layout) as [Enc [Frame [Ptr _]]].
  assert (Input : guard_input (set_reg S64 RCX 8192 (reads_machine inside)) half_memory 8192 (Obj (Oid 8192 O))).
  { apply (GuardObject _ _ (Oid 8192 O) (mkRegion (Oid 8192 O) 8208 Heap Live) false); [|reflexivity].
    constructor; try reflexivity; [cbn [addr]; lia|intro H; discriminate H]. }
  destruct (Execute rt hs (reads_machine inside) (back_address inside) 8192 (Obj (Oid 8192 O))
    eq_refl Enc Frame Ptr Input) as [Native IR].
  destruct (finish_read inside rt hs rc (decimal i)
    (setup ++ guard_lines (rc_cx rc) (Some Lower) 8 Read 1) Layout Native)
    as (t & Run & Result).
  destruct Layout as [_ [_ [_ [_ [_ [Home _]]]]]].
  assert (Move : emitted_move rc (decimal i) = back_move).
  { unfold emitted_move. cbn [rraw_access rraw_load EmitOps.load_op].
    rewrite Home. reflexivity. }
  rewrite Move in Run.
  exists ps,outputs,code,pre,setup,post,rc,t.
  split; [exact Build|]. split; [exact All|]. split; [exact Output|].
  split; [rewrite Split in Lines; rewrite <- Move; exact Lines|].
  split; [exact Reached|].
  assert (Check : step reads_ge (reads_pending inside) = reads_next inside)
    by (destruct inside; exact IR).
  split; [unfold two_steps; rewrite Check; destruct inside; reflexivity|].
  exact (conj Run Result).
Qed.
