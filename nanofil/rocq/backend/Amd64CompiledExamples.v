(** The source reads memory twice without checking either address.
    Where does the compiler put the second check? We run all the
    check passes together, follow the IR to the second load's
    [[half_check|half check]] and find its guard in the assembly.

    We follow IR executions in the interpreter's runtime, which never
    reuses an address. The [GIMSO] theorem in Gimso.v allows the heap
    allocator to reuse addresses. *)

From Stdlib Require Import String List ZArith Bool Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Walk Runtime Chain.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile PizlonateEvidenceProof
  Amd64Word Amd64Machine Amd64Checks Amd64Flow Amd64IR Amd64Access Amd64Guarded
  Amd64Gimso Amd64Compiled Amd64HalfReachExamples Amd64GimsoExamples.
From Backend Require PizlonateProof.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition unchecked_reads :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "read_back") (TAtom "export") (RClass L) [(P,TAtom "p")]
      [mkUBlock (TAtom "entry") []
        [UCore (Let (TAtom "x") P Add [Tmp (TAtom "p"); Const 8]);
         ULoad (TAtom "v") L LdL (Tmp (TAtom "x"));
         ULoad (TAtom "y") L LdL (Tmp (TAtom "p"))]
        (JRet (Tmp (TAtom "y")))])].

Module CompiledIR.
Import IRNotation.

Definition checked_reads :=
  ir_fn{ "export" "read_back"(P %"p") -> (RClass L) {
    @"entry":
      %"x" = %"p" +p #8;
      %"chk0" : A = (Check 0 8 Read 1) %"x";
      %"v" : L = (RawLoad LdL 0) %"chk0";
      %"chk1" : A = (HalfCheck Lower 0 8 Read 1) %"chk0", %"p";
      %"y" : L = (RawLoad LdL 0) %"chk1"
      => ret %"y"
  } }.

End CompiledIR.
Import CompiledIR.

(** ## Both compiler entry points

    The two loads make the first module a Fil-C module. The
    compiler for C also accepts the second module, which
    computes an integer sum without any pointers. *)

Local Definition complete result :=
  match result with
  | Pieces ps => match force_pieces ps with Some _ => True | None => False end
  | _ => False
  end.

Local Lemma complete_pieces result :
  complete result ->
  exists ps outputs, result = Pieces ps /\ force_pieces ps = Some outputs.
Proof.
  destruct result as [| |ps]; try contradiction. unfold complete.
  destruct (force_pieces ps) as [outputs|] eqn:All; [|contradiction].
  intros _. exists ps,outputs. now split.
Qed.

Definition reads_module := [IFunc checked_reads].
Definition reads_ge := mkGenv reads_module [] InterpRuntime.free.

Example combined_reads :
  exists ps outputs,
    compile_allocated_checks CMCombined unchecked_reads = Pieces ps /\
    force_pieces ps = Some outputs /\ final_module CMCombined unchecked_reads = Some reads_module /\
    Validate.valid reads_module = Some true /\ safe_runs reads_module outputs.
Proof.
  assert (Build : complete (compile_allocated_checks CMCombined unchecked_reads))
    by (vm_compute; exact I).
  destruct (complete_pieces _ Build) as [ps [outputs [Entry All]]].
  destruct (compiled_guards _ _ _ _ (or_introl Entry) All) as [md [Final [Valid [_ Safe]]]].
  assert (Expected : final_module CMCombined unchecked_reads = Some reads_module)
    by (vm_compute; reflexivity).
  rewrite Expected in Final. injection Final as <-.
  exists ps,outputs. exact (conj Entry (conj All (conj Expected (conj Valid Safe)))).
Qed.

Example plain_sum :
  let source := PizlonateProof.example_plain_module in
  compile_allocated_checks CMCombined source = Outside "a plain module" /\
  exists ps outputs md,
    cc_allocated_checks CMCombined source = Pieces ps /\ force_pieces ps = Some outputs /\
    final_module CMCombined source = Some md /\ Validate.module_checked md = false /\
    safe_runs md outputs.
Proof.
  intro source. split; [vm_compute; reflexivity|].
  assert (Build : complete (cc_allocated_checks CMCombined source)) by (vm_compute; exact I).
  destruct (complete_pieces _ Build) as [ps [outputs [Entry All]]].
  destruct (compiled_guards _ _ _ _ (or_intror Entry) All) as [md [Final [_ [_ Safe]]]].
  exists ps,outputs,md. split; [exact Entry|]. split; [exact All|].
  split; [exact Final|]. split; [|exact Safe].
  assert (Expected : final_module CMCombined source = Some [IFunc PizlonateProof.example_plain_func])
    by (vm_compute; reflexivity).
  rewrite Expected in Final. injection Final as <-. reflexivity.
Qed.

(** ## The guard in the first piece

    Adding eight gives a valid address in both runs. The
    original address can still lie before the object. The first
    check lets the compiler omit the upper comparison, while
    the lower comparison distinguishes these two inputs. *)

Definition reads_initial inside :=
  Semantics.mkFrame checked_reads (half_input inside) [] None (Enter (TAtom "entry") None).
Definition reads_start inside := mkConfig (reads_initial inside) [] half_memory 1.
Definition reads_env inside :=
  let old := half_pointer (back_address inside + 8) in
  put (TAtom "v") (WInt (if inside then 95 else 37))
    (put (TAtom "chk0") old (put (TAtom "x") old (half_input inside))).
Definition reads_raw := Let (TAtom "y") L (RawLoad LdL 0) [Tmp (TAtom "chk1")].
Definition reads_test :=
  aligned_test (TAtom "p") (TAtom "chk1") (TAtom "chk0") (Some Lower) 8 Read 1.
Definition reads_pending inside :=
  at_code (mkConfig (reads_initial inside) [] half_memory 0) (TAtom "entry")
    [reads_test;reads_raw] (JRet (Tmp (TAtom "y"))) (reads_env inside) half_memory.

Local Lemma reads_reached inside :
  mreachable reads_ge (reads_start inside,16384) (reads_pending inside,16384).
Proof.
  destruct inside.
  all: do 3 (eapply rt_trans; [eapply rt_step, mstep_next; reflexivity|]).
  all: apply rt_step, mstep_next; vm_compute; reflexivity.
Qed.

Definition reads_next (inside : bool) :=
  if inside then
    Next (at_code (reads_pending true) (TAtom "entry") [reads_raw]
      (JRet (Tmp (TAtom "y")))
      (put (TAtom "chk1") (half_pointer 8192) (reads_env true)) half_memory)
  else Done (Trap OutOfBounds).

Definition reads_guarded inside rt hs outputs :=
  exists code pre post rc i,
    let cx := rc_cx rc in
    let guard := guard_lines cx (Some Lower) 8 Read 1 in
    let move := rraw_access rc (TAtom "entry") i
      (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "p")))) in
    nth_error outputs O = Some [code] /\ code = pre ++ guard ++ move ++ post /\
    guarded rt hs (back_registers inside) guard move (failure_label_aligned cx 8 Read 1)
      half_memory (back_address inside) 8192 (Obj (global_id 8192)) 8 Read 1 (Validate.XLoad LdL) Read.

Local Opaque lower_function function_code_allocated.

Example generated_guard inside rt hs :
  exists ps outputs,
    compile_allocated_checks CMCombined unchecked_reads = Pieces ps /\
    force_pieces ps = Some outputs /\
    mreachable reads_ge (reads_start inside,16384) (reads_pending inside,16384) /\
    step reads_ge (reads_pending inside) = reads_next inside /\
    reads_guarded inside rt hs outputs.
Proof.
  destruct combined_reads as (ps & outputs & Build & All & Final & Valid & Safe).
  exists ps,outputs. split; [exact Build|]. split; [exact All|].
  pose proof (reads_reached inside) as Reached. split; [exact Reached|].
  destruct (Safe [] checked_reads [half_pointer (back_address inside)] (reads_initial inside)
    half_memory 1 16384 (reads_pending inside) 16384
    (or_introl eq_refl) eq_refl half_memory_ready Reached) as [_ Guard].
  destruct (Guard (TAtom "entry") [] (JRet (Tmp (TAtom "y"))) (TAtom "p")
    (TAtom "chk1") (TAtom "chk0") (Some Lower) 8 Read 1 reads_raw (Validate.XLoad LdL)
    Read eq_refl eq_refl eq_refl eq_refl)
    as (index & pl & code & ac & Item & Output & _ & _ & Select & Site).
  destruct index as [|[|index]]; try discriminate Item.
  change (Some (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "p")))) = Some ac) in Select.
  injection Select as <-.
  destruct Site as (b & _ & _ & pb & ei & rc & pre & post & _ & _ & _ & _ &
    _ & _ & _ & Lines & setup & i & Split & Execute).
  assert (Address : get_reg S64 RAX (back_registers inside) = back_address inside)
    by (destruct inside; reflexivity).
  destruct (Execute rt hs (back_registers inside) (back_address inside) 8192 (Obj (global_id 8192))
    eq_refl Address eq_refl (Amd64GimsoExamples.header_input inside)) as [Native IR].
  split; [destruct inside; exact IR|].
  exists code, (pre ++ setup), post, rc, (Text.decimal i).
  split; [exact Output|]. split; [|exact Native].
  rewrite Split in Lines. rewrite <- !app_assoc in Lines |- *. exact Lines.
Qed.
