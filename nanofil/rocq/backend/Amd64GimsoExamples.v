(** These examples locate a [[half_check|half check]] in the
    allocated function. We enter its guard with the two pointer
    words in registers. A valid address reaches the load. An
    address in the object's header must branch away even though
    the machine could read those bytes. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Layout Abi EmitInst Emit Regs Amd64Word
  Amd64Machine Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64AllocatedExamples
  Amd64Guarded Amd64Gimso Amd64HalfReachExamples.
Import HalfIR ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The guard in the compiled function

    The earlier access read from the argument plus eight.
    Its success established the upper bound. The remaining
    instructions test the lower bound, the free bit and the
    address alignment. *)

Definition back_guard := guard_lines (rc_cx read_context) (Some Lower) 8 Read 8.
Definition back_move := [ins "mov" "q" [mem 0 "rax"; reg "r10"]].
Definition back_registers inside :=
  set_reg S64 RAX (back_address inside) (set_reg S64 RCX 8192 (half_state inside)).

Local Lemma guard_target cx :
  failure_label_aligned cx 8 Read 8 = half_failure ->
  guard_lines cx (Some Lower) 8 Read 8 = back_guard.
Proof.
  unfold failure_label_aligned, guard_lines. cbn [aligned_check heap_check].
  intro Target. rewrite Target. reflexivity.
Qed.

Local Lemma header_input inside :
  guard_input (back_registers inside) half_memory 8192 (Obj (global_id 8192)).
Proof.
  apply (GuardObject _ _ (global_id 8192) (mkRegion (global_id 8192) 8208 Heap Live) false); [|reflexivity].
  constructor; try reflexivity; try discriminate; cbn [addr global_id]; lia.
Qed.

Definition after_guard (inside : bool) :=
  if inside then
    Next (at_code (half_pending true) (TAtom "entry")
      [Let (TAtom "y") L (RawLoad LdL 0) [Tmp (TAtom "r")]] (JRet (Tmp (TAtom "y")))
      (put (TAtom "r") (half_pointer 8192) (half_env true)) half_memory)
  else Done (Trap OutOfBounds).

Local Opaque lower_function function_code_allocated.

Lemma read_back_guard inside rt hs :
  (exists pre post, allocated_function read_back =
    Some (pre ++ back_guard ++ back_move ++ post)) /\
  step half_ge (half_pending inside) = after_guard inside /\
  guarded rt hs (back_registers inside) back_guard back_move half_failure
    half_memory (back_address inside) 8192 (Obj (global_id 8192)) 8 Read 8 (Validate.XLoad LdL) Read.
Proof.
  destruct (proj2 (proj2 read_back_compiled)) as [start [finish Emit]].
  pose proof Emit as Compiled.
  unfold allocated_function in Emit. cbv zeta in Emit. fold half_module half_symbols in Emit.
  destruct (lower_function half_symbols read_back) as [pl|] eqn:Lowered; [|discriminate Emit].
  pose proof (reached_guard half_module [] read_back
    [half_pointer (back_address inside)] (half_initial inside) half_memory 1 16384
    (half_pending inside) 16384 (TAtom "entry") [] (JRet (Tmp (TAtom "y")))
    (TAtom "p") (TAtom "r") (TAtom "q") (Some Lower) 8 Read 8
    (Let (TAtom "y") L (RawLoad LdL 0) [Tmp (TAtom "r")]) (Validate.XLoad LdL) Read
    half_symbols pl (start ++ next_lines ++ back_lines ++ finish)
    (proj1 read_back_compiled) (or_introl eq_refl) eq_refl
    half_memory_ready (back_reached inside) eq_refl eq_refl eq_refl Lowered Emit) as Site.
  destruct Site as (ac & Select & b & _ & _ & pb & ei & rc & pre & post & _ & _ & _ & _ &
    _ & Context & _ & Code & setup & i & Lines & Run).
  change (Some (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "p")))) = Some ac) in Select.
  injection Select as <-.
  destruct (read_back_layout pl rc Lowered Context) as [_ [_ [_ [_ [Fail [Home _]]]]]].
  assert (Move : rraw_access rc (TAtom "entry") (decimal i)
    (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "p")))) = back_move).
  { cbn [rraw_access rraw_load EmitOps.load_op]. rewrite Home. reflexivity. }
  cbv zeta in Lines, Run. rewrite (guard_target _ Fail), Move in Lines, Run.
  rewrite Fail in Run.
  split.
  - exists (pre ++ setup), post. rewrite Lines in Code. rewrite Code in Compiled.
    rewrite <- !app_assoc in Compiled |- *. exact Compiled.
  - assert (Address : get_reg S64 RAX (back_registers inside) = back_address inside)
      by (destruct inside; reflexivity).
    destruct (Run rt hs (back_registers inside) (back_address inside) 8192 (Obj (global_id 8192))
      eq_refl Address eq_refl (header_input inside)) as [Guard IR].
    split; [destruct inside; exact IR|exact Guard].
Qed.

(** ## Which instructions can execute

    A successful check must authorize the operand at the
    address held in RAX. On the other path even replacing
    the load by a helper call cannot produce a call event. *)

Example guard_permits_load rt hs :
  step half_ge (half_pending true) = after_guard true /\
  exists u,
    run_flow rt hs back_guard (back_registers true) = Some (None,u,[]) /\
    get_reg S64 RAX u = 8192 /\ get_reg S64 RCX u = 8192 /\
    authorized half_memory (Obj (global_id 8192)) (Validate.XLoad LdL) Read u /\
    run_flow rt hs (back_guard ++ back_move) (back_registers true) =
      run_flow rt (advance hs back_guard) back_move u.
Proof.
  destruct (read_back_guard true rt hs) as [_ [Step Guard]].
  split; [exact Step|].
  pose proof Guard as Run. destruct Run as [u [_ [_ [_ [_ [Pass [_ Continue]]]]]]].
  destruct (fallthrough_authorized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Guard Pass)
    as [_ [Address [Base [_ Permission]]]].
  exists u. exact (conj Pass (conj Address (conj Base (conj Permission Continue)))).
Qed.

Example guard_denies_header rt hs :
  step half_ge (half_pending false) = Done (Trap OutOfBounds) /\
  exists u, bytes u = half_bytes /\ scratch_only (back_registers false) u /\
    run_flow rt hs (back_guard ++ back_move) (back_registers false) =
      Some (Some half_failure,u,[]) /\
    forall helper,
      run_flow rt hs (back_guard ++ [ins0 "call" [OPlt (LSym helper)]])
        (back_registers false) = Some (Some half_failure,u,[]).
Proof.
  destruct (read_back_guard false rt hs) as [_ [Step Guard]].
  split; [exact Step|].
  assert (Denied : access_res half_memory 8184 (Obj (global_id 8192)) 8 Read 1 <> Some ok)
    by (intro H; discriminate H).
  destruct (denied_skips_access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Guard Denied)
    as [u [Bytes [Keep [Jump Skip]]]].
  exists u. split; [exact Bytes|]. split; [exact Keep|]. split; [exact Jump|].
  intro helper. apply Skip. reflexivity.
Qed.

(** Removing the comparison and its branch leaves the free
    bit and alignment tests. Both pass for the aligned address
    in the header. The altered code reads zero and overwrites
    R10, even though the interpreter traps. *)
Definition guard_without_lower := skipn 2 back_guard.

Example missing_lower_reads_header hs :
  access_res half_memory 8184 (Obj (global_id 8192)) 8 Read 1 = Some (RTrap OutOfBounds) /\
  match run_flow no_helpers hs (guard_without_lower ++ back_move) (back_registers false) with
  | Some (None,t,[]) => get_reg S64 R10 t = 0 /\ get_reg S64 RAX t = 8184
  | _ => False
  end.
Proof. split; [reflexivity|]. vm_compute. split; reflexivity. Qed.

Example missing_lower_rejected hs :
  ~ guarded no_helpers hs (back_registers false) guard_without_lower back_move half_failure
      half_memory 8184 8192 (Obj (global_id 8192)) 8 Read 8 (Validate.XLoad LdL) Read.
Proof.
  intro Guard. destruct (missing_lower_reads_header hs) as [Trap Wrong].
  assert (Denied : access_res half_memory 8184 (Obj (global_id 8192)) 8 Read 1 <> Some ok).
  { rewrite Trap. discriminate. }
  destruct (denied_skips_access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Guard Denied)
    as [u [_ [_ [Jump _]]]].
  now rewrite Jump in Wrong.
Qed.
