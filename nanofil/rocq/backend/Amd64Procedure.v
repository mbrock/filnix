(** We follow the instructions of an AMD64 procedure from
    its entry label to a return or a failure handler. This
    runner covers forward branches and the stack operations
    used by the examples. Each result records the lines
    that ran and the state after each instruction.

    A call to the access reporter records the state just before
    the call would push a return address. A stack alarm records
    the state at the jump. We do not execute either handler.
    For other calls through the procedure linkage table the
    runtime model maps the named helper and its input state
    to the state after return. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Procedure boundaries

    The stack pointer addresses the caller's return address
    on entry. The prologue saves the old frame pointer one
    word below it. The epilogue reads both words, checking
    the mapping on every stack access. *)

Inductive procedure_exit :=
| Returned (address : Z)
| AccessFailure
| StackOverflow.

Inductive procedure_action :=
| Continue (target : option string)
| Stop (reason : procedure_exit).

(** A local data getter reads two words at a linked
    symbol. The assembly names the symbol itself or
    the symbol plus eight. The linker supplies the
    address, and the runner checks the entire read. *)

Definition linked_word (rt : linkage) (name : string) (d : Z) :=
  match symbol_address rt name with
  | Some base =>
      if (0 <=? base) && (0 <=? d) && (base + d + 8 <=? size_modulus S64)
      then Some (base + d) else None
  | None => None
  end.

Definition rip_word (rt : linkage) (e : expr) :=
  match e with
  | ELit (LSym name) => linked_word rt name 0
  | EAdd (ELit (LSym name)) (ELit (LInt 8)) => linked_word rt name 8
  | _ => None
  end.

Definition procedure_step (rt : linkage) (h : havoc) (l : line) (s : machine)
    : option (procedure_action * machine) :=
  match l with
  | Ins "push" (Some "q") [OReg "rbp"] =>
      let sp := wrap S64 (get_reg S64 RSP s - 8) in
      if accessible S64 sp s then
        let saved := write_at S64 (bytes s) sp (get_reg S64 RBP s) in
        Some (Continue None, set_reg S64 RSP sp (set_bytes saved s))
      else None
  | Ins "push" (Some "q") [OReg "rbx"] =>
      let sp := wrap S64 (get_reg S64 RSP s - 8) in
      if accessible S64 sp s then
        let saved := write_at S64 (bytes s) sp (get_reg S64 RBX s) in
        Some (Continue None, set_reg S64 RSP sp (set_bytes saved s))
      else None
  | Ins "pop" (Some "q") [OReg "rbx"] =>
      let sp := get_reg S64 RSP s in
      if accessible S64 sp s then
        let saved := read_at S64 (bytes s) sp in
        Some (Continue None, set_reg S64 RSP (sp + 8) (set_reg S64 RBX saved s))
      else None
  | Ins "lea" (Some "q") [ORip (EAdd (ELit (LSym name)) (ELit (LInt 16))); OReg "rax"] =>
      match symbol_address rt name with
      | Some header => Some (Continue None, set_reg S64 RAX (header + 16) s)
      | None => None
      end
  | Ins "leave" None [] =>
      let bp := get_reg S64 RBP s in
      if accessible S64 bp s then
        let saved := read_at S64 (bytes s) bp in
        Some (Continue None, set_reg S64 RSP (bp + 8) (set_reg S64 RBP saved s))
      else None
  | Ins "ret" None [] =>
      let sp := get_reg S64 RSP s in
      if accessible S64 sp s then
        Some (Stop (Returned (read_at S64 (bytes s) sp)), set_reg S64 RSP (sp + 8) s)
      else None
  | Ins "mov" (Some "q") [ORip e; OReg dst] =>
      match rip_word rt e, sized_register S64 (reg dst) with
      | Some p, Some r =>
          if accessible S64 p s then
            Some (Continue None, set_reg S64 r (read_at S64 (bytes s) p) s)
          else None
      | _, _ => None
      end
  | Ins "cmp" (Some "q") [OReg src; OMem d b] =>
      match sized_register S64 (reg src), memory_operand (OMem d b) with
      | Some r, Some a =>
          let p := effective_address a s in
          if accessible S64 p s then
            let lhs := read_at S64 (bytes s) p in
            let rhs := get_reg S64 r s in
            Some (Continue None, set_flags h (binary_flags BCmp S64 lhs rhs) s)
          else None
      | _, _ => None
      end
  | Ins "jae" None [OPlt (LSym name)] =>
      if String.eqb name "filc_stack_overflow_failure" then
        Some ((if condition_holds CondAE (flags s) then Stop StackOverflow else Continue None), s)
      else None
  | Ins "call" None [OPlt (LSym name)] =>
      if String.eqb name "filc_optimized_access_check_fail"
      then Some (Stop AccessFailure, s)
      else option_map (fun t => (Continue None,t)) (call_helper rt name s)
  | _ =>
      match flow_step rt h l s with
      | Some (dst,t,[]) => Some (Continue dst,t)
      | _ => None
      end
  end.

(** The access reporter always stops the run. Every other
    direct PLT call needs a return state from the runtime model. *)
Lemma procedure_helper rt h name s :
  name <> "filc_optimized_access_check_fail" ->
  procedure_step rt h (ins0 "call" [plt name]) s =
    option_map (fun t => (Continue None,t)) (call_helper rt name s).
Proof.
  intro Other. cbn [procedure_step ins0 plt].
  now rewrite (proj2 (String.eqb_neq _ _) Other).
Qed.

(** ## Forward execution

    Each trace index counts lines from zero in the full
    assembly piece, including directives and labels. Only
    instructions that execute contribute states to the trace.
    A missing label, an unsupported instruction or a memory
    fault gives no result. *)

Definition procedure_trace := list (Z * machine).
Definition procedure_result := option (procedure_exit * machine * procedure_trace).

Local Definition record_instruction l i t (result : procedure_result) : procedure_result :=
  match l, result with
  | Ins _ _ _, Some (why,final,trace) => Some (why,final,(i,t) :: trace)
  | _, _ => result
  end.

Fixpoint run_from (rt : linkage) (hs : nat -> havoc) (ls : list line)
    (i : Z) (target : option string) (s : machine) : procedure_result :=
  match ls with
  | [] => None
  | l :: rest =>
      let next := run_from rt (fun k => hs (S k)) rest (i+1) in
      match target with
      | Some label => next (seek label l) s
      | None =>
          match procedure_step rt (hs O) l s with
          | Some (Continue dst,t) => record_instruction l i t (next dst t)
          | Some (Stop why,t) => Some (why,t,[(i,t)])
          | None => None
          end
      end
  end.

Definition run_procedure rt hs entry ls s :=
  run_from rt hs ls 0 (Some entry) s.

(** ## Reading a trace

    Each event identifies a real instruction in the original
    list. The poststate comes from a successful step of that
    instruction with the flag choices for that line. This also
    holds when a branch skips several intervening lines. *)

Definition instruction_event rt hs ls start i t :=
  exists k op suffix args input action,
    i = start + Z.of_nat k /\ nth_error ls k = Some (Ins op suffix args) /\
    procedure_step rt (hs k) (Ins op suffix args) input = Some (action,t).

Local Lemma event_after rt hs l ls start i t :
  instruction_event rt (fun k => hs (S k)) ls (start + 1) i t ->
  instruction_event rt hs (l :: ls) start i t.
Proof.
  intros (k & op & suffix & args & input & action & Index & At & Step).
  exists (S k), op, suffix, args, input, action. rewrite Nat2Z.inj_succ.
  split; [lia|now split].
Qed.

Local Lemma event_source rt hs ls start target s why final trace i t :
  run_from rt hs ls start target s = Some (why,final,trace) ->
  In (i,t) trace -> instruction_event rt hs ls start i t.
Proof.
  revert hs start target s trace. induction ls as [|l ls IH]; [discriminate|].
  intros hs start target s trace. cbn [run_from].
  destruct target as [dst|].
  { intros Run Event. apply event_after. eapply IH; eassumption. }
  destruct l as [[|label]|m|op suffix args|d]; [discriminate| |discriminate| |discriminate].
  - intros Run Event. apply event_after.
    exact (IH _ _ None s _ Run Event).
  - destruct (procedure_step rt (hs O) (Ins op suffix args) s)
      as [[[dst|exit] u]|] eqn:Step; [| |discriminate].
    + destruct (run_from _ _ _ _ _ _) as [[[reason v] tail]|] eqn:Rest; [|discriminate].
      intros Run. injection Run as -> -> <-. intros [Here|Later].
      * injection Here as <- <-. exists O, op, suffix, args, s, (Continue dst).
        rewrite Z.add_0_r. exact (conj eq_refl (conj eq_refl Step)).
      * apply event_after. eapply IH; eassumption.
    + intros Run. injection Run as _ _ <-. intros [Here|[]].
      injection Here as <- <-. exists O, op, suffix, args, s, (Stop exit).
      rewrite Z.add_0_r. exact (conj eq_refl (conj eq_refl Step)).
Qed.

Theorem procedure_event rt hs entry ls s why final trace i t :
  run_procedure rt hs entry ls s = Some (why,final,trace) ->
  In (i,t) trace ->
  exists op suffix args input action,
    nth_error ls (Z.to_nat i) = Some (Ins op suffix args) /\
    procedure_step rt (hs (Z.to_nat i)) (Ins op suffix args) input = Some (action,t).
Proof.
  intros Run Event.
  destruct (event_source _ _ _ _ _ _ _ _ _ _ _ Run Event)
    as (k & op & suffix & args & input & action & -> & At & Step).
  rewrite Z.add_0_l, Nat2Z.id. exists op, suffix, args, input, action. now split.
Qed.

(** A successful return consumes both stack words and leaves
    the rest of the procedure unexecuted. If either word is
    inaccessible the runner has no result. *)
Lemma leave_and_return rt hs rest i s :
  let bp := get_reg S64 RBP s in
  let slot := wrap S64 (bp + 8) in
  let saved := read_at S64 (bytes s) bp in
  let caller := read_at S64 (bytes s) slot in
  let u := set_reg S64 RSP (bp + 8) (set_reg S64 RBP saved s) in
  let t := set_reg S64 RSP (slot + 8) u in
  run_from rt hs (ins0 "leave" [] :: ins0 "ret" [] :: rest) i None s =
    if accessible S64 bp s && accessible S64 slot s
    then Some (Returned caller,t,[(i,u);(i+1,t)]) else None.
Proof.
  intros bp slot saved caller u t.
  assert (SP : get_reg S64 RSP u = slot)
    by (unfold u; now rewrite get_set_reg_same by reflexivity).
  cbn [run_from procedure_step ins0]. fold bp.
  destruct (accessible S64 bp s); [|reflexivity]. fold saved u. rewrite SP.
  change (accessible S64 slot u) with (accessible S64 slot s).
  destruct (accessible S64 slot s); reflexivity.
Qed.
