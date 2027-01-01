(** A pointer access can jump over several instructions and resume at
    a local label. For example, when an object has no [[aux]] array,
    the code skips the shadow load and supplies a null [[lower]].
    The access check can also jump out to the failure block.

    We follow forward jumps within one emitted instruction. A target
    that does not occur in the remaining lines is an exit. The result
    records that exit, the machine state and the calls to the runtime
    in execution order. Each call records the state just before it. *)

From Stdlib Require Import String Ascii ZArith List Bool Lia.
From Nanofil Require Memory.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Runtime calls and additional operands

    A linked program has addresses for external data and implementations
    of the runtime helpers. We take both as inputs so that a proof must
    state what it needs from a helper, including what survives a call. *)

(** A helper can stop the program instead of returning to the caller.
    A failed check records the lower word and, when available, the IR
    diagnosis. A missing diagnosis denotes a pointer to freed storage.

    The runtime also checks its own private state with assertions that
    say nothing about the program's pointers. We use [FailedAssertion]
    when one of these assertions stops the process. A library may
    reject a call before returning a result. Its contract explains
    which checks can produce [LibraryAbort]. *)
Inductive stop_reason := Exhausted | SizePanic | AlignmentPanic | BeginOverflow
| FailedCheck (lower : Z) (diagnostic : option Memory.reason) | CallbackExit
| FailedFreeGlobal (lower : Z) | FailedAssertion | LibraryAbort.

(** The file runner consults [helper_stop] only when [call_helper]
    has no successor. A missing contract supplies neither result. *)
Record linkage := mkResumingLinkage {
  symbol_address : string -> option Z;
  call_helper : string -> machine -> option machine;
  helper_stop : string -> machine -> option stop_reason;
  helper_resume : string -> machine -> option (Z * machine)
}.

(** A runtime without [longjmp] returns to its caller or stops. *)
Abbreviation mkLinkage a h s := (mkResumingLinkage a h s (fun _ _ => None)).

Definition no_stops (_ : string) (_ : machine) : option stop_reason := None.
Definition no_helpers := mkLinkage (fun _ => None) (fun _ _ => None) no_stops.
Definition calls := list (string * machine).
Definition flow_result := option (option string * machine * calls).

(** A register outside the scratch set survives a store's preparation
    if the helpers actually called preserve it. This condition is
    vacuous for a path that calls neither helper. *)
Definition saved_through (rt : linkage) (trace : calls) (s t : machine) :=
  forall g, g <> RAX -> g <> RDX -> g <> RSI -> g <> RDI ->
    (forall f call ret, In (f,call) trace -> call_helper rt f call = Some ret ->
                        regs ret g = regs call g) ->
    regs t g = regs s g.

Lemma saved_through_app rt first second s u t :
  saved_through rt first s u -> saved_through rt second u t ->
  saved_through rt (first ++ second) s t.
Proof.
  intros X Y g A D I J Keep. transitivity (regs u g).
  - apply Y; try assumption. intros f call ret InTrace H. apply (Keep f call ret); [apply in_or_app; now right|exact H].
  - apply X; try assumption. intros f call ret InTrace H. apply (Keep f call ret); [apply in_or_app; now left|exact H].
Qed.

(** An indexed operand adds a byte offset to a base. The processor
    cannot use the stack pointer as the index in this addressing mode. *)
Definition indexed_address (d : lit) (b i : string) (s : machine) : option Z :=
  match memory_operand (OMem d b), sized_register S64 (reg i) with
  | Some a, Some x =>
      if gpr_eqb x RSP then None
      else Some (wrap S64 (effective_address a s + get_reg S64 x s))
  | _, _ => None
  end.

(** The two moves through a shadow array check the mapping at the
    computed address. A load reads its index before it overwrites the
    destination, even when both names denote the same register. *)
Definition indexed_move (write : bool) (d : lit) (b i r : string) (s : machine)
    : flow_result :=
  match indexed_address d b i s, sized_register S64 (reg r) with
  | Some a, Some x =>
      if accessible S64 a s then
        let t := if write then set_bytes (write_at S64 (bytes s) a (get_reg S64 x s)) s
                 else set_reg S64 x (read_at S64 (bytes s) a) s in
        Some (None, t, [])
      else None
  | _, _ => None
  end.

(** An indexed [lea] computes a sum without reading the memory
    at that address. Adding or subtracting a spilled index reads
    eight bytes from the frame and updates the arithmetic flags. *)
Definition memory_arithmetic (op : binary) (h : havoc) (d : lit) (b r : string) (s : machine) : flow_result :=
  match memory_operand (OMem d b), sized_register S64 (reg r) with
  | Some a, Some x =>
      let p := effective_address a s in
      if accessible S64 p s then
        let lhs := get_reg S64 x s in
        let rhs := read_at S64 (bytes s) p in
        let t := set_reg S64 x (binary_value op S64 lhs rhs) s in
        Some (None, set_flags h (binary_flags op S64 lhs rhs) t, [])
      else None
  | _, _ => None
  end.

Definition memory_add := memory_arithmetic BAdd.

(** A comparison with a memory source subtracts the
    memory word from the register. It only updates
    flags. A narrow comparison reads exactly four
    bytes and preserves the high half of the register. *)
Definition memory_compare (z : size) (h : havoc) (d : lit) (b r : string) (s : machine) : flow_result :=
  match memory_operand (OMem d b), sized_register z (reg r) with
  | Some a, Some x =>
      let p := effective_address a s in
      if accessible z p s then
        let lhs := get_reg z x s in
        let rhs := read_at z (bytes s) p in
        Some (None, set_flags h (binary_flags BCmp z lhs rhs) s, [])
      else None
  | _, _ => None
  end.

(** The marking flag lives at a symbol whose address the code gets
    from the global offset table. A call to an atomic helper also
    records the address of the source location in the frame. *)
Definition symbolic_address (rt : linkage) (name dst : string) (s : machine)
    : flow_result :=
  match symbol_address rt name, sized_register S64 (reg dst) with
  | Some a, Some x => Some (None, set_reg S64 x a s, [])
  | _, _ => None
  end.

(** A move to memory can encode at most four immediate bytes.
    A quadword store sign-extends those bytes to eight. The shorter
    stores write the low bytes of the immediate directly. *)
Definition immediate_store (suffix : string) (n : Z) (d : lit) (b : string)
    (s : machine) : flow_result :=
  match suffix_size suffix, memory_operand (OMem d b) with
  | Some z, Some a =>
      let p := effective_address a s in
      if immediate_fits z n && accessible z p s then
        let v := match z with S64 => signed_at S32 n | _ => n end in
        Some (None, set_bytes (write_at z (bytes s) p v) s, [])
      else None
  | _, _ => None
  end.

(** A locked compare-and-exchange is one step in this sequential
    model. It compares the low part of the accumulator with the
    old memory value and sets flags as for a subtraction in that
    order. On success it writes the source and leaves the accumulator
    alone. On failure it loads the old value into the accumulator.
    The model observes the bytes after the instruction, so it cannot
    distinguish a write of the old bytes from leaving them in place. *)
Definition cmpxchg_state (h : havoc) (z : size) (a : Z) (src : gpr) (s : machine) :=
  let expected := get_reg z RAX s in
  let old := read_at z (bytes s) a in
  let t := if old =? expected
           then set_bytes (write_at z (bytes s) a (get_reg z src s)) s
           else set_reg z RAX old s in
  set_flags h (binary_flags BCmp z expected old) t.

Definition locked_exchange (h : havoc) (suffix r : string) (d : lit) (b : string)
    (s : machine) : flow_result :=
  match suffix_size suffix, memory_operand (OMem d b) with
  | Some z, Some addr =>
      match sized_register z (reg r) with
      | Some src =>
          let a := effective_address addr s in
          if accessible z a s then Some (None, cmpxchg_state h z a src s, []) else None
      | None => None
      end
  | _, _ => None
  end.

(** ## Extended precision transfers

    The emitted [fldt] and [fstpt] instructions move ten bytes
    between memory and the x87 stack. We model ordinary transfers
    of raw bits. Floating-point arithmetic, exceptions and tag
    handling lie outside these operations. *)

Definition x87_mapped p s := all_mapped 10 (mapped s) p.
Definition x87_room (stack : list Z) := Nat.ltb (List.length stack) 8.

(** A load needs one free entry. A store needs a top word and
    at most seven other entries. This also rejects an oversized
    initial stack supplied by a caller. *)
Definition x87_transfer (write : bool) p s :=
  if x87_mapped p s then
    if write then
      match x87 s with
      | word :: tail =>
          if x87_room tail then
            Some (set_x87 tail (set_bytes (write_bytes 10 (bytes s) p word) s))
          else None
      | [] => None
      end
    else if x87_room (x87 s) then
      Some (set_x87 (read_bytes 10 (bytes s) p :: x87 s) s)
    else None
  else None.

Definition x87_move (write : bool) (d : lit) (b : string) s :=
  match memory_operand (OMem d b) with
  | Some addr => x87_transfer write (effective_address addr s) s
  | None => None
  end.

(** These forms extend the straight-line and check instructions.
    An unknown line, a mismatched operand or an unmapped read or
    write stops the execution. *)
Definition extra_step (rt : linkage) (h : havoc) (l : line) (s : machine) : flow_result :=
  match l with
  | Label (LSym _) => Some (None, s, [])
  | Ins "jmp" None [OSym (ELit (LSym dst))] => Some (Some dst, s, [])
  | Ins "mov" (Some suffix) [OImm (ELit (LInt n)); OMem d b] =>
      immediate_store suffix n d b s
  | Ins "mov" (Some "q") [OMemIndex d b i; OReg r] => indexed_move false d b i r s
  | Ins "mov" (Some "q") [OReg r; OMemIndex d b i] => indexed_move true d b i r s
  | Ins "add" (Some "q") [OMem d b; OReg r] => memory_add h d b r s
  | Ins "sub" (Some "q") [OMem d b; OReg r] => memory_arithmetic BSub h d b r s
  | Ins "cmp" (Some "q") [OMem d b; OReg r] => memory_compare S64 h d b r s
  | Ins "cmp" (Some "l") [OMem d b; OReg r] => memory_compare S32 h d b r s
  | Ins "lea" (Some "q") [OMemIndex d b i; OReg r] =>
      match indexed_address d b i s, sized_register S64 (reg r) with
      | Some a, Some x => Some (None, set_reg S64 x a s, [])
      | _, _ => None
      end
  | Ins "lea" (Some "q") [OMem d b; OReg r] =>
      match memory_operand (OMem d b), sized_register S64 (reg r) with
      | Some a, Some x => Some (None, set_reg S64 x (effective_address a s) s, [])
      | _, _ => None
      end
  | Ins "lea" (Some "q") [ORip (ELit (LSym name)); OReg r]
  | Ins "mov" (Some "q") [OGotpcrel (LSym name); OReg r] => symbolic_address rt name r s
  | Ins "cmp" (Some "b") [OImm (ELit (LInt n)); OMem d b] =>
      match memory_operand (OMem d b) with
      | Some a =>
          let p := effective_address a s in
          if (n =? 0) && accessible S8 p s then
            Some (None, set_flags h (binary_flags BCmp S8 (read_at S8 (bytes s) p) 0) s, [])
          else None
      | None => None
      end
  | Ins "cmp" (Some "l") [OImm (ELit (LInt n)); OMem d b] =>
      match memory_operand (OMem d b) with
      | Some a =>
          let p := effective_address a s in
          if immediate_fits S32 n && accessible S32 p s then
            Some (None, set_flags h (binary_flags BCmp S32 (read_at S32 (bytes s) p)
                                       (wrap S32 n)) s, [])
          else None
      | None => None
      end
  | Ins "lock cmpxchg" (Some suffix) [OReg r; OMem d b] =>
      locked_exchange h suffix r d b s
  | Ins "fld" (Some "t") [OMem d b] =>
      match x87_move false d b s with
      | Some t => Some (None, t, [])
      | None => None
      end
  | Ins "fstp" (Some "t") [OMem d b] =>
      match x87_move true d b s with
      | Some t => Some (None, t, [])
      | None => None
      end
  | Ins "call" None [OPlt (LSym name)] =>
      match call_helper rt name s with
      | Some t => Some (None, t, [(name,s)])
      | None => None
      end
  | _ => None
  end.

Definition flow_step rt h l s :=
  match check_step h l s with
  | Some (target, t) => Some (target, t, [])
  | None => extra_step rt h l s
  end.

(** ## Forward branches

    A pending target skips instructions until the matching label.
    Each line has its own independent choice of undefined flags,
    indexed by its position, including the lines a branch skips. *)

Definition seek (target : string) (l : line) :=
  match l with
  | Label (LSym name) => if String.eqb name target then None else Some target
  | _ => Some target
  end.

Definition record_calls (before : calls) (out : flow_result) : flow_result :=
  match out with
  | Some (label, t, after) => Some (label, t, before ++ after)
  | None => None
  end.

Fixpoint forward (rt : linkage) (hs : nat -> havoc) (ls : list line)
    (target : option string) (s : machine) : flow_result :=
  match ls with
  | [] => Some (target, s, [])
  | l :: rest =>
      let next := forward rt (fun i => hs (S i)) rest in
      match target with
      | Some name => next (seek name l) s
      | None =>
          match flow_step rt (hs O) l s with
          | Some (dst, t, trace) => record_calls trace (next dst t)
          | None => None
          end
      end
  end.

Definition run_flow rt hs ls s := forward rt hs ls None s.

(** Starting later in a list gives the suffix the same choices of
    flags it had in the entire list. *)
Definition advance (hs : nat -> havoc) (ls : list line) :=
  fun i => hs (List.length ls + i)%nat.

Lemma record_empty out : record_calls [] out = out.
Proof. destruct out as [[[label t] trace]|]; reflexivity. Qed.

Lemma record_append xs ys out :
  record_calls xs (record_calls ys out) = record_calls (xs ++ ys) out.
Proof.
  destruct out as [[[label t] trace]|]; [cbn [record_calls]; now rewrite app_assoc|reflexivity].
Qed.

(** Splitting a sequence at an arbitrary point preserves both
    pending branches and the order of the runtime calls. *)
Lemma forward_app rt hs xs ys target s :
  forward rt hs (xs ++ ys) target s =
  match forward rt hs xs target s with
  | Some (dst, t, trace) => record_calls trace (forward rt (advance hs xs) ys dst t)
  | None => None
  end.
Proof.
  revert hs target s. induction xs as [|l xs IH]; intros hs target s.
  - cbn [app forward]. now rewrite record_empty.
  - cbn [app forward]. destruct target as [name|].
    + apply IH.
    + destruct (flow_step rt (hs O) l s) as [[[dst t] trace]|]; [|reflexivity].
      rewrite IH. destruct (forward rt (fun i => hs (S i)) xs dst t)
        as [[[jump u] rest]|]; [apply record_append|reflexivity].
Qed.

Lemma run_flow_app rt hs xs ys s :
  run_flow rt hs (xs ++ ys) s =
  match run_flow rt hs xs s with
  | Some (dst, t, trace) => record_calls trace (forward rt (advance hs xs) ys dst t)
  | None => None
  end.
Proof. apply forward_app. Qed.

(** A sequence that falls through a check executes unchanged in the
    larger model, with no helper calls. *)
Lemma checked_flow rt hs ls s t :
  run_check hs ls s = Some (None,t) ->
  run_flow rt hs ls s = Some (None,t,[]).
Proof.
  unfold run_flow. revert hs s. induction ls as [|l ls IH]; intros hs s H.
  - now injection H as ->.
  - cbn [run_check] in H. cbn [forward]. unfold flow_step.
    destruct (check_step (hs O) l s) as [[[dst|] u]|] eqn:E;
      try discriminate H.
    rewrite record_empty. now apply IH.
Qed.

(** A jump can skip a suffix if none of its labels defines the
    target. This is how an access check reaches a failure block
    outside the fused instruction. *)
Definition avoids dst ls :=
  forallb (fun l => match l with
                    | Label (LSym name) => negb (String.eqb name dst)
                    | _ => true
                    end) ls.

Lemma forward_avoids rt hs ls dst s :
  avoids dst ls = true ->
  forward rt hs ls (Some dst) s = Some (Some dst,s,[]).
Proof.
  unfold avoids. revert hs. induction ls as [|l ls IH]; intros hs H.
  - reflexivity.
  - apply andb_true_iff in H as [Head Tail]. cbn [forward].
    assert (K : seek dst l = Some dst).
    { destruct l as [[]| | |]; try reflexivity.
      apply negb_true_iff in Head. unfold seek. now rewrite Head. }
    rewrite K. now apply IH.
Qed.

Lemma checked_exit rt hs ls s t dst :
  run_check hs ls s = Some (Some dst,t) ->
  avoids dst ls = true ->
  run_flow rt hs ls s = Some (Some dst,t,[]).
Proof.
  unfold run_flow. revert hs s. induction ls as [|l ls IH]; intros hs s H A.
  - discriminate.
  - cbn [run_check] in H. apply andb_true_iff in A as [_ Tail].
    cbn [forward]. unfold flow_step.
    destruct (check_step (hs O) l s) as [[[name|] u]|] eqn:E; try discriminate H;
      rewrite record_empty.
    + injection H as -> ->. now apply forward_avoids.
    + now apply IH.
Qed.

(** Two segments that execute in succession contribute their calls
    in the same order as their lines. *)
Lemma flow_continue rt hs xs ys s t u events more dst :
  run_flow rt hs xs s = Some (None,t,events) ->
  run_flow rt (advance hs xs) ys t = Some (dst,u,more) ->
  run_flow rt hs (xs ++ ys) s = Some (dst,u,events ++ more).
Proof.
  intros X Y. rewrite run_flow_app, X. unfold run_flow in Y. now rewrite Y.
Qed.

Lemma flow_exit rt hs xs ys s t events dst :
  run_flow rt hs xs s = Some (Some dst,t,events) ->
  avoids dst ys = true ->
  run_flow rt hs (xs ++ ys) s = Some (Some dst,t,events).
Proof.
  intros X Y. rewrite run_flow_app, X, forward_avoids by exact Y.
  cbn [record_calls]. now rewrite app_nil_r.
Qed.

(** ## Local labels

    The emitter prefixes a local label with the function, block and
    instruction index. Two branches in the same instruction can
    therefore compare the final tags alone. *)

Lemma label_prefix prefix x y :
  String.eqb (String.append prefix x) (String.append prefix y) = String.eqb x y.
Proof.
  induction prefix as [|c prefix IH]; [reflexivity|].
  cbn [String.append String.eqb]. now rewrite Ascii.eqb_refl.
Qed.

Lemma local_label_eqb cx b index x y :
  String.eqb (local_label cx b index x) (local_label cx b index y) = String.eqb x y.
Proof. unfold local_label. now repeat rewrite label_prefix. Qed.

(** A shared label has an extra dot after the function name.
    Every block starts with a letter, digit, underscore or dollar
    sign. This distinction holds for all the local branches the
    emitter might add to a block. *)
Lemma block_component_head cx b :
  exists c rest, block_component cx b = String c rest /\ c <> "."%char.
Proof.
  unfold block_component. destruct (plain_block b) as [s|] eqn:E.
  - destruct b as [|a| | ]; try discriminate.
    destruct a as [|c rest]; [discriminate|].
    cbn [plain_block] in E.
    destruct (IrText.is_alnum (nat_of_ascii c)) eqn:H; [|discriminate].
    cbn [andb] in E. destruct (plain_tail rest); [|discriminate].
    injection E as <-. exists c, rest. split; [reflexivity|].
    intros ->. discriminate.
  - destruct (Maps.nm_find b (cx_blocks cx)) as [[i phis]|];
      eexists; eexists; split; [reflexivity|discriminate|reflexivity|discriminate].
Qed.

Lemma block_not_failure cx b k :
  String.eqb (block_label cx b) (check_fail_label cx k) = false.
Proof.
  destruct (block_component_head cx b) as [c [rest [E Diff]]].
  unfold block_label, check_fail_label. rewrite E. repeat rewrite label_prefix.
  apply String.eqb_neq. intro H. apply Diff. now injection H.
Qed.

Lemma local_not_failure cx b index tag k :
  String.eqb (local_label cx b index tag) (check_fail_label cx k) = false.
Proof.
  destruct (block_component_head cx b) as [c [rest [E Diff]]].
  unfold local_label, check_fail_label. rewrite E. repeat rewrite label_prefix.
  apply String.eqb_neq. intro H. apply Diff. now injection H.
Qed.
