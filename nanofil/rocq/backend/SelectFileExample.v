(** The caller keeps its argument in RBX across a direct call. The
    callee returns without touching RBX, so the caller can move the
    argument into RDX and restore its own caller's RBX from the stack. *)

From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64Compiled Amd64AuditCompiler Located LocatedAllocation
  SelectTerms Amd64File SelectFile.
From Backend Require Abi Regs Amd64Step.
Import ListNotations.
#[local] Existing Instance OpenIR.E_safe.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Source.
Import IRNotation.
Definition caller := ir_fn{ "export" "a"(L %"x") -> (RClass L) {
  @"entry": call void $"b" () => ret %"x"
} }.
Definition callee := ir_fn{ "export" "b"() -> RVoid {
  @"entry": => ret void
} }.
End Source.
Import Source.

Definition program := [IFunc caller; IFunc callee].
Definition outputs := Eval vm_compute in
  match force_pieces (Regs.module_code_allocated program) with Some os => os | None => [] end.
Definition code := output_lines outputs.
Definition lo := allocated_layout (Abi.module_symbols program).

Example validated : Validate.valid program = Some true.
Proof. vm_compute. reflexivity. Qed.

Example compiled : force_pieces (Regs.module_code_allocated program) = Some outputs.
Proof. vm_compute. reflexivity. Qed.

Definition homes x : store := fun h =>
  match h with HReg Regs.HRbx => CWord (WInt x) | _ => CWord (WInt 0) end.
Definition enter := Enter (TAtom "entry") None.
Definition body f := match fn_blocks f with
  | b :: _ => Exec (b_label b) (b_insts b) (b_jump b)
  | [] => enter end.
Definition suspended x := mkLFrame caller (homes x) [] None
  (Exec (TAtom "entry") [] (JRet (Tmp (TAtom "x")))).
Definition pending_call x := [(suspended x, mkPending CVoid None)].
Definition start x m := mkLConfig (mkLFrame caller (homes x) [] None enter) [] m (-1).
Definition nested x m := mkLConfig (mkLFrame callee (homes 0) [] None enter) (pending_call x) m (-2).
Definition resumed x m := mkLConfig (suspended x) [] m (-3).

Lemma live_home : pm_home (lo_place lo caller) (TAtom "x") = HReg Regs.HRbx /\
  ~ lo_return lo caller (HReg Regs.HRbx).
Proof.
  split; [vm_compute; reflexivity|]. intros (r & E & InRegs). injection E as <-.
  vm_compute in InRegs. intuition discriminate.
Qed.

Section Calls.
Context (globals : list (name * ptr)) (free : word -> mem -> option (res unit * mem)).
Let ge := mkGenv program globals free.

Lemma suspend x m : lreachable ge lo (start x m) (nested x m).
Proof.
  set (mid := mkLConfig (mkLFrame caller (homes x) [] None (body caller)) [] m (-2)).
  eapply rt_trans with (y := mid); apply rt_step.
  - eapply lstep_local with (s0 := homes x) (s1 := homes x) (s2 := homes x)
      (c' := config_of lo mid); try apply loses_same; try reflexivity.
    + apply step_next. reflexivity.
    + apply writes_same.
  - eapply lstep_call with (s0 := homes x) (c' := config_of lo (nested x m))
      (suspended := frame_of lo (suspended x)); try apply loses_same; try reflexivity.
    + apply step_next. reflexivity.
    + intros n k y _ Bad. vm_compute in Bad. discriminate.
Qed.

Lemma resume x m : lreachable ge lo (nested x m) (resumed x m).
Proof.
  set (mid := mkLConfig (mkLFrame callee (homes 0) [] None (body callee)) (pending_call x) m (-3)).
  eapply rt_trans with (y := mid); apply rt_step.
  - eapply lstep_local with (s0 := homes 0) (s1 := homes 0) (s2 := homes 0)
      (c' := config_of lo mid); try apply loses_same; try reflexivity.
    + apply step_next. reflexivity.
    + apply writes_same.
  - eapply lstep_return with (c' := config_of lo (resumed x m)) (s1 := homes x);
      try apply loses_same; try reflexivity.
    + apply step_next. reflexivity.
    + apply writes_same.
Qed.

Lemma done x m : 0 <= x < size_modulus S64 -> lfinal ge lo (resumed x m) (Ret (WInt x)).
Proof.
  intro Range. exists (homes x). split; [apply loses_same|].
  change (final ge (mkConfig (mkFrame caller (view (lo_place lo caller) (homes x)) [] None
    (lf_at (suspended x))) [] m (-3)) (Ret (WInt x))).
  assert (Temps : pm_temps (lo_place lo caller) = [(TAtom "x",L)]) by (vm_compute; reflexivity).
  unfold view. rewrite Temps. cbn [flat_map fst snd read_temp]. rewrite (proj1 live_home).
  change (Done (Ret (WInt (wrap S64 x))) = Done (Ret (WInt x))). now rewrite wrap_small.
Qed.
End Calls.

(** The recursive function has no base case. Entering its block spends
    one unit of negative fuel and adds one suspended return to the IR
    stack. The machine guard will eventually stop the descent. *)
Module Recursion.
Import IRNotation.
Definition recur := ir_fn{ "export" "a"() -> RVoid {
  @"entry": call void $"a" () => ret void
} }.
End Recursion.
Import Recursion.
Definition recursive := [IFunc recur].
Definition text := Eval vm_compute in
  match force_pieces (Regs.module_code_allocated recursive) with
  | Some os => output_lines os | None => [] end.
Definition layout := allocated_layout (Abi.module_symbols recursive).
Definition parent := mkLFrame recur (homes 0) [] None (Exec (TAtom "entry") [] JRetVoid).
Definition depth n m fuel := mkLConfig (mkLFrame recur (homes 0) [] None enter)
  (repeat (parent, mkPending CVoid None) n) m fuel.

Example recursive_valid : Validate.valid recursive = Some true.
Proof. vm_compute. reflexivity. Qed.

Lemma descend globals free n m fuel : fuel < 0 ->
  lreachable (mkGenv recursive globals free) layout (depth n m fuel) (depth (S n) m (fuel - 1)).
Proof.
  intro Neg. assert (Test : (fuel =? 0) = false) by (apply Z.eqb_neq; lia).
  set (mid := mkLConfig (mkLFrame recur (homes 0) [] None (body recur))
    (lc_callers (depth n m fuel)) m (fuel - 1)).
  eapply rt_trans with (y := mid); apply rt_step.
  - eapply lstep_local with (s0 := homes 0) (s1 := homes 0) (s2 := homes 0)
      (c' := config_of layout mid); try apply loses_same; try reflexivity.
    + apply step_next. unfold step. cbn [config_of c_fuel depth lc_fuel]. now rewrite Test.
    + apply writes_same.
  - eapply lstep_call with (s0 := homes 0) (c' := config_of layout (depth (S n) m (fuel - 1)))
      (suspended := frame_of layout parent); try apply loses_same; try reflexivity.
    + apply step_next. reflexivity.
    + intros k j y _ Bad. vm_compute in Bad. discriminate.
Qed.

(** ## The two machine frames

    We measure each slot from the outer stack pointer. The inner
    return address lies 64 bytes below it. The two frames together
    reserve 104 bytes, disjoint from the thread record. *)
Section Machine.
Context {rt : linkage} (a : addresses rt code) (s : machine).
Let sp := get_reg S64 RSP s.
Let tp := get_reg S64 RDI s.
Let x := get_reg S64 RDX s.
Let outer := read_at S64 (bytes s) sp.
Let link := read_at S64 (bytes s) (tp + 16).
Hypothesis separate : tp + 24 <= sp - 104.
Hypothesis top : sp + 8 < size_modulus S64.
Hypothesis outside : line_at a outer = None.

Hypothesis available : forall p, sp - 104 <= p < sp + 8 \/ tp <= p < tp + 24 -> mapped s p = true.

Definition invocation m := mkFunctionCall "pizlonatedFIP135_a" caller [WInt x] m s.
Definition ready c := exists m, c = invocation m.
Definition owned low (_ : function_call) (_ : mem) (_ : machine) p n (need : rights) :=
  (low <= p /\ p + n <= sp + 8 /\ (need = Write -> p + n <= sp)) \/
  (tp <= p /\ p + n <= tp + 24 /\ (need = Write -> p = tp + 16 /\ n = 8)).
Definition result (_ : function_call) why v o (_ : mem) :=
  why = Returned outer /\ o = Ret (WInt x) /\ get_reg S64 RDX v = x /\
  get_reg S64 RAX v = 0 /\ get_reg S64 RSP v = sp + 8 /\
  get_reg S64 RBP v = get_reg S64 RBP s /\ get_reg S64 RBX v = get_reg S64 RBX s /\
  read_at S64 (bytes v) (tp + 16) = link.

(** The saved registers belong to the outer caller. The active RBX
    holds the located argument, and the saved thread link lets the
    caller detach its frame on the way out. *)
Record saved (u : machine) : Prop := {
  mapping : mapped u = mapped s;
  frame_pointer : get_reg S64 RBP u = sp - 8;
  argument : get_reg S64 RBX u = x;
  old_bp : read_at S64 (bytes u) (sp - 8) = get_reg S64 RBP s;
  old_bx : read_at S64 (bytes u) (sp - 32) = get_reg S64 RBX s;
  thread_slot : read_at S64 (bytes u) (sp - 16) = tp;
  link_slot : read_at S64 (bytes u) (sp - 48) = link;
  outer_slot : read_at S64 (bytes u) sp = outer
}.

Definition cuts pc := match pc with 5%nat | 125%nat | 23%nat => true | _ => false end.
Inductive rep : function_call -> lconfig -> nat -> machine -> Prop :=
| initial m : rep (invocation m) (start x m) 5 s
| called m u : saved u -> get_reg S64 RSP u = sp - 64 -> get_reg S64 RDI u = tp ->
    read_at S64 (bytes u) (sp - 64) = address_of a 23 -> rep (invocation m) (nested x m) 125 u
| returned m u : saved u -> get_reg S64 RSP u = sp - 56 -> get_reg S8 RAX u = 0 ->
    rep (invocation m) (resumed x m) 23 u.

(** We check the footprint first. We then prove that the machine maps
    every byte, so a missing step cannot close a branch of the proof. *)
Local Ltac simplify :=
  unfold Amd64Step.effective_address;
  cbn [bytes mapped set_bytes set_flags set_reg
    Amd64Step.address_base Amd64Step.address_displacement];
  repeat first [rewrite get_set_reg_other by discriminate | rewrite get_reg_set_flags |
    rewrite get_reg_set_bytes | rewrite get_64_set_32 | rewrite get_set_reg_same by easy |
    rewrite wrap_wrap | rewrite Z.lxor_nilpotent |
    match goal with E : get_reg _ _ ?u = _ |- _ => rewrite E end];
  fold sp tp x; change (operand_size S64) with 8;
  repeat first [match goal with |- context [wrap S64 ?p] =>
      rewrite (wrap_small S64 p) by (first [apply get_reg_range | apply read_at_range | lia]) end |
    rewrite read_write_at_apart by (cbn; lia) | rewrite read_write_at_same |
    match goal with E : read_at S64 ?b ?p = _ |- context [read_at S64 ?b ?q] =>
      replace q with p by lia; rewrite E end |
    match goal with |- context [read_at S64 (write_at S64 _ ?p _) ?q] =>
      replace q with p by lia; rewrite read_write_at_same end].

Local Ltac access :=
  left; unfold owned; cbv zeta; simplify;
  first [left; intuition (try discriminate; lia) | right; intuition (try discriminate; lia)].

Local Ltac run :=
  lazymatch goal with |- @segment _ ?own ?res _ ?text ?ad ?hs ?ge ?lo ?cuts ?rep ?c _ ?l ?pc ?u =>
    let line := eval vm_compute in (nth_error text pc) in
    lazymatch line with
    | Some (Label (LSym ?name)) => apply (skip_label own res ad hs ge lo cuts rep c l pc u name eq_refl)
    | Some (Ins ?op ?z ?args) =>
      let dec := eval vm_compute in (file_decode text (Ins op z args)) in
      lazymatch dec with Some ?o =>
        apply (line_rule own res ad hs ge lo cuts rep c l pc u op z args eq_refl);
        [exists o; split; [reflexivity|]; intros addr n need Touch;
          first [rewrite file_attempted_basic in Touch | rewrite file_attempted_direct in Touch];
          first [discriminate Touch | injection Touch as <- <- <-; access]|
         let h := fresh "h" in intro h;
         lazymatch op with
         | "call" => unfold file_step;
             lazymatch o with Direct ?dst => change (local_call text (Ins op z args)) with (Some dst) end;
             change (Nat.ltb (S pc) (List.length text)) with true; cbn [andb]
         | _ => unfold file_step; cbn [local_call helper_form is_ret];
             lazymatch o with Basic ?base =>
               rewrite (audit_decode_sound rt h (Ins op z args) base u eq_refl) end;
             cbn [audit_step Amd64Step.step Amd64Step.source_value Amd64Step.binary_writes
               Amd64Step.binary_value compare_size compare_flags]
         end;
         lazymatch goal with
         | |- context [if Amd64Step.accessible ?sz ?p ?v then _ else _] =>
             let M := fresh "Mapped" in
             assert (M : Amd64Step.accessible sz p v = true) by
               (apply all_mapped_spec; intros i Hi; change (0 <= i < 8) in Hi;
                simplify; try match goal with E : mapped _ = mapped s |- _ => rewrite E end;
                match goal with H : forall p, _ -> mapped s p = true |- _ => apply H; lia end);
             rewrite M; clear M
         | |- context [option_map _ (symbol_address _ ?name)] =>
             let dst := eval vm_compute in (label_pc text name) in
             lazymatch dst with Some ?j => rewrite (linked _ _ ad name j eq_refl) end
         | _ => idtac
         end;
         cbn [advance_file next_pc resume_pc option_map]]
      end
    end
  end.
Local Ltac stay := eexists; split; [apply rt_refl|].
Local Ltac advance := run; stay; simplify.
Local Ltac overflow :=
  run; match goal with |- context [if ?c then _ else _] => destruct c end;
  [exact I|cbn [advance_file next_pc resume_pc option_map]; stay].

Theorem call_selected hs globals free :
  selected ready (owned (sp - 104)) result a hs (mkGenv program globals free) lo.
Proof.
  apply (compose _ _ _ _ _ _ _ cuts rep).
  - intros initial_state l pc u _ R. pose proof (get_reg_range S64 RDI s) as T. fold tp in T.
    pose proof (get_reg_range S64 RDX s) as X. fold x in X.
    assert (Valid : (23 < List.length code)%nat) by (vm_compute; lia).
    pose proof (address_word _ _ a 23 Valid) as Addr.
    assert (Back : line_at a (address_of a 23) = Some 23%nat) by (eapply (Amd64File.returns_to _ _ a 22); [reflexivity|assumption]).
    destruct R as [m|m u Saved SP TP RA|m u Saved SP AX].
    + do 4 advance. overflow. do 9 advance. run. do 2 advance. run.
      exists (nested x m). split; [apply suspend|]. apply leaf. apply called; [constructor| | |];
        simplify; try assumption; try reflexivity; try lia.
    + destruct Saved. do 4 advance. overflow. advance. run. do 2 advance. run.
      simplify. rewrite Back.
      exists (resumed x m). split; [apply resume|]. apply leaf. apply returned; [constructor| |];
        simplify; try assumption; try reflexivity; try lia.
    + destruct Saved. advance. run.
      unfold Amd64Step.condition_holds. erewrite flags_set_flags_defined by reflexivity.
      match goal with |- context [if ?c then _ else _] => change c with false end.
      cbn [advance_file next_pc resume_pc option_map]. stay.
      do 7 advance. run. simplify. rewrite outside. cbn [finished].
      exists (resumed x m), (Ret (WInt x)). split; [apply rt_refl|]. split; [now apply done|].
      split; [exact I|]. unfold result. repeat split; simplify; try reflexivity; try lia.
  - intros c pc (m & ->) Entry. cbn [invocation call_function call_arguments call_machine call_memory].
    change (Some 5%nat = Some pc) in Entry. injection Entry as <-.
    exists (mkFrame caller [(TAtom "x", WInt x)] [] None enter), (homes x), (-1).
    split; [reflexivity|]. split; [lia|]. split.
    + assert (Temps : pm_temps (lo_place lo caller) = [(TAtom "x",L)]) by (vm_compute; reflexivity).
      unfold loaded. rewrite Temps. intros n k y [E|[]] V. injection E as <- <-.
      injection V as <-. unfold read_temp. now rewrite (proj1 live_home).
    + split; [reflexivity|constructor].
Defined.

(** ## An arbitrary number of callers

    The recursive call always returns to the same line. We follow the
    saved frame pointers back to the original caller, checking a real
    return word at each depth. No temporary is live across this call. *)
Context (r : addresses rt text).
Let limit := read_at S64 (bytes s) tp.
Hypothesis room : tp + 96 <= limit <= sp.
Hypothesis reserved : forall p, limit - 16 <= p < sp + 8 \/ tp <= p < tp + 24 -> mapped s p = true.

Fixpoint stack n p bp b :=
  match n with
  | O => p = sp /\ bp = get_reg S64 RBP s /\ read_at S64 b p = outer
  | S k => bp = p + 40 /\ read_at S64 b p = address_of r 21 /\
      stack k (p + 48) (read_at S64 b bp) b
  end.

Lemma preserve_stack n p bp b b' : stack n p bp b ->
  (forall q, p <= q -> read_at S64 b' q = read_at S64 b q) -> stack n p bp b'.
Proof.
  revert p bp. induction n as [|n IH]; intros p bp (P & Q & Rest) Agree; cbn [stack].
  - rewrite Agree by lia. now repeat split.
  - rewrite !Agree by lia. split; [exact P|]. split; [exact Q|].
    apply IH; [exact Rest|]. intros q Bound. apply Agree. lia.
Qed.

Definition recursive_call m := mkFunctionCall "pizlonatedFIP1_a" recur [] m s.
Definition recursive_ready c := exists m, c = recursive_call m.
Definition never (_ : function_call) (_ : procedure_exit) (_ : machine) (_ : outcome) (_ : mem) := False.
Inductive recursive_rep : function_call -> lconfig -> nat -> machine -> Prop :=
| at_depth m n fuel u p : fuel < 0 -> limit - 8 <= p <= sp ->
    mapped u = mapped s -> get_reg S64 RSP u = p -> get_reg S64 RDI u = tp ->
    read_at S64 (bytes u) tp = limit -> stack n p (get_reg S64 RBP u) (bytes u) ->
    recursive_rep (recursive_call m) (depth n m fuel) 5 u.

(** A successful comparison leaves room for the call and the next
    frame pointer push. Both happen before the next stack check. *)
Theorem recursive_selected hs globals free :
  selected recursive_ready (owned (limit - 16)) never r hs (mkGenv recursive globals free) layout.
Proof.
  clear available separate outside.
  apply (compose _ _ _ _ _ _ _ (Nat.eqb 5) recursive_rep).
  - intros c l pc u _ R. destruct R as [m count fuel u p Neg Bounds Map SP TP Limit Stack].
    pose proof (get_reg_range S64 RDI s) as T. fold tp in T.
    assert (Valid : (21 < List.length text)%nat) by (vm_compute; lia).
    pose proof (address_word _ _ r 21 Valid) as Addr.
    do 4 advance. run. unfold Amd64Step.condition_holds.
    erewrite flags_set_flags_defined by reflexivity.
    destruct (negb (limit <? p - 8 - 32)) eqn:Guard; [exact I|].
    apply negb_false_iff, Z.ltb_lt in Guard. cbn [advance_file next_pc resume_pc option_map]. stay.
    do 7 advance. run. do 2 advance. run.
    exists (depth (S count) m (fuel - 1)). split; [now apply descend|]. apply leaf.
    apply at_depth with (p := p - 48); simplify; try assumption; try reflexivity; try lia.
    cbn [stack]. split; [lia|]. split; [simplify; reflexivity|].
    replace (p - 48 + 48) with p by lia. simplify.
    eapply preserve_stack; [exact Stack|]. intros q Bound. simplify. reflexivity.
  - intros c pc (m & ->) Entry. change (Some 5%nat = Some pc) in Entry. injection Entry as <-.
    exists (mkFrame recur [] [] None enter), (homes 0), (-1).
    split; [reflexivity|]. split; [lia|]. split; [intros k j y _ Bad; discriminate|].
    split; [reflexivity|]. apply (at_depth m O (-1) s sp); try reflexivity; try lia. now repeat split.
Defined.
End Machine.
