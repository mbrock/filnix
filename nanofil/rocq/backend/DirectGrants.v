(** Which runtime helpers need permission to borrow the caller's stack?
    The selector asks for a loan at a direct helper call or a data
    [[getter]]. We collect those names from each file. A local label
    or a link to another file can send the call to compiled code.
    Only the remaining calls need permission from the runtime.

    The input guard repairs the premise for initialization end alone.
    The scan still admits arbitrary argument registers for begin,
    relocations, promotion, cursor operations and poll, subject to the
    site conditions. The runtime contract allows those helpers to stop
    or to return without changing the machine. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64AuditDecode Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require SelectExternal ImagePolicy.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** Reporters stop the machine. Their instruction rules never ask the
    runtime for a loan. We use the runtime's own list of reporters. *)
Definition report n : {reporter n} + {~ reporter n}.
Proof. unfold reporter. apply in_dec. exact string_dec. Defined.

Definition wants w n := if report n then false else SelectExternal.runtime_name n || data_getter w n.

(** The scan includes calls in dead code. It covers the requests made by
    selection, not every call that a raw machine trace might visit. *)
Definition names (A : file) w := flat_map (fun l => match l with
  | Ins "call" None [OPlt (LSym n)] => if wants w n then [n] else []
  | _ => [] end) (code A).

(** The first caller fixes the thread and the stack limit. Each nested
    call starts lower on that stack with an aligned return address. *)
Definition frame first s := let r := call_machine first in s = r \/
  (limit s = limit r /\ tls s = tls r /\ limit r - stack_slack + 8 <= stack s < stack r /\ stack s mod 16 = 8).

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable V : @views count.
Variable first : function_call.

(** The list of names is finite. The runtime still has to accept each
    call and respect its loan for every represented, coherent input.
    This law makes no assumption about where a callee returns. *)
Definition grants := forall i c n v m, let w := at_file V i in let s := call_machine c in
  In n (names (files i) w) -> frame first s -> In (IFunc (call_function c)) (program (files i)) ->
  represents_memory w v m -> (site s n v \/ data_getter_site w c n v) ->
  coherent v (lock_state w (bytes v) (tls s)) -> valid_call w n v /\ borrows w c n v.

Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.

(** A compiled call can have the same name as a runtime helper.
    The runtime owes a loan only when the call finds neither a local
    label nor a destination in another file. *)
Definition routed_grants := forall i c n v m, let w := at_file V i in let s := call_machine c in
  local_call (code (files i)) (ins0 "call" [plt n]) = None ->
  foreign files locate relocate i (ins0 "call" [plt n]) v = None ->
  In n (names (files i) w) -> frame first s -> In (IFunc (call_function c)) (program (files i)) ->
  represents_memory w v m -> (site s n v \/ data_getter_site w c n v) ->
  coherent v (lock_state w (bytes v) (tls s)) -> valid_call w n v /\ borrows w c n v.

Lemma routed : grants -> routed_grants.
Proof. intros Law i c n v m. cbv zeta. intros _ _. exact (Law i c n v m). Qed.

(** The scan sees the release instruction even when the lock is free.
    Selection supplies the missing fact about the helper's input before
    it asks the runtime to release the lock. *)
Definition guarded_grants := forall i c n v m, let w := at_file V i in let s := call_machine c in
  local_call (code (files i)) (ins0 "call" [plt n]) = None ->
  foreign files locate relocate i (ins0 "call" [plt n]) v = None ->
  In n (names (files i) w) -> frame first s -> In (IFunc (call_function c)) (program (files i)) ->
  represents_memory w v m -> (site s n v \/ data_getter_site w c n v) ->
  coherent v (lock_state w (bytes v) (tls s)) -> helper_input w s n v -> valid_call w n v /\ borrows w c n v.

Lemma guarded : routed_grants -> guarded_grants.
Proof. intros Law i c n v m w s Local Stay Names Frame Member Mem Input Lock _.
  exact (Law i c n v m Local Stay Names Frame Member Mem Input Lock). Qed.

(** Selection rules out a local call when it decodes the helper.
    The execution prefix rules out a transfer to another file. *)
Theorem routed_sites i D c : guarded_grants -> frame first (call_machine c) ->
  In (IFunc (call_function c)) (program (files i)) ->
  ImagePolicy.selected_sites files locate relocate (active_world V i D) i c.
Proof.
  intros Law Frame Reg p l n v m _ _ _ [(key & Here & Ordinary & Test) [_ Stay]] At Kind Mem Input Lock.
  rewrite Here in At. injection At as <-.
  assert (Same : key = n /\ local_call (code (files i)) (ins0 "call" [plt key]) = None).
  { destruct Kind as [[Local Form]|[a [Dec _]]].
    - split; [|exact Local]. change (ins0 "call" [plt key] = ins0 "call" [plt n]) in Form. now injection Form.
    - unfold file_decode in Dec. destruct (local_call _ _); [discriminate|].
      change (extra_decode _) with (match reporter_reason key with
        | Some why => Some (Report why) | None => if String.eqb key "_setjmp" then Some Capture else None end) in Dec.
      destruct (reporter_reason key); [discriminate|]. destruct (String.eqb key "_setjmp"); [discriminate|]. cbn [option_map] in Dec. destruct (audit_decode _); discriminate. }
  destruct Same as [-> Local]. refine (Law i c n v m Local _ _ Frame Reg Mem Input Lock).
  { specialize (Stay _ Here). unfold ImagePolicy.leaves in Stay. destruct (foreign _ _ _ _ _ _) eqn:E in Stay; [discriminate|exact E]. }
  unfold names. apply in_flat_map. exists (ins0 "call" [plt n]). split; [eapply nth_error_In; eassumption|].
  change (In n (if wants (at_file V i) n then [n] else [])).
  assert (Want : wants (at_file V i) n = true).
  { unfold wants. destruct (report n); [contradiction|now apply orb_true_iff]. }
  rewrite Want. now left.
Qed.

Corollary sites i D c : grants -> frame first (call_machine c) ->
  In (IFunc (call_function c)) (program (files i)) ->
  ImagePolicy.selected_sites files locate relocate (active_world V i D) i c.
Proof. intro Law. exact (routed_sites i D c (guarded (routed Law))). Qed.
End Image.

Lemma down first a b : frame first a -> limit b = limit a -> tls b = tls a ->
  limit b - stack_slack + 8 <= stack b -> stack b < stack a -> stack b mod 16 = 8 -> frame first b.
Proof. unfold frame. cbv zeta. intros [->|[L [T [Range _]]]] Lim Thread Lo Hi Align; right; repeat split; congruence || lia. Qed.

(** The call history records the stack bounds at each push. A pop
    restores the bounds we already proved for the suspended caller. *)
Lemma frames {count} (files : Fin.t count -> file) locate units V L start first log rest j i D c :
  explains files locate units V L start first log rest j i D c ->
  frame first (call_machine c) /\ Forall (fun fr => frame first (call_machine (parent fr))) rest.
Proof.
  intro Why. induction Why.
  - split; [left;reflexivity|constructor].
  - destruct H0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Lo & Align & _ & _ & Lim & T & _) & (_ & _ & Base & _ & Less & _) & _).
    rewrite Base in Lim,T. split; [exact (down _ _ _ (proj1 IHWhy) Lim T Lo Less Align)|constructor; tauto].
  - destruct H as [(_ & _ & _ & _ & _ & _ & _ & (_ & Lo & Align & _ & _ & Lim & T & _) & (_ & _ & Base & _ & Less & _)) _].
    rewrite Base in Lim,T. split; [exact (down _ _ _ (proj1 IHWhy) Lim T Lo Less Align)|constructor; tauto].
  - destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Base & _ & Less & _) & (_ & Lo & Align & _ & Lim & T & _) & _).
    rewrite Base in Lim,T. split; [exact (down _ _ _ (proj1 IHWhy) Lim T Lo Less Align)|constructor; tauto].
  - split; [tauto|constructor; tauto].
  - destruct IHWhy as [_ Tail]. inversion Tail; subst; auto.
Qed.
