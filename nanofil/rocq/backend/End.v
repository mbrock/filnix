(** A file can contain a call that ends global initialization even
    when no initializer is active at entry. The loan premise asks the
    runtime to accept that call on a released lock. An honest runtime
    cannot do so. This is a defect in a premise, not an unsafe execution. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64File Amd64GetterCold
  SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews DirectGrants.
From Backend Require LockHelpers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition finish := ins0 "call" [plt end_name].
Lemma scanned A w : In finish (code A) -> In end_name (names A w).
Proof.
  intro Hit. unfold names. apply in_flat_map. exists finish. split; [exact Hit|].
  change (In end_name (if wants w end_name then [end_name] else [])).
  assert (Yes : wants w end_name = true) by reflexivity. rewrite Yes. now left.
Qed.

(** Moving the stack pointer down one word satisfies the call alignment
    without changing memory. The scan asks for permission on that state
    without asking whether execution can reach it at this call. *)
Theorem released_end {count} (files : Fin.t count -> file) V first locate relocate i :
  let A := files i in let w := at_file V i in let s := call_machine first in
  In finish (code A) -> local_call (code A) finish = None ->
  (forall v, foreign files locate relocate i finish v = None) ->
  limit s <= stack s + 24 ->
  ready w (program A) first -> honest w (rt A) ->
  ~ routed_grants files V first locate relocate.
Proof.
  intros A w s Hit Local Stay Room Ready Honest Law.
  destruct (initial_call _ _ _ Ready) as [[Member (spec & a & _ & _ & _ & Eq & (Check & _) & _)] _].
  assert (Align : stack s mod 16 = 8) by (unfold s; rewrite Eq; exact (FileCall.entry_aligned Check)).
  pose proof (get_reg_range S64 RSP s) as Range. change (0 <= stack s < size_modulus S64) in Range.
  pose proof (Z.div_mod (stack s) 16 ltac:(lia)) as Div.
  set (v := set_reg S64 RSP (stack s - 8) s).
  assert (Sp : stack v = stack s - 8).
  { unfold v,stack. rewrite get_set_reg_same by easy. apply wrap_small. fold (stack s). lia. }
  assert (Id : reg64_at v RDI = tls s) by (unfold reg64_at,v,tls; now rewrite get_set_reg_other by discriminate).
  assert (Input : site s end_name v).
  { split; [change (limit s - 32 <= stack v <= stack s); lia|].
    split; [rewrite Sp; symmetry; apply Z.mod_unique with (q:=stack s / 16); [left|]; lia|]. split; [now left|]. right. right. right. now left. }
  assert (Private : private_change s s v) by (intros x _; split; reflexivity).
  destruct (private_stable _ _ _ Ready s v _ (initial_history _ _ _ Ready) Private) as [Hist Lock].
  fold s in Lock. pose proof (initial_generation _ _ _ Ready) as Free. fold s in Free. rewrite Free in Lock.
  assert (Clean : coherent v (lock_state w (bytes v) (tls s))) by (rewrite Lock; apply LockHelpers.clean).
  destruct (Law i first end_name v _ Local (Stay v) (scanned A w Hit) (or_introl eq_refl) Member Hist (or_introl Input) Clean) as [Valid _].
  destruct (end_returns _ _ Honest v Valid) as [t Reply].
  destruct (end_ok _ _ Honest v t Valid Reply) as [_ [(_ & _ & c & rest & Active & _) _]].
  rewrite Id,Lock in Active. discriminate.
Qed.

(** The Hello replay supplies the line and link observations separately.
    The stack pointer and limit are inputs to that replay. *)
Theorem hello_end {count} (files : Fin.t count -> file) V first locate relocate i :
  let A := files i in let w := at_file V i in let s := call_machine first in
  nth_error (code A) 1585 = Some finish -> local_call (code A) finish = None ->
  relocate i end_name = Some 44752 -> FunctionImage.lookup files locate i 44752 = None ->
  stack s = 1052680 -> limit s = 1048576 ->
  ~ (ready w (program A) first /\ honest w (rt A) /\ routed_grants files V first locate relocate).
Proof.
  intros A w s At Local Rel Miss Sp Lim (Ready & Honest & Grants).
  refine (released_end files V first locate relocate i (nth_error_In _ _ At) Local _ _ Ready Honest Grants).
  - intro v. unfold foreign,destination,file_decode. fold A. rewrite Local.
    change (match (match relocate i end_name with Some x => FunctionImage.lookup files locate i x | None => None end) with Some (j,q) =>
      if Fin.eq_dec i j then None else Some (j,q) | None => None end = None).
    now rewrite Rel,Miss.
  - fold s. lia.
Qed.

(** A sparse symbol table can also prevent the runtime from satisfying
    its contract, independently of any loan. *)
Lemma no_singleton w rt : symbol_address rt "filc_free_singleton" = None -> ~ honest w rt.
Proof. intros Absent H. rewrite (linked_singleton _ _ H) in Absent. discriminate. Qed.
