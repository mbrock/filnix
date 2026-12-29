(** A direct call reserves stack space for every argument word after
    the fourth. The callee subtracts its frame size before testing the
    stack limit, so we must rule out wraparound even on the path that
    reports stack overflow. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Plan Layout Regs Gimso SelectRep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The call and the callee each push one word. Even if the caller
    starts at the limit, the runtime's reserve covers both pushes and
    the subtraction that precedes the check. *)
Lemma packet_room md c sp0 pop rc : FileCall.admitted md c ->
  limit (call_machine c) <= sp0 -> pop + 16 + Z.max 0 (depth rc) <= stack_slack ->
  depth rc + 8 <= sp0 - pop - 8.
Proof.
  intros [T [(_ & spec & w & _ & _ & _ & Init & (_ & _ & _ & Low & _) & _) _]] Floor Fits.
  rewrite <- Init in Low. lia.
Qed.

(** Each integer word consumes one register until the bank runs out.
    The remaining words occupy consecutive slots. *)
Lemma integer_locations ks rs i : Forall (fun k => float_class k = false) ks ->
  let '(ls,ns,nx) := bank_locations ks rs 0 i in
  ns = i + Z.of_nat (List.length ks - List.length rs) /\ nx = 0 /\
  (forall j, In (LocStack j) ls -> i <= j < ns).
Proof.
  intro Types. revert rs i. induction Types as [|k ks Int Types IH]; intros rs i.
  - cbn. split; [lia|]. split; [reflexivity|contradiction].
  - cbn [bank_locations]. rewrite Int. destruct rs as [|r rs].
    + specialize (IH [] (i+1)). destruct (bank_locations ks [] 0 (i+1)) as [[ls ns] nx].
      destruct IH as (N & X & Range). cbn [List.length] in *. split; [lia|]. split; [exact X|].
      intros j [E|InJ]; [injection E as <-|specialize (Range j InJ)]; lia.
    + specialize (IH rs i). destruct (bank_locations ks rs 0 i) as [[ls ns] nx].
      destruct IH as (N & X & Range). split; [exact N|]. split; [exact X|].
      intros j [Bad|InJ]; [discriminate|now apply Range].
Qed.

Definition reservation ws := stack_bytes (snd (fst (typed_locations ws Registers))).

(** The private entry receives two extra words in registers, but the
    caller still reserves their slots. Both conventions round the
    packet up to a multiple of sixteen bytes. *)
Lemma reservation_size ws : Forall (fun w => float_class (word_class w) = false) ws ->
  reservation ws = 16 * ((Z.of_nat (List.length ws - 4) + 1) / 2) /\
  reservation ws mod 16 = 0 /\ 0 <= reservation ws /\
  forall i, In (LocStack i) (fst (fst (typed_locations ws Registers))) ->
    0 <= i /\ 8*i + 8 <= reservation ws.
Proof.
  intro Types. assert (Kinds : Forall (fun k => float_class k = false) (map word_class ws)).
  { now apply Forall_map. }
  pose proof (integer_locations _ (form_short_regs Registers) 0 Kinds) as Shape.
  unfold reservation,typed_locations. destruct (bank_locations _ _ _ _) as [[ls ns] nx].
  destruct Shape as (N & _ & Bounds). rewrite length_map in N.
  change (List.length (form_short_regs Registers)) with 4%nat in N.
  cbn [fst snd]. unfold stack_bytes,sixteen. rewrite Z.add_0_l in N. subst ns.
  split; [apply Z.mul_comm|]. split; [apply Z.mod_mul; lia|].
  set (n := Z.of_nat (List.length ws - 4)) in *.
  pose proof (Z.div_mod (n+1) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (n+1) 2 ltac:(lia)).
  assert (0 <= n) by (unfold n; lia).
  split; [lia|]. intros i I. specialize (Bounds i I). lia.
Qed.

Definition reserve pop := if pop >? 0 then [ins "sub" "q" [imm pop; reg "rsp"]] else [].
Definition release pop := if pop >? 0 then [ins "add" "q" [imm pop; reg "rsp"]] else [].

(** The first and last instructions use exactly the size we checked.
    The intervening code includes the call but excludes its result test. *)
Lemma packet_ends rc ws target (private : bool) :
  exists middle, (if private then rprivate_call rc ws target
    else rfast_call rc Registers ws (Some (sym target))) =
    reserve (reservation ws) ++ middle ++ release (reservation ws).
Proof.
  unfold reservation,reserve,release,rprivate_call,rfast_call.
  destruct (typed_locations ws Registers) as [[ls ns] nx]. cbn [fst snd].
  destruct private; eexists; f_equal; rewrite !app_assoc; reflexivity.
Qed.
