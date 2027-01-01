(** A readable function object does not identify its service. We compare
    the caller's decoded helper with the key the provider promises for
    that object and slot. A local or foreign instruction takes priority
    over the helper, so we reject both kinds of instruction address. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Plan Abi Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64File
  SelectCrossEdge FunctionImage OpaqueRoute.
From Backend Require OutsideEntry OpaqueService.
Module E := OpaqueService.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma positive_digits ks ds : all_some class_digit ks = Some ds -> 0 <= bijective_value ds.
Proof.
  revert ds. induction ks as [|k ks IH]; intros ds Eq; cbn [all_some] in Eq.
  - injection Eq as <-. reflexivity.
  - destruct (class_digit k) as [d|] eqn:D; [|discriminate].
    destruct (all_some class_digit ks) as [rest|] eqn:R; [|discriminate].
    injection Eq as <-. specialize (IH rest eq_refl). cbn [bijective_value].
    destruct k; inversion D; lia.
Qed.

(** No call can select the fast slot of a zero-tagged object. *)
Lemma positive d args sig : call_signature d args = Some sig -> 0 < sig.
Proof.
  unfold call_signature,signature,word_codes. destruct (ret_kinds (result_ret d)) as [ks|]; [|discriminate].
  cbn zeta. destruct (all_some class_digit ks) as [rs|] eqn:R; [|discriminate].
  destruct (all_some class_digit (map Validate.arg_class args)) as [xs|] eqn:X; [|discriminate].
  pose proof (positive_digits _ _ R). pose proof (positive_digits _ _ X).
  destruct (andb _ _); injection 1 as <-; [change (0 < 1 + bijective_value rs + 133 * bijective_value xs); lia|reflexivity].
Qed.

Section Loader.
Context {count:nat} (files:Fin.t count -> file) (locate:Z -> option (Fin.t count * nat))
  (i:Fin.t count) (initial:machine) (expected:Z -> Z -> option string).
Let a := addr (files i).
Definition slot b off := let q := b + off in let target := read_at S64 (bytes initial) q in
  accessible S64 q initial &&
  match expected b off with
  | Some key => OutsideEntry.check files locate i target key
  | None => false end.
Definition row b := accessible S64 (b+16) initial && slot b 8 &&
  ((read_at S64 (bytes initial) (b+16) =? 0) || slot b 0).
Definition check bs := forallb row bs.

Theorem sound bs b d args sig : check bs = true -> In b bs -> call_signature d args = Some sig ->
  exists tag key, tagged initial b tag /\ expected b (offset tag sig) = Some key /\
    service a initial b tag sig key /\ locate (read_at S64 (bytes initial) (b + offset tag sig)) = None.
Proof.
  intros All Hit Sig. pose proof (proj1 (forallb_forall _ _) All b Hit) as C.
  unfold row in C. rewrite !andb_true_iff,orb_true_iff,Z.eqb_eq in C.
  destruct C as [[Read Generic] Fast]. set (tag := read_at S64 (bytes initial) (b+16)) in *.
  assert (S : slot b (offset tag sig) = true).
  { unfold offset. destruct (Z.eqb_spec tag sig); [|exact Generic].
    destruct Fast as [Zero|F]; [pose proof (positive _ _ _ Sig); lia|exact F]. }
  unfold slot in S. apply andb_true_iff in S as [Access S].
  destruct (expected _ _) as [key|] eqn:Want; [|discriminate].
  destruct (OutsideEntry.sound _ _ _ _ _ S) as [Out Entry].
  exists tag,key. split; [now split|]. split; [exact Want|]. split; [exact (conj Access Entry)|].
  unfold lookup in Out. now rewrite (proj1 Entry) in Out.
Qed.

Corollary at_event ge ir x sig : check (ge_opaque ge) = true -> E.at_lower ge ir x ->
  call_signature (E.dest x) (E.args x) = Some sig ->
  let b := E.base x in exists tag key, tagged initial b tag /\ expected b (offset tag sig) = Some key /\
    service a initial b tag sig key /\ locate (read_at S64 (bytes initial) (b + offset tag sig)) = None.
Proof.
  intros All (_ & _ & _ & Exact) Sig. apply E.check_exact in Exact.
  exact (sound _ _ _ _ _ All (proj2 Exact) Sig).
Qed.
End Loader.
