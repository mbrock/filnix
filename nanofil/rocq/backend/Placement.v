(** An address can occur in two files when the linker merges copies
    of a weak [[thunk]]. We check each overlap against the compiler's
    plan and the addresses that both copies use for external calls. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64File SelectCrossEdge ImageEnvironment FunctionImage.
From Backend Require Abi ImageFold ImageLines SelectImport.
From Backend Require Import Ownership.
From Backend Require ImageBuild.
Local Open Scope Z_scope.

Section Image.
Variable T : ImageEnvironment.table.
Variable base : Z.
Variable source : nat -> Syntax.module.
Variable listing : nat -> list line.
Variable points : nat -> ImageLines.rows.
Variable count : nat.
Variable units : nat -> nat.
Variable reloc : nat -> string -> option Z.
Variable pairs : list span.
Let idx := number count.
Let global := locate count points base.
Definition plan j s := match Abi.lower_thunks (Abi.module_symbols (source j)) (source j) with
  | Some ts => find (fun t => String.eqb (ImageFold.ident t) s) ts
  | None => None end.
Definition external i j s := match reloc i s, reloc j s, symbol T i s, symbol T j s with
  | Some x,Some y,Some a,Some b => (x =? y) && (x =? a) && (x =? b) &&
      match global x with None => true | Some _ => false end
  | _,_,_,_ => false end.
Definition pair_ok (r : span) := let '(i,_,j,_,_,_) := r in
  Nat.ltb i count && Nat.ltb j count && Nat.eqb (units i) (units j) &&
  ImageFold.check_pair count listing points plan external r.
Definition check := let index := all count points in
  covered count pairs index && forallb (selected count points index) pairs && forallb pair_ok pairs.

Hypothesis Accepted : ImageBuild.check T base source listing points count = true.
Variable choose : Fin.t count -> Z -> option string.
Variable H : helpers.
Variable imports : Fin.t count -> SelectImport.imports.
Let image := ImageBuild.files T base source listing points count Accepted choose H imports.
Let rel i := reloc (idx i).
Let unit_of i := units (idx i).

Lemma external_ok i j s : external (idx i) (idx j) s = true ->
  same_operand image global rel i j (OPlt (LSym s)).
Proof.
  unfold external, same_operand, rel.
  destruct (reloc (idx i) s) as [x|]; [|discriminate].
  destruct (reloc (idx j) s) as [y|]; [|discriminate].
  destruct (symbol T (idx i) s) as [a|] eqn:A; [|discriminate].
  destruct (symbol T (idx j) s) as [b|] eqn:B; [|discriminate].
  rewrite !andb_true_iff, !Z.eqb_eq. intros [[[<- <-] <-] Miss].
  destruct (global x) eqn:M; [discriminate|].
  exists x. exact (conj eq_refl (conj eq_refl (conj M (conj A (conj B
    (conj (fun _ => eq_refl) (fun _ => eq_refl))))))).
Qed.

Theorem placement : check = true -> placed image global unit_of rel.
Proof.
  unfold check. rewrite !andb_true_iff. intros [[Hits Choices] Verified]. split.
  - intros x j q Hit. exact (Ownership.sound count points base x j q Hit).
  - intros x i p Hit. destruct (covered_at count points pairs Hits base x i p Hit) as [Same|Shared]; [now left|].
    destruct Shared as (j & a & b & n & name & d & Pair & D & -> & Found).
    right. exists j,(b+d)%nat. split; [exact Found|].
    pose proof (proj1 (forallb_forall _ _) Verified _ Pair) as V. unfold pair_ok in V.
    apply andb_true_iff in V as [U V]. apply andb_true_iff in U as [_ U]. apply Nat.eqb_eq in U.
    refine (ImageFold.shared count listing points plan external image global unit_of rel base
      (fun _ => eq_refl) (fun _ _ => eq_refl) external_ok i a j b n name U V _ d D).
    intros k K y Line. apply (canonical count points pairs Choices base i a j b n name Pair k K).
    change (ImageLines.lookup (points (idx i))
      (base + ImageLines.offset (points (idx i)) (a+k) - base) = Some (a+k)%nat) in Line.
    replace (base + ImageLines.offset (points (idx i)) (a+k) - base)
      with (ImageLines.offset (points (idx i)) (a+k)) in Line by lia. exact Line.
Qed.
End Image.
