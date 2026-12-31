(** An address can occur in two files when the linker merges copies
    of a weak [[thunk]]. We check each overlap against the compiler's
    plan and the addresses that both copies use for external calls. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Layout Amd64ProcedureLoop Amd64File SelectCrossEdge ImageEnvironment FunctionImage SelectFunctionGet.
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

(** A label with the right spelling can still name the wrong line.
    We match the provider's definition as well as its entry address.
    A local destination is correct only in the provider's own file. *)
Definition provides md s it := match it with
  | IFunc f => String.eqb s (getter_symbol (name_text (fn_name f))) && function_ok md (fn_name f)
  | IData n lk _ _ => String.eqb s (getter_symbol (name_text n)) &&
      match EmitData.linkage_flags lk with
      | Some (tag,_) => term_eqb tag (TAtom "export") | None => false end
  | _ => false end.
Definition side i k r s x := match ImageLines.lookup (points i) (x-base), label_pc (listing i) s with
  | Some p,Some q => Nat.eqb i k && Nat.eqb p r && Nat.eqb q r
  | None,None => negb (Nat.eqb i k)
  | _,_ => false end.
Definition inside i j k r s x :=
  negb (Nat.eqb i j) && side i k r s x && side j k r s x &&
  ImageFold.label_at (listing k) s r && existsb (provides (source k) s) (source k).
Definition external i j s := match reloc i s, reloc j s, symbol T i s, symbol T j s with
  | Some x,Some y,Some a,Some b => (x =? y) && (x =? a) && (x =? b) &&
      match global x with None => true | Some (k,r) => inside i j (idx k) r s x end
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

Lemma side_ok i k r s x : side (idx i) (idx k) r s x = true -> getter_side image i k r s x.
Proof.
  unfold side. destruct (ImageLines.lookup (points (idx i)) _) as [p|] eqn:At;
    destruct (label_pc (listing (idx i)) s) as [q|] eqn:Label; try discriminate.
  - rewrite !andb_true_iff,!Nat.eqb_eq. intros [[Eq ->] ->].
    left. split; [now apply Fin.to_nat_inj|exact (conj At Label)].
  - rewrite negb_true_iff,Nat.eqb_neq. intro Ne. right. split; [congruence|exact (conj At Label)].
Qed.

Lemma external_ok i j s : external (idx i) (idx j) s = true ->
  same_operand image global rel i j (OPlt (LSym s)).
Proof.
  unfold external, same_operand, rel.
  destruct (reloc (idx i) s) as [x|]; [|discriminate].
  destruct (reloc (idx j) s) as [y|]; [|discriminate].
  destruct (symbol T (idx i) s) as [a|] eqn:A; [|discriminate].
  destruct (symbol T (idx j) s) as [b|] eqn:B; [|discriminate].
  rewrite !andb_true_iff, !Z.eqb_eq. intros [[[<- <-] <-] Miss].
  exists x. refine (conj eq_refl (conj eq_refl (conj _ (conj A (conj B
    (conj (fun _ => eq_refl) (conj (fun _ => eq_refl) (fun _ => eq_refl)))))))).
  destruct (global x) as [[k r]|]; [right|now left].
  unfold inside,ImageFold.label_at in Miss.
  rewrite !andb_true_iff,!negb_true_iff,!Nat.eqb_neq,existsb_exists in Miss.
  destruct Miss as [[[[Ne Left] Right] Label] [it [Member Def]]].
  destruct (label_pc (listing (idx k)) s) as [pc|] eqn:R; [|discriminate].
  apply Nat.eqb_eq in Label. subst pc.
  destruct it; cbn [provides] in Def; try discriminate.
  all: apply andb_true_iff in Def as [Name Ok]; apply String.eqb_eq in Name.
  all: exists k,r; eexists; split; [reflexivity|]; split; [congruence|];
    split; [now apply side_ok|]; split; [now apply side_ok|];
    split; [exact Name|]; split; [exact R|].
  all: try (left; exact Ok).
  right. match type of Ok with context [EmitData.linkage_flags ?lk] =>
    destruct (EmitData.linkage_flags lk) as [[tag fs]|] eqn:Flags; [|discriminate] end.
  apply term_eqb_eq in Ok. subst tag. do 4 eexists. split; [exact Member|exact Flags].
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
