(** A weak getter or thunk cannot change a direct call. A hidden
    thunk entry cannot hide a getter either. We check both properties
    as we follow the emitter through its instructions and directives. *)
From Stdlib Require Import String List Bool ZArith Ascii.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Text Asm Plan Abi Layout EmitOps EmitInst EmitObject Emit EmitData EmitThunk Regs Amd64EmitSymbols.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Inductive direct : string -> Prop :=
| Private n : direct (private_label n)
| Implementation s n : direct (impl_symbol s n).

Lemma entry s n : ~ direct (entry_symbol s n).
Proof.
  destruct s as [z|r a]; intro H; inversion H; try discriminate.
  pose proof (decimal_excludes "P"%char z eq_refl) as Digits.
  destruct (decimal z) as [|c rest]; [discriminate|].
  injection H1 as <- _.
  discriminate.
Qed.

Inductive watched : directive -> Prop :=
| binding name : direct name -> watched (DWeak (LSym name))
| hidden name : String.prefix "pizlonated_" name = true -> watched (DHidden (LSym name)).

Lemma hidden_entry s n : ~ watched (DHidden (LSym (entry_symbol s n))).
Proof. intro H. inversion H. destruct s; discriminate. Qed.

Definition clean ls := forall d, watched d -> ~ In (Dir d) ls.
Lemma empty : clean []. Proof. intros n D I. contradiction. Qed.
Lemma more l ls : (forall d, l = Dir d -> ~ watched d) -> clean ls -> clean (l :: ls).
Proof. intros A B n D [E|I]; [exact (A n E D)|exact (B n D I)]. Qed.
Lemma join xs ys : clean xs -> clean ys -> clean (xs ++ ys).
Proof. intros A B n D I. apply in_app_iff in I as [I|I]; [exact (A n D I)|exact (B n D I)]. Qed.
Lemma backwards xs ys : clean xs -> clean ys -> clean (rev_append xs ys).
Proof. rewrite rev_append_rev. intros A B. apply join; [|exact B]. intros n D I. apply in_rev in I. exact (A n D I). Qed.
Lemma each {A} (f : A -> list line) xs : (forall a, clean (f a)) -> clean (flat_map f xs).
Proof. intros C n D I. apply in_flat_map in I as (a & _ & I). exact (C a n D I). Qed.
Lemma mapped {A} (f : A -> line) xs : (forall a, clean [f a]) -> clean (map f xs).
Proof. intros C n D I. apply in_map_iff in I as (a & E & _). apply (C a n D). now left. Qed.

(** The tactic splits a list before considering its operands. It only
    inspects a branch when the branch chooses which lines to emit. *)
Local Ltac root xs := lazymatch xs with ?f _ => root f | _ => xs end.
Ltac scan known :=
  repeat first [assumption | progress cbv beta iota zeta
    | lazymatch goal with
      | |- clean [] => apply empty
      | |- clean (_ :: _) => let D := fresh in let E := fresh in
        apply more; [intros ? E; first [discriminate | injection E as <-;
          first [apply hidden_entry | intro D; inversion D; subst;
            match goal with H : direct _ |- _ => first [exact (entry _ _ H) | inversion H] end]]|]
      | |- clean (_ ++ _) => apply join
      | |- clean (rev_append _ _) => apply backwards
      | |- clean (flat_map _ _) => apply each; intro
      | |- clean (map _ _) => apply mapped; intro
      | |- clean (match ?x with _ => _ end) => case x; intros
      | |- clean ?xs => first [known | match goal with H : forall _, _ |- _ => simple apply H end
        | let h := root xs in is_const h; unfold h at 1]
      end].
Ltac lines := scan ltac:(fail).

Lemma payload it off rs : clean (fst (fst (payload_item it off rs))).
Proof.
  destruct it; cbn [payload_item fst]; try destruct w; try destruct (forallb is_byte codes);
    try destruct (off mod eight =? 0); cbn [fst]; lines.
Qed.
Lemma payloads items off rs : clean (fst (fst (payload_items items off rs))).
Proof.
  revert off rs. induction items as [|it items IH]; intros off rs; [apply empty|].
  cbn [payload_items]. pose proof (payload it off rs) as First.
  destruct (payload_item it off rs) as [[ls off1] rs1].
  specialize (IH off1 rs1). destruct (payload_items items off1 rs1) as [[more off2] rs2].
  exact (join _ _ First IH).
Qed.
Lemma relocs rs n : clean (relocations rs n).
Proof.
  unfold relocations. apply join; generalize 0; induction rs; intro i; cbn [reloc_entries reloc_nodes]; lines.
Qed.
Lemma filtered ls : clean (filter is_todo ls).
Proof. intros n D I. apply filter_In in I as [_ Bad]. destruct D; discriminate. Qed.
Local Ltac storage := scan ltac:(first [simple apply relocs | simple apply filtered]).
Lemma global n lk a items : clean (data_object n lk a items).
Proof.
  unfold data_object. destruct (linkage_flags lk) as [[l flags]|]; [|lines].
  pose proof (payloads items 0 []) as C. destruct (payload_items items 0 []) as [[ls size] rs]. cbn [fst] in C. storage.
Qed.
Lemma tls n lk a items : clean (thread_local_object n lk a items).
Proof.
  unfold thread_local_object. pose proof (payloads items 0 []) as C.
  destruct (payload_items items 0 []) as [[ls size] rs]. cbn [fst] in C. storage.
Qed.
Lemma data n lk a items : clean (data_lines n lk a items).
Proof.
  destruct lk; try apply global.
  - apply tls.
  - destruct items as [|[| |s [| |]| |] [|i rest]]; try apply global. cbn [data_lines]. lines.
  - destruct items; [cbn [data_lines]; lines|apply global].
  - destruct items; [apply empty|apply global].
Qed.
Lemma alias sy n lk t : clean (alias_lines sy n lk t).
Proof. unfold alias_lines. lines. Qed.
