(** The public entry may load two stack arguments before the private
    label. Neither load changes a home register. The following stores
    save the caller's registers and thread pointer before the callee
    begins to install its arguments. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Frame
  Amd64Machine Amd64Step Amd64Flow Amd64AuditDecode Amd64AllocatedHome
  Amd64Survives Amd64StaticUsesLines Amd64AuditInterface Amd64EmitFrame Amd64EmitStack
  Amd64EmitListing Amd64Labels Located LocatedAllocation SelectDriver SelectRep SelectInstall SelectHomes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition untouched (rs : gpr -> word_source) := forall h, rs (home_register h) = Original (home_register h).

Local Definition load f l :=
  (l = ins "mov" "q" [mem 8 "rsp"; reg "rsi"] /\ In (LocStack 0) (inputs f)) \/
  (l = ins "mov" "q" [mem 16 "rsp"; reg "rax"] /\ In (LocStack 1) (inputs f)).

Local Lemma loads f ws ls acc : incl ls (inputs f) -> Forall (load f) acc ->
  Forall (load f) (private_shim_acc ws ls acc).
Proof.
  revert ls acc. induction ws as [|w ws IH]; intros [|l ls] acc Sub All;
    cbn [private_shim_acc]; try (unfold rev'; rewrite <- rev_alt; now apply Forall_rev).
  apply IH; [intros a I; apply Sub; now right|].
  destruct l as [| |i]; try exact All. unfold private_reg. destruct (class_half _); [|exact All].
  destruct (Z.eqb_spec i 0) as [->|N].
  - constructor; [left; split; [reflexivity|apply Sub; now left]|exact All].
  - destruct (Z.eqb_spec i 1) as [->|M]; [|exact All].
    constructor; [right; split; [reflexivity|apply Sub; now left]|exact All].
Qed.

Lemma public sy f pl rc : lower_function sy f = Some pl ->
  exists rs, shim_regs (private_body f) Original (shim f pl rc) = Some rs /\ untouched rs.
Proof.
  intros L. unfold shim. destruct (has_private_entry _) eqn:H; [|now exists Original].
  unfold has_private_entry in H. apply andb_true_iff in H as [_ Ret]. destruct (pl_return _); [|discriminate].
  assert (Words : pl_incoming (entry_plan f pl) = fast_params (body_params f)).
  { pose proof (lowered_words _ _ _ L) as W.
    unfold entry_plan,share_param_lowers. destruct (shared_flights _); exact W. }
  rewrite Words. destruct (typed_locations _ _) as [[ls n] x] eqn:T.
  assert (Sub : incl ls (inputs (private_body f))) by (unfold inputs; cbn [private_body fn_params]; rewrite T; apply incl_refl).
  pose proof (loads _ (fast_params (body_params f)) _ [] Sub (Forall_nil _)) as All.
  enough (forall rs, untouched rs -> exists out,
    shim_regs (private_body f) rs (private_shim_acc (fast_params (body_params f)) ls [] ++
      [label (private_label (cx_name (rc_cx rc)))]) = Some out /\ untouched out) as Run by (apply Run; now intro).
  induction All as [|l lines Case All IH]; intros rs U; [now exists rs|].
  assert (Stack : forall i, In (LocStack i) (inputs (private_body f)) -> stack_arg (private_body f) (16+8*i) = true).
  { intros i I. apply existsb_exists. exists (LocStack i). split; [exact I|apply Z.eqb_refl]. }
  destruct Case as [[-> I]|[-> I]].
  - specialize (Stack 0 I). change (stack_arg (private_body f) 16 = true) in Stack.
    simpl shim_regs. rewrite Stack. apply IH.
    intro h. destruct h; apply U.
  - specialize (Stack 1 I). change (stack_arg (private_body f) 24 = true) in Stack.
    simpl shim_regs. rewrite Stack. apply IH.
    intro h. destruct h; apply U.
Qed.

(** We can start the remaining symbolic execution with the saved
    words already in place. The displacement bound comes from the
    subtraction that opened the frame, even in a leaf function. *)
Definition save im (rd : hreg * Z) := put_slot im (snd rd) (Original (home_register (fst rd))).

Definition installed rc rs := put_slot (fold_left save (rc_saves rc) (start_image rs))
  (thread_offset rc) (Original RDI).

Section Prefix.
Context (rc : rctx) (count : Z).
Hypothesis Ready : frame_ready rc count.
Hypothesis Fits : frame_encodable (rc_cx rc).

Lemma word d : frame_word (rc_cx rc) d ->
  fits_signed S32 (-d) = true /\ slot_test rc d = true.
Proof.
  intros [Bounds Align]. pose proof (base_bounds _ _ Ready).
  unfold slot_test,depth. rewrite fits_signed_iff,!andb_true_iff,!Z.leb_le,Z.eqb_eq.
  change (size_modulus S32 / 2) with 2147483648. unfold frame_encodable in Fits. lia.
Qed.

Local Lemma store f names im d name r : frame_word (rc_cx rc) d -> spells name r ->
  readable_reg r = true -> source_reg im r = Original r ->
  transfer rc f names im (ins "mov" "q" [reg name; mem (-d) "rbp"]) = Some (put_slot im d (Original r)).
Proof.
  intros Bounds Name Read Src. destruct (word _ Bounds) as [Fit Test].
  pose proof (decode_stack_store _ _ _ Fit Name) as Dec. unfold ins in Dec |- *.
  cbn [transfer]. rewrite Dec. cbn [move store_source]. rewrite Read,Src,Z.opp_involutive,Test. reflexivity.
Qed.

Local Lemma saves f names waiting im tail : incl waiting (rc_saves rc) -> untouched (registers im) ->
  compute rc f names im (callee_save_stores waiting ++ tail) =
    compute rc f names (fold_left save waiting im) tail.
Proof.
  revert im. induction waiting as [|[h d] rest IH]; intros im Sub U; [reflexivity|].
  pose proof (proj1 (save_bounds _ _ Ready h d (Sub _ (or_introl eq_refl)))) as B.
  cbn [callee_save_stores map app compute save_store_line fst snd fold_left].
  rewrite (store _ _ _ _ _ _ B (home_spelling h)); [apply IH|destruct h; reflexivity|destruct h; apply U].
  - intros a I. apply Sub. now right.
  - exact U.
Qed.

Definition suffix f pl := skipn (List.length (rc_saves rc) + 1) (transfers f pl rc).

Lemma prefix f pl rs : pl_return pl = Registers -> untouched rs ->
  compute rc (private_body f) (symbolic_labels (allocated_tail f pl rc)) (start_image rs) (transfers f pl rc) =
  compute rc (private_body f) (symbolic_labels (allocated_tail f pl rc)) (installed rc rs) (suffix f pl).
Proof.
  intros Ret U. assert (E : pl_return (entry_plan f pl) = Registers).
  { unfold entry_plan,share_param_lowers. destruct (shared_flights f); exact Ret. }
  pose proof (thread_at _ _ Ready) as T. pose proof (word_bounds _ _ Ready _ _ T) as B.
  unfold suffix,transfers,rentry_lines. rewrite E. cbn [entry_regs_shift app skipn].
  unfold slot_store at 1 2. unfold with_slot at 1 2. rewrite T.
  rewrite saves by (apply incl_refl || exact U).
  cbn [app compute]. rewrite (store _ _ _ _ "rdi" RDI B eq_refl eq_refl eq_refl).
  rewrite skipn_app. unfold callee_save_stores. rewrite length_map.
  rewrite skipn_all2 by (rewrite length_map; lia).
  replace (List.length (rc_saves rc) + 1 - List.length (rc_saves rc))%nat with 1%nat by lia. reflexivity.
Qed.

Local Lemma outside saves' im d : ~ In d (map snd saves') ->
  slots (fold_left save saves' im) d = slots im d.
Proof.
  revert im. induction saves' as [|[h a] rest IH]; intros im N; [reflexivity|].
  cbn [fold_left]. rewrite IH by (intro I; apply N; now right). cbn [save slots put_slot snd].
  destruct (Z.eqb_spec d a) as [->|]; [exfalso; apply N; now left|reflexivity].
Qed.

Lemma saved rs h d : In (h,d) (rc_saves rc) -> slots (installed rc rs) d = Original (home_register h).
Proof.
  intro Member. assert (N : d <> thread_offset rc).
  { intro Eq. subst d. exact (save_only _ _ Ready _ _ Member _ (thread_at _ _ Ready)). }
  unfold installed. cbn [slots put_slot]. rewrite (proj2 (Z.eqb_neq _ _) N).
  pose proof (save_unique _ _ Ready) as Unique. generalize (start_image rs).
  revert Member Unique. generalize (rc_saves rc). intros xs I U. revert I.
  induction xs as [|[r a] rest IH]; intros I im; [contradiction|].
  inversion U as [|? ? Clear Tail]; subst. cbn [fold_left]. destruct I as [Eq|I].
  - injection Eq as <- <-. rewrite outside by exact Clear. cbn [save slots put_slot snd fst]. now rewrite Z.eqb_refl.
  - now apply IH.
Qed.

Lemma caller rs d : d <= 0 -> slots (installed rc rs) d = slots (start_image rs) d.
Proof.
  intro D. pose proof (word_bounds _ _ Ready _ _ (thread_at _ _ Ready)) as [T _].
  unfold installed. cbn [slots put_slot]. rewrite (proj2 (Z.eqb_neq d (thread_offset rc)) ltac:(lia)).
  apply outside. intros I%in_map_iff. destruct I as ([h a] & Eq & I). cbn [snd] in Eq.
  pose proof (proj1 (proj1 (save_bounds _ _ Ready _ _ I))). lia.
Qed.

Lemma unchanged rs : registers (installed rc rs) = rs /\ link (installed rc rs) = OldTop.
Proof.
  unfold installed. cbn [registers link put_slot]. generalize (rc_saves rc).
  enough (forall xs im, registers (fold_left save xs im) = registers im /\ link (fold_left save xs im) = link im)
    as H by (intro xs; apply H).
  induction xs; intro im; [now split|exact (IHxs (save im a))].
Qed.
End Prefix.
