(** A raw log determines the entry label of each suspended caller.
    This lets us reject a second explanation that would give a fixed
    caller the stack loan of a variadic [[fast-generic-convention|adapter]]. *)
From Stdlib Require Import List String Ascii ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Flow Amd64File
  Amd64ProcedureLoop Amd64AuditInterface Amd64AuditOperand Gimso SelectRep SelectTerms SelectRuntime SelectContext
  SelectCrossEdge SelectImport FunctionImage ImageViews.
From Backend Require PacketRoot BufferEntry BufferedOrigin SelectLibrary SelectIndirectLink LinkedIR Text
  PizlonatePollProof Amd64LoopPredecessor.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Fixpoint clean (s : string) := match s with
  | EmptyString => True | String a t => a <> "_"%char /\ clean t end.
Lemma clean_digits fuel n s : clean s -> clean (Text.digits fuel n s).
Proof.
  revert n s. induction fuel as [|fuel IH]; intros n s H; [exact H|].
  cbn [Text.digits]. destruct (Z.div_eucl _ _) as [q r]. destruct (q =? 0); [|apply IH].
  all: change (clean (Text.digit (Z.to_nat r) ++ s)).
  all: destruct (Z.to_nat r) as [|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]; (split; [discriminate|assumption]).
Qed.
Lemma symbols a b sig : 1 <= sig -> impl_symbol 0 a <> impl_symbol sig b.
Proof.
  intros Pos Eq. unfold impl_symbol in Eq. injection Eq as E.
  assert (C : clean (Text.decimal sig)).
  { unfold Text.decimal. destruct (Z.ltb_spec sig 0); [lia|]. apply clean_digits. exact I. }
  assert (Same : Text.decimal 0 = Text.decimal sig).
  { destruct (Text.decimal sig) as [|d [|e t]]; cbn in E; try discriminate.
    - injection E as EqD _. now subst.
    - injection E as _ EqE _. destruct C as [_ [Bad _]]. congruence. }
  pose proof (PizlonatePollProof.decimal_injective 0 sig ltac:(lia) ltac:(lia) Same). lia.
Qed.

Lemma positive r ks sig : Abi.signature r ks = Some sig -> 1 <= sig.
Proof.
  assert (Digits : forall xs ds, all_some Abi.class_digit xs = Some ds -> 0 <= Abi.bijective_value ds).
  { induction xs as [|k xs IH]; intros ds H; cbn [all_some] in H.
    - injection H as <-. reflexivity.
    - destruct (Abi.class_digit k) as [d|] eqn:D; [|discriminate].
      destruct (all_some _ _) as [tail|]; [|discriminate]. injection H as <-.
      specialize (IH tail eq_refl). cbn [Abi.bijective_value]. destruct k; inversion D; lia. }
  unfold Abi.signature,Abi.word_codes. destruct (Abi.ret_kinds _) as [rs|]; [|discriminate].
  destruct (all_some Abi.class_digit rs) eqn:R; [|discriminate].
  destruct (all_some Abi.class_digit ks) eqn:A; [|discriminate].
  pose proof (Digits _ _ R). pose proof (Digits _ _ A).
  cbn [fst snd]. destruct (andb _ _).
  - match goal with |- Some ?z = _ -> _ => assert (P : 1 <= z) by lia end. congruence.
  - injection 1 as <-. easy.
Qed.

Lemma fixed_label w md c a : ready w md c -> call_label c <> impl_symbol 0 a.
Proof.
  intro R. destruct (proj2 (proj1 (initial_call _ _ _ R))) as (spec & v & Interface & Label & _).
  unfold function_interface in Interface. destruct (Abi.lower_function _ _) as [pl|] eqn:Low; [|discriminate].
  destruct (pl_return pl); try discriminate. destruct (selected_emitter _ _ _) as [em|]; try discriminate.
  injection Interface as <-. rewrite Label. apply not_eq_sym. apply symbols.
  unfold Abi.lower_function in Low. repeat match type of Low with
  | context [match ?e with Some _ => _ | None => _ end] => destruct e eqn:?; [|discriminate]
  end. injection Low as <-. cbn [pl_sig]. eapply positive; eassumption.
Qed.

Lemma separated origin other w md : BufferedOrigin.buffered origin = true ->
  ready w md other -> call_label origin <> call_label other.
Proof.
  intros H R Eq. pose proof (fixed_label _ _ _ (name_text (fn_name (call_function origin))) R) as Ne.
  apply orb_true_iff in H as [A|B].
  - apply andb_true_iff in A as [_ A]. apply String.eqb_eq in A. congruence.
  - unfold BufferEntry.buffer,BufferEntry.label in B.
    destruct (Abi.public_object _) as [[]|]; try discriminate; apply String.eqb_eq in B; [|congruence].
    destruct (proj2 (proj1 (initial_call _ _ _ R))) as (spec & v & Interface & Label & _).
    unfold function_interface in Interface. destruct (Abi.lower_function _ _) as [pl|]; [|discriminate].
    destruct (pl_return pl); try discriminate. destruct (selected_emitter _ _ _) as [em|]; try discriminate.
    injection Interface as <-. rewrite Eq,Label in B. discriminate B.
Qed.

Lemma fixed w md c : ready w md c -> BufferedOrigin.buffered c = false.
Proof.
  intro R. destruct (BufferedOrigin.buffered c) eqn:B; [|reflexivity].
  exact (False_rect _ (separated c c w md B R eq_refl)).
Qed.

Section Calls.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Local Abbreviation old := (explains files locate units V L start first).

Definition mark c := Some (Label (LSym (call_label c))).
Fixpoint stack_of (log : list (@event count)) : list (option line) := match log with
  | [] => [mark first]
  | into _ _ _ j q :: rest => nth_error (code (files j)) (Nat.pred q) :: stack_of rest
  | back _ _ _ _ :: rest => tl (stack_of rest) end.
Lemma label_at ls key q : label_pc ls key = Some q -> nth_error ls (Nat.pred q) = Some (Label (LSym key)).
Proof. intro H. destruct (Amd64LoopPredecessor.label_pc_source _ _ _ H) as [i [-> Hit]]. exact Hit. Qed.

(** A getter visits the provider on behalf of the caller. Its own
    label need not match that caller, but the saved labels still do. *)
Lemma labels log rest i caller D c : old log rest i caller D c ->
  exists x, stack_of log = x :: map (fun f => mark (parent f)) rest /\ (i = caller -> x = mark c).
Proof.
  induction 1; cbn zeta in *.
  { exists (mark first). auto. }
  all: destruct IHexplains as (x & Eq & Head); cbn [stack_of]; rewrite Eq.
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intros _. apply label_at. exact (proj2 (proj2 H2)).
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intros _. apply label_at. assumption.
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intros _. apply label_at. exact (proj2 (proj2 (proj2 (proj2 H3)))).
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intro E. contradict E. exact (not_eq_sym (proj1 H0)).
  - exists (mark (parent frame)). now split.
Qed.

Lemma different log before i D origin rest D' other w md : old log before i i D origin ->
  BufferedOrigin.buffered origin = true -> old log rest i i D' other -> ready w md other -> False.
Proof.
  intros A Adapter B R. destruct (labels _ _ _ _ _ _ A) as (a & H & P).
  destruct (labels _ _ _ _ _ _ B) as (b & G & Q). specialize (P eq_refl). specialize (Q eq_refl).
  rewrite H in G. injection G as Same _. apply (separated _ _ _ _ Adapter R). unfold mark in *. congruence.
Qed.

Section Roots.
Context {extra : list Values.ptr}.
Inductive buffered_call_roots : id -> nat -> machine -> id -> nat -> footprint -> function_call -> BufferedOrigin.binding ->
    footprint -> function_call -> (machine -> Prop) -> Prop :=
| public i p u j q D o how site b xs m F thread D' name :
    let A := files i in let B := files j in let w := active_world V i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    BufferedOrigin.buffered o = true -> overrides files units i name j q ->
    BufferedOrigin.direct_ask w A o how site b xs m p u F thread D' name -> direct_route L A B site b q ->
    buffered_call_roots i p u j q D o how D' c (receives_roots L extra A B w D' F c k site xs m)
| thunk i p u j q D o how site b xs m F thread D' :
    let A := files i in let B := files j in let w := active_world V i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    BufferedOrigin.buffered o = true -> BufferedOrigin.ask w A o how site b xs m p u F thread D' ->
    routes L A B site b u -> label_pc (code B) (symbol_name b) = Some q ->
    buffered_call_roots i p u j q D o how D' c (receives_roots L extra A B w D' F c k site xs m)
| named_packet i p u j q D o how site b xs m F thread D' r :
    let A := files i in let B := files j in let w := active_world V i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    BufferedOrigin.buffered o = true -> BufferedOrigin.generic_ask w (program A) (addr A) (table A) o how site b xs m p u F thread D' ->
    getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
    buffered_call_roots i p u j q D o how D' c (generic_receives_roots L extra A B w D' F c k site xs m).
End Roots.
Definition buffered_call := @buffered_call_roots [].

Lemma excludes i p u j q D o how D' c receive : buffered_call i p u j q D o how D' c receive ->
  forall log before, old log before i i D o -> forall rest z caller d req,
  ~ old (into i p u j q :: log) rest z caller d req.
Proof.
  intros Out log before Prev rest z caller d req Next.
  assert (A : BufferedOrigin.buffered o = true) by (inversion Out; assumption).
  inversion Next; subst; cbn zeta in *.
  - match goal with H : direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & R & _) & _) end.
    eapply different; [exact Prev|exact A|eassumption|exact R].
  - match goal with H : ask _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & R & _) _] end.
    eapply different; [exact Prev|exact A|eassumption|exact R].
  - match goal with H : SelectLibrary.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & R & _) & _) end.
    eapply different; [exact Prev|exact A|eassumption|exact R].
  - inversion Out; subst; cbn zeta in *.
    all: match goal with
    | H : BufferedOrigin.direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct H as (_ & _ & _ & _ & _ & (sig & _ & -> & _) & Line & _)
    | H : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & Line & _)
    | H : BufferedOrigin.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct H as (_ & _ & _ & _ & _ & _ & _ & Line & _) end.
    all: match goal with H : nth_error _ _ = Some ?l, G : helper_form ?l = _ |- _ =>
      pose proof (eq_trans (eq_sym H) Line) as Bad; injection Bad as ->; discriminate G end.
Qed.
End Calls.
