(** The object encoder resolves jumps with a table of label addresses.
    A repeated name could send a jump to the wrong block. We prove
    that whenever the encoder succeeds, its input passes the label
    test we use to follow a failed [[access]] check to its reporter. *)

From Stdlib Require Import String ZArith List Lia.
From Nanofil Require Import Maps.
From Backend Require Import Asm Layout Encode Amd64Labels.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ## The symbol table

    The encoder records the section of each label when it sees the
    definition. Updating a symbol must preserve every other symbol,
    even when two names occupy the same hash bucket. *)

Local Lemma assoc_drop_other {A} x y (bucket : list (string * A)) :
  String.eqb y x = false -> assoc x (assoc_drop y bucket) = assoc x bucket.
Proof.
  intro Ne. induction bucket as [|[k v] rest IH]; [reflexivity|].
  cbn [assoc_drop assoc]. destruct (String.eqb k y) eqn:E.
  - apply String.eqb_eq in E. subst k. now rewrite Ne.
  - cbn [assoc]. now rewrite IH.
Qed.

Local Lemma find_add {A} x y (v : A) m :
  sm_find x (sm_add y v m) = if String.eqb y x then Some v else sm_find x m.
Proof.
  unfold sm_find, sm_add.
  destruct (Z.eq_dec (string_hash y 0) (string_hash x 0)) as [E|E].
  - rewrite ZF.add_eq_o by exact E. cbn [assoc].
    destruct (String.eqb y x) eqn:Ne; [reflexivity|].
    rewrite assoc_drop_other by exact Ne. rewrite E.
    destruct (ZMap.find _ m); reflexivity.
  - rewrite ZF.add_neq_o by exact E. destruct (String.eqb y x) eqn:Ne; [|reflexivity].
    apply String.eqb_eq in Ne. congruence.
Qed.

Local Lemma get_put st x y v :
  get_sym (put_sym st y v) x = if String.eqb y x then v else get_sym st x.
Proof.
  unfold get_sym, put_sym. cbn [p_syms]. rewrite find_add.
  now destruct (String.eqb y x).
Qed.

Local Lemma get_added st it data x :
  get_sym (add_item st it data) x = get_sym st x.
Proof. reflexivity. Qed.

Local Definition binding (y : sym) := (s_def y, s_set y).

Local Lemma update_preserves st x y f :
  (forall v, binding (f v) = binding v) ->
  binding (get_sym (upd_sym st y f) x) = binding (get_sym st x).
Proof.
  intro E. unfold upd_sym. rewrite get_put. destruct (String.eqb y x) eqn:Same.
  - apply String.eqb_eq in Same. now subst y.
  - reflexivity.
Qed.

(** Instructions may mark a symbol for thread-local storage. That
    flag does not affect the section of a label. *)
Local Lemma instruction_preserves regs forms st op suffix os st' x :
  step regs forms st (Ins op suffix os) = inl st' ->
  binding (get_sym st' x) = binding (get_sym st x).
Proof.
  unfold step.
  destruct (sm_find _ forms), (dec_all regs os) as [ps|]; try discriminate.
  destruct (encode_form _ _ _); [|discriminate].
  intro H. injection H as <-.
  set (init := if is_got ps then _ else _).
  assert (E : binding (get_sym init x) = binding (get_sym st x)).
  { unfold init. now destruct (is_got ps). }
  clearbody init. induction (tpoff_syms ps) as [|s rest IH] in init, E |- *.
  - exact E.
  - apply IH. rewrite update_preserves by reflexivity. exact E.
Qed.

(** Only a .set directive for the symbol itself can change its
    binding. Even a switch to another section keeps that binding. *)
Local Lemma directive_preserves regs forms st d st' x :
  step regs forms st (Dir d) = inl st' ->
  (forall e, d <> DSet (LSym x) e) ->
  binding (get_sym st' x) = binding (get_sym st x).
Proof.
  intros H Other. destruct d; cbn [step] in H;
    repeat match type of H with
    | (match ?e with _ => _ end) = _ => destruct e
    end; try discriminate; injection H as <-;
    try reflexivity; try (apply update_preserves; reflexivity).
  - unfold switch. destruct (String.eqb _ _); [reflexivity|].
    destruct (take_sec _ _) as [found tmp].
    destruct (take_sec _ _) as [[c|] rest]; reflexivity.
  - rewrite get_put. destruct (String.eqb _ x) eqn:E; [|reflexivity].
    apply String.eqb_eq in E. subst. exfalso. eapply Other. reflexivity.
Qed.

(** An alias requires a name without a label. It leaves that name
    bound, so a later label cannot take it either. *)
Local Lemma alias_step regs forms st x e st' :
  step regs forms st (Dir (DSet (LSym x) e)) = inl st' ->
  s_def (get_sym st x) = None /\ binding (get_sym st' x) <> (None, None).
Proof.
  cbn [step]. destruct (s_def (get_sym st x)); [discriminate|].
  destruct (flat e) as [[[t|] a]|]; try discriminate.
  intros [= <-]. rewrite get_put, String.eqb_refl. repeat split. discriminate.
Qed.

(** ## The lines that remain

    We work backwards from the last line. The remaining labels must
    be distinct and unbound. An alias may reuse an alias name, but
    no label on either side of the directive may have that name. *)

Local Definition fresh (st : pstate) (ls : list line) :=
  NoDup (symbolic_labels ls) /\
  (forall x, In x (symbolic_labels ls) -> binding (get_sym st x) = (None, None)) /\
  forall x e, In (Dir (DSet (LSym x) e)) ls ->
    s_def (get_sym st x) = None /\ ~ In x (symbolic_labels ls).

Local Lemma fresh_nil st : fresh st [].
Proof. split; [constructor|]. split; intros; contradiction. Qed.

Local Lemma fresh_step regs forms st l st' ls :
  step regs forms st l = inl st' ->
  fresh st' ls -> fresh st (l :: ls).
Proof.
  intros Run [Unique [New Aliases]].
  destruct l as [[n|s]|m|op suffix os|d]; [discriminate| | | |].
  - cbn [step] in Run. destruct (s_def (get_sym st s)) eqn:Def; [discriminate|].
    destruct (s_set (get_sym st s)) eqn:Unset; [discriminate|]. injection Run as <-.
    split.
    + constructor; [|exact Unique]. intro Seen.
      specialize (New s Seen).
      rewrite get_added, get_put, String.eqb_refl in New. discriminate.
    + split.
      * intros x [<-|Seen]; [unfold binding; now rewrite Def,Unset|].
        specialize (New x Seen). rewrite get_added, get_put in New.
        destruct (String.eqb s x); [discriminate|exact New].
      * intros x e [Bad|Seen]; [discriminate|]. destruct (Aliases x e Seen) as [Free Absent].
        rewrite get_added, get_put in Free. destruct (String.eqb s x) eqn:Eq; [discriminate|].
        apply String.eqb_neq in Eq. split; [exact Free|]. intros [Same|InTail]; contradiction.
  - injection Run as <-. split; [exact Unique|]. split; [exact New|].
    intros x e [Bad|Seen]; [discriminate|now apply (Aliases x e)].
  - split; [exact Unique|]. split.
    + intros x Seen. rewrite <- (instruction_preserves _ _ _ _ _ _ _ x Run). now apply New.
    + intros x e [Bad|Seen]; [discriminate|]. destruct (Aliases x e Seen) as [Free Absent].
      split; [|exact Absent]. change (fst (binding (get_sym st x)) = None).
      now rewrite <- (instruction_preserves _ _ _ _ _ _ _ x Run).
  - split; [exact Unique|]. split.
    + intros x Seen. rewrite <- (directive_preserves _ _ _ _ _ x Run); [now apply New|].
      intros e Eq. subst d. exact (proj2 (alias_step _ _ _ _ _ _ Run) (New x Seen)).
    + intros x e [Head|Seen].
      * injection Head as ->. destruct (alias_step _ _ _ _ _ _ Run) as [Free Bound].
        split; [exact Free|]. intro L. exact (Bound (New x L)).
      * destruct (Aliases x e Seen) as [Free Absent]. split; [|exact Absent].
        destruct (s_def (get_sym st x)) eqn:Def; [|reflexivity].
        assert (Other : forall t, d <> DSet (LSym x) t).
        { intros t Eq. subst d. destruct (alias_step _ _ _ _ _ _ Run) as [Before _]. congruence. }
        pose proof (directive_preserves _ _ _ _ _ x Run Other) as Same.
        unfold binding in Same. congruence.
Qed.

(** Each batch consumes its full allowance or exhausts the input.
    In particular, the fuel in [steps_runs] never runs out with
    labels still to inspect. *)
Local Lemma fresh_batch regs forms n st ls st' rest :
  steps_n regs forms n st ls = inl (st', rest) ->
  length rest = (length ls - n)%nat /\ (fresh st' rest -> fresh st ls).
Proof.
  revert st ls. induction n as [|n IH]; intros st [|l ls] Run;
    try (injection Run as <- <-; split; [cbn; lia|auto]).
  cbn [steps_n] in Run.
  destruct (step regs forms st l) as [mid|] eqn:Step; [|discriminate].
  destruct (IH _ _ Run) as [Len Fresh]. split; [exact Len|].
  intro H. eapply fresh_step; [exact Step|now apply Fresh].
Qed.

Local Lemma fresh_runs regs forms fuel st ls st' :
  (length ls <= fuel)%nat ->
  steps_runs regs forms fuel st ls = inl st' ->
  fresh st ls.
Proof.
  revert st ls. induction fuel as [|fuel IH]; intros st [|l ls] Bound Run;
    try apply fresh_nil; [cbn in Bound; lia|].
  cbn [steps_runs] in Run.
  destruct (steps_n regs forms 256 st (l :: ls)) as [[mid rest]|] eqn:Batch;
    [|discriminate].
  destruct (fresh_batch _ _ _ _ _ _ _ Batch) as [Len Fresh].
  apply Fresh. eapply IH; [|exact Run]. cbn [length] in Bound, Len. lia.
Qed.

(** The certificate applies to the complete input of the encoder.
    It therefore also rules out duplicate labels in different
    functions or sections of the same object. *)
Theorem encode_lines_unique rest_first ls o :
  encode_lines rest_first ls = inl o -> unique_labels ls = true.
Proof.
  unfold encode_lines.
  destruct (steps _ ls) as [st|] eqn:Run; [|discriminate].
  intros _. apply unique_labels_spec.
  exact (proj1 (fresh_runs _ _ _ _ _ _ (Nat.le_refl _) Run)).
Qed.

(** A successful object cannot give an alias the name of a block,
    even when the two definitions lie in different batches. *)
Theorem encode_lines_disjoint rest_first ls o x e :
  encode_lines rest_first ls = inl o ->
  In (Dir (DSet (LSym x) e)) ls -> ~ In x (symbolic_labels ls).
Proof.
  unfold encode_lines. destruct (steps _ ls) as [st|] eqn:Run; [|discriminate].
  intros _ Alias. destruct (fresh_runs _ _ _ _ _ _ (Nat.le_refl _) Run) as [_ [_ A]].
  exact (proj2 (A x e Alias)).
Qed.

(** A function in a larger module inherits the certificate.
    Either emitter can use it to identify its failure blocks. *)
Corollary encoded_function_unique rest_first pre code post o :
  encode_lines rest_first (pre ++ code ++ post) = inl o ->
  unique_labels code = true.
Proof.
  intro Run. apply encode_lines_unique, unique_labels_spec in Run.
  rewrite !symbolic_labels_app in Run.
  apply NoDup_app_remove_l, NoDup_app_remove_r in Run.
  now apply unique_labels_spec.
Qed.

(** The encoder must remember the first definition across a batch
    boundary and a change of section. The diagnostic identifies
    the shared failure label that the two sections would define. *)
Example duplicate_failure_label :
  encode_lines false
    (label ".Lf..fail.8.0.8" :: repeat (Dir (DZero (LInt 1))) 255 ++
     [Dir (DSection SRodata); label ".Lf..fail.8.0.8"]) =
  inr "duplicate label .Lf..fail.8.0.8".
Proof. vm_compute. reflexivity. Qed.

(** A declaration before a definition and a size directive after it
    are normal parts of a function. Neither is a second label. *)
Example declared_function :
  match encode_lines false [Dir (DGlobl (LSym "f")); label "f"; label ".Lf.entry";
                            Dir (DSize (LSym "f"))] with
  | inl _ => true
  | inr _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** An alias can refer to a label. It cannot also define the name
    of a label, whichever definition the encoder sees first. *)
Local Definition alias_f := Dir (DSet (LSym "g") (ELit (LSym "f"))).
Example label_and_alias :
  encode_lines false [label "f"; label "g"; alias_f] = inr "label and alias g" /\
  encode_lines false [alias_f; label "f"; label "g"] = inr "label and alias g" /\
  match encode_lines false [Dir (DGlobl (LSym "g")); alias_f; label "f"] with
  | inl _ => true
  | inr _ => false
  end = true.
Proof. vm_compute. repeat split. Qed.
