(** A variadic callee can read the packet as it was sent, even when the
    adapter converted its fixed prefix. Both lists must exclude pointers
    to the suspended caller's local objects. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Identity ExternalCalls ExternalMachine Steps.
From Backend Require Import OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin.
Import ListNotations.
Local Open Scope Z_scope.
(** Without extra marks, registration reduces to the original region check. *)
Lemma unmarked m k c : Marked.registered_cap LocalNested.clear m k c <-> registered_cap m k c.
Proof.
  destruct c; cbn [registered_cap Marked.registered_cap]; try tauto.
  all: split; [intros (r & R & K & _); now exists r|intros (r & R & K); exists r; repeat split; auto; exact I].
Qed.
(** The source check accounts for every pointer in the argument list. *)
Lemma source_words ge m xs : sources_ok ge xs m -> Forall (clean m) xs.
Proof.
  intros (_ & _ & Args). apply Forall_forall. intros [n|p|a b] InX; [exact I| |exact I].
  exact (proj2 (unmarked _ _ _) (Args p InX)).
Qed.
(** Converting the fixed parameters cannot introduce a pointer to an older local. *)
Lemma converted ge s m xs f ys cv : sources_ok ge xs m -> Forall2 form (map arg_class (site_args s)) xs ->
  indirect_call_conv f (site_result s) (site_args s) xs = Some (Converted ys cv) ->
  Forall (clean m) ys /\ Forall2 form (map fst (fn_params f)) ys /\
  compatible_return f (mkPending (site_result s) cv).
Proof.
  intros Src Forms Conv. unfold indirect_call_conv in Conv. destruct (Nat.ltb _ _) eqn:Len; [discriminate|].
  destruct (map2_option _ _ _) eqn:Map; [|discriminate]. injection Conv as <- <-.
  split.
  - eapply Marked.clean_map; [|apply Marked.clean_first; exact (source_words _ _ _ Src)|exact Map].
    intros a x y H Y. exact (Marked.clean_generic _ _ (fst a) (snd a) _ _ H Y).
  - split.
    + eapply convert_words; [exact Forms|rewrite length_map with (f:=arg_class); now apply Nat.ltb_ge|rewrite firstn_map; exact Map].
    + unfold compatible_return. cbn [pd_conv pd_res]. destruct (fn_ret f); cbv beta iota zeta delta [orb]; try (left; reflexivity).
      all: destruct (same_words _ _); [right; reflexivity|reflexivity].
Qed.
(** A read-only pointer could still reveal the saved bytes, so we exclude both forms. *)
Definition apart b c := c <> Obj b /\ c <> Ro b.
(** No temporary may hold a pointer to this object. *)
Definition avoids b (e:Semantics.env) := forall n p, lookup n e = Some (WPtr p) -> apart b (ptr_cap p).
(** The exclusion also covers bindings that a later return can restore. *)
Definition separate b c := avoids b (fr_env (c_frame c)) /\
  Forall (fun saved => avoids b (fr_env (fst saved))) (c_callers c).
(** Updating one temporary preserves the exclusion when the new word satisfies it. *)
Lemma put_away b e n x : avoids b e -> (forall p, x = WPtr p -> apart b (ptr_cap p)) -> avoids b (put n x e).
Proof.
  intros E X d p. rewrite lookup_put_name. destruct (name_eqb d n); [intros [= H]; now apply X|apply E].
Qed.
(** An ordinary word cannot name a region whose kind is stack. *)
Lemma clean_away m b r x : object_region b (m_regions m) = Some r -> r_kind r = Stack -> clean m x ->
  forall p, x = WPtr p -> apart b (ptr_cap p).
Proof.
  intros At K C p ->. change (Marked.ordinary LocalNested.clear m (ptr_cap p)) in C. split; intro Bad; rewrite Bad in C;
  destruct C as (s & S & N & _); congruence.
Qed.
(** Binding the arguments leaves the older stack object out of reach in the new frame. *)
Lemma packet_away m b r f xs packet fr : object_region b (m_regions m) = Some r -> r_kind r = Stack ->
  Forall (clean m) xs -> packet_frame f (xs,packet) = Some fr -> avoids b (fr_env fr).
Proof.
  intros At K X F. unfold packet_frame in F. destruct (Nat.ltb _ _); [discriminate|].
  destruct (fn_blocks f); [discriminate|]. injection F as <-. cbn [fr_env].
  generalize (Marked.clean_first _ _ (length (fn_params f)) _ X).
  generalize (firstn (length (fn_params f)) xs). generalize (fn_params f).
  match goal with |- forall ps ws, _ -> avoids _ (fold_left ?step _ _) =>
    enough (Fold : forall ps ws e, Forall (clean m) ws -> avoids b e ->
      avoids b (fold_left step (combine ps ws) e)) by (intros; apply Fold; [assumption|intros n p; discriminate]) end.
  intro ps. induction ps as [|[k d] ps IH]; intros [|x ws] e All Old; try exact Old.
  inversion All; subst. cbn [combine fold_left]. apply IH; [assumption|apply put_away; [exact Old|eapply clean_away; eassumption]].
Qed.
Section Image.
Context {count:nat} (files:Fin.t count -> file).
(** Each step preserves the typing of bindings, the sources of pointers
    and the objects that were on the stack when this call began. *)
Definition state ge m c := canonical_memory (c_mem c) /\ ImageExtended.identities files (c_mem c) /\
  state_form (ge_module ge) c /\ Marked.safe_state LocalNested.clear ge c /\
  LinkedRows.book m (c_mem c) (LinkedRows.frames c) /\ intact m (c_mem c) /\
  forall b r, object_region b (m_regions m) = Some r -> r_kind r = Stack -> r_life r = Live -> separate b c.
(** A linked call starts the invariant with the provider's own globals. *)
Lemma push ge s m xs j f ys cv fr fuel : let dst := SelectCrossEdge.env (files j) in
  valid (ge_module dst) = Some true -> In (IFunc f) (ge_module dst) -> input files ge s xs m ->
  indirect_call_conv f (site_result s) (site_args s) xs = Some (Converted ys cv) ->
  packet_frame f (ys,xs) = Some fr -> state dst m (mkConfig fr [] m fuel).
Proof.
  intros dst V M (Canon & Empty & G & Src & Forms & _) Conv Frame.
  destruct (converted _ _ _ _ _ _ _ Src Forms Conv) as (Clean & Typed & _).
  split; [exact Canon|]. split; [exact G|]. split.
  - split; [exact I|]. eapply entry_form; [exact V|exact M| |exact Frame]. cbn [fst].
    rewrite firstn_all2; [exact Typed|apply Forall2_length in Typed; rewrite length_map in Typed; lia].
  - split.
    + split; [|constructor]. split.
      * split; [intros p H; apply unmarked; exact (G j p H)|]. split; [intro a; apply unmarked; exact (proj1 (proj2 Src) a)|intros p []].
      * split; [exact (Marked.clean_packet _ _ _ _ _ _ Clean (source_words _ _ _ Src) Frame)|constructor].
    + split.
      * eapply (LinkedRows.enter_book m m [] f (ys,xs) fr); [apply LinkedRows.begin_book; [exact Empty|intros b (? & [] & _)]|exact Frame].
      * split; [apply SelectRetained.same_rows|]. intros b r At K _. split; [exact (packet_away _ _ _ _ _ _ _ At K Clean Frame)|constructor].
Qed.
End Image.
