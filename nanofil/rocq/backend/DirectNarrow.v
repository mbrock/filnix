(** A function that receives every argument in a register needs no
    mapping above the return address. We also check that no function
    allocates local objects or copies an unpinned value-only import. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics Steps ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Machine Amd64Flow Amd64File Gimso SelectRep SelectRuntime SelectTerms
  SelectCrossEdge SelectImport FunctionImage ImageViews.
From Backend Require PacketRoot ImageEnter Ownership.
From Backend Require DirectSafety DirectInventory DirectManifest.
Import ListNotations.
Local Open Scope Z_scope.
Definition registers f := snd (fst (typed_locations (Abi.fast_params (fn_params f)) Registers)) =? 0.
Definition flat f := match local_objects f with [] => true | _ => false end.
Definition pinned w md op := match op with
  | Let _ P Copy [Global n] => match find_direct n md,find_alias n md with
    | None,None => Validate.data_named md n || DirectInventory.foreign_fn w n || is_free_name n || existsb (fun it => Validate.calls_global it n) md
    | _,_ => true end
  | _ => true end.
Definition test w md it := match it with
  | IFunc f => registers f && flat f && forallb (fun b => forallb (pinned w md) (b_insts b)) (fn_blocks f)
  | _ => true end.
Definition check w md := forallb (test w md) md.
Lemma no_cold w md c : check w md = true -> DirectInventory.pending w md c.
Proof.
  intros Ok n g flag ((f & b & d & F & B & I) & _ & Direct & Alias & Data & Free & Calls) No.
  pose proof (proj1 (forallb_forall _ _) Ok _ F) as H. cbn [test] in H. apply andb_true_iff in H as [_ H].
  pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) H _ B) _ I) as Pin.
  cbn [pinned] in Pin. rewrite Direct,Alias,Data,No,Free,Calls in Pin. discriminate.
Qed.
Lemma no_locals w md f : check w md = true -> In (IFunc f) md -> local_objects f = [].
Proof.
  intros Ok F. pose proof (proj1 (forallb_forall _ _) Ok _ F) as H. cbn [test] in H.
  rewrite !andb_true_iff in H. destruct H as [[_ Flat] _]. unfold flat in Flat. destruct (local_objects f); congruence.
Qed.
Lemma no_overflow w md c : check w md = true -> ready w md c -> PacketRoot.overflow_backed w c.
Proof.
  intros Ok R v m Mem x Range. pose proof (proj1 (proj1 (initial_call _ _ _ R))) as F.
  pose proof (proj1 (forallb_forall _ _) Ok _ F) as H. cbn [test] in H.
  rewrite !andb_true_iff in H. destruct H as [[Reg _] _]. unfold registers in Reg. apply Z.eqb_eq in Reg.
  unfold PacketRoot.stack_end in Range. rewrite Reg in Range. destruct (PacketRoot.adapter c); lia.
Qed.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Let files := DirectManifest.image raw V providers.
Let L := DirectManifest.lookup raw V providers.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable start : id.
Variable first : function_call.
Let called := ImageEnter.called files locate units relocate V L start first.
Let W := active_world V.
Definition checked := forallb (fun i => check (at_file V i) (program (files i))) (Ownership.enumerate count).
Hypothesis Good : forall i, built (files i).
Hypothesis Fixed : ready (at_file V start) (program (files start)) first.
Definition member i c := In (IFunc (call_function c)) (program (files i)).
Lemma linked ge n i b : L ge n = Some (env (files i),callee b) -> In (IFunc (callee b)) (program (files i)).
Proof.
  unfold L,DirectManifest.lookup,DirectManifest.binding_at. destruct (find_fn ge n); [discriminate|].
  destruct (DirectManifest.owner providers n) as [j|]; [|discriminate]. destruct (fast_object _ _) as [[sig x]|]; [|discriminate].
  destruct (find_fn _ _) as [[f|]|] eqn:Found; try discriminate. intros [= E G].
  rewrite E,G in Found. pose proof (find_fn_in _ _ _ Found) as InF.
  rewrite <- (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good i)))))). exact InF.
Qed.

(** We need the callee's declaration before we know that it can start.
    Each lookup supplies that declaration. Saving the caller's declaration
    with its frame lets us recover it after a return. *)
Lemma explained log rest j i D c : explains files locate units V L start first log rest j i D c ->
  member i c /\ Forall (fun fr => member (owner fr) (parent fr)) rest.
Proof.
  intro Why. induction Why.
  - split; [exact (proj1 (proj1 (initial_call _ _ _ Fixed)))|constructor].
  - split; [apply (linked (env A) (site_name site) j b); exact (proj1 H1)|constructor; tauto].
  - split; [apply (linked (env A) (site_name site) j b); exact (proj1 H0)|constructor; tauto].
  - split; [apply (linked (env A) (site_name site) j b); exact (proj1 H2)|constructor; tauto].
  - split; [tauto|constructor; tauto].
  - destruct IHWhy as [_ Tail]. inversion Tail; subst; auto.
Qed.
Definition below i D c := called i D c /\ stack (call_machine c) < stack (call_machine first).
Theorem resources (sites : world -> id -> function_call -> Prop) : checked = true -> PacketRoot.stack_space (at_file V start) first ->
  (forall i D c, below i D c -> honest (W i D) (rt (files i))) ->
  (forall i D c, below i D c -> sites (W i D) i c) ->
  DirectSafety.resources_for raw units V providers locate relocate start first sites.
Proof.
  intros Check Space Runtime Sites. split; [exact Space|].
  assert (Ok : forall i D, check (W i D) (program (files i)) = true).
  { intros i D. exact (proj1 (forallb_forall _ _) Check i (Ownership.full _ i)). }
  split; [intros i D c _ _ R; exact (no_overflow _ _ _ (Ok i D) R)|].
  intros i D c Called Less. pose proof (conj Called Less) as Child.
  split; [exact (no_cold _ _ _ (Ok i D))|]. split; [|exact (conj (Runtime i D c Child) (Sites i D c Child))].
  destruct Called as (log & rest & p & _ & _ & Why). pose proof (proj1 (explained _ _ _ _ _ _ Why)) as Member.
  apply flat_locals; [exact (no_locals _ _ _ (Ok i D) Member)|intros g G; exact (no_locals _ _ _ (Ok i D) G)].
Qed.
End Image.
