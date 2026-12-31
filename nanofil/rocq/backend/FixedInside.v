(** The public adapter does not suspend an IR caller. We use the
    cross-file stack rules with an empty list of new [[frame]] links.
    The registered roots still belong to the public caller. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Gimso SelectTerms
  SelectRep SelectHeap SelectFootprint SelectStack SelectRuntime SelectRetained SelectContext SelectMapKeep.
From Backend Require BufferBody BufferEntry SelectReturn LocatedTyped SelectGenericRead.
Local Open Scope Z_scope.

Lemma classes f ys zs R : LocatedTyped.canonical_args f ys -> SelectGenericRead.adapted R (fn_params f) ys zs ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params f) ys.
Proof.
  unfold LocatedTyped.canonical_args. generalize (fn_params f). intros ps Canon Adapt.
  assert (Len : List.length ys = List.length ps) by (clear Canon; induction Adapt; cbn; congruence).
  rewrite firstn_all2 in Canon by lia. clear Adapt Len. revert ys Canon.
  induction ps as [|p ps IH]; intros ys C; inversion C; subst; constructor.
  - apply LocatedTyped.canonical_at_class. tauto.
  - now apply IH.
Qed.

Lemma heap w md c u K ro : let s := call_machine c in let m := call_memory c in
  BufferBody.body w md c -> preservation w md c -> private_heap s K m ro (arrays_of s) s ->
  cache_state w K m ro s -> shadow_rules w s K m (arrays_of s) s -> protected_apart w s K m (arrays_of s) s ->
  mapped u = mapped s -> private_change s s u -> metadata_kept w s u ->
  retained w s m u K ro (arrays_of s) /\ lock_state w (bytes u) (tls s) = released.
Proof.
  intros s m Body Stable Private Cache Rules Apart Map Change Meta.
  destruct (entry_stable _ _ _ Stable _ _ _ (BufferBody.memory_at_entry _ _ _ Body) Change) as [Hist Eq].
  fold s m in Hist,Eq.
  assert (Free : lock_state w (bytes u) (tls s) = released) by (rewrite Eq; exact (BufferBody.lock _ _ _ Body)).
  pose proof (Private s eq_refl (fun _ _ => conj eq_refl eq_refl)) as Current.
  pose proof (private_shadow _ _ _ _ _ _ _ Apart Change) as Same.
  split; [|exact Free]. constructor; try assumption.
  - rewrite Free. split; [constructor|]. split; [intros x X; contradiction|]. split; [auto|constructor].
  - rewrite Free. intros a X. contradiction.
  - intros t M C. apply Private; [congruence|]. intros x Out. destruct (Change x Out),(C x Out). split; congruence.
  - apply (cache_unchanged _ _ _ _ _ _ Cache). intros n g flag Entry x Range. apply Change.
    pose proof (entry_cache _ _ _ Stable n g flag Entry x Range) as Away. fold s in Away. unfold reserved,cc,cc_at in *. lia.
  - eapply protected_transport; [exact Apart|exact Current|reflexivity|exact Eq|exact Same].
  - eapply shadow_transport; [exact Rules|exact Current|auto|auto|reflexivity|reflexivity|exact Map|exact Eq|exact Same].
Qed.

Definition context_at c b K ro := let s := call_machine c in
  Context s (BufferEntry.loan c) (SelectReturn.caller_pc (call_machine b)) nil empty_frame K ro (arrays_of s) (args_of (call_function b)).

Lemma enter w md c b K ro : let s := call_machine c in let u := call_machine b in let m := call_memory c in
  BufferBody.body w md c -> call_memory b = m ->
  limit s - stack_slack + 8 <= stack u -> stack u mod 16 = 8 -> mapped u = mapped s -> borrowed c b ->
  limit u = limit s -> tls u = tls s -> stack u < stack s -> top_link s u = top_link s s ->
  retained w s m u K ro (arrays_of s) -> lock_state w (bytes u) (tls s) = released ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params (call_function b)) (call_arguments b) ->
  public_packet w b K ro -> entered (context_at c b K ro) w b.
Proof.
  intros s u m Body Mem Low Align Map Borrow Lim TLS Below Top State Free Classes Packet.
  split; [reflexivity|]. split; [fold u; lia|]. split; [exact Align|]. split.
  { intros x _. exact (f_equal (fun g => g x) Map). }
  split; [right; destruct Borrow as [E|B]; [unfold u,s in Below; rewrite E in Below; lia|exact B]|].
  split; [exact Lim|]. split; [exact TLS|]. split; [exact (Z.lt_le_incl _ _ Below)|].
  split; [rewrite Mem; exact State|]. split; [fold u; now rewrite TLS|]. split; [exact Top|].
  split; [intros p cap Bad; contradiction|]. split; [intros x Bad; contradiction|].
  split; [rewrite Mem; exact (BufferBody.memory_ok _ _ _ Body)|].
  destruct (BufferBody.regions _ _ _ Body) as [Fit Empty]. split; [now rewrite Mem|]. split; [now rewrite Mem|].
  exact (conj Classes Packet).
Qed.
