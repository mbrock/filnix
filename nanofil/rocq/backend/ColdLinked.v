(** A linked call suspends one file and runs another with its own
    globals. We follow the same table through argument conversion,
    execution and cleanup. Only calls outside the image need a promise
    about the atomic map. *)
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate
  Identity Steps ExternalCalls ExternalMachine.
From Backend Require Import LocatedBindings LocatedMemory LocatedResult OpenIR LinkedIR ColdPermission ColdWalk.
From Backend Require ColdContents ColdAtomic ColdAddress LinkedRows LinkedExact Marked LocalEnd LocalPop.
Import ListNotations.
Local Open Scope Z_scope.

Section Image.
Variable extra : list ptr.
Variable L : links.

(** We keep the linker's choice of destination and the actual crossing
    witness. At an unresolved name, the frame must hold for the very
    memory that the library returned. *)
Fixpoint depth (n : nat) : OpenIR.effect := fun ge s xs m o t =>
  match L ge (site_name s) with
  | None => E_roots extra ge s xs m o t /\ ColdAtomic.frame extra ge xs m t
  | Some (dst,f) => match n with
    | O => False
    | S k => fn_name f = site_name s /\ find_fn dst (site_name s) = Some (Defined f) /\
        crossing (depth k) dst f s xs m o t
    end
  end.
Definition framed : OpenIR.effect := fun ge s xs m o t => exists n, depth n ge s xs m o t.

Lemma erase n : includes (depth n) (E_n_roots extra L n).
Proof.
  induction n as [|n IH]; intros ge s xs m o t; cbn [depth E_n_roots]; unfold extend_roots;
    destruct (L ge (site_name s)) as [[dst f]|]; try tauto.
  intros [Name [Found Run]]. exact (conj Name (conj Found (lift_crossing _ _ IH _ _ _ _ _ _ _ Run))).
Qed.

Theorem linked : includes framed (E_link_roots extra L).
Proof. intros ge s xs m o t [n Run]. exists n. exact (erase n _ _ _ _ _ _ Run). Qed.

Definition targets := forall ge n dst f, L ge n = Some (dst,f) -> valid (ge_module dst) = Some true /\
  In (IFunc f) (ge_module dst) /\ ge_free dst = free_res /\ canonical_environment dst.

Variable p : Z.
Local Abbreviation tag := (mark p).

(** A variadic callee can read both the converted fixed arguments and
    the original packet. Both lists retain the caller's permissions. *)
Lemma enter ge s xs m dst f ys cv fr fuel : targets -> L ge (site_name s) = Some (dst,f) ->
  input p extra L ge s xs m ->
  indirect_call_conv f (site_result s) (site_args s) xs = Some (Converted ys cv) ->
  packet_frame f (ys,xs) = Some fr ->
  cursor p extra dst m (mkConfig fr [] m fuel) /\ compatible_return f (mkPending (site_result s) cv).
Proof.
  intros T Link (Canon & Empty & [_ Globals] & (_ & Aux & Args) & Roots & Forms & _) Conv Frame.
  destruct (T _ _ _ _ Link) as (V & Member & _).
  assert (X : Forall (Marked.clean tag m) xs).
  { apply Forall_forall. intros [n|q|a b] I; [exact Logic.I|now apply Args|exact Logic.I]. }
  unfold indirect_call_conv in Conv. destruct (Nat.ltb _ _) eqn:Len; [discriminate|].
  destruct (map2_option _ _ _) eqn:Map; [|discriminate]. injection Conv as -> <-.
  split.
  - split.
    + split; [exact Canon|]. split.
      * split; [exact I|]. eapply entry_form; [exact V|exact Member| |exact Frame].
        assert (Typed : Forall2 form (map fst (fn_params f)) ys).
        { eapply convert_words; [exact Forms|rewrite length_map with (f:=arg_class); now apply Nat.ltb_ge|rewrite firstn_map; exact Map]. }
        cbn [fst]. rewrite firstn_all2; [exact Typed|apply Forall2_length in Typed; rewrite length_map in Typed; lia].
      * split; [|exact Roots]. split; [|constructor]. split.
        -- exact (conj (Globals _ _ _ _ Link) (conj Aux (fun _ H => False_rect _ H))).
        -- split; [|constructor]. refine (Marked.clean_packet _ _ _ _ _ _ _ X Frame).
           eapply Marked.clean_map; [|apply Marked.clean_first; exact X|exact Map].
           intros a x y H Y. exact (Marked.clean_generic _ _ (fst a) (snd a) _ _ H Y).
    + split; [split; [exact (ColdAddress.packet p _ _ _ _ V Member Frame)|constructor]|].
      split; [|apply ColdContents.refl]. eapply (LinkedRows.enter_book m m [] f (ys,xs) fr);
        [apply LinkedRows.begin_book; [exact Empty|intros b (? & [] & _)]|exact Frame].
  - unfold compatible_return. cbn [pd_conv pd_res]. destruct (fn_ret f); cbv beta iota zeta delta [orb]; try (left; reflexivity).
    all: destruct (same_words _ _); [right; reflexivity|reflexivity].
Qed.

(** The caller takes the converted result and the table contents from
    the same final configuration. Cleanup changes neither the shadow
    words nor the identities of the live globals. *)
Theorem body E ge s xs m o t dst f : targets -> handles p extra L E -> L ge (site_name s) = Some (dst,f) ->
  crossing E dst f s xs m o t -> input p extra L ge s xs m -> answer p s m o t.
Proof.
  intros T IH Link (ys & cv & fr & fuel & ir & raw & Conv & Frame & _ & Run & Stack & Last & Pop & Out) Pre.
  destruct (T _ _ _ _ Link) as (V & Member & Free & Env).
  destruct (enter _ _ _ _ _ _ _ _ _ fuel T Link Pre Conv Frame) as [Start Compatible].
  destruct Pre as (_ & _ & G & _ & _ & _ & Ordinary).
  destruct (path p extra L E dst m _ _ V Free Env IH G Run Start) as ((Canon & Form & Safe & _) & _ & Book & Keep).
  assert (Root : fr_fn (c_frame ir) = f).
  { pose proof (LinkedExact.root_path _ _ _ _ Run) as R. unfold LinkedExact.root in R. rewrite Stack in R.
    unfold packet_frame in Frame. destruct (Nat.ltb _ _); [discriminate|]. destruct (fn_blocks f); [discriminate|].
    injection Frame as <-. exact R. }
  assert (N : LocalEnd.normal raw) by (destruct raw; try discriminate; exact I).
  destruct (LocalEnd.terminal_by tag _ _ _ V Canon Form Safe Stack N Last) as [F Good]. rewrite Root in F.
  destruct (LocalPop.delivered_by tag _ _ _ _ _ _ Compatible Ordinary F Good Out) as [Words Accept].
  unfold LinkedRows.frames in Book. rewrite Stack in Book.
  pose proof (kept_ids_persists _ _ (invalidate_locals_kept _ _ _ Pop) (invalidate_locals_ids _ _ _ Pop)) as Later.
  split; [exact (invalidate_memory _ _ _ Canon Pop)|]. split; [exact (LinkedRows.leave_book _ _ _ _ _ Book Pop)|].
  split; [exact (ColdContents.compose _ _ _ _ Keep (ColdContents.cleanup _ _ _ _ Pop))|]. split.
  - intro a. rewrite (Marked.invalidated _ _ _ Pop). exact (Marked.transport _ _ _ _ _ Later (proj1 (proj2 (proj1 (proj1 Safe))) a)).
  - split; [|now right].
    assert (Move : forall x, Marked.clean tag (c_mem ir) x -> Marked.clean tag t x).
    { intros [n|q|a b] H; try exact I. exact (Marked.transport _ _ _ _ _ Later H). }
    destruct o; try contradiction; try exact I; try now apply Move.
    all: eapply Forall_impl; eassumption.
Qed.

Theorem returns : targets -> handles p extra L framed.
Proof.
  intros T ge s xs m o t [n Run]. revert ge s xs m o t Run.
  induction n as [|n IH]; intros ge s xs m o t Run; cbn [depth] in Run;
    destruct (L ge (site_name s)) as [[dst f]|] eqn:Link; try contradiction;
    try exact (leaf p extra L _ _ _ _ _ _ (proj1 Run) (proj2 Run)).
  exact (body _ _ _ _ _ _ _ _ _ T IH Link (proj2 (proj2 Run))).
Qed.
End Image.
