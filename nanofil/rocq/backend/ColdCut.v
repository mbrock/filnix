(** The IR can run between the cold check and relocation. The table
    keeps its initial contents if each byte belongs to it alone and
    no writer obtains a writable [[capability]] for it. An import must
    also leave the table's atomic slots alone. *)
From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Runtime Ops Semantics Machine
  Steps Identity ExternalCalls ExternalMachine.
From Backend Require Import Amd64Word Amd64Memory Amd64Published OpenIR SelectLocalFrame
  FrozenCold ColdPublication ColdContents.
Import ListNotations.
Local Open Scope Z_scope.

Lemma growth p m born u : grows m born u -> preserves p m u.
Proof.
  intro G. induction G; [apply refl|]. eapply compose; [apply grant; eassumption|assumption].
Qed.

Definition shield p extra ge xs m t :=
  ~ supplied xs (extra ++ map snd (ge_globals ge)) m (Obj (global_id p)) /\
  forall x, cell m p x -> x mod 8 = 0 -> atomic_address t x = atomic_address m x.

Lemma imported p extra ge site xs m o t : E_roots extra ge site xs m o t ->
  shield p extra ge xs m t -> preserves p m t.
Proof.
  intros (born & u & src & wr & rel & ys & G & Offered & _ & Local & _) [Hidden Atomic].
  pose proof (proj1 (local_effect_kept _ _ _ _ _ _ Local)) as Rows.
  destruct Local as (Ids & Regions & Writes & _).
  pose (v := mkMem (m_bytes t) (m_regions t) (m_aux t) (atomic_address u)).
  assert (P : preserves p u v).
  { apply local_rows; [exact Rows| |].
    - intros b r [F [Kind Life]]. destruct (Ids _ _ F) as (r' & A).
      destruct (Regions _ _ A) as (old & O & [E|(_ & K & _)]); cbn [v m_regions]; congruence.
    - intros x [Own (r & [F [Kind Life]] & Range)].
      assert (N : ~ write_authority wr born u x).
      { intros [(s & Member & (_ & d & obj & Eq & At & _ & Access) & Hit)|
                (d & obj & _ & At & K & _ & Hit)].
        - pose proof (write_owner _ _ _ _ _ _ _ Own Access Hit) as Owner.
          specialize (Offered s (in_or_app _ _ _ (or_intror Member))).
          rewrite Eq,Owner in Offered. contradiction.
        - pose proof (proj2 Own _ _ At Hit) as Eq. subst d. congruence. }
      destruct (Writes x N) as [B A]. split; [exact B|]. split; [exact A|reflexivity]. }
  destruct (compose _ _ _ _ (growth p _ _ _ G) P) as [Keep Same].
  split; [exact Keep|]. intros x C. destruct (Same x C) as [X [B [A _]]].
  split; [exact X|]. split; [exact B|]. split; [exact A|now apply Atomic].
Qed.

(** Even an import with no write spans may change the atomic map.
    A void return can therefore invalidate any nonempty cold table. *)
Lemma atomic_gap ge site m p resolve x xs : site_result site = CVoid ->
  LocatedMemory.canonical_memory m -> exists t, E_safe ge site [] m RetVoid t /\
  ~ contents t p resolve (x::xs).
Proof.
  intros Void Canon. exists (mkMem (m_bytes m) (m_regions m) (m_aux m) (fun _ => Some 0)).
  split.
  - exists [],m,[],[],[],[]. split; [constructor|]. split; [contradiction|].
    split; [contradiction|]. split; [exact (local_effect_refl [] [] [] [] m)|].
    split; [exact Canon|]. split; [now rewrite Void|constructor].
  - intro C. destruct (C O x eq_refl) as (_ & _ & _ & A & _). discriminate.
Qed.

(** The guards concern only steps on the way to the relocation call.
    In particular, a call that never returns cannot spoil this prefix. *)
Definition protected p extra ge start stop := forall c d,
  open_reachable (E_roots extra) ge start c -> open_reachable (E_roots extra) ge d stop ->
  (step_rel ge c d -> guard p ge c) /\
  forall site xs o t e, open_site ge c site ->
    map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs ->
    E_roots extra ge site xs (c_mem c) o t ->
    returned_env (site_result site) o (fr_env (c_frame c)) = Some e ->
    d = resume_external c site e t -> shield p extra ge xs (c_mem c) t.

Lemma prefix p extra ge start stop : ge_free ge = free_res ->
  protected p extra ge start stop -> open_reachable (E_roots extra) ge start stop ->
  preserves p (c_mem start) (c_mem stop).
Proof.
  intros Free Guard Run. revert Guard. induction Run as [c d S|c|c d f L IH R J]; intro Guard.
  - destruct S as [c d S|c site xs o t e Site Args Effect Return].
    + eapply core; [exact Free|apply (proj1 (Guard c d (rt_refl _ _ _) (rt_refl _ _ _)) S)|exact S].
    + eapply imported; [exact Effect|].
      eapply (proj2 (Guard c _ (rt_refl _ _ _) (rt_refl _ _ _))); eauto.
  - apply refl.
  - eapply compose.
    + apply IH. intros a b A B. apply Guard; [exact A|eapply rt_trans; eassumption].
    + apply J. intros a b A B. apply Guard; [eapply rt_trans; eassumption|exact B].
Qed.

(** The check fixes the size and alignment of each pointer. Exclusivity
    covers its eight bytes, while only the first byte holds the shadow. *)
Theorem at_cut md resolve table n its p ks u extra ge start stop :
  test_array md resolve table n its p ks (c_mem start) u = true ->
  EntryHeap.fresh (c_mem start) ->
  (forall x, p <= x < p + 8 * Z.of_nat (length its) -> exclusive (c_mem start) (global_id p) x) ->
  ge_free ge = free_res -> protected p extra ge start stop ->
  open_reachable (E_roots extra) ge start stop -> contents (c_mem stop) p resolve its.
Proof.
  intros Test Fresh Own Free Guard Run i x Hit.
  destruct (prefix _ _ _ _ _ Free Guard Run) as [Keep Same].
  destruct (cold_contents _ _ _ _ _ _ _ _ _ Test Fresh i x Hit) as
    [(r & At & Pos) [Value [Cap [Plain (leaf & LiveLeaf)]]]].
  destruct (bounds _ _ _ (proj2 (proj2 (retained_heap _ _ _ _ _ _ _ _ _ Test)))) as
    (_ & obj & F & Kind & Life & End). rewrite At in F. injection F as <-.
  assert (G : live_global (c_mem start) (global_id p) r) by (unfold live_global; auto).
  assert (Inside : (i < length its)%nat) by (apply nth_error_Some; congruence).
  assert (Bytes : forall j, 0 <= j < 8 ->
    same (c_mem start) (c_mem stop) (p + 8 * Z.of_nat i + j)).
  { intros j Range. apply Same. unfold pointer_position in Pos. split; [apply Own; lia|].
    exists r. split; [exact G|lia]. }
  specialize (Bytes 0 ltac:(lia)) as Head. rewrite Z.add_0_r in Head.
  destruct Head as [_ [Aux Atomic]]. split.
  - exists r. split; [exact (proj1 (Keep _ _ G))|exact Pos].
  - split; [rewrite <- Value; apply read_at_agree; intros j J; exact (proj1 (Bytes j J))|].
    split; [unfold aux_at; now rewrite Aux|]. split.
    + now rewrite Atomic by exact (proj2 (proj2 Pos)).
    + exists leaf. exact (Keep _ _ LiveLeaf).
Qed.
