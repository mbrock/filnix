(** The loader can scatter function addresses across several read-only
    areas. If the runtime keeps each byte of a requested word mapped and
    unchanged, every later machine reads the word that startup checked. *)
From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Memory.
From Backend Require Import Amd64Machine Amd64Step Amd64Word Amd64Memory SelectRuntime SelectCrossEdge ImageViews.
From Backend Require PacketWords LocalStartup IndirectStartup RemoteFixedSite
  JointInvariant ImageEnvironment.
Local Open Scope Z_scope.

(** Each word needs eight read-only bytes. The loader can leave gaps
    between words because the machine never reads those gaps here. *)
Definition check (fixed : Z -> bool) (slots : list Z) := forallb (all_mapped 8 fixed) slots.

Lemma check_spec fixed slots : check fixed slots = true <->
  forall a, In a slots -> forall i, 0 <= i < 8 -> fixed (a+i) = true.
Proof.
  unfold check. rewrite forallb_forall. split; intros H a Member.
  - exact (proj1 (all_mapped_spec 8 fixed a) (H a Member)).
  - exact (proj2 (all_mapped_spec 8 fixed a) (H a Member)).
Qed.

Definition inventory {count:nat} (raw : Fin.t count -> file) (units : Fin.t count -> nat)
  (relocate : Fin.t count -> String.string -> option Z) (V : @views count)
  (names : list (name * Fin.t count)) (T : ImageEnvironment.table)
  (request ptr : JointInvariant.test count) :=
  PacketWords.slots raw V names ++ LocalStartup.slots raw units relocate V names ++
  IndirectStartup.slots raw V names T request ++ RemoteFixedSite.missing raw V names T request ptr.

(** The two words before a function belong to its header. A registered
    fast entry also fixes the two entry addresses and the signature.
    A generic entry alone makes no such promise about those words. *)
Definition known w n a := match function_lower w n with
  | None => false
  | Some b => (a =? b-16) || (a =? b-8) ||
      match fast_object w n with
      | Some _ => (a =? b) || (a =? b+8) || (a =? b+16)
      | None => false end
  end.

Lemma known_word w rt n a v m t u : honest w rt -> known w n a = true ->
  represents_memory w v m -> represents_memory w t u ->
  accessible S64 a t = true /\ word_at t a = word_at v a.
Proof.
  intros Honest Hit Rep Later. unfold known in Hit.
  destruct (function_lower w n) as [b|] eqn:Lower; [|discriminate].
  apply orb_true_iff in Hit as [Header|Fast].
  - pose proof (proj2 (linked_functions _ _ Honest n b Lower)) as H.
    destruct (H v m Rep) as (_ & _ & _ & A & _ & B).
    destruct (H t u Later) as (_ & _ & Map & C & Map' & D).
    rewrite orb_true_iff,!Z.eqb_eq in Header. destruct Header as [-> | ->]; unfold word_at; split; congruence.
  - destruct (fast_object w n) as [[tag pc]|] eqn:Row; [|discriminate].
    destruct (linked_fast _ _ Honest n tag pc Row) as (c & generic & Pin & _ & _ & H).
    rewrite Lower in Pin. injection Pin as <-.
    destruct (H v m Rep) as (_ & A & _ & B & _ & C).
    destruct (H t u Later) as (Map & D & Map' & E & Map'' & F).
    rewrite !orb_true_iff,!Z.eqb_eq in Fast. destruct Fast as [[-> | ->] | ->]; split; congruence.
Qed.

Definition remaining w (names : list name) (slots : list Z) :=
  filter (fun a => negb (existsb (fun n => known w n a) names)) slots.

Lemma from_words {count:nat} (raw : Fin.t count -> file) (units : Fin.t count -> nat)
  (relocate : Fin.t count -> String.string -> option Z) (V : @views count)
  (names : list (name * Fin.t count)) (T : ImageEnvironment.table)
  (request ptr : JointInvariant.test count) v :
  (forall a, In a (inventory raw units relocate V names T request ptr) -> forall t u,
    represents_memory (shared_world V) t u -> accessible S64 a t = true /\ word_at t a = word_at v a) ->
  PacketWords.preserved raw V names v /\
  LocalStartup.preserved raw units relocate V names v /\
  IndirectStartup.preserved raw V names T request v /\ RemoteFixedSite.preserved raw V names T request ptr v.
Proof.
  intro Keep. split; [|split; [|split]]; intros a H; apply Keep; unfold inventory; rewrite !in_app_iff; auto.
Qed.

Theorem preserved {count:nat} (raw : Fin.t count -> file) (units : Fin.t count -> nat)
  (relocate : Fin.t count -> String.string -> option Z) (V : @views count)
  (names : list (name * Fin.t count)) (T : ImageEnvironment.table)
  (request ptr : JointInvariant.test count) (start : Fin.t count) v m (fixed : Z -> Prop) (data : byte_map) :
  let slots := inventory raw units relocate V names T request ptr in
  represents_memory (at_file V start) v m ->
  (forall t u, represents_memory (shared_world V) t u -> forall x, fixed x ->
    bytes t x = data x /\ mapped t x = true) ->
  (forall a, In a slots -> forall i, 0 <= i < 8 -> fixed (a+i)) ->
  PacketWords.preserved raw V names v /\
  LocalStartup.preserved raw units relocate V names v /\
  IndirectStartup.preserved raw V names T request v /\ RemoteFixedSite.preserved raw V names T request ptr v.
Proof.
  intros slots Rep Fixed Bounds.
  apply from_words. intros a H t u Later. split; [apply all_mapped_spec|apply read_at_agree]; intros i I.
  - exact (proj2 (Fixed t u Later _ (Bounds a H i I))).
  - transitivity (data (a+i)); [apply (Fixed t u Later)|symmetry; apply (Fixed v m Rep)];
      exact (Bounds a H i I).
Qed.

(** The loader only needs to protect the words that the runtime does
    not already fix. We compare words because each machine read uses
    just the low eight bits of each byte in the model. *)
Theorem residual w rt names slots v m fixed :
  honest w rt -> represents_memory w v m -> check fixed (remaining w names slots) = true ->
  (forall t u, represents_memory w t u -> forall x, fixed x = true -> bytes t x = bytes v x /\ mapped t x = true) ->
  forall a, In a slots -> forall t u, represents_memory w t u ->
    accessible S64 a t = true /\ word_at t a = word_at v a.
Proof.
  intros Honest Rep Check Fixed a Member t u Later.
  destruct (existsb (fun n => known w n a) names) eqn:Hit.
  - apply existsb_exists in Hit as (n & _ & Known). exact (known_word w rt n a v m t u Honest Known Rep Later).
  - assert (Here : In a (remaining w names slots)) by (apply filter_In; now rewrite Hit).
    pose proof (proj1 (check_spec _ _) Check a Here) as Bounds.
    split; [apply all_mapped_spec|apply read_at_agree]; intros i I; apply (Fixed t u Later _ (Bounds i I)).
Qed.

(** The second word ends at byte 71. Removing just that byte must make
    the check fail even though both starting addresses are present. *)
Example last_byte :
  let spans := fun stop x => ((16 <=? x) && (x <? 24) || (64 <=? x) && (x <? stop))%bool in
  check (spans 72) (16 :: 64 :: nil) = true /\ check (spans 71) (16 :: 64 :: nil) = false.
Proof. vm_compute. split; reflexivity. Qed.
