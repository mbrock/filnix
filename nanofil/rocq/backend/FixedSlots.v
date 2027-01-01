(** The loader can scatter function addresses across several read-only
    areas. If the runtime keeps each byte of a requested word mapped and
    unchanged, every later machine reads the word that startup checked. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Memory.
From Backend Require Import Amd64Machine Amd64Step Amd64Word Amd64Memory SelectRuntime SelectCrossEdge ImageViews.
From Backend Require PacketWords LocalStartup IndirectStartup RemoteFixedSite
  JointInvariant ImageEnvironment.
Local Open Scope Z_scope.

Theorem preserved {count:nat} (raw : Fin.t count -> file) (units : Fin.t count -> nat)
  (relocate : Fin.t count -> String.string -> option Z) (V : @views count)
  (names : list (name * Fin.t count)) (T : ImageEnvironment.table)
  (request ptr : JointInvariant.test count) (start : Fin.t count) v m (fixed : Z -> Prop) (data : byte_map) :
  let slots := PacketWords.slots raw V names ++ LocalStartup.slots raw units relocate V names ++
    IndirectStartup.slots raw V names T request ++ RemoteFixedSite.missing raw V names T request ptr in
  represents_memory (at_file V start) v m ->
  (forall t u, represents_memory (shared_world V) t u -> forall x, fixed x ->
    bytes t x = data x /\ mapped t x = true) ->
  (forall a, In a slots -> forall i, 0 <= i < 8 -> fixed (a+i)) ->
  PacketWords.preserved raw V names v /\
  LocalStartup.preserved raw units relocate V names v /\
  IndirectStartup.preserved raw V names T request v /\ RemoteFixedSite.preserved raw V names T request ptr v.
Proof.
  intros slots Rep Fixed Bounds.
  assert (Keep : forall a, In a slots -> forall t u, represents_memory (shared_world V) t u ->
    accessible S64 a t = true /\ word_at t a = word_at v a).
  { intros a H t u Later. split; [apply all_mapped_spec|apply read_at_agree]; intros i I.
    - exact (proj2 (Fixed t u Later _ (Bounds a H i I))).
    - transitivity (data (a+i)); [apply (Fixed t u Later)|symmetry; apply (Fixed v m Rep)];
        exact (Bounds a H i I). }
  split; [|split; [|split]]; intros a H; apply Keep; unfold slots; rewrite !in_app_iff; auto.
Qed.
