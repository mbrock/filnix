(** A list of saved frames is useful only if the machine's links visit
    those frames in order and the collector sees the advertised roots.
    We check both equalities before using those roots to justify the heap. *)
From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine SelectStack SelectRuntime.
From Backend Require Import HeapCheck Frozen StartWalk CallerChain CallerRoots EntryFinite EntryBridge.
From Backend Require EntryPacket EntrySpace EntryChecked EntryMetadata EntryLoader EntryOpaque ImageEnvironment.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint links v head ps := match ps with
  | [] => head =? 0
  | p :: rest => (head =? p) && negb (p =? 0) && links v (read_at S64 (bytes v) p) rest
  end.

Lemma links_exact v head ps : links v head ps = true <-> linked_prefix v 0 head ps.
Proof.
  revert head. induction ps as [|p ps IH]; intro head; cbn [links linked_prefix].
  - apply Z.eqb_eq.
  - rewrite !andb_true_iff, negb_true_iff, Z.eqb_eq, Z.eqb_neq, IH. tauto.
Qed.

Definition same xs ys := if list_eq_dec Z.eq_dec xs ys then true else false.
Lemma same_exact xs ys : same xs ys = true <-> xs = ys.
Proof. unfold same. destruct (list_eq_dec _ _ _); split; congruence. Qed.

Definition inputs ks m v n a e fs gs :=
  let ps := positions fs in let slots := Frozen.roots fs [] in let all := Frozen.roots fs gs in
  EntryPacket.check (fst ks) m (ro v) v n a e && layout v && forallb fit (m_regions m) &&
  links v (top v) ps && forallb (good v) ps && same (flat_map (scan v) ps) slots &&
  same all (slots ++ map snd (warm gs)) && forallb (warm_at v) (warm gs) &&
  forallb (known ks m (get_reg S64 RSI v)) slots &&
  forallb (fun b => oid_eqb b (id (addr b))) (fst ks) && reached ks m all.

Theorem inputs_exact ks m v n a e fs gs :
  inputs ks m v n a e fs gs = true <-> finite ks m v n a e fs gs.
Proof.
  unfold inputs, finite, certificate, verified. cbn zeta.
  rewrite !andb_true_iff, links_exact, !same_exact. tauto.
Qed.

(** One decision uses the same bytes for the packet, the heap and the
    loader's metadata. The runtime must separately attest the identities
    of the thread objects and jump buffers. *)
Definition check T i ks m v n a e fs gs marker os functions :=
  inputs ks m v n a e fs gs && EntryLoader.check T i v fs gs (get_reg S64 RSI v) marker os functions &&
  EntryChecked.test ks m v fs gs marker os functions &&
  EntryOpaque.check (ImageEnvironment.opaque_rows T) ks m v &&
  EntryMetadata.check v marker os functions (EntrySpace.pairs_of gs).

Theorem exact_checks T i ks m v n a e fs gs marker os functions :
  check T i ks m v n a e fs gs marker os functions = true <->
  finite ks m v n a e fs gs /\ EntryLoader.check T i v fs gs (get_reg S64 RSI v) marker os functions = true /\
  EntryChecked.test ks m v fs gs marker os functions = true /\
  EntryOpaque.check (ImageEnvironment.opaque_rows T) ks m v = true /\
  EntryMetadata.check v marker os functions (EntrySpace.pairs_of gs) = true.
Proof. unfold check. rewrite !andb_true_iff, inputs_exact. tauto. Qed.
