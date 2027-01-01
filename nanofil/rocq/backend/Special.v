(** A caller can hold a special object through an ordinary data object.
    The heap checks its shadow even if the callee never reads that data. *)
From Stdlib Require Import ZArith Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks
  Amd64NativeHeap Amd64Published SelectFootprint.
Local Open Scope Z_scope.

(** The thread header includes flags besides the type. We inspect only
    the type bits when we identify the handle behind a shadow word. *)
Definition kind flags := if flags =? 12544 then ThreadObject else JumpBuffer.

Lemma special K m ro arrays v lw c flags : heap_on K m ro arrays v ->
  16 <= lw < 2^48 -> (flags = 12544 \/ flags = 896) ->
  read_at S64 (bytes v) (lw-8) = lw + 2^48 * flags -> lower_on K m ro v lw c ->
  exists i, c = Special (kind flags) i /\ lw = addr i /\ handles K (kind flags) i.
Proof.
  intros Heap Range Kind Word.
  assert (Bad : forall r f, ~ header_at (set_reg S64 RCX lw v) lw r f).
  { intros r f H. pose proof (data_tag _ _ _ _ H) as Tag.
    rewrite bytes_set_reg,Word,type_bits in Tag by lia. destruct Kind as [->| ->]; discriminate. }
  intros [[[Root Keep]|(i & r & _ & _ & _ & _ & [[E H]|[_ [_ H]]])]|[(n & _ & _ & _ & _ & _ & _ & H)|[(b & _ & <- & _ & _ & _ & _ & _ & H)|(k & i & C & E & Held)]]].
  6: { destruct (special_headers _ _ _ _ _ Heap k i Held) as (_ & _ & _ & Tag).
       rewrite <- E,Word,type_bits in Tag by lia.
       assert (k = kind flags) by (destruct Kind as [->| ->]; destruct k; first [reflexivity|discriminate]).
       subst k. exists i. auto. }
  all: exfalso.
  - destruct Root as [|i r At]; [lia|]. destruct Keep as [E|(j & Eq & Kj)].
    + unfold object_cap in E. destruct (ro i); discriminate.
    + unfold object_cap in Eq. destruct (ro i),(ro j); try discriminate; injection Eq as <-;
        exact (Bad r _ (headers_on _ _ _ _ _ Heap i r Kj At)).
  - rewrite <- E in H. exact (Bad _ _ H).
  - lia.
  - lia.
  - lia.
Qed.

Theorem edge (K : tracked) m ro (arrays : oid -> Z) v i r a lw flags : K i ->
  object_region i (m_regions m) = Some r -> pointer_position (addr i) r a ->
  arrays i <> 0 -> resolved v (read_at S64 (bytes v) (arrays i+(a-addr i))) = lw ->
  16 <= lw < 2^48 -> (flags = 12544 \/ flags = 896) ->
  read_at S64 (bytes v) (lw-8) = lw + 2^48 * flags -> heap_on K m ro arrays v ->
  exists j, aux_at m a = Special (kind flags) j /\ lw = addr j /\ handles K (kind flags) j.
Proof.
  intros Ki At Pos NZ E Range Kind Word Heap.
  pose proof (shadows_on _ _ _ _ _ Heap i r Ki At a Pos) as Shadow.
  unfold shadow_on in Shadow. rewrite (proj2 (Z.eqb_neq _ _) NZ) in Shadow.
  destruct Shadow as (_ & _ & _ & _ & _ & Lower). rewrite E in Lower.
  exact (special _ _ _ _ _ _ _ _ Heap Range Kind Word Lower).
Qed.

Corollary ordinary K m ro (arrays : oid -> Z) v i r a lw flags : K i ->
  object_region i (m_regions m) = Some r -> pointer_position (addr i) r a ->
  arrays i <> 0 -> resolved v (read_at S64 (bytes v) (arrays i+(a-addr i))) = lw ->
  16 <= lw < 2^48 -> (flags = 12544 \/ flags = 896) ->
  read_at S64 (bytes v) (lw-8) = lw + 2^48 * flags -> ~ heap_on (plain K) m ro arrays v.
Proof.
  intros Ki At Pos NZ E Range Kind Word Heap.
  destruct (edge (plain K) m ro arrays v i r a lw flags Ki At Pos NZ E Range Kind Word Heap)
    as (j & _ & _ & Bad). contradiction.
Qed.
