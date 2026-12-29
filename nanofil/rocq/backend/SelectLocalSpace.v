(** The machine reuses the bytes of a [[frame]] when a function returns.
    The IR remembers the old local's identity and gives the next local
    at that address a new one. We reserve space for one invocation and
    advance through it in the order that the function declares its locals. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime.
Import ListNotations.
Local Open Scope Z_scope.

(** Even an empty object needs its own aligned base. *)
Definition stride size := Z.max 16 (Memory.align_up size 16).
Fixpoint budget (ls : list (name * Z)) := match ls with
  | [] => 0
  | (_,size)::rest => stride size + budget rest end.

(** We used to require zero bytes and no [[capability|capabilities]]
    in the reserved interval. Each grant now clears its own bytes and
    shadow slots. [SelectLocalPublish.install] shows that the emitted
    stores clear the matching payload and auxiliary array. Even an
    empty live object still needs its base address. *)
Definition room (space : Z * Z) m n :=
  let '(lo,hi) := space in
  0 < lo /\ lo mod 16 = 0 /\ lo+n <= hi /\ hi <= 2^48 /\
  forall x, lo <= x < lo+n -> forall i r, object_region i (m_regions m) = Some r ->
    r_life r = Live -> x < addr i \/ (addr i < x /\ r_end r <= x).

(** A local can acquire a fresh region, change its contents or end its
    lifetime. The runtime should recognize the same heap after each
    change, since the machine keeps the local in its own frame. *)
Inductive local_change (space : Z * Z) (m : mem) : mem -> Prop :=
| local_begin b n : fst space <= b -> b < snd space -> 0 <= n -> b+n <= snd space ->
    fresh m (local_req n) b -> local_change space m (allocated m (local_req n) b)
| local_write b e t : fst space <= addr b -> e <= snd space ->
    object_region b (m_regions m) = Some (mkRegion b e Stack Live) -> m_regions t = m_regions m ->
    (forall x, ~ addr b <= x < e -> m_bytes t x = m_bytes m x /\ m_aux t x = m_aux m x /\
      atomic_address t x = atomic_address m x) ->
    local_change space m t
| local_end b e rs : fst space <= addr b -> addr b < snd space -> addr b <= e -> e <= snd space ->
    object_region b (m_regions m) = Some (mkRegion b e Stack Live) ->
    replace_region b (mkRegion b (addr b) Stack Freed) (m_regions m) = Some rs ->
    local_change space m (mkMem (m_bytes m) rs (m_aux m) (atomic_address m)).

Lemma stride_spec n : 16 <= stride n /\ n <= stride n /\ stride n mod 16 = 0.
Proof.
  unfold stride, Memory.align_up. replace (n + 16 - 1) with (n+15) by lia.
  pose proof (Z.div_mod (n+15) 16 ltac:(lia)).
  pose proof (Z.mod_pos_bound (n+15) 16 ltac:(lia)). split; [lia|]. split; [lia|].
  destruct (Z.max_spec 16 ((n+15)/16*16)) as [[_ ->]|[_ ->]]; [apply Z.mod_mul; lia|reflexivity].
Qed.

Lemma budget_nonnegative ls : 0 <= budget ls.
Proof. induction ls as [|[x n] ls IH]; simpl; [lia|pose proof (stride_spec n); lia]. Qed.

Lemma clean_fresh lo hi m n size : room (lo,hi) m n -> 0 < n -> 0 <= size <= n ->
  fresh m (local_req size) lo.
Proof.
  intros (Pos & Al & End & Fit & Clean) Nonempty Size. unfold fresh. cbn [local_req req_extent req_align].
  split; [lia|]. split; [assumption|]. split; [lia|].
  intros d r At LiveR Hit. pose proof (Clean lo ltac:(lia) d r At LiveR).
  unfold collision,r_base in Hit. cbn [local_req req_extent] in Hit.
  rewrite (proj1 (lookup_id _ _ _ At)), Bool.orb_true_iff, Bool.andb_true_iff, Z.eqb_eq, !Z.ltb_lt in Hit.
  specialize (Clean (addr d) ltac:(lia) d r At LiveR). lia.
Qed.

(** Allocating the next object consumes its padded size. No later
    declaration can see that object's base or any of its bytes. *)
Lemma take_local lo hi m x size rest : room (lo,hi) m (budget ((x,size)::rest)) -> 0 <= size ->
  fresh m (local_req size) lo /\
  room (lo + stride size,hi) (allocated m (local_req size) lo) (budget rest).
Proof.
  cbn [budget]. intros Room Size. pose proof (stride_spec size) as (Min & Enough & Al).
  pose proof (budget_nonnegative rest). split; [eapply clean_fresh; [exact Room|lia|lia]|].
  destruct Room as (Pos & Align & End & Fit & Clean). split; [lia|]. split.
  - rewrite Z.add_mod, Align, Al by lia. reflexivity.
  - split; [lia|]. split; [assumption|]. intros a Range.
    intros d r At LiveR. cbn [allocated m_regions object_region r_id] in At.
    destruct (oid_eqb (new_id m lo) d) eqn:E.
    + apply oid_eqb_eq in E. subst d. injection At as <-. cbn [addr new_id r_end local_req req_extent]. lia.
    + rewrite lookup_retire in At. destruct (object_region d (m_regions m)) eqn:F; [|discriminate].
      injection At as <-. exact (Clean a ltac:(lia) d r0 F LiveR).
Qed.
