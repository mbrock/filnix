(** The machine reuses the bytes of a [[frame]] when a function returns.
    The IR remembers every local's base address, even after the local
    dies. We reserve space for one invocation and advance through it
    in the order that the function declares its locals. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime.
Import ListNotations.
Local Open Scope Z_scope.

(** Even an empty object needs its own aligned base. *)
Definition stride size := Z.max 16 (Memory.align_up size 16).
Fixpoint budget (ls : list (name * Z)) := match ls with
  | [] => 0
  | (_,size)::rest => stride size + budget rest end.

Definition room (space : Z * Z) m n :=
  let '(lo,hi) := space in
  0 < lo /\ lo mod 16 = 0 /\ lo+n <= hi /\ hi <= 2^48 /\
  forall x, lo <= x < lo+n -> (forall r, In r (m_regions m) -> r_base r <> x) /\ ~ in_object m x /\
    m_bytes m x = 0 /\ m_aux m x = CNone.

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
  destruct (Clean lo ltac:(lia)) as (Unused & Outside & _).
  split; [lia|]. split; [assumption|]. split; [lia|]. split; [assumption|]. split.
  - intros d r At [A B]. destruct (Z_le_dec (addr d) lo).
    + apply Outside. exists d,r. auto with zarith.
    + destruct (lookup_id _ _ _ At) as [Id I]. apply (proj1 (Clean (addr d) ltac:(lia)) r I).
      unfold r_base. now rewrite Id.
  - intros x Range. exact (proj2 (proj2 (Clean x ltac:(lia)))).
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
    destruct (Clean a ltac:(lia)) as (Unused & Outside & Zero). split.
    + intros r [<-|I]; [unfold r_base; simpl; lia|auto].
    + split; [|exact Zero]. intros (d & r & At & Inside). cbn [allocated m_regions object_region r_id] in At.
      destruct (oid_eqb (new_id m lo) d) eqn:E.
      { apply oid_eqb_eq in E. subst d. injection At as <-. simpl in Inside. lia. }
      apply Outside. now exists d,r.
Qed.
