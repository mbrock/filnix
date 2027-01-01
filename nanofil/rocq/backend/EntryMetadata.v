(** The adapter writes to the stack, thread record and argument buffer.
    We check that none of these writes can change an origin, a function
    object or a global cache. The loader identifies the addresses to check. *)
From Stdlib Require Import List Bool ZArith Lia.
From Backend Require Import Amd64Memory Amd64Machine SelectTerms SelectRep SelectRuntime.
From Backend Require SelectRetained SelectContext DirectInventory.
Local Open Scope Z_scope.

Definition outside v x :=
  ((x <? limit v - stack_slack) || (stack v + 8 <=? x)) &&
  ((x <? tls v) || (tls v + 24 <=? x)) &&
  ((x <? tls v + 128) || (tls v + 640 <=? x)).
Definition range v a n := all_mapped n (fun x => mapped v x && outside v x) a.
Definition origin v (row : Z * Z) := let '(o,info) := row in
  negb (o =? 0) && (word_at v o =? info) && range v o 8 &&
  range v (info+16) 4 && range v (info+36) 8.
Definition check v marker os functions caches :=
  range v (marker-16) 16 && forallb (origin v) os &&
  forallb (fun b => range v (b-16) 40) functions &&
  forallb (fun g => all_mapped 16 (outside v) (address g)) caches.

Lemma away v x : outside v x = true -> ~ reserved v x.
Proof.
  unfold outside,reserved,cc,cc_at. rewrite !andb_true_iff,!orb_true_iff,!Z.ltb_lt,!Z.leb_le. lia.
Qed.
Lemma inside v a n : range v a n = true -> forall x, a <= x < a + Z.of_nat n ->
  mapped v x = true /\ ~ reserved v x.
Proof.
  unfold range. rewrite all_mapped_spec. intros H x X. specialize (H (x-a) ltac:(lia)).
  replace (a+(x-a)) with x in H by lia. apply andb_true_iff in H as [M A].
  split; [exact M|now apply away].
Qed.

(** A later write can put a registered function in a shadow even if
    no shadow names it at startup. Check every registered header. *)
Definition headers w v := forall b, outside_function w b -> forall x, b-16 <= x < b ->
  mapped v x = true /\ ~ reserved v x.

Theorem prior w md c K marker os functions caches : let v := call_machine c in
  DirectInventory.check w md v = true -> check v marker os functions caches = true ->
  singleton w = marker -> (forall o info, listed w o info -> In (o,info) os) ->
  (forall n b, function_lower w n = Some b -> In b functions) ->
  (forall n g flag, data_cache w n = Some (g,flag) -> In g caches) ->
  headers w v -> registered_frame w = empty_frame -> caller_roots w K v (call_memory c) ->
  (forall s t m, represents_memory w s m -> private_change v s t -> represents_memory w t m /\
    lock_state w (bytes t) (tls v) = lock_state w (bytes s) (tls v)) ->
  SelectRetained.preservation w md c.
Proof.
  intros v Inventory Tests <- Origins Functions Caches Headers Empty Frames Stable.
  unfold check in Tests. rewrite !andb_true_iff,!forallb_forall in Tests.
  destruct Tests as [[[Marker Rows] Bodies] Pairs].
  assert (Read : forall o info, listed w o info -> o <> 0 /\ word_at v o = info).
  { intros o info Row. specialize (Rows _ (Origins o info Row)).
    unfold origin in Rows. rewrite !andb_true_iff,negb_true_iff,Z.eqb_neq,Z.eqb_eq in Rows. tauto. }
  assert (Link : SelectContext.static_link w md v (limit v)).
  { apply (DirectInventory.static w md c c Inventory); [split; [reflexivity|intros; now split]|exact Read]. }
  constructor; [now exists K|rewrite Empty; intros p cap Bad; contradiction|rewrite Empty; intros x Bad; contradiction| | |exact Stable].
  - refine (conj (SelectContext.records _ _ _ _ Link) (conj Read _)).
    intros x [M|[(o & info & Row & R)|[(n & b & Pin & R)|(b & Pin & R)]]].
    + apply (inside _ _ _ Marker). cbn. lia.
    + specialize (Rows _ (Origins o info Row)). unfold origin in Rows. rewrite !andb_true_iff in Rows.
      destruct Rows as [[[_ A] B] C]. destruct R as [X|[X|X]];
        [apply (inside _ _ _ A)|apply (inside _ _ _ B)|apply (inside _ _ _ C)]; cbn; lia.
    + apply (inside _ _ _ (Bodies _ (Functions n b Pin))). unfold function_bytes in R. cbn. lia.
    + exact (Headers b Pin x R).
  - intros n g flag Row x X. apply away. specialize (Pairs _ (Caches _ _ _ Row)).
    rewrite all_mapped_spec in Pairs. replace x with (address g + (x-address g)) by lia.
    apply Pairs. cbn. lia.
Qed.
