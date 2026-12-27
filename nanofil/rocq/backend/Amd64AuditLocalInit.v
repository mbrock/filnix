(** Local storage can contain arbitrary caller bytes on
    entry. The compiler clears both arrays with word stores.
    We record which stores have already executed and require
    a witness for every byte of a later scratch-register
    access.

    A recorded word means that the procedure initialized
    it. Its contents can change again before the load or
    store we want to justify. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditState
  Amd64AuditClaims Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRegisters.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Remembering a successful initialization

    The origin of the destination must be the entry stack
    pointer plus a constant. We track a zero store only if
    its entire word lies inside the frame and below the
    saved frame pointer. *)

Definition zero_at rt hs entry code w tick d :=
  exists earlier pc v t l addr, (earlier < tick)%nat /\
    arrives rt hs entry code (initial w) earlier pc v /\
    nth_error code pc = Some l /\ audit_decode l = Some (Immediate S64 0 addr) /\
    effective_address addr v = sp w + d /\
    procedure_step rt (hs earlier pc) l v = Some (Continue None,t) /\
    read_at S64 (bytes t) (sp w + d) = 0.

Definition zero_word a k op :=
  match op with
  | Immediate S64 0 addr =>
      match address_origin (words k) addr with
      | Some (Origin RSP d) =>
          if (-stack_depth a <=? d) && (d + 8 <=? -8) then Some d else None
      | _ => None
      end
  | _ => None
  end.

Definition record_zero a k op ds :=
  match zero_word a k op with
  | Some d => d :: ds
  | None => ds
  end.

Lemma zero_word_sound rt hs entry code a w n pc v k l op dst t d :
  well_placed a w -> holds_all a w k v ->
  arrives rt hs entry code (initial w) n pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  audit_step rt (hs n pc) op v = Some (Continue dst,t) ->
  zero_word a k op = Some d -> zero_at rt hs entry code w (S n) d.
Proof.
  intros Layout (_ & Known & _) Seen At Decode Step Zero.
  unfold zero_word in Zero.
  destruct op; try discriminate. destruct z; try discriminate.
  match type of Zero with
  | match ?num with _ => _ end = _ => destruct num; try discriminate
  end.
  destruct (address_origin _ _) as [[r off]|] eqn:Base; [|discriminate].
  destruct r; try discriminate.
  destruct (_ && _) eqn:Bounds; [|discriminate]. injection Zero as ->.
  rewrite andb_true_iff, !Z.leb_le in Bounds.
  pose proof (address_origin_sound _ _ _ _ _ Known Base) as Address.
  unfold word_of in Address. fold (sp w) in Address.
  rewrite wrap_small in Address by
    (pose proof (stack_extent _ _ Layout); pose proof (stack_top _ _ Layout); lia).
  exists n,pc,v,t,l. eexists. split; [lia|]. split; [exact Seen|].
  split; [exact At|]. split; [exact Decode|]. split; [exact Address|].
  rewrite (audit_decode_sound rt _ _ _ v Decode).
  cbn [audit_step] in Step |- *.
  destruct (_ && _) eqn:Ready; [|discriminate].
  injection Step as <- <-. split; [reflexivity|].
  cbn [set_bytes bytes]. rewrite Address, read_write_at_same. reflexivity.
Qed.

Lemma record_zero_sound rt hs entry code a w n pc v k l op dst t ds :
  well_placed a w -> holds_all a w k v ->
  arrives rt hs entry code (initial w) n pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  audit_step rt (hs n pc) op v = Some (Continue dst,t) ->
  Forall (zero_at rt hs entry code w n) ds ->
  Forall (zero_at rt hs entry code w (S n)) (record_zero a k op ds).
Proof.
  intros Layout Known Seen At Decode Step All.
  assert (Later : Forall (zero_at rt hs entry code w (S n)) ds).
  { eapply Forall_impl; [|exact All].
    intros d (earlier & here & u & out & line & addr & Before & Rest).
    exists earlier,here,u,out,line,addr. split; [lia|exact Rest]. }
  unfold record_zero. destruct (zero_word _ _ _) as [d|] eqn:Zero; [|exact Later].
  constructor; [|exact Later]. eapply zero_word_sound; eassumption.
Qed.

(** ## Covering the actual bytes

    An unaligned load can span two words. A long double
    occupies ten bytes. Testing each byte lets us use the
    same rule for all widths. *)

Definition bytes_ready ds d n :=
  forallb (fun i =>
    let x := d + Z.of_nat i in
    existsb (fun z => (z <=? x) && (x <? z + 8)) ds) (seq 0 (Z.to_nat n)).

Definition initialized_range rt hs entry code w tick p n :=
  forall x, p <= x < p + n ->
    exists d, sp w + d <= x < sp w + d + 8 /\ zero_at rt hs entry code w tick d.

Lemma bytes_ready_sound rt hs entry code w tick ds d n :
  Forall (zero_at rt hs entry code w tick) ds ->
  bytes_ready ds d n = true ->
  initialized_range rt hs entry code w tick (sp w + d) n.
Proof.
  intros All Ready x Range. unfold bytes_ready in Ready.
  rewrite forallb_forall in Ready. set (i := Z.to_nat (x - (sp w + d))).
  specialize (Ready i ltac:(apply in_seq; unfold i; lia)).
  apply existsb_exists in Ready as (z & Member & Covers).
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Covers.
  exists z. split; [unfold i in Covers; lia|]. rewrite Forall_forall in All.
  exact (All z Member).
Qed.

(** ## Joining two paths

    An instruction reached from either predecessor can
    rely only on initializations known on both paths.
    Every incoming edge must justify the retained facts. *)

Record local_row := LocalRow {
  local_facts : knowledge;
  local_zeros : list Z
}.

Definition local_start_row := LocalRow starts [].

Definition local_weaker x y :=
  weaker (local_facts x) (local_facts y) &&
  forallb (fun d => existsb (Z.eqb d) (local_zeros x)) (local_zeros y).

Definition local_common x y :=
  LocalRow (common (local_facts x) (local_facts y))
    (filter (fun d => existsb (Z.eqb d) (local_zeros y)) (local_zeros x)).

Definition local_holds rt hs entry code a w tick row v :=
  holds_all a w (local_facts row) v /\
  Forall (zero_at rt hs entry code w tick) (local_zeros row).

Theorem local_weaker_sound rt hs entry code a w tick x y v :
  local_holds rt hs entry code a w tick x v -> local_weaker x y = true ->
  local_holds rt hs entry code a w tick y v.
Proof.
  intros (Known & All) Test. unfold local_weaker in Test.
  rewrite andb_true_iff, forallb_forall in Test. destruct Test as [Facts Subset].
  split; [exact (weaker_sound _ _ _ _ _ Known Facts)|].
  rewrite Forall_forall in *. intros d Member.
  specialize (Subset d Member). apply existsb_exists in Subset as (q & Held & Eq).
  apply Z.eqb_eq in Eq as ->. exact (All _ Held).
Qed.
