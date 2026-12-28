(** To count the visits to a load, we must rule out
    extra visits between the ones we found. A table
    gives two lower bounds at each instruction. One
    measures the distance from entry. The other
    measures the distance from an earlier visit to
    the load.

    We check these bounds along each edge of the
    decoded procedure. A label costs no instructions.
    The second counter restarts after each visit. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopTrace Amd64LoopAttempt Amd64TraceDeterminism Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditTable Amd64CursorLoop Amd64CursorLoopLocations.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition distance_weaker (a b : nat * nat) :=
  (fst b <=? fst a) && (snd b <=? snd a).

Definition distance_step site pc (d : nat * nat) (_ : opcode) :=
  Some (S (fst d),if pc =? site then 1 else S (snd d)).

Definition distances code entry site table :=
  check_control code entry (0,0) distance_weaker (distance_step site) table.

Definition distance_holds rt hs entry code s site n (d : nat * nat) :=
  fst d <= n /\
  forall k u, arrives rt hs entry code s k site u -> k < n -> k + snd d <= n.

Lemma distance_drop rt hs entry code s site n a b :
  distance_holds rt hs entry code s site n a ->
  distance_weaker a b = true ->
  distance_holds rt hs entry code s site n b.
Proof.
  intros [First Later] Weaker. unfold distance_weaker in Weaker.
  rewrite andb_true_iff, !Nat.leb_le in Weaker.
  split; [lia|]. intros k u Seen Before. specialize (Later _ _ Seen Before). lia.
Qed.

Lemma distance_edge rt hs entry code s site n pc v d op name suffix args other sz ops :
  nth_error code site = Some (Ins name suffix args) ->
  nth_error code pc = Some (Ins other sz ops) ->
  arrives rt hs entry code s n pc v ->
  distance_holds rt hs entry code s site n d ->
  forall post, distance_step site pc d op = Some post ->
  distance_holds rt hs entry code s site (S n) post.
Proof.
  intros Site Line Seen [First Later] post Step. injection Step as <-.
  split; [cbn; lia|]. intros k u Visit Before. cbn.
  destruct (pc =? site) eqn:Here; [lia|]. apply Nat.eqb_neq in Here.
  assert (k <> n).
  { intros ->. apply Here. exact (proj1 (pending_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Seen Visit Line Site)). }
  specialize (Later _ _ Visit ltac:(lia)). lia.
Qed.

Theorem distances_sound rt hs entry code s site table name suffix args :
  distances code entry site table = true ->
  nth_error code site = Some (Ins name suffix args) ->
  forall n pc v, arrives rt hs entry code s n pc v ->
  exists d, nth_error table pc = Some (Some d) /\
    distance_holds rt hs entry code s site n d.
Proof.
  intros Check Site n pc v Seen.
  induction Seen as [pc Entry|n pc v label Seen IH At
    |n pc v other sz ops dst t next Seen IH Line Step Next].
  - pose proof Check as Start. unfold distances,check_control in Start.
    rewrite !andb_true_iff, Entry in Start. destruct Start as [[_ Edge] _].
    destruct (edge_accepted _ _ _ _ Edge) as (d & Row & Weak).
    exists d. split; [exact Row|]. refine (distance_drop _ _ _ _ _ _ _ _ _ _ Weak).
    split; [reflexivity|intros; lia].
  - destruct IH as (d & Row & Holds).
    pose proof (certified_at _ _ _ _ _ _ _ _ Check Row) as Cert.
    destruct (edge_accepted _ _ _ _ (certified_label _ _ _ _ _ _ _ Cert At))
      as (d' & Row' & Weak).
    exists d'. split; [exact Row'|]. exact (distance_drop _ _ _ _ _ _ _ _ _ Holds Weak).
  - destruct IH as (d & Row & Holds).
    pose proof (certified_at _ _ _ _ _ _ _ _ Check Row) as Cert.
    destruct (certified_instruction _ _ _ _ _ _ _ _ _ Cert Line)
      as (op & post & Decode & Advance & Edges).
    rewrite (audit_decode_sound _ _ _ _ _ Decode) in Step.
    specialize (Edges _ (continues_to _ _ _ _ _ _ Step)). rewrite Next in Edges.
    destruct (edge_accepted _ _ _ _ Edges) as (d' & Row' & Weak).
    exists d'. split; [exact Row'|]. refine (distance_drop _ _ _ _ _ _ _ _ _ _ Weak).
    exact (distance_edge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Line Seen Holds _ Advance).
Qed.

(** ## The repeated load

    The repeat loop first reaches the byte after at
    least 48 instructions. It then needs at least 24
    instructions to reach the same byte load again.
    The second bound uses the shorter path past the
    slow poll call. *)

Definition first_distance pc :=
  if pc <=? 25 then pc - 5
  else if pc <=? 40 then pc - 6
  else if pc <=? 55 then pc - 7
  else if pc <=? 69 then 34 else 0.

Definition repeat_distance pc :=
  if pc <=? 40 then first_distance pc
  else if pc <=? 55 then pc - 31
  else if pc <=? 69 then Nat.min (pc - 55) 9 else 0.

Definition repeat_byte_distances :=
  map (fun pc => match nth_error repeat_byte_table pc with
    | Some (Some _) => Some (first_distance pc,repeat_distance pc)
    | _ => None
    end) (seq 0 (List.length repeat_byte_code)).

Lemma repeat_byte_spaced :
  distances repeat_byte_code repeat_byte_entry 55 repeat_byte_distances = true.
Proof. vm_compute. reflexivity. Qed.

Lemma repeat_byte_site :
  nth_error repeat_byte_code 55 = Some repeat_byte_load.
Proof. vm_compute. reflexivity. Qed.

Lemma repeat_byte_time rt hs s n v :
  arrives rt hs repeat_byte_entry repeat_byte_code s n 55 v ->
  48 <= n /\
  forall k u, arrives rt hs repeat_byte_entry repeat_byte_code s k 55 u ->
    k < n -> k + 24 <= n.
Proof.
  intro Seen.
  destruct (distances_sound _ _ _ _ _ _ _ _ _ _ repeat_byte_spaced repeat_byte_site _ _ _ Seen)
    as (d & Row & Bound).
  assert (At : nth_error repeat_byte_distances 55 = Some (Some (48,24)))
    by (vm_compute; reflexivity).
  rewrite At in Row. injection Row as <-. exact Bound.
Qed.
