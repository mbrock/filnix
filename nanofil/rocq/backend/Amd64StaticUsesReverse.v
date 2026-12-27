(** We look up an assembly line to find the
    [[raw-access|raw access]] that emitted it. The result names the block,
    the instruction, the kind of check and the line's offset
    within the emitted sequence.

    Setup and guard instructions belong to that same
    sequence. Other lines, such as a function prologue,
    can fall outside every reported interval. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64LoopGuard
  Amd64StaticUsesMap Amd64StaticUsesMapped Amd64StaticUsesLookup
  Amd64StaticUsesReport Amd64StaticUsesReasons Amd64StaticUsesDisjoint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The interval containing a line

    Each interval starts at the reported position and ends
    just before the first line beyond the sequence. We search
    only the rows of the requested module item. *)

Definition contains_line (item pc : nat)
    (row : nat * nat * nat * string * nat * list string) :=
  let '(i,_,_,_,start,text) := row in
  (item =? i) && (start <=? pc) && (pc <? start + List.length text).

Definition lookup_source md item pc :=
  match find (contains_line item pc) (proof_map_at md item) with
  | Some (_,ordinal,k,tag,start,text) =>
      let offset := pc - start in
      match nth_error text offset with
      | Some rendered => Some (ordinal,k,tag,start,offset,rendered)
      | None => None
      end
  | None => None
  end.

Local Lemma contains_spec item pc i ordinal k tag start text :
  contains_line item pc (i,ordinal,k,tag,start,text) = true <->
  item = i /\ start <= pc < start + List.length text.
Proof.
  unfold contains_line. rewrite !andb_true_iff, Nat.eqb_eq, Nat.leb_le, Nat.ltb_lt. tauto.
Qed.

(** A single lookup prepares only the requested item. Its
    first matching interval agrees with the complete report,
    even when the module does not compile. *)
Theorem find_requested_line md item pc :
  find (contains_line item pc) (proof_map_at md item) =
  find (contains_line item pc) (proof_map md).
Proof.
  apply find_in_item. intros i ordinal k tag start text Hit.
  now apply contains_spec in Hit as [<- _].
Qed.

(** ## An assembly line has at most one source position

    Different source positions in the same function have
    disjoint intervals. At the same position, lowering and
    instruction selection compute a unique sequence. *)

Lemma row_unique md outputs item pc ordinal k tag start text next k' other pos lines :
  mapped_positions md outputs ->
  In (item,ordinal,k,tag,start,text) (proof_map md) ->
  In (item,next,k',other,pos,lines) (proof_map md) ->
  start <= pc < start + List.length text ->
  pos <= pc < pos + List.length lines ->
  ordinal = next /\ k = k' /\ tag = other /\ start = pos /\ text = lines.
Proof.
  intros Sites Row Row' Here There.
  pose proof (proof_map_disjoint _ _ _ _ _ _ _ _ _ _ _ _ _ Sites Row Row') as Before.
  pose proof (proof_map_disjoint _ _ _ _ _ _ _ _ _ _ _ _ _ Sites Row' Row) as After.
  assert (ordinal = next /\ k = k') as [<- <-] by lia.
  split; [reflexivity|]. split; [reflexivity|].
  destruct (proof_map_sound _ _ _ _ _ _ _ _ Sites Row) as
    (f & b & raw & rest & q & x & off & need & body &
     (Fn & Block & _) & (pl & _ & _ & Lowered & Located & _) & -> & _ & ->).
  destruct (proof_map_sound _ _ _ _ _ _ _ _ Sites Row') as
    (g & d & op & tail & p & y & delta & r & body' &
     (Fn' & Block' & _) & (pl' & _ & _ & Lowered' & Located' & _) & -> & _ & ->).
  rewrite Fn in Fn'. injection Fn' as <-. rewrite Block in Block'. injection Block' as <-.
  rewrite Lowered in Lowered'. injection Lowered' as <-.
  rewrite Located in Located'. injection Located' as <- <-. repeat split.
Qed.

Lemma find_interval md outputs item pc ordinal k tag start text :
  mapped_positions md outputs ->
  In (item,ordinal,k,tag,start,text) (proof_map md) ->
  start <= pc < start + List.length text ->
  find (contains_line item pc) (proof_map md) = Some (item,ordinal,k,tag,start,text).
Proof.
  intros Sites Row Here. destruct (find _ _) as [[[[[[i j] m] name] pos] lines]|] eqn:Found.
  - apply find_some in Found as (Row' & Hit). apply contains_spec in Hit as [<- There].
    destruct (row_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sites Row Row' Here There)
      as (-> & -> & -> & -> & ->). reflexivity.
  - pose proof (find_none _ _ Found _ Row) as Miss.
    rewrite (proj2 (contains_spec _ _ _ _ _ _ _ _) (conj eq_refl Here)) in Miss.
    discriminate.
Qed.

(** ## Agreement with the printed instruction

    A successful lookup gives the actual assembly instruction
    in the selected output and the evidence for the entire
    sequence that contains it. Every line in such a sequence
    maps back to its own source position. *)

Theorem lookup_source_sound md outputs item pc ordinal k tag start offset rendered :
  mapped_positions md outputs ->
  lookup_source md item pc = Some (ordinal,k,tag,start,offset,rendered) ->
  exists f b raw rest q x off need code body l,
    raw_at md item ordinal k f b raw rest q x off need /\
    nth_error outputs item = Some [code] /\ placed_at code start body /\
    pc = start + offset /\ nth_error code pc = Some l /\
    nth_error body offset = Some l /\ rendered = rendered_line l /\
    reported_reason md f code start body b k raw rest q x off need tag.
Proof.
  intros Sites. unfold lookup_source. rewrite find_requested_line.
  destruct (find _ _) as [[[[[[i j] m] name] pos] text]|] eqn:Found; [|discriminate].
  destruct (nth_error text (pc-pos)) as [line_text|] eqn:Line; [|discriminate].
  intro Result. injection Result as -> -> -> -> <- <-.
  apply find_some in Found as (Row & Hit). apply contains_spec in Hit as [<- Here].
  destruct (proof_map_explained _ _ _ _ _ _ _ _ Sites Row) as
    (f & b & raw & rest & q & x & off & need & code & body & At & Piece & Placed & -> & Reason).
  rewrite nth_error_map in Line. destruct (nth_error body (pc-start)) as [l|] eqn:Step;
    [|discriminate]. injection Line as <-.
  exists f,b,raw,rest,q,x,off,need,code,body,l.
  split; [exact At|]. split; [exact Piece|]. split; [exact Placed|]. split; [lia|].
  split.
  - replace pc with (start + (pc-start)) by lia. exact (Placed _ _ Step).
  - exact (conj Step (conj eq_refl Reason)).
Qed.

Theorem lookup_source_complete md outputs item ordinal k f b raw rest q x off need
    start body offset l :
  mapped_positions md outputs ->
  raw_at md item ordinal k f b raw rest q x off need ->
  located_operand md outputs item ordinal k f b raw rest q x off need start body ->
  nth_error body offset = Some l ->
  lookup_source md item (start + offset) =
    Some (ordinal,k,guard_name b k,start,offset,rendered_line l).
Proof.
  intros Sites At (pl & _ & _ & Lowered & Located & _) Step.
  destruct (proof_map_complete _ _ _ _ _ _ _ _ _ _ _ _ _ Sites At) as
    (pos & lines & (pl' & _ & _ & Lowered' & Located' & _) & Row).
  rewrite Lowered in Lowered'. injection Lowered' as <-.
  rewrite Located in Located'. injection Located' as <- <-.
  assert (Range : offset < List.length body) by (apply nth_error_Some; now rewrite Step).
  unfold lookup_source. rewrite find_requested_line.
  rewrite (find_interval _ _ _ (start + offset) _ _ _ _ _ Sites Row ltac:(rewrite length_map; lia)).
  replace (start + offset - start) with offset by lia. now rewrite nth_error_map, Step.
Qed.

Theorem lookup_round_trip md outputs item ordinal k start body :
  mapped_positions md outputs ->
  lookup_operand md item ordinal k = Some (start,body) ->
  exists tag, forall offset l, nth_error body offset = Some l ->
    lookup_source md item (start + offset) = Some (ordinal,k,tag,start,offset,rendered_line l).
Proof.
  intros Sites Found.
  destruct (lookup_sound _ _ _ _ _ _ _ Sites Found) as
    (f & b & raw & rest & q & x & off & need & At & Located).
  exists (guard_name b k). intros offset l Step.
  eapply lookup_source_complete; [exact Sites|exact At|exact Located|exact Step].
Qed.
