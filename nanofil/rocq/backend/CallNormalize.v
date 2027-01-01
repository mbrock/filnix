(** A return first binds the result at the exact source point saved by
    the caller. The same machine step can then cross source marks before
    the caller copies the result. We keep the raw witness for predicates
    that describe the return itself. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Syntax Values Semantics Memory.
From Backend Require Import Asm Plan Layout Fuse Regs Amd64Flow Amd64File
  Amd64AuditCompiler Amd64Machine Amd64ProcedureLoop Located Gimso SelectDriver SelectFragment SelectRep
  SelectTerms SelectCopy SelectInv SelectCall SelectImportLane SelectForwardWindow.
From Backend Require SelectRuntime SelectRetained SelectLocalState
  SelectLocalPrefix LocatedReplay SelectResult.
Import ListNotations.
Local Open Scope list_scope.

(** Only a named exit can take the extra steps. A fallthrough at the
    empty fragment has no machine instruction left to pay for them. *)
Lemma advance {rt code owned} (a : addresses rt code) result c ge lo
    (raw post : option target -> lconfig -> machine -> Prop) lines pc l u :
  (forall next v, raw None next v -> False) ->
  (forall dst next v, raw (Some dst) next v ->
    exists later, lreachable ge lo next later /\ post (Some dst) later v) ->
  fragment_with owned result a c ge lo raw lines pc l u -> fragment_with owned result a c ge lo post lines pc l u.
Proof.
  intros Named Only. revert pc l u.
  induction lines as [|[[z|n]|x|op suf args|d] tail IH]; intros pc l u Run; try contradiction.
  - now destruct (Named l u Run).
  - now apply IH.
  - destruct Run as [Access Step]. split; [exact Access|]. intro h. specialize (Step h).
    destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|]; try exact Step.
    destruct Step as (m & Next & [[Same Rest]|(name & Target & End)]).
    + exists m. split; [exact Next|]. left. split; [exact Same|now apply IH].
    + destruct (Only name m v End) as (later & Path & Done).
      exists later. split; [eapply rt_trans; eassumption|]. right. exists name. now split.
Qed.

Section Caller.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv)
  (c : function_call) (f : func) (st : store) (locals : list (name * option oid))
  (cs : list (lframe * Semantics.pending)) (b : name) (rest : list inst) (j : jump) (m : Memory.mem) (fuel : Z).
Let at_tail xs := at_inst f st locals cs b xs j m fuel.

(** A location cannot start a new check. Any check that could still
    supply a forwarded pointer after a mark was already available before it. *)
Lemma clear marks : prepared_insts marks = [] -> program_ok md ge ->
  body_history md (at_tail (marks ++ rest)) -> vacant f (Exec b (marks ++ rest) j) -> vacant f (Exec b rest j).
Proof.
  induction marks as [|i marks IH]; intros Empty (V & P & R & E) Path Free; [exact Free|].
  assert (At : exists D, LocatedLive.ready f D (Exec b (i :: marks ++ rest) j)).
  { destruct Path as (state & Inv & _). inversion Inv; subst. eexists; eassumption. }
  destruct At as [D At]. destruct i; try discriminate.
  eapply IH; [exact Empty|exact (conj V (conj P (conj R E)))| |].
  - match type of Path with context [Loc ?file ?line] =>
      exact (proj1 (carry_path_body _ _ _ _ _ V P R E Path
        (local_locations ge (layout_of md) [] f st locals cs b [Loc file line] (marks ++ rest) j m fuel eq_refl))) end.
  - intros pm p q W. destruct (before_window pm f b (marks ++ rest) j p q _ D At W) as [Bad|[_ Old]];
      [discriminate|exact (Free pm p q Old)].
Qed.

Lemma local_state marks v : prepared_insts marks = [] ->
  SelectLocalState.live w md c (at_tail (marks ++ rest)) v -> SelectLocalState.live w md c (at_tail rest) v.
Proof.
  induction marks as [|i marks IH]; intro Empty; [auto|]. destruct i; try discriminate. exact (IH Empty).
Qed.

Lemma active marks s v : active_frame w md os a c s (at_tail (marks ++ rest)) v ->
  active_frame w md os a c s (at_tail rest) v.
Proof. intros [A B C D E F G H I J]. constructor; assumption. Qed.

Lemma pending marks rc pop d u : vacant f (Exec b rest j) ->
  pending_moves w md os a c (at_tail (marks ++ rest)) u rc pop (General (SelectResult.Plain d)) ->
  pending_moves w md os a c (at_tail rest) u rc pop (General (SelectResult.Plain d)).
Proof.
  intros Free [Reg|[_ Spill]].
  - left. intro h. specialize (Reg h). destruct d as [n|].
    + destruct Reg as (Zero & r & Home & Done). split; [exact Zero|]. exists r. split; [exact Home|].
      intro g. destruct (Done g) as [s Frame]. exists s. exact (active marks _ _ Frame).
    + destruct Reg as [Zero Done]. split; [exact Zero|]. intro g. destruct (Done g) as [s Frame].
      exists s. exact (active marks _ _ Frame).
  - right. split; [exact Free|]. destruct Spill as (n & pl & s & e & D & P & C & N & S & Home & Cap & Bound & Run).
    exists n,pl,s,e. split; [exact D|]. split; [exact P|]. split; [exact C|]. split; [exact N|].
    split; [exact S|]. split; [exact Home|]. split; [exact Cap|]. split; [exact Bound|].
    intro h. destruct (Run h) as (Zero & Frame & Slot & Done).
    split; [exact Zero|]. split; [exact Frame|]. split; [exact Slot|]. intro g. exact (active marks _ _ (Done g)).
Qed.

(** The return proof supplies the roots at the raw point. The liveness
    proof takes each demand at the next instruction back over the marks.
    The same machine and the same heap still satisfy that demand. *)
Lemma roots marks v : prepared_insts marks = [] -> program_ok md ge ->
  body_history md (at_tail (marks ++ rest)) -> vacant f (Exec b rest j) ->
  SelectRetained.resident w md c (at_tail (marks ++ rest)) v -> SelectRetained.resident w md c (at_tail rest) v.
Proof.
  intros Empty (V & P & R & E) Path Free (K & ro & arrays & Heap & Home & [Now _] & Older & Slots & Lock).
  pose proof (local_locations ge (layout_of md) [] f st locals cs b marks rest j m fuel Empty) as Steps.
  destruct (carry_path_body _ _ _ _ _ V P R E Path Steps) as (_ & _ & Keep).
  exists K,ro,arrays. split; [destruct Heap; constructor; assumption|]. split; [exact Home|].
  split; [apply SelectRetained.at_cut; [exact Free|]|split; [exact Older|]; now split].
  intros n ptr Class Need Outside Read d Slot.
  destruct (Keep n Need Class Outside d Slot) as [Prev _]. exact (Now n ptr Class Prev Outside Read d Slot).
Qed.

(** The saved frame supplies two sites. The machine return binds its
    result at the first. We install the second before running the result
    moves, so their exact cursor contract stays unchanged. *)
Theorem resume marks v pc rc d pop allow sites :
  let raw := at_tail (marks ++ rest) in let next := at_tail rest in
  prepared_insts marks = [] -> program_ok md ge -> SelectRuntime.ready w md c ->
  returns_outside a c /\ sites c -> (exists entry, label_pc (output_lines os) (call_label c) = Some entry) ->
  reached md ge c raw -> LocatedReplay.replay md ge c raw -> backed c v ->
  frame_ready raw -> vacant f (lf_at (lc_frame raw)) ->
  pending_moves w md os a c raw v rc pop (General (SelectResult.Plain d)) ->
  SelectRetained.resident w md c raw v -> SelectLocalState.live w md c raw v ->
  balance w allow c (lc_frame raw) cs m -> resume_suffix md os pc ->
  (0 <= pop <= stack_slack - 16)%Z -> result_window md os (lc_frame next) cs rc d pop pc ->
  (exists x, site os md x next pc) ->
  lreachable ge (layout_of md) raw next /\ rep os md (inv_with w md os a ge allow sites []) c next pc v.
Proof.
  intros raw next Empty Program Ready Outside Origin Path Replay Map Frame Vac Moves Heap Live Bank Suffix Room Window Site.
  pose proof (local_locations ge (layout_of md) [] f st locals cs b marks rest j m fuel Empty) as Steps.
  pose proof Program as (V & P & R & E).
  pose proof (reached_body _ _ _ _ V P R E (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Path) as Body.
  pose proof (clear marks Empty Program Body Vac) as Free.
  split; [exact (local_run _ _ _ _ _ Steps)|]. split; [exact Site|]. constructor; try assumption.
  - exact (proj1 (carry_path _ _ _ _ _ _ _ V P R E Ready Path Steps)).
  - exact (replay_local _ _ _ _ _ _ _ Program Ready Replay Steps).
  - refine (resuming _ _ _ _ _ next pc v rc (General (SelectResult.Plain d)) Suffix _ _).
    + split; [destruct Frame as (A & B & C & _); split; [exact A|]; split; [exact B|]; split; [exact C|discriminate]|].
      exists pop. split; [exact Room|]. split; [exact Window|exact (pending marks rc pop d v Free Moves)].
    + discriminate.
  - exact (roots marks v Empty Program Body Free Heap).
  - exact (local_state marks v Empty Live).
Qed.
End Caller.
