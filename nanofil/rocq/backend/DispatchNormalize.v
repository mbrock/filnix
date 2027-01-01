(** The return writes the result into the actual caller before we
    cross its source marks. The machine still owes the same moves,
    including the store of a pointer's lower word. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Syntax Values Semantics Memory.
From Backend Require Import Asm Plan Layout Fuse Regs Amd64Flow Amd64File Amd64AuditCompiler
  Amd64Machine Amd64ProcedureLoop Located Gimso SelectDriver SelectFragment SelectRep
  SelectTerms SelectCopy SelectInv SelectCall SelectImportLane SelectForwardWindow SelectMoves.
From Backend Require SelectRuntime SelectRetained SelectLocalState LocatedReplay SelectResult CallNormalize Amd64StaticUsesLines.
Import ListNotations.
Local Open Scope list_scope.

Section Return.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv)
  (c : function_call) (f : func) (st : store) (locals : list (name * option oid))
  (cs : list (lframe * Semantics.pending)) (b : name) (rest : list inst) (j : jump) (m : Memory.mem) (fuel : Z).
Let at_tail xs := at_inst f st locals cs b xs j m fuel.
Let lo := layout_of md.

(** A mark supplies no operand authority. Any permission used by a
    result move there must already come from the machine or memory. *)
Lemma move marks u lines v : prepared_insts marks = [] ->
  moves a c lo (at_tail (marks ++ rest)) u lines v -> moves a c lo (at_tail rest) u lines v.
Proof.
  intros Empty Old. destruct marks as [|i marks]; [exact Old|]. destruct i; try discriminate.
  destruct Old as (op & suf & args & Eq & (o & Decode & Permit) & Step).
  exists op,suf,args. split; [exact Eq|]. split; [|exact Step]. exists o. split; [exact Decode|].
  intros p n need Touch. destruct (Permit p n need Touch) as [Own|[Read|(_ & _ & Use)]];
    [now left|right; now left|].
  destruct Use as [(q & x & cap & Bad & _)|[(_ & _ & _ & l & id & k & Bad & _)|
    [(_ & l & d & k & q & xs & jump & ptr & x & next & Bad & _)|(_ & q & x & cap & id & Bad & _)]]];
    contradiction || discriminate.
Qed.

Lemma pending marks rc pop d u : prepared_insts marks = [] -> program_ok md ge ->
  body_history md (at_tail (marks ++ rest)) -> vacant f (Exec b rest j) ->
  pending_moves w md os a c (at_tail (marks ++ rest)) u rc pop d ->
  pending_moves w md os a c (at_tail rest) u rc pop d.
Proof.
  intros Empty Program Body Free Old.
  destruct d as [[dest|dest]|p n|x y]; [now apply (CallNormalize.pending w md os a c f st locals cs b rest j m fuel marks)|exact Old| |].
  - intros h. destruct (Old h) as [Zero Done]. split; [exact Zero|]. intro g.
    destruct (Done g) as (v & Run & Back & (s & Frame) & Roots & Live). exists v.
    split; [exact (move _ _ _ _ Empty Run)|]. split; [exact Back|]. split.
    + exists s. exact (CallNormalize.active w md os a c f st locals cs b rest j m fuel marks s v Frame).
    + split; [exact (CallNormalize.roots w md ge c f st locals cs b rest j m fuel marks v Empty Program Body Free Roots)|
        exact (CallNormalize.local_state w md c f st locals cs b rest j m fuel marks v Empty Live)].
  - intros h. destruct (Old h) as [Zero Done]. split; [exact Zero|]. intro g.
    destruct (Done g) as (mid & v & One & Reg & Two & Back & (s & Frame) & Roots & Live). exists mid,v.
    split; [exact (move _ _ _ _ Empty One)|]. split; [exact Reg|]. split; [exact (move _ _ _ _ Empty Two)|].
    split; [exact Back|]. split.
    + exists s. exact (CallNormalize.active w md os a c f st locals cs b rest j m fuel marks s v Frame).
    + split; [exact (CallNormalize.roots w md ge c f st locals cs b rest j m fuel marks v Empty Program Body Free Roots)|
        exact (CallNormalize.local_state w md c f st locals cs b rest j m fuel marks v Empty Live)].
Qed.

Lemma pair marks rc pop d u :
  pair_pending w md os a c (at_tail (marks ++ rest)) rc d pop u ->
  pair_pending w md os a c (at_tail rest) rc d pop u.
Proof.
  intros [Temp [Reg|Spill]]; split; try exact Temp.
  - left. intro h. destruct (Reg h) as (Zero & s & r & off & Bound & Dest & Wide & Low & Slot & Frame & Done).
    split; [exact Zero|]. exists s,r,off. split; [exact Bound|]. split; [exact Dest|]. split; [exact Wide|].
    split; [exact Low|]. split; [exact Slot|]. split; [exact Frame|]. intro g. destruct (Done g) as [Active Home].
    split; [exact (CallNormalize.active w md os a c f st locals cs b rest j m fuel marks s _ Active)|exact Home].
  - right. destruct Spill as (s & e & off & D & S & Low & L & H & Cap & Bound & Run).
    exists s,e,off. split; [exact D|]. split; [exact S|]. split; [exact Low|]. split; [exact L|]. split; [exact H|].
    split; [exact Cap|]. split; [exact Bound|]. intro h. destruct (Run h) as (Zero & Frame & First & Second & Done).
    split; [exact Zero|]. split; [exact Frame|]. split; [exact First|]. split; [exact Second|]. intro g.
    exact (CallNormalize.active w md os a c f st locals cs b rest j m fuel marks s _ (Done g)).
Qed.

Lemma roots marks v d : prepared_insts marks = [] -> program_ok md ge ->
  body_history md (at_tail (marks ++ rest)) ->
  SelectRetained.resident_with [d] w md c (at_tail (marks ++ rest)) v ->
  SelectRetained.resident_with [d] w md c (at_tail rest) v.
Proof.
  intros Empty (V & P & R & E) Path (K & ro & arrays & Heap & Home & [Now Lower] & Older & Slots & Lock).
  pose proof (local_locations ge lo [d] f st locals cs b marks rest j m fuel Empty) as Steps.
  destruct (carry_path_body _ _ _ _ _ V P R E Path Steps) as (_ & _ & Keep).
  exists K,ro,arrays. split; [destruct Heap; constructor; assumption|]. split; [exact Home|].
  split; [split; [|exact Lower]|split; [exact Older|]; now split].
  intros n ptr Class Need Outside Read off Slot.
  destruct (Keep n Need Class Outside off Slot) as [Prev _]. exact (Now n ptr Class Prev Outside Read off Slot).
Qed.

(** The execution history reaches the true return point first. The
    result window and its site refer to the point after the marks.
    The collector still finds a pending pointer's lower word in RCX. *)
Theorem resume marks v pc rc d pop allow sites :
  let raw := at_tail (marks ++ rest) in let next := at_tail rest in
  let skip := match d with General (SelectResult.Pair n) => [n] | _ => [] end in
  prepared_insts marks = [] -> program_ok md ge -> SelectRuntime.ready w md c ->
  returns_outside a c /\ sites c -> (exists entry, label_pc (output_lines os) (call_label c) = Some entry) ->
  reached md ge c raw -> LocatedReplay.replay md ge c raw -> backed c v ->
  frame_ready raw -> vacant f (lf_at (lc_frame raw)) ->
  (match d with General (SelectResult.Pair n) =>
      (exists pl, Abi.lower_function (Abi.module_symbols md) f = Some pl /\
        Amd64StaticUsesLines.allocated_context (Abi.module_symbols md) f pl = Some rc) /\
      pair_pending w md os a c raw rc n pop v
    | _ => pending_moves w md os a c raw v rc pop d end) ->
  SelectRetained.resident_with skip w md c raw v -> SelectLocalState.live w md c raw v ->
  balance w allow c (lc_frame raw) cs m -> resume_suffix md os pc ->
  (0 <= pop <= stack_slack - 16)%Z -> channel_window md os (lc_frame next) cs rc (channels_of d) pop pc ->
  (exists x, site os md x next pc) ->
  lreachable ge lo raw next /\ rep os md (inv_with w md os a ge allow sites skip) c next pc v.
Proof.
  intros raw next skip Empty Program Ready Outside Origin Path Replay Map Frame Vac Moves Heap Live Bank Suffix Room Window Site.
  pose proof (local_locations ge lo [] f st locals cs b marks rest j m fuel Empty) as Steps.
  pose proof Program as (V & P & R & E).
  pose proof (reached_body _ _ _ _ V P R E (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Path) as Body.
  pose proof (CallNormalize.clear md ge f st locals cs b rest j m fuel marks Empty Program Body Vac) as Free.
  assert (Control : frame_ready next).
  { destruct Frame as (A & B & C & _). split; [exact A|]. split; [exact B|]. split; [exact C|discriminate]. }
  split; [exact (local_run _ _ _ _ _ Steps)|]. split; [exact Site|]. constructor; try assumption.
  - exact (proj1 (carry_path _ _ _ _ _ _ _ V P R E Ready Path Steps)).
  - exact (replay_local _ _ _ _ _ _ _ Program Ready Replay Steps).
  - unfold skip. destruct d as [[dest|dest]|p n|x y].
    2: { destruct Moves as [Plan Pair]. exact (resuming_pointer w md os a c next pc v dest rc pop Suffix Control Room Free Window Plan (pair marks rc pop dest v Pair)). }
    all: match type of Window with context [channels_of ?out] =>
      refine (resuming _ _ _ _ _ next pc v rc out Suffix _ _) end; [|discriminate];
      split; [exact Control|]; exists pop; split; [exact Room|]; split; [exact Window|];
      exact (pending marks rc pop _ v Empty Program Body Free Moves).
  - unfold skip in *. destruct d as [[dest|dest]|p n|x y];
      [|exact (roots marks v dest Empty Program Body Heap)| |];
      exact (CallNormalize.roots w md ge c f st locals cs b rest j m fuel marks v Empty Program Body Free Heap).
  - exact (CallNormalize.local_state w md c f st locals cs b rest j m fuel marks v Empty Live).
Qed.
End Return.

(** The same return step works whether or not the caller left marks.
    In either case the pointer stays pending until the machine copies it. *)
Theorem direct w md os {rt : linkage} (a : addresses rt (output_lines os)) ge allow mode :
  pair_resume w md os a ge allow mode.
Proof.
  intros c lf nf cs m fuel out rc d pop pc v raw next Shift Program Ready Outside Origin Path Replay Map Frame Vac
    Plan Pending Heap Live Bank Suffix Room Window Site.
  destruct Shift as [lf|f st locals b marks rest j Empty].
  - split; [apply rt_refl|]. split; [exact Site|]. constructor; try assumption.
    exact (resuming_pointer w md os a c next pc v d rc pop Suffix Frame Room Vac Window Plan Pending).
  - exact (resume w md os a ge c f out locals cs b rest j m fuel marks v pc rc (General (SelectResult.Pair d)) pop
      allow (SelectRouting.services mode w md) Empty Program Ready Outside Origin Path Replay Map Frame Vac
      (conj Plan Pending) Heap Live Bank Suffix Room Window Site).
Qed.
