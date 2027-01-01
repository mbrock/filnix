(** A scalar caller saves its exact source point and the window for
    copying its result. Only location markers may separate those points.
    The return binds the result before the caller crosses the markers. *)
From Stdlib Require Import String List ZArith Relations.
From Nanofil Require Import Term Syntax Values Semantics Memory.
From Backend Require Import Asm Plan Layout Fuse Regs Amd64Flow Amd64File
  Amd64AuditCompiler Amd64Machine Amd64ProcedureLoop Amd64Word Located Gimso
  SelectDriver SelectFragment SelectRep SelectTerms SelectCopy SelectInv SelectCall
  SelectImportLane SelectForwardWindow SelectInvoke SelectReturn SelectRouting Amd64StaticUsesLines.
From Backend Require Import SelectRelease Amd64Memory Amd64LoopGuard SelectDirect SelectLayout SelectReservation
  SelectWindows Amd64Compiled Amd64Survives SelectAccessSource.
From Backend Require CallLocations.
From Backend Require SelectRuntime SelectRetained SelectLocalState LocatedReplay SelectResult CallNormalize SelectForwardTrace SelectForwardKeep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The scalar return proof handles the markers after the call. The
    source check still compares the result, callee and every argument.
    Other channels need a real instruction or the end of the block. *)
Definition direct_source xs rc d name args :=
  source_ok (match d with General (SelectResult.Plain _) => firstn 1 xs | _ => xs end)
    (binding_of rc d) name args.

Lemma direct_source_spec xs rc d name args : direct_source xs rc d name args = true ->
  exists raw, xs = Call (binding_of rc d) (Global name) args :: raw /\
    (real_head raw \/ exists dest, d = General (SelectResult.Plain dest)).
Proof.
  unfold direct_source. intro Test. apply source_spec in Test as (rest & Eq & Head).
  destruct d as [[dest|p]|p n|x y]; try solve [exists rest; exact (conj Eq (or_introl Head))].
  destruct xs as [|i raw]; [discriminate|]. injection Eq as -> _.
  exists raw. split; [reflexivity|right; now exists dest].
Qed.

Section Scalar.
Context (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)).

Definition saved entry pop f st locals b raw j cs m fuel rc d pc :=
  (exists x, site os md x (at_inst f st locals cs b raw j m fuel) pc) /\
  exists marks rest, raw = marks ++ rest /\ prepared_insts marks = [] /\
    saved_continuation md os a entry pop (mkLFrame f st locals None (Exec b rest j)) cs m fuel rc
      (General (SelectResult.Plain d)) pc.

(** Existing callers that already have an exact window need no new
    layout or history evidence. They take zero source steps. *)
Lemma exact_frame entry pop f st locals b raw j cs m fuel rc d pc :
  saved_continuation md os a entry pop (mkLFrame f st locals None (Exec b raw j)) cs m fuel rc
    (General (SelectResult.Plain d)) pc -> saved entry pop f st locals b raw j cs m fuel rc d pc.
Proof.
  intro Old. split; [exact (proj1 (proj2 (proj2 (proj2 Old))))|].
  exists [],raw. exact (conj eq_refl (conj eq_refl Old)).
Qed.

(** The call may own some or all of the trailing markers in the
    alignment. Recover the exact suffix from the block, then choose
    the alignment that gives the result moves their successor. *)
Lemma window x n eb b pre g post off op d invoke extra st locals cs pop :
  let pc := start os x in let resume := pc + length invoke in
  let last := resume + length (release pop ++ rfast_result (context x) Registers (channel d)) in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  listing os (index x) (fn x) (lowered x) (context x) -> action x = Instruction n eb off op ->
  nth_error (fn_blocks (fn x)) n = Some b -> nth_error (allocated_blocks (lowered x)) n = Some eb ->
  aligned (lowered x) b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [op] -> source_count op = 1 ->
  emitted x = invoke ++ (release pop ++ rfast_result (context x) Registers (channel d)) ++ extra ->
  (extra = [] \/ exists name tail, extra = ins0 "jmp" [sym name] :: tail /\
    label_pc (output_lines os) name = Some (last + length extra)) ->
  In resume (resumes os md x) -> (forall k, In k (resumes os md x) -> k = resume \/ last < k) ->
  placed_at (output_lines os) pc (emitted x) ->
  placed_at (output_lines os) pc invoke /\ (forall k, pc < k < resume -> cuts os md k = false) /\
  resume_suffix md os resume /\ exists i marks rest,
    call_suffix b eb off = i :: marks ++ rest /\ prepared_insts marks = [] /\
    result_window md os (mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b))) cs (context x) d pop resume /\
    forall m fuel, let point xs := at_inst (fn x) st locals cs (b_label b) xs (b_jump b) m fuel in
      site os md x (point (marks ++ rest)) resume /\ site os md x (point rest) resume.
Proof.
  intros pc resume last Built X List Act B E Align Prefix Pick Count Code Exit Return Returns Here.
  destruct (CallLocations.resume os md x n eb b pre g post off op X List Act B E Align Prefix Pick Count)
    as (i & raw & marks & rest & h & after & Suffix & -> & Empty & Head & Next & Chosen & Rest & Raw & _).
  destruct (call_window os md x n eb b pre h after off op (General (SelectResult.Plain d)) invoke extra st locals cs pop
    Built X List Act B E Next Prefix Chosen ltac:(now rewrite Rest) Code Exit Return Returns Here)
    as (Placed & Quiet & Inside & Window & Site).
  rewrite Rest in Window,Site. split; [exact Placed|]. split; [exact Quiet|]. split; [exact Inside|].
  exists i,marks,rest. split; [exact Suffix|]. split; [exact Empty|]. split; [exact Window|].
  intros m fuel point. split; [exact (Raw _ (point (marks ++ rest)) Return eq_refl eq_refl)|apply Site].
Qed.

(** All three direct dispatch rules use the same raw caller. For the
    other channels a real head forces the trailing prefix to be empty. *)
Lemma direct_call x n eb b pre g post off op d invoke st locals cs pop i raw trail :
  let pc := start os x in let resume := pc + length invoke in
  let lines := release pop ++ rfast_result (context x) Registers (channels_of d) in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  listing os (index x) (fn x) (lowered x) (context x) -> action x = Instruction n eb off op ->
  nth_error (fn_blocks (fn x)) n = Some b -> nth_error (allocated_blocks (lowered x)) n = Some eb ->
  aligned (lowered x) b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [op] -> source_count op = 1 -> call_suffix b eb off = i :: raw ->
  (real_head raw \/ exists dest, d = General (SelectResult.Plain dest)) ->
  raw = trail ++ flat_map source post ++ residual b (pre ++ g :: post) -> prepared_insts trail = [] ->
  emitted x = invoke ++ lines -> resumes os md x = [resume] ->
  placed_at (output_lines os) pc (emitted x) ->
  placed_at (output_lines os) pc invoke /\ (forall k, pc < k < resume -> cuts os md k = false) /\
  resume_suffix md os resume /\
  caller_window md os (fn x) st locals (b_label b) raw (b_jump b) cs (context x) d pop resume /\
  forall m fuel, site os md x (at_inst (fn x) st locals cs (b_label b) raw (b_jump b) m fuel) resume.
Proof.
  intros pc resume lines Built X List Act B E Align Prefix Pick Count Orig Head Rest Trail Code Returns Here.
  assert (Return : In resume (resumes os md x)) by (rewrite Returns; now left).
  assert (Only : forall k, In k (resumes os md x) -> k = resume \/ resume + length lines < k)
    by (rewrite Returns; intros k [<-|[]]; now left).
  destruct Head as [Real|[dest ->]].
  - rewrite Rest in Real. pose proof (no_prefix _ _ Real Trail) as Z. subst trail raw.
    destruct (call_window os md x n eb b pre g post off op d invoke [] st locals cs pop
      Built X List Act B E Align Prefix Pick Real ltac:(now rewrite app_nil_r) (or_introl eq_refl) Return Only Here)
      as (Placed & Quiet & Suffix & Window & Site).
    exact (conj Placed (conj Quiet (conj Suffix (conj (or_introl Window) Site)))).
  - destruct (window x n eb b pre g post off op dest invoke [] st locals cs pop Built X List Act B E Align Prefix Pick
      Count ltac:(now rewrite app_nil_r) (or_introl eq_refl) Return Only Here)
      as (Placed & Quiet & Suffix & k & marks & rest & Eq & Skip & Window & Sites).
    rewrite Orig in Eq. injection Eq as _ ->. split; [exact Placed|]. split; [exact Quiet|]. split; [exact Suffix|].
    split; [|intros m fuel; exact (proj1 (Sites m fuel))]. right. exists dest,marks,rest.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Skip|]. split; [exact Window|].
    intros m fuel. exists x. exact (proj2 (Sites m fuel)).
Qed.

Lemma save entry pop f st locals b marks rest j cs pl rc d pc :
  let raw := mkLFrame f st locals None (Exec b (marks ++ rest) j) in
  let next := mkLFrame f st locals None (Exec b rest j) in
  validated md -> In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc ->
  SelectLocalState.done_at raw -> local_home (lo_place (layout_of md) f) rc (General (SelectResult.Plain d)) ->
  prepared_insts marks = [] -> resume_suffix md os pc -> result_window md os next cs rc d pop pc ->
  (forall m fuel, exists x, site os md x (mkLConfig raw cs m fuel) pc) ->
  (forall m fuel, exists x, site os md x (mkLConfig next cs m fuel) pc) ->
  line_at a (caller_pc entry) = Some pc -> (0 <= pop <= stack_slack - 16)%Z ->
  (stack entry + 8 + pop = get_reg S64 RBP entry - depth rc)%Z ->
  forall m fuel, saved entry pop f st locals b (marks ++ rest) j cs m fuel rc d pc.
Proof.
  intros raw next Valid Member Plan Ctx Done Home Empty Suffix Window Raw Site Address Room Stack m fuel.
  split; [apply Raw|]. exists marks,rest. split; [reflexivity|]. split; [exact Empty|].
  refine (save_resume md os a Valid pop f st locals b rest j cs pl rc entry _ pc Member Plan Ctx _
    Home Suffix Window Site Address Room Stack m fuel).
  unfold raw in Done. clear -Empty Done. induction marks as [|i marks IH]; [exact Done|].
  destruct i; try discriminate. now apply IH.
Qed.

(** The history predicate may distinguish the two source points. We
    keep its original witness and extend replay and reachability along
    the actual local path before installing the result moves. *)
Theorem install w ge allow sites c result lines start l u entry pop f st locals b raw j cs m fuel rc d pc
    returning (history : lconfig -> machine -> Prop) :
  let lo := layout_of md in let point out xs := at_inst f out locals cs b xs j m fuel in
  program_ok md ge -> SelectRuntime.ready w md c -> returns_outside a c /\ sites c ->
  (exists origin, label_pc (output_lines os) (call_label c) = Some origin) ->
  saved entry pop f st locals b raw j cs m fuel rc d pc ->
  fragment result a c ge lo (fun dst r v => dst = Some (Resume pc) /\ exists out,
    r = point out raw /\ lstep ge lo returning r /\ history r v /\ reached md ge c r /\
    LocatedReplay.replay md ge c r /\ backed c v /\ frame_ready r /\ vacant f (lf_at (lc_frame r)) /\
    pending_moves w md os a c r v rc pop (General (SelectResult.Plain d)) /\
    SelectRetained.resident w md c r v /\ SelectLocalState.live w md c r v /\
    balance w allow c (lc_frame r) cs m) lines start l u ->
  fragment result a c ge lo (fun dst n v => dst = Some (Resume pc) /\ exists out,
    lstep ge lo returning (point out raw) /\ history (point out raw) v /\
    local_path ge lo [] (point out raw) n /\ rep os md (inv_with w md os a ge allow sites []) c n pc v)
    lines start l u.
Proof.
  intros lo point Program Ready Outside Origin (_ & marks & rest & -> & Empty & _ & Suffix & Window & Site & _ & _ & Room & _) Run.
  refine (CallNormalize.advance a result c ge lo _ _ lines start l u _ _ Run).
  - intros r v [Bad _]. discriminate.
  - intros dst r v (Dst & out & -> & Step & History & Path & Replay & Map & Frame & Free & Moves & Heap & Live & Bank).
    destruct (CallNormalize.resume w md os a ge c f out locals cs b rest j m fuel marks v pc rc d pop allow sites
      Empty Program Ready Outside Origin Path Replay Map Frame Free Moves Heap Live Bank Suffix Room Window Site) as [Steps Inv].
    exists (point out rest). split; [exact Steps|]. split; [exact Dst|]. exists out.
    split; [exact Step|]. split; [exact History|]. split; [now apply local_locations|exact Inv].
Qed.
(** The callee's epilogue provides the same fragment as an ordinary
    nested return. The path to the return instruction lets us establish
    the raw history before we extend the fragment to its new endpoint. *)
Theorem segment {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}
    w ge allow hs (mode : routing a) c pc u line tail resume fr f st locals b raw j pd cs prior m fuel caller d s parent ret pop :
  let lf := mkLFrame f st locals None (Exec b raw j) in
  let l := mkLConfig fr ((lf,pd)::cs) prior fuel in
  let lo := layout_of md in let point out := at_inst f out locals cs b raw j m fuel in
  stays_on mode (line :: tail) -> program_ok md ge -> SelectRuntime.ready w md c ->
  returns_outside a c /\ services mode w md c ->
  (exists origin, label_pc (output_lines os) (call_label c) = Some origin) ->
  reached md ge c l -> local_path ge lo [] l ret ->
  (forall out, lstep ge lo ret (point out) -> LocatedReplay.replay md ge c (point out)) ->
  backed c u -> balance w allow c lf cs m ->
  (forall out v, lstep ge lo ret (point out) -> mapped v = mapped u -> private_change (call_machine c) u v ->
    (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) ->
    scalar_returned w md os a hs c parent (point out) caller d pop v ->
    SelectRetained.resident w md c (point out) v /\ SelectLocalState.live w md c (point out) v) ->
  saved s pop f st locals b raw j cs m fuel caller d resume -> frame_ready (mkLConfig lf cs m fuel) ->
  (forall out v, backed c v -> private_change (call_machine c) u v ->
    (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) ->
    active md parent (point out) v -> active_frame w md os a c parent (point out) v) ->
  placed_at (output_lines os) pc (line :: tail) ->
  (forall k, (pc < k < pc + length (line :: tail))%nat -> cuts os md k = false) ->
  fragment result a c ge lo (fun dst next v => dst = Some (Resume resume) /\
    (exists out, next = point out /\ lstep ge lo ret next) /\
    mapped v = mapped u /\ private_change (call_machine c) u v /\
    (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) /\
    scalar_returned w md os a hs c parent next caller d pop v) (line :: tail) pc l u ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
    (region_post m (rep os md (inv_by w md os a ge allow mode))) c false l pc u.
Proof.
  intros lf l lo point Stay Program Ready Outside Origin Path Local Replay Map Bank Roots Saved Control Restore Here Interior Run.
  pose proof Program as (V & P & R & E).
  pose proof (SelectForwardTrace.caller_cut _ _ _ _ _ _ _ _ _ _ V P R E Ready Path) as Free.
  pose proof Saved as (_ & _ & _ & _ & _ & _ & (x & X & Resume & _) & _).
  refine (segment_local mode c ge lo (cuts os md) (region_post m (rep os md (inv_by w md os a ge allow mode)))
    _ _ l _ _ _ _ _ Stay (rt_refl _ _ _) Here eq_refl Interior
    (install w ge allow (services mode w md) c result _ pc l u s pop f st locals b raw j cs m fuel caller d resume ret
      (fun r v => scalar_returned w md os a hs c parent r caller d pop v) Program Ready Outside Origin Saved _)).
  - intros dst n v k _ (-> & out & Step & History & Steps & Inv) Dst.
    change (k = resume) in Dst. subst k. split.
    + apply existsb_exists. exists x. split; [exact X|]. apply existsb_exists. exists resume. split; [now right|apply Nat.eqb_refl].
    + exact (conj (SelectForwardKeep.regions _ _ _ _ _ Steps) Inv).
  - eapply result_post; [exact Run|].
    intros dst r v (Dst & (out & -> & Step) & Same & Private & Bytes & Pending).
    split; [exact Dst|]. exists out. split; [reflexivity|]. split; [exact Step|]. split; [exact Pending|]. split.
    + destruct Path as (n & init & first & Neg & Start & Reach). exists n,init,first. split; [exact Neg|].
      split; [exact Start|]. eapply append_core; [exact Reach|]. eapply rt_trans; [exact (local_run _ _ _ _ _ Local)|now apply rt_step].
    + split; [exact (Replay out Step)|]. split; [unfold backed; now rewrite Same|]. split; [exact Control|].
      split; [exact Free|]. split; [|exact (conj (proj1 (Roots out v Step Same Private Bytes Pending))
        (conj (proj2 (Roots out v Step Same Private Bytes Pending)) Bank))].
      destruct Pending as [Pending|[_ Pending]]; [left|now right].
      intro h0. specialize (Pending h0). unfold released in Pending |- *.
      destruct (pop >? 0)%Z; destruct d as [d|].
      1,3: destruct Pending as [Clear [r [Home Write]]]; split; [exact Clear|]; exists r; split; [exact Home|].
      all: try (destruct Pending as [Clear Write]; split; [exact Clear|]).
      all: intro h; exists parent; apply Restore; [|exact Private|exact Bytes|apply Write];
        intros p L; change (mapped v p = mapped (call_machine c) p); rewrite Same; now apply Map.
Qed.

(** An exact frame can have any source point. When the frames differ,
    the saved marks supply the path from the return to the result copy. *)
Theorem direct {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}
    w ge allow hs (mode : routing a) :
  direct_segment w md os a ge allow (result:=result) (OutsideStep:=OutsideStep) hs mode.
Proof.
  intros c pc u line tail resume fr lf pd cs prior m fuel caller d s parent ret pop l point
    Stay Program Ready External Origin Path Local Replay Map Bank Roots (Site & nf & Move & Saved) Control Restore Here Interior Run.
  unfold point,l in *. destruct Move as [lf|f st locals b marks rest j Empty].
  - destruct Saved as (_ & Suffix & Window & _ & Point & _ & Room & _).
    exact (resume_segment_by w md os a ge allow hs mode c pc u line tail resume fr lf pd cs prior m fuel caller d s parent ret pop
      Stay Program Ready External Origin Path Replay Map Bank Roots Suffix Room Window Control Restore Point Site Here Interior Run).
  - refine (segment w ge allow hs mode c pc u line tail resume fr f st locals b (marks ++ rest) j pd cs prior m fuel caller d s parent ret pop
      Stay Program Ready External Origin Path Local Replay Map Bank Roots _ Control Restore Here Interior Run).
    split; [exact Site|]. exists marks,rest. exact (conj eq_refl (conj Empty Saved)).
Qed.
End Scalar.
