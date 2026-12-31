(** A named call selects one callee, but several IR calls can explain
    the same registers. We prove safety directly for every explanation
    that the extended rules admit. Both policies handle direct calls
    and getter visits. The second also admits fast pointer calls.

    A finite check inspects the declarations in each file. The loader
    places the files in memory, connects their views of the same data
    and supplies live globals at startup. The runtime keeps the stack
    mapped and meets its contract at each nested call.

    The machine must reach the callee with the arguments that the
    caller passed. We record this in [NativeEntry.called_at]. At each
    selected call, [Offer] guarantees that the globals remain live and
    that the callee has room for its locals. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Memory Semantics Steps ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectImport SelectCrossEdge FunctionImage FileCuts ImageViews ImageExtended.
From Backend Require LinkedIR LinkedRows SelectReturn ImagePoint ImageAdmission PacketRoot UniqueCheck.
From Backend Require DirectEntry DirectPolicy DirectMachine DirectHistory StackWindow DirectProvider DirectVisit.
From Backend Require BufferedOrigin BufferedEvent DirectPrefix BufferEntry.
From Backend Require Spine Push DirectCursor.
From Backend Require HitHandler HitCursor ImageSeparation.
Import ListNotations.
Local Open Scope string_scope.
Section Close.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Variable scope : id -> bool.
Variable sites : world -> id -> function_call -> Prop.
Let actual := DirectCursor.actual files V L.
Let called := DirectCursor.called files locate units relocate V L start first.
Let admitted := ImageAdmission.entry_with files sites.
Let W := active_world V.
Let crossing := Push.crossing files locate relocate start first first.

(** ## What the caller supplies *)

(** The image fixes the code and the routes between files. The runtime
    supplies its contract and the site checks at nested entries. *)
Hypothesis Closed : closed_scope files locate units start scope.
Hypothesis Good : forall i, scope i = true -> built (files i).
Hypothesis Envs : LinkedRows.environments L.
Hypothesis Place : placed files locate units relocate.
Hypothesis Linked : image_linked files locate units relocate.
Hypothesis RootSpace : PacketRoot.stack_space (at_file V start) first.
Hypothesis HelpersKeepStack : forall i, StackWindow.keeps first (rt (files i)).
Hypothesis Table : forall i n b, table (files i) n = Some b ->
  exists sig x, fast_object (shared_world V) n = Some (sig,x) /\ symbol_name b = impl_symbol sig (name_text n).
Hypothesis InventoryOK : forall j, DirectEntry.check V first j (program (files j)) = true.
Hypothesis Entry : admitted (at_file V start) start first.
Hypothesis Fixed : ready (at_file V start) (program (files start)) first.
Hypothesis Outside : locate (SelectReturn.caller_pc (call_machine first)) = None.
Let cur := DirectMachine.cursor files locate units relocate V L.
Hypothesis Select : forall i D c p, scope i = true -> admitted (W i D) i c -> called i D c ->
  ready (W i D) (program (files i)) c -> PacketRoot.stack_space (W i D) c ->
  label_pc (code (files i)) (call_label c) = Some p -> cur i D c p (call_machine c).
Hypothesis SelectHits : forall i D c p, scope i = true -> admitted (W i D) i c -> called i D c ->
  ready (W i D) (program (files i)) c -> PacketRoot.stack_space (W i D) c ->
  label_pc (code (files i)) (call_label c) = Some p -> HitCursor.cursor files locate units relocate V L first scope i D c p (call_machine c).
Hypothesis Routes : forall i D c, called i D c -> admitted (W i D) i c ->
  ready (W i D) (program (files i)) c -> PacketRoot.stack_space (W i D) c -> DirectPolicy.routes files units V L i D c.
Hypothesis Dynamic : forall j D c, called j D c ->
  (stack (call_machine c) < stack (call_machine first))%Z -> honest (W j D) (rt (files j)) /\ sites (W j D) j c.
Hypothesis Laws : forall j, view_laws files V j.
Hypothesis RootGlobals : globals files V (call_memory first).
(** The selected call must justify the entry even if another call
    explains the same machine step. *)
Hypothesis Offer : forall i D origin site b xs m p u F thread B name j q,
  scope i = true -> called i D origin -> globals files V (call_memory origin) ->
  ready (W i D) (program (files i)) origin ->
  direct_ask (W i D) (files i) origin site b xs m p u F thread B name -> overrides files units i name j q ->
  direct_route L (files i) (files j) site b q ->
  sites (W i D) i origin -> DirectPolicy.picked (W i D) L (files i) origin site xs m ->
  entry_account files V L first j (invoke b xs m u (address_of (addr (files i)) (S p))) BufferedOrigin.ordinary.

Section ByPolicy.
Variable request : DirectMachine.ByRequest.requests count.
Variable other : id -> nat -> line -> Prop.
Hypothesis Cases : DirectMachine.ByRequest.cases files locate units relocate V L request other.
Hypothesis OtherForm : forall i p l, other i p l -> l = fast_line /\
  forall out, nth_error (code (files i)) (S p) <> Some (ins0 "jmp" [sym out]).
Let cursor := DirectCursor.state files locate units relocate V L start first scope sites request.
Let selected := DirectMachine.ByRequest.cursor files locate relocate V L request.
Hypothesis StartWith : forall i D c p, scope i = true -> admitted (W i D) i c -> called i D c ->
  ready (W i D) (program (files i)) c -> PacketRoot.stack_space (W i D) c ->
  label_pc (code (files i)) (call_label c) = Some p -> selected i D c p (call_machine c).
(** The caller chooses one continuation. The callee must also be
    safe for every other explanation of the same push. *)
Hypothesis ChooseFast : forall log i p u j q v, crossing log i p u j q v ->
  other i p fast_line -> nth_error (code (files i)) p = Some fast_line ->
  Spine.covers (extra:=nil) files locate units relocate V L start first cursor log i p u ->
  Spine.suspend (extra:=nil) files locate units relocate V L start first first cursor actual log i p u j q.
Hypothesis Fast : forall log i p u j q v rest D origin how, crossing log i p u j q v ->
  explains_extended files locate units relocate V L start first log rest i i D origin how ->
  cursor rest i i D origin how p u -> Push.fast (extra:=nil) files locate relocate V L first cursor i p u j q v rest D origin how.

Lemma swap c m v p n r : agrees c -> PacketRoot.image_owned c m v p n r -> BufferEntry.owned c m v p n r.
Proof. unfold agrees,BufferEntry.owned,PacketRoot.image_owned. intros ->. exact (fun H => H). Qed.

Lemma audit rest i caller D c how p u : cursor rest i caller D c how p u -> StackWindow.full first u ->
  Spine.observe (extra:=nil) files locate relocate L first first actual rest i caller D c how p u.
Proof.
  intros [(-> & Global & -> & Scope & Start & Anchor & Space & Bound & Within & Called & Ready & End & Cursor)|
    (-> & Global & Ne & Agree & Visit)] Full.
  - destruct (DirectMachine.ByRequest.audit files locate units relocate V L i D c request other Cases Linked (Good i Scope) Ready _ _ Cursor) as (Rec & Prog & ir & Path & Permits).
    split; [exact Rec|]. split; [exact Prog|]. split; [|split].
    + intros op suf args h x v At Step.
      destruct (DirectMachine.ByRequest.exiting files locate units relocate V L i D c request other Cases Linked _ _ _ _ _ _ _ _ Cursor At Step) as (-> & Miss & Result).
      unfold DirectPrefix.finish in End. specialize (End v Result). cbv beta zeta in End. rewrite Miss in End.
      destruct End as [E P]. split; [|exact P]. destruct rest; [reflexivity|discriminate].
    + intros op suf args h j q v At Step Map.
      destruct (DirectMachine.ByRequest.exiting files locate units relocate V L i D c request other Cases Linked _ _ _ _ _ _ _ _ Cursor At Step) as (Hit & Result).
      unfold DirectPrefix.finish in End. specialize (End v Result). cbv beta zeta in End. rewrite Hit in End.
      destruct (End Map) as (fr & tail & Eq & Owner & Addr & Accept).
      destruct rest as [|[f prev] rest']; [discriminate|]. cbn [map fst] in Eq. injection Eq as E1 E2. subst fr.
      exists f,prev,rest'. split; [reflexivity|]. split; [exact Owner|]. split; [exact Addr|]. split; [exact Accept|]. intros _. exact Result.
    + exists ir. split; [exact Path|]. intros a T. destruct (Permits a T) as [Own|Cap]; [left|right; exact Cap].
      destruct Own as [Own|Other]; [left|right; exact Other]. exact (swap _ _ _ _ _ _ (ready_agreement _ _ _ Ready) Own).
  - destruct (ImagePoint.observe files locate units relocate V L first (map fst rest) i caller D c p u (or_intror Visit))
      as (Rec & Prog & End & Back & ir & Path & Permits).
    split; [exact Rec|]. split; [exact Prog|]. split; [|split].
    + intros op suf args h x v At Step. destruct (End _ _ _ _ _ _ At Step) as [E P]. split; [|exact P]. destruct rest; [reflexivity|discriminate].
    + intros op suf args h j q v At Step Map. destruct (Back _ _ _ _ _ _ _ At Step) as (fr & tail & Eq & Owner & Addr & Accept).
      destruct rest as [|[f prev] rest']; [discriminate|]. cbn [map fst] in Eq. injection Eq as E1 E2. subst fr.
      exists f,prev,rest'. split; [reflexivity|]. split; [exact Owner|]. split; [exact Addr|]. split; [exact Accept|]. intro Same. congruence.
    + exists ir. split; [exact Path|]. intros a T. destruct (Permits a T) as [Own|Cap]; [left|right; exact Cap].
      destruct Own as [Own|Other]; [left|right; exact Other]. exact (swap _ _ _ _ _ _ Agree Own).
Qed.

Lemma begin p : label_pc (code (files start)) (call_label first) = Some p ->
  cursor [] start start (registered_frame (at_file V start)) first BufferedOrigin.ordinary p (call_machine first).
Proof.
  intro Label.
  assert (Called : called start (registered_frame (at_file V start)) first).
  { exists [],[],p. split; [now apply begin_at|]. split; [exact Label|apply start_at]. }
  left. split; [reflexivity|]. split; [exact RootGlobals|].
  split; [reflexivity|]. split; [exact (proj1 Closed)|]. split; [exact Entry|]. split; [split; [reflexivity|intros; now split]|].
  split; [exact RootSpace|]. split; [apply Z.le_refl|]. split; [exact (StackWindow.inside _ _ _ _ Fixed eq_refl (Z.le_refl _))|].
  split; [exact Called|]. split; [exact Fixed|]. split.
  - intros t _. rewrite Outside. now split.
  - apply StartWith; [exact (proj1 Closed)|exact Entry|exact Called|exact Fixed|exact RootSpace|exact Label].
Qed.

Lemma at_label rest i caller D c how p u n : cursor rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Label (LSym n)) -> cursor rest i caller D c how (S p) u.
Proof.
  intros [(H & G & E & Scope & Start & Anchor & Space & Bound & Within & Called & Ready & End & Cursor)|
    (H & G & Ne & Agree & IR & state & Here & All)] At.
  - left. do 11 (split; [assumption|]). split; [exact End|].
    subst caller. exact (DirectMachine.ByRequest.label files locate units relocate V L request i D c p u n Cursor At).
  - right. do 5 (split; [assumption|]). exists state. split; [|exact All].
    destruct (All _ _ Here) as (_ & _ & _ & [(a & b & d & At')|(m & At' & Next)] & _); congruence.
Qed.

Lemma local rest i caller D c how p u op suf args h q v : cursor rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next i q None,v) -> cursor rest i caller D c how q v.
Proof.
  intros [(H & G & E & Scope & Start & Anchor & Space & Bound & Within & Called & Ready & End & Cursor)|
    (H & G & Ne & Agree & IR & state & Here & All)] At Step.
  - left. do 11 (split; [assumption|]). split; [exact End|].
    subst caller. exact (DirectMachine.ByRequest.move files locate units relocate V L i D c request other Cases Linked _ _ _ _ _ _ _ _ Cursor At Step).
  - right. do 5 (split; [assumption|]). exists state. split; [|exact All].
    destruct (All _ _ Here) as (_ & _ & _ & _ & Next).
    destruct (Next _ _ _ _ _ _ At Step) as [(k & Eq & Stay)|[(k & r & Eq & _)|(n & why & _ & Eq & _)]]; congruence.
Qed.

(** ## Which calls can cross files? *)

Lemma parent log i p u j q v rest D origin how : crossing log i p u j q v -> cursor rest i i D origin how p u ->
  how = BufferedOrigin.ordinary /\ ready (W i D) (program (files i)) origin /\
  exists op suf args, nth_error (code (files i)) p = Some (Ins op suf args) /\
    ((exists name, Ins op suf args = ins0 "call" [sym name]) \/ (exists n, Ins op suf args = ins0 "call" [plt (DirectProvider.sym_of n)]) \/
     (Ins op suf args = fast_line /\ forall out, nth_error (code (files i)) (S p) <> Some (ins0 "jmp" [sym out]))).
Proof.
  intros (_ & _ & _ & op & suf & args & h & At & Step) [(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ready & _ & Cursor)|(_ & _ & Ne & _)]; [|contradiction].
  split; [exact H|]. split; [exact Ready|]. exists op,suf,args. split; [exact At|].
  destruct (DirectMachine.ByRequest.choose files locate units relocate V L i D origin request other Cases Linked
    _ _ _ _ _ _ _ _ _ Cursor At Step) as [Extra|[(name & s & b0 & xs0 & m0 & f & th & d0 & Eq & _)|(n & r & Eq & _)]].
  - right; right. exact (OtherForm _ _ _ Extra).
  - left. now exists name.
  - right; left. now exists n.
Qed.
Lemma thunk log i p u j q v rest D origin how : crossing log i p u j q v -> cursor rest i i D origin how p u ->
  Push.thunk (extra:=nil) files V L first cursor i p u j q v rest D origin how.
Proof.
  intros Move Here. destruct (parent _ _ _ _ _ _ _ _ _ _ _ Move Here) as (_ & _ & op & suf & args & At & Form).
  intros site b xs m F thread d C Ask. exfalso. destruct Ask as [(_ & Line & (out & Jump) & _) _].
  rewrite At in Line. destruct Form as [(name & Eq)|[(n & Eq)|(Eq & No)]];[rewrite Eq in Line;discriminate|rewrite Eq in Line;discriminate|exact (No out Jump)].
Qed.
Lemma generic log i p u j q v rest D origin how : crossing log i p u j q v -> cursor rest i i D origin how p u ->
  Push.generic (extra:=nil) files locate V L first cursor i p u j q v rest D origin how.
Proof.
  intros Move Here. destruct (parent _ _ _ _ _ _ _ _ _ _ _ Move Here) as (_ & _ & op & suf & args & At & Form).
  intros site b xs m F thread d r C Ask. exfalso. destruct Ask as (_ & _ & _ & _ & _ & _ & _ & Line & _).
  rewrite At in Line. destruct Form as [(name & Eq)|[(n & Eq)|(Eq & No)]]; rewrite Eq in Line; discriminate.
Qed.
Lemma missed log i p u j q v rest D origin how : crossing log i p u j q v -> cursor rest i i D origin how p u ->
  Push.missed (extra:=nil) files locate relocate V L first cursor i p u j q v rest D origin how.
Proof.
  intros Move Here. destruct (parent _ _ _ _ _ _ _ _ _ _ _ Move Here) as (_ & _ & op & suf & args & At & Form).
  intros d c bound receive (raw & s & cfg & F & ys & words & fr & [Line _] & _). exfalso.
  rewrite At in Line. destruct Form as [(name & Eq)|[(n & Eq)|(Eq & No)]]; rewrite Eq in Line; discriminate.
Qed.
Lemma refused log i p u j q v rest D origin how : crossing log i p u j q v -> cursor rest i i D origin how p u ->
  Push.refused (extra:=nil) files locate relocate V L cursor i p u j q v rest D origin how.
Proof.
  intros Move Here. destruct (parent _ _ _ _ _ _ _ _ _ _ _ Move Here) as (_ & _ & op & suf & args & At & Form).
  intros receive (d & raw & s & cfg & F & [Line _] & _). exfalso.
  rewrite At in Line. destruct Form as [(name & Eq)|[(n & Eq)|(Eq & No)]]; rewrite Eq in Line; discriminate.
Qed.
Lemma buffered log i p u j q v rest D origin how : crossing log i p u j q v -> cursor rest i i D origin how p u ->
  Push.buffered (extra:=nil) files locate units V L first cursor i p u j q v rest D origin how.
Proof.
  intros Move Here. destruct (parent _ _ _ _ _ _ _ _ _ _ _ Move Here) as (_ & Ready & _).
  intros d c receive Out. exfalso.
  assert (B : BufferedOrigin.buffered origin = true) by (inversion Out; assumption).
  exact (BufferedEvent.separated _ _ _ _ B Ready eq_refl).
Qed.
Lemma buffered_getter log i p u j q v rest D origin how : crossing log i p u j q v -> cursor rest i i D origin how p u ->
  Push.buffered_getter files locate V cursor i p u j q v rest D origin how.
Proof.
  intros Move Here. destruct (parent _ _ _ _ _ _ _ _ _ _ _ Move Here) as (_ & Ready & _).
  intros n receive _ _ [B _]. exfalso. exact (BufferedEvent.separated _ _ _ _ B Ready eq_refl).
Qed.

Lemma getter log i p u j q v rest D origin how : crossing log i p u j q v -> cursor rest i i D origin how p u ->
  Push.getter files locate V cursor i p u j q v rest D origin how.
Proof.
  intros (_ & _ & _ & op & suf & args & h & At & Step)
    [(H & Global & _ & Scope & Start & Anchor & Space & Bound & Within & Called & Ready & End & Cursor)|(_ & _ & Ne & _)]; [|contradiction].
  intros n receive l Route Here Form Request.
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
  assert (Pushed : v = push_address u (address_of (addr (files i)) (S p))).
  { unfold step in Step. rewrite Away in Step. unfold enter_local in Step.
    destruct (_ && _)%bool; [now inversion Step|discriminate]. }
  destruct (DirectMachine.ByRequest.choose files locate units relocate V L i D origin request other Cases Linked
    _ _ _ _ _ _ _ _ _ Cursor At Step) as [Extra|Named].
  { rewrite At,(proj1 (OtherForm _ _ _ Extra)) in Here. injection Here as <-. discriminate. }
  destruct Named
    as [(symbol & s0 & b0 & xs0 & m0 & f0 & th0 & d0 & Eq & Over0 & Ask0 & Push & _ & Resume)|(key & answer & Eq & Visit & Continue)].
  - rewrite At,Eq in Here. injection Here as <-. destruct Ask0 as (_ & _ & _ & _ & _ & [sig [_ [-> _]]] & _). discriminate.
  - right. split; [exact H|]. split; [exact Global|]. split; [exact (proj1 Route)|]. split; [exact (ready_agreement _ _ _ Ready)|].
    rewrite At,Eq in Here. injection Here as <-.
    destruct Visit as (Check & Kind & Hit & _ & Room & Align & Limit & Low & High & [mem History] & Getters & _).
    destruct (DirectMachine.ByRequest.audit files locate units relocate V L i D origin request other Cases Linked (Good i Scope) Ready _ _ Cursor)
      as (_ & _ & ir & Path & _).
    subst v. cbn [map fst].
    eapply (DirectVisit.visit files locate relocate V L i D origin (map fst rest) p u j q key mem n receive);
      [exact (Good i Scope)|exact (Good j (proj2 (proj2 Closed i Scope) _ _ _ Route))|exact (proj1 Start)|exact Ready|
       exact Getters|exact Check|exact Kind|now rewrite At,Eq|
       exact Hit|exact (proj1 Cursor)|now exists ir|exact History|exact Room|exact Align|exact Limit|exact Low|exact High|
       injection Form as Same; unfold DirectProvider.sym_of; now rewrite Same|exact Request].
Qed.

(** The caller resumes with the result of the child it selected. A
    getter supplies its answer directly, without an IR function return. *)
Lemma choose log i p u j q v : crossing log i p u j q v ->
  Spine.covers (extra:=nil) files locate units relocate V L start first cursor log i p u ->
  Spine.suspend (extra:=nil) files locate units relocate V L start first first cursor actual log i p u j q.
Proof.
  intros Move Cover. pose proof Move as (Run & Full & Next & op & suf & args & h & At & Step).
  intros rest caller D c how Parent.
  destruct (Cover _ _ _ _ _ Parent) as [(-> & Global & -> & Scope & Start & Anchor & Space & Bound & Within & Called & Ready & End & Cursor)|
    (-> & Global & Ne & Agree & _ & state & Here & All)].
  2: { destruct (All _ _ Here) as (_ & _ & _ & _ & Go).
       destruct (Go _ _ _ _ _ _ At Step) as [(k & Eq & _)|[(k & r & Eq & _)|(n & why & _ & Eq & _)]]; discriminate. }
  split; [reflexivity|].
  destruct (DirectMachine.ByRequest.choose files locate units relocate V L i D c request other Cases Linked
    _ _ _ _ _ _ _ _ _ Cursor At Step) as [Extra|Named].
  { pose proof (proj1 (OtherForm _ _ _ Extra)) as Text. rewrite Text in At,Extra.
    exact (proj2 (ChooseFast _ _ _ _ _ _ _ Move Extra At Cover _ _ _ _ _ Parent)). }
  destruct Named
    as [(name & site & b & xs & m & F & thread & B & Form & Over & Ask & Push & Offered & Resume)|(n & receive & Form & Visit & Resume)].
  - destruct (Routes i D c Called Start Ready Space _ _ _ _ _ _ _ _ _ _ _ _ Ask Over) as [Route Found].
    pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Cont & _ & _ & _ & Enter & _).
    pose proof (eq_trans (proj1 Enter) Cont) as Pc.
    pose proof (Offer i D c site b xs m p u F thread B name j q Scope Called Global Ready Ask Over Route
      (proj2 (proj2 (proj2 Start))) Offered) as Facts.
    eexists. exists j,B. eexists. exists BufferedOrigin.ordinary. cbv zeta. split.
    + eapply override_call; [exact Parent|exact Over|exact Ask|exact Route|exact Facts].
    + intros t _ Actual Map Replay. specialize (Actual eq_refl). left. split; [reflexivity|]. split; [exact Global|].
      split; [reflexivity|]. do 8 (split; [assumption|]). split; [exact End|].
      apply Resume; [|exact Replay]. unfold DirectPolicy.answer. split; [exact (Within t Map)|]. rewrite (proj1 (proj2 Route)).
      unfold DirectHistory.actual in Actual. rewrite Pc in Actual. exact Actual.
  - destruct Visit as (_ & _ & _ & Route & _ & _ & _ & _ & _ & _ & _ & Request).
    rewrite Form in At. exists receive,i,D,c,BufferedOrigin.ordinary. cbv zeta. split.
    + eapply getter_call; [exact Parent|exact Route|exact At|reflexivity|exact Request].
    + intros t Return _ _ Replay. left. split; [reflexivity|]. split; [exact Global|].
      split; [reflexivity|]. do 8 (split; [assumption|]). split; [exact End|]. exact (Resume t Return Replay).
Qed.

Theorem by_request (AtCall : DirectCursor.dynamic files locate units relocate V L start first sites) :
  safe_extended files locate units relocate V L start first.
Proof.
  apply (Spine.safe (extra:=nil) files locate units relocate V L start first first cursor actual HelpersKeepStack (StackWindow.initial _ _ _ Fixed) begin audit at_label local).
  apply (Push.push (extra:=nil) files locate units relocate V L start first first cursor actual).
  - exact choose.
  - intros log i p u j q v rest D origin how Move Parent Here.
    split; [exact (DirectCursor.override files locate units relocate V L start first scope sites request Closed other Cases (fun i p l E => proj1 (OtherForm i p l E)) Good Envs Place Linked Table
      InventoryOK Laws AtCall StartWith Routes log i p u j q v rest D origin how Move Parent Here)|].
    split; [exact (thunk _ _ _ _ _ _ _ _ _ _ _ Move Here)|]. split; [exact (generic _ _ _ _ _ _ _ _ _ _ _ Move Here)|].
    split; [exact (getter _ _ _ _ _ _ _ _ _ _ _ Move Here)|].
    split; [exact (Fast _ _ _ _ _ _ _ _ _ _ _ Move Parent Here)|].
    split; [exact (missed _ _ _ _ _ _ _ _ _ _ _ Move Here)|]. split; [exact (refused _ _ _ _ _ _ _ _ _ _ _ Move Here)|].
    split; [exact (buffered _ _ _ _ _ _ _ _ _ _ _ Move Here)|]. exact (buffered_getter _ _ _ _ _ _ _ _ _ _ _ Move Here).
Qed.
End ByPolicy.

(** Direct selection allows only named calls and getter visits. Neither
    instruction can be the indirect call that a fast event requires. *)
Theorem safe_by (AtCall : DirectCursor.dynamic files locate units relocate V L start first sites) :
  safe_extended files locate units relocate V L start first.
Proof.
  refine (by_request (DirectPolicy.request files locate units relocate V L)
    (fun _ _ _ => False) (fun _ _ _ _ _ _ _ H => or_introl H) _ Select _ _ AtCall).
  - intros; contradiction.
  - intros; contradiction.
  - intros log i p u j q v rest D origin how Move Parent Here.
    destruct Move as (_ & _ & _ & op & suf & args & h & At & Step).
    destruct Here as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cursor)|(_ & _ & Ne & _)]; [|contradiction].
    intros d c receive Fast Facts.
    destruct (ImageSeparation.fast_lines files locate relocate V L _ _ _ _ _ _ _ _ _ _ _ Fast) as [Line _].
    destruct (DirectMachine.choose files locate units relocate V L i D origin Linked _ _ _ _ _ _ _ _ _ Cursor At Step)
      as [(name & s & b0 & xs0 & m0 & f & th & d0 & Eq & _)|(n & r & Eq & _)]; rewrite At,Eq in Line; discriminate.
Qed.

Theorem safe : safe_extended files locate units relocate V L start first.
Proof.
  apply safe_by. intros i D origin site b xs m p u F thread d name j q c _ _ _ _.
  exact (Dynamic j d c).
Qed.

(** This instance also admits fast pointer calls to files in scope.
    Its selector must exclude every other pointer transfer. *)
Theorem pointers : safe_extended files locate units relocate V L start first.
Proof.
  refine (by_request (HitCursor.request files locate units relocate V L first scope)
    (fun i p l => l = fast_line /\ forall out, nth_error (code (files i)) (S p) <> Some (ins0 "jmp" [sym out]))
    _ (fun _ _ _ H => H) SelectHits _ _ _).
  - intros i D c p l u accept [Named|(-> & j & q & [(_ & _ & Room & _) (d & child & receive & Fast & _)])]; [now left|].
    right. split.
    + split; [reflexivity|exact (proj2 (ImageSeparation.fast_lines files locate relocate V L _ _ _ _ _ _ _ _ _ _ _ Fast))].
    + exists j,q. split; [inversion Fast;assumption|exact Room].
  - intros log i p u j q v Move _. exact (HitHandler.choose files locate units relocate V L start first scope sites _ _ _ _ _ _ _ Move).
  - exact (HitHandler.fast files locate units relocate V L start first scope sites Envs Good InventoryOK Laws Dynamic SelectHits).
  - intros i D origin site b xs m p u F thread d name j q c _ _ _ _. exact (Dynamic j d c).
Qed.
End Close.
