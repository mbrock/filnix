(** A call through a function pointer can enter a fixed body, pass
    through an [[fast-generic-convention|adapter]] or stop at an argument check. A function
    that received a packet can also call a named function in another
    file. We explain these transfers without changing the machine log.

    A variadic function binds the converted parameters but reads the
    original words with va_arg. We save that choice of arguments with
    each suspended caller and restore it on return. The getter rule
    still requires the original request, so it does not cover a cold
    getter from a fixed function entered through its adapter. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEdge FunctionImage.
From Backend Require GenericMiss Refusal BufferEntry Amd64ByteOpenLookup Amd64WordFile.
From Backend Require BufferedOrigin BufferedEvent LinkedIR ImageViews PacketRoot FastEvent.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Accounts.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Local Abbreviation old := (FunctionImage.explains files locate units V L start first).
Local Abbreviation active := (ImageViews.active_world V).

Inductive explains_extended : list (@event count) -> list (@suspended count * BufferedOrigin.binding) -> id -> id -> footprint -> function_call -> BufferedOrigin.binding -> Prop :=
| start_at : explains_extended [] [] start start (registered_frame (ImageViews.at_file V start)) first BufferedOrigin.ordinary
| override_call log rest i D origin how p u j q site b xs m F thread D' name :
    let A := files i in let B := files j in let w := active i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    explains_extended log rest i i D origin how -> overrides files units i name j q ->
    direct_ask w A origin site b xs m p u F thread D' name -> direct_route L A B site b q ->
    explains_extended (into i p u j q :: log)
      ((Suspend i (S p) D origin (receives L A B w D' F c k site xs m),how) :: rest) j j D' c BufferedOrigin.ordinary
| thunk_call log rest i D origin how p u j q site b xs m F thread D' :
    let A := files i in let B := files j in let w := active i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    explains_extended log rest i i D origin how -> ask w A origin site b xs m p u F thread D' ->
    routes L A B site b u -> label_pc (code B) (symbol_name b) = Some q ->
    explains_extended (into i p u j q :: log)
      ((Suspend i (S p) D origin (receives L A B w D' F c k site xs m),how) :: rest) j j D' c BufferedOrigin.ordinary
| generic_call log rest i D origin how p u j q site b xs m F thread D' r :
    let A := files i in let B := files j in let w := active i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    explains_extended log rest i i D origin how ->
    SelectLibrary.generic_ask w (program A) (addr A) (table A) origin site b xs m p u F thread D' ->
    getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
    explains_extended (into i p u j q :: log)
      ((Suspend i (S p) D origin (generic_receives L A B w D' F c k site xs m),how) :: rest) j j D' c BufferedOrigin.ordinary
| getter_call log rest i D origin how p u j q n receive l :
    explains_extended log rest i i D origin how -> getter_route files locate i j q n ->
    nth_error (code (files i)) p = Some l -> helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] ->
    getter_request files (active i D) origin i j n l u receive ->
    explains_extended (into i p u j q :: log) ((Suspend i (S p) D origin receive,how) :: rest) j i D origin how
| resume_at log rest frame previous j caller D c how v :
    explains_extended log ((frame,previous) :: rest) j caller D c how -> accepts frame v ->
    explains_extended (back j (owner frame) (resume frame) v :: log) rest (owner frame) (owner frame) (saved frame) (parent frame) previous
| fast_call log rest i D origin how p u j q D' c receive :
    explains_extended log rest i i D origin how -> FastEvent.fast files locate relocate V L i p u j q D origin how D' c receive ->
    explains_extended (into i p u j q :: log)
      ((Suspend i (S p) D origin receive,how) :: rest) j j D' c BufferedOrigin.ordinary
| missed_call log rest i D origin how p u j q D' c bound receive :
    explains_extended log rest i i D origin how -> GenericMiss.miss files locate relocate V L i p u j q D origin how D' c bound receive ->
    explains_extended (into i p u j q :: log)
      ((Suspend i (S p) D origin receive,how) :: rest) j j D' c bound
| refused_call log rest i D origin how p u j q receive :
    explains_extended log rest i i D origin how -> Refusal.refused files locate relocate V L i p u j q D origin how receive ->
    explains_extended (into i p u j q :: log)
      ((Suspend i (S p) D origin receive,how) :: rest) j i D origin how
| buffered_call log rest i D origin how p u j q D' c receive :
    explains_extended log rest i i D origin how -> BufferedEvent.buffered_call files locate units V L i p u j q D origin how D' c receive ->
    explains_extended (into i p u j q :: log)
      ((Suspend i (S p) D origin receive,how) :: rest) j j D' c BufferedOrigin.ordinary.
Definition safe_extended : Prop :=
  forall log i p u, reaches files locate relocate start first log i p u -> let A := files i in
    recognised (code A) p /\ progress files locate relocate i p u /\
    (exists rest caller D c how, explains_extended log rest i caller D c how) /\
    forall rest caller D c how, explains_extended log rest i caller D c how ->
      (forall op suf args h x v, nth_error (code A) p = Some (Ins op suf args) ->
        FunctionImage.step files locate relocate i p h (Ins op suf args) u = Some (done (Procedure (Returned x)),v) ->
        rest = [] /\ x = SelectReturn.caller_pc (call_machine first)) /\
      (forall op suf args h j q v, nth_error (code A) p = Some (Ins op suf args) ->
        FunctionImage.step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (back i j q v)),v) ->
        exists frame previous tail, rest = (frame,previous) :: tail /\ j = owner frame /\ q = resume frame /\ accepts frame v) /\
      exists ir, BufferedOrigin.reaches_from how (LinkedIR.E_link L) (env (files caller)) c ir /\
      forall access, amd64_attempts (addr A) p u access ->
        owns BufferEntry.owned (rt A) (code A) c ir u access \/ capability_permits ir access.

Lemma old_refuses i p u j q log rest z caller d req :
  nth_error (code (files i)) p = Some fast_line ->
  (forall out, nth_error (code (files i)) (S p) <> Some (ins0 "jmp" [sym out])) ->
  ~ old (into i p u j q :: log) rest z caller d req.
Proof.
  intros Line Next X. inversion X; subst; cbn zeta in *.
  - match goal with Hd : direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hd as (_ & _ & _ & _ & _ & _ & H1a & _) end.
    pose proof (eq_trans (eq_sym H1a) Line) as Bad. cbv in Bad. discriminate Bad.
  - match goal with Hd : ask _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hd as [[_ [_ [[out Jump] _]]] _]; exact (Next out Jump) end.
  - match goal with Hd : SelectLibrary.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hd as (_ & _ & _ & _ & _ & _ & _ & H1a & _) end.
    pose proof (eq_trans (eq_sym H1a) Line) as Bad. cbv in Bad. discriminate Bad.
  - match goal with Hn : nth_error _ _ = Some ?line, G : helper_form ?line = _ |- _ =>
      pose proof (eq_trans (eq_sym Hn) Line) as Bad; injection Bad as ->; unfold fast_line, Layout.ins, Layout.ins0 in G; cbn [helper_form] in G; discriminate G end.
Qed.

Lemma fast_separate i p u j q D origin how D' c receive :
  FastEvent.fast files locate relocate V L i p u j q D origin how D' c receive ->
  forall log rest z caller d req, ~ old (into i p u j q :: log) rest z caller d req.
Proof.
  intro X. destruct X as [i D origin how p u j q s b xs ys m F thread D' A B w k c Route Ask].
  destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Off & Next & _).
  destruct Off as (_ & _ & _ & _ & Line & _). intros. apply old_refuses; [exact Line|].
  unfold A in Next. rewrite Next. discriminate.
Qed.

(** A packet belongs to the function whose parameters it converts.
    We keep that connection for suspended callers too, so a return
    cannot restore a different function's snapshot. *)
Definition tied c how := match how with
  | BufferedOrigin.ordinary => True
  | BufferedOrigin.packet ys xs => let f := call_function c in
      BufferEntry.buffer c = true /\ call_arguments c = (if variadic_func f then xs else ys) /\
      exists r args words fr, indirect_call_conv f r args xs = Some (Converted ys words) /\ packet_frame f (ys,xs) = Some fr
  end.
Theorem threaded log stack i caller D c how : explains_extended log stack i caller D c how ->
  tied c how /\ Forall (fun fh => tied (parent (fst fh)) (snd fh)) stack.
Proof.
  induction 1; cbn zeta in *.
  1: split; [exact I|constructor].
  all: destruct IHexplains_extended as [Now Saved].
  all: try solve [split; [exact I|constructor; [exact Now|exact Saved]]].
  all: try solve [split; [exact Now|constructor; [exact Now|exact Saved]]].
  - apply Forall_cons_iff in Saved as [Top Rest]. split; [exact Top|exact Rest].
  - split; [|constructor; [exact Now|exact Saved]].
    destruct H0 as (raw & site & cfg & F & ys & words & fr & Pk & Conv & -> & -> & Frame & _).
    destruct Pk as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & Label & _ & -> & _).
    cbn [tied BufferedOrigin.with_arguments call_function call_arguments]. split; [|split].
    + unfold BufferEntry.buffer. cbn [BufferedOrigin.with_arguments call_function call_label]. rewrite Label. apply String.eqb_refl.
    + reflexivity.
    + exists (site_result site),(site_args site),words,fr. exact (conj Conv Frame).
Qed.

Definition ordinary_stack (rest : list (@suspended count)) := map (fun frame => (frame,BufferedOrigin.ordinary)) rest.

Lemma lift log rest i caller D c : old log rest i caller D c ->
  explains_extended log (ordinary_stack rest) i caller D c BufferedOrigin.ordinary.
Proof.
  induction 1; cbn [ordinary_stack map] in *; solve [econstructor; eassumption].
Qed.

(** An old explanation rules out every new kind of call in the log,
    including calls that have already returned. In particular, all
    suspended callers and the active function keep ordinary bindings. *)
Theorem conservative log rest i caller D c : old log rest i caller D c ->
  forall stack j who d child how, explains_extended log stack j who d child how <->
    how = BufferedOrigin.ordinary /\ exists r, stack = ordinary_stack r /\ old log r j who d child.
Proof.
  intros H stack j who d child how. split.
  2: intros [-> [r [-> X]]]; now apply lift.
  intro X. revert rest i caller D c H. induction X; intros r0 i0 j0 d0 c0 Past.
  1: split; [reflexivity|exists []; split; [reflexivity|constructor]].
  all: assert (Suffix : exists r i j d c, old log r i j d c) by
    (inversion Past; subst; do 5 eexists; eassumption).
  all: destruct Suffix as (rh & ih & jh & dh & ch & Hist);
    destruct (IHX _ _ _ _ _ Hist) as [-> (r1 & Eq & Prev)].
  - subst rest. split; [reflexivity|]. eexists. split; [|eapply direct; eassumption]. reflexivity.
  - subst rest. split; [reflexivity|]. eexists. split; [|eapply FunctionImage.push; eassumption]. reflexivity.
  - subst rest. split; [reflexivity|]. eexists. split; [|eapply generic_push; eassumption]. reflexivity.
  - subst rest. split; [reflexivity|]. eexists. split; [|eapply FunctionImage.get; eassumption]. reflexivity.
  - destruct r1 as [|f r]; [discriminate|]. injection Eq as -> -> ->.
    split; [reflexivity|]. exists r. split; [reflexivity|]. eapply FunctionImage.pop; eassumption.
  - exfalso. eapply fast_separate; [exact H|exact Past].
  - exfalso. destruct H as (raw & s & cfg & F & ys & words & fr & Packet & _). eapply GenericMiss.excludes; [exact Packet|exact Past].
  - exfalso. destruct H as (d & raw & s & cfg & F & Packet & _). eapply GenericMiss.excludes; [exact Packet|exact Past].
  - exfalso. eapply BufferedEvent.excludes; [exact H|exact Prev|exact Past].
Qed.

(** The original rules count only variadic adapters as packet entries.
    To reuse their ownership proofs we show that both tests give the
    same stack loan throughout each history they explain. *)
Definition agrees c := BufferEntry.buffer c = PacketRoot.adapter c.

Lemma ready_agreement w md c : ready w md c -> agrees c.
Proof.
  intro R. assert (Fixed : BufferedOrigin.buffered c = false).
  { destruct (BufferedOrigin.buffered c) eqn:B; [|reflexivity].
    exfalso. exact (BufferedEvent.separated _ _ _ _ B R eq_refl). }
  apply orb_false_iff in Fixed as [A B]. unfold agrees. now rewrite A,B.
Qed.

Lemma entry_agreement w i c : entry files locate relocate w i c -> agrees c.
Proof.
  intros [_ [[R|R] _]]; [exact (ready_agreement _ _ _ R)|].
  destruct (PacketRoot.Generic.initial_call _ _ _ R) as (_ & A & _ & Ret & _).
  unfold agrees. rewrite A. unfold PacketRoot.adapter in A. apply andb_true_iff in A as [Var Name].
  unfold BufferEntry.buffer, BufferEntry.label, Abi.public_object. rewrite Var.
  destruct Ret as [E|[E|[E|[E|[]]]]]; rewrite <- E; exact Name.
Qed.

Corollary fixed_root w i c : entry files locate relocate w i c -> variadic_func (call_function c) = false -> BufferEntry.buffer c = false.
Proof. intros H F. rewrite (entry_agreement _ _ _ H). unfold PacketRoot.adapter. now rewrite F. Qed.

Lemma fixed_child b xs m u k r args sig n : Abi.call_signature r args = Some sig ->
  symbol_name b = impl_symbol sig n -> agrees (invoke b xs m u k).
Proof.
  intros Sig Label. unfold agrees,BufferEntry.buffer,BufferEntry.label,PacketRoot.adapter.
  cbn [invoke call_function call_label]. rewrite Label.
  assert (Off : String.eqb (impl_symbol sig n) (impl_symbol 0 (name_text (fn_name (callee b)))) = false).
  { apply String.eqb_neq,not_eq_sym,BufferedEvent.symbols. exact (BufferedEvent.positive _ _ _ Sig). }
  rewrite Off,andb_false_r. destruct (Abi.public_object _) as [[]|]; [reflexivity|exact Off|reflexivity].
Qed.

Lemma packet_child A B site b q xs m u k : built B -> defines_packet B site -> generic_route L A B site b q ->
  agrees (invoke b xs m u k).
Proof.
  intros (Valid & _ & _ & Env) (g & Member & Name & Var & _ & _ & _ & _ & pl & rc & Low & _)
    (_ & _ & Found & Symbol & _).
  pose proof (Amd64ByteOpenLookup.valid_member_direct _ _ Valid Member) as Direct.
  unfold find_fn in Found. rewrite (proj1 (environment_base _ _ _ Env)),<- Name,Direct in Found. injection Found as ->.
  unfold agrees, BufferEntry.buffer, BufferEntry.label, PacketRoot.adapter. cbn [invoke call_function call_label].
  pose proof (proj2 (Amd64WordFile.lowered_public _ _ _ Low)) as Obj.
  unfold Abi.public_object in Obj |- *. rewrite Var in Obj |- *.
  destruct (Abi.adapter_return _) eqn:Ret; [reflexivity|discriminate].
Qed.

(** Scope checks need only cover files that actually receive control
    as callees. A getter borrows the caller's frame instead. *)
Definition built_at_calls := forall log i p u rest D c,
  reaches files locate relocate start first log i p u -> old log rest i i D c -> built (files i).

Lemma history_agreement : built_at_calls -> agrees first ->
  forall log i p u, reaches files locate relocate start first log i p u ->
  forall rest caller D c, old log rest i caller D c -> agrees c /\ Forall (fun f => agrees (parent f)) rest.
Proof.
  intros Good Root log i p u Run. induction Run as [p Label|log i p u name Run IH Label|log i p u op suf args h j q change v Run IH At Step].
  - intros rest caller D c X. inversion X; subst. split; [exact Root|constructor].
  - exact IH.
  - pose proof (execute files locate relocate start first log i p u op suf args h j q change v Run At Step) as Next.
    destruct (event_of files locate relocate _ _ _ _ _ _ _ _ _ Step) as [[-> ->]|[-> | ->]]; [exact IH| |].
    + intros rest caller D c X. inversion X; subst; cbn zeta in *.
      all: match goal with P : explains _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct (IH _ _ _ _ P) as [Prev Saved] end.
      all: split; [|constructor; assumption].
      * match goal with R : direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
          destruct R as (_ & _ & _ & _ & _ & (sig & Sig & _ & Name) & _) end.
        eapply fixed_child; eassumption.
      * match goal with R : ask _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
          destruct R as [[(_ & _ & _ & _ & _ & _ & _ & _ & _ & (sig & Sig & Name) & _) _] _] end.
        eapply fixed_child; eassumption.
      * eapply packet_child; [exact (Good _ _ _ _ _ _ _ Next X)|eassumption|eassumption].
      * exact Prev.
    + intros rest caller D c X. inversion X; subst.
      match goal with P : explains _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct (IH _ _ _ _ P) as [_ Saved] end.
      now apply Forall_cons_iff in Saved.
Qed.

(** This proof reuses an existing account of every reachable log.
    An image that actually takes one of the new calls needs its own
    proof that the extended rules explain that call. *)
Theorem upgrade_reachable : built_at_calls -> agrees first ->
  safe_execution files locate units relocate V L start first -> safe_extended.
Proof.
  intros Good Root Safe log i p u R. destruct (Safe log i p u R) as (K & P & (r & j & D & c & One) & All).
  split; [exact K|]. split; [exact P|]. split.
  - do 5 eexists. eapply lift. exact One.
  - intros stack caller d child how X.
    destruct (proj1 (conservative _ _ _ _ _ _ One _ _ _ _ _ _) X) as [-> [rest [-> Old]]].
    destruct (All _ _ _ _ Old) as (End & Back & ir & Reach & Own).
    split; [intros; destruct (End _ _ _ _ _ _ ltac:(eassumption) ltac:(eassumption)) as [-> Eq]; now split|].
    split.
    + intros op suf args h dst q v At Step. destruct (Back _ _ _ _ _ _ _ At Step) as (frame & tail & -> & Rest).
      exists frame,BufferedOrigin.ordinary,(ordinary_stack tail). now split.
    + exists ir. split; [exact Reach|].
      pose proof (proj1 (history_agreement Good Root _ _ _ _ R _ _ _ _ Old)) as Agree.
      unfold agrees in Agree. unfold owns,BufferEntry.owned,PacketRoot.image_owned in Own |- *. now rewrite Agree.
Qed.

Theorem upgrade : (forall i, built (files i)) -> agrees first ->
  safe_execution files locate units relocate V L start first -> safe_extended.
Proof. intro Good. apply upgrade_reachable. intros log i p u rest D c R X. apply Good. Qed.
End Accounts.
