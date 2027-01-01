(** A call through a function pointer can enter a fixed body, pass
    through an [[fast-generic-convention|adapter]] or stop at an argument check. A function
    that received a packet can also call a named function in another
    file. We explain these transfers without changing the machine log.

    A variadic function binds the converted parameters but reads the
    original words with va_arg. We save that choice of arguments with
    each suspended caller and restore it on return. A function that
    received a packet can ask a [[getter]] to initialize a global.
    No theorem yet proves that such a caller resumes after the visit.

    With private [[root|roots]], we consider only histories that register
    them at every new function entry. The initial premise gives [start_at]
    its [PrivateHeap.registered] fact. This restriction favours the library
    supplier as well as restricting the conclusion. [called_at] limits the
    histories that [RuntimeAtChild], [Supply], [at_entry] and [covers]
    ask the supplier to handle. [DirectUpgrade] and [NativeDirect] build
    explanations without a private root history. They use the empty list,
    as do the older direct, hit, leaf and packet drivers. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEdge FunctionImage.
From Backend Require GenericMiss Refusal BufferEntry Amd64ByteOpenLookup Amd64WordFile.
From Backend Require BufferedOrigin BufferedEvent LinkedIR ImageViews PacketRoot FastEvent.
From Backend Require ImageGlobals BufferedGetter InitialCaps Ownership.
From Backend Require PrivateHeap ColdRequest.
From Backend Require Import SelectLocalSpace.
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

(** Before the first getter fills a cache, a copy of an imported address
    still needs a live object. We keep this fact for every file because
    the next call can transfer control to another file. *)
Definition globals m := forall i n g flag, let w := ImageViews.at_file V i in
  value_only_import (program (files i)) n -> ImageGlobals.foreign_fn w n = false ->
  imported_data w n = Some (g,flag) -> ImageGlobals.live m g.

(** The current function must have space for its own objects. Calls
    within its file also draw on the credit for nested frames. *)
Definition entry_room j c := let space := local_space (ImageViews.at_file V j) in
  (local_objects (call_function c) <> [] -> room space (call_memory c) (budget (local_objects (call_function c)))) /\
  (nested (program (files j)) -> room space (call_memory c) (local_credit c)).
Definition entry_facts j c := entry_room j c /\ globals (call_memory c).

(** A file without locals can still call a file that allocates them.
    A named call follows its link. At a pointer call we include every
    linked destination, even another entry in the same file. *)
Definition body_edge i j := exists g b n f,
  In (IFunc g) (program (files i)) /\ In b (fn_blocks g) /\
  (exists d args, In (Call d (Global n) args) (b_insts b) \/
    (exists x, In (Call d (Tmp x) args) (b_insts b)) \/
    (exists x, In (RawCall d x args) (b_insts b))) /\
  L (env (files i)) n = Some (env (files j),f).
Inductive needs : id -> Prop :=
| own i f : In (IFunc f) (program (files i)) -> local_objects f <> [] -> needs i
| later i j : body_edge i j -> needs j -> needs i.

(** The reserve covers the largest local allocation budget and the
    distance the stack can descend from the first call. *)
Definition bound := let s := call_machine first in
  fold_right Z.max 0 (map (fun i => fold_right Z.max 0 (map (fun it => match it with
    | IFunc f => budget (local_objects f) | _ => 0 end) (program (files i)))) (Ownership.enumerate count)) +
  Z.max 0 (stack s - (limit s - stack_slack)).
Definition identities m := forall i p, In p (map snd (ge_globals (env (files i)))) ->
  InitialCaps.registered_cap m (eq GlobalData) (ptr_cap p).
Definition words m xs := forall p, In (WPtr p) xs -> InitialCaps.ordinary m (ptr_cap p).

(** Every explanation that can reach local storage must keep the
    reserve free and account for the sources of its [[capability]] values.
    A callee that cannot reach such storage can leave its caller's
    objects in the reserve until it returns. *)
Definition entry_account j c how := let m := call_memory c in
  entry_facts j c /\ (needs j ->
  room (local_space (ImageViews.at_file V j)) m bound /\
  InitialCaps.sources_ok (env (files j)) (call_arguments c) m /\ identities m /\
  match how with BufferedOrigin.ordinary => True
  | BufferedOrigin.packet ys xs => words m ys /\ words m xs end).

Lemma flat_specialization : (forall i f, In (IFunc f) (program (files i)) -> local_objects f = []) ->
  forall j c how, entry_account j c how <-> entry_facts j c.
Proof.
  intros Empty j c how. split; [now intros [Facts _]|]. intro Facts. split; [exact Facts|].
  intro Need. exfalso. clear Facts. induction Need as [i f Here Bad|i j Edge Need IH].
  - exact (Bad (Empty _ _ Here)).
  - exact IH.
Qed.

(** Even a leaf may allocate a local. We need the address bound and
    stability whenever any function in this file has locals. *)
Definition view_laws j := let w := ImageViews.at_file V j in let md := program (files j) in
  ((exists g, In (IFunc g) md /\ local_objects g <> []) -> 2^47 <= fst (local_space w)) /\
  ((exists g, In (IFunc g) md /\ local_objects g <> []) -> stable w).

Lemma room_of_requirements j D c : local_requirements (active j D) (program (files j)) c -> entry_room j c.
Proof. intros [Own Nested _ _]. exact (conj Own Nested). Qed.

Lemma requirements j D c : view_laws j -> In (IFunc (call_function c)) (program (files j)) ->
  entry_room j c -> local_requirements (active j D) (program (files j)) c.
Proof.
  intros [High Stable] Member [Own Nested]. constructor; [exact Own|exact Nested| |].
  { intros (f & b & g & d & args & _ & _ & Called & Local & _). exact (High (ex_intro _ _ (conj Called Local))). }
  intros [Local|(f & b & g & d & args & _ & _ & Called & Local & _)].
  - exact (Stable (ex_intro _ _ (conj Member Local))).
  - exact (Stable (ex_intro _ _ (conj Called Local))).
Qed.

(** Each explanation of a new body must account for the private [[root|roots]]
    in its chosen memory. The library retains its authority even when
    the file needs no local storage. A release leaves the heap identity registered.
    The saved account suffices when a getter borrows a frame or a return
    restores one. An explanation of a refusal enters no body. *)
Definition child_account (extra : list ptr) j c how :=
  match extra with
  | [] => entry_account j c how
  | _ :: _ => entry_account j c how /\ PrivateHeap.registered extra (call_memory c)
  end.

Lemma child_facts extra j c how : child_account extra j c how <->
  entry_account j c how /\ PrivateHeap.registered extra (call_memory c).
Proof.
  destruct extra; [|reflexivity]. split; [intro H; split; [exact H|intros p []]|intros [H _]; exact H].
Qed.

Section Roots.
Context {extra : list Values.ptr} {loader : option ColdRequest.snapshot}.
Inductive explains_with : list (@event count) -> list (@suspended count * BufferedOrigin.binding) -> id -> id -> footprint -> function_call -> BufferedOrigin.binding -> Prop :=
| start_at : explains_with [] [] start start (registered_frame (ImageViews.at_file V start)) first BufferedOrigin.ordinary
| override_call log rest i D origin how p u j q site b xs m F thread D' name :
    let A := files i in let B := files j in let w := active i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    explains_with log rest i i D origin how -> overrides files units i name j q ->
    direct_ask w A origin site b xs m p u F thread D' name -> direct_route L A B site b q ->
    child_account extra j c BufferedOrigin.ordinary ->
    explains_with (into i p u j q :: log)
      ((Suspend i (S p) D origin (receives_roots L extra A B w D' F c k site xs m),how) :: rest) j j D' c BufferedOrigin.ordinary
| thunk_call log rest i D origin how p u j q site b xs m F thread D' :
    let A := files i in let B := files j in let w := active i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    explains_with log rest i i D origin how -> ask w A origin site b xs m p u F thread D' ->
    routes L A B site b u -> label_pc (code B) (symbol_name b) = Some q ->
    child_account extra j c BufferedOrigin.ordinary ->
    explains_with (into i p u j q :: log)
      ((Suspend i (S p) D origin (receives_roots L extra A B w D' F c k site xs m),how) :: rest) j j D' c BufferedOrigin.ordinary
| generic_call log rest i D origin how p u j q site b xs m F thread D' r :
    let A := files i in let B := files j in let w := active i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    explains_with log rest i i D origin how ->
    SelectLibrary.generic_ask w (program A) (addr A) (table A) origin site b xs m p u F thread D' ->
    getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
    child_account extra j c BufferedOrigin.ordinary ->
    explains_with (into i p u j q :: log)
      ((Suspend i (S p) D origin (generic_receives_roots L extra A B w D' F c k site xs m),how) :: rest) j j D' c BufferedOrigin.ordinary
| getter_call log rest i D origin how p u j q n receive l :
    explains_with log rest i i D origin how -> getter_route files locate i j q n ->
    nth_error (code (files i)) p = Some l -> helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] ->
    getter_request files (active i D) origin i j n l u receive ->
    explains_with (into i p u j q :: log) ((Suspend i (S p) D origin receive,how) :: rest) j i D origin how
| resume_at log rest frame previous j caller D c how v :
    explains_with log ((frame,previous) :: rest) j caller D c how -> accepts frame v ->
    explains_with (back j (owner frame) (resume frame) v :: log) rest (owner frame) (owner frame) (saved frame) (parent frame) previous
| fast_call log rest i D origin how p u j q D' c receive :
    explains_with log rest i i D origin how -> FastEvent.fast_roots files locate relocate V L (extra:=extra) i p u j q D origin how D' c receive ->
    child_account extra j c BufferedOrigin.ordinary ->
    explains_with (into i p u j q :: log)
      ((Suspend i (S p) D origin receive,how) :: rest) j j D' c BufferedOrigin.ordinary
| missed_call log rest i D origin how p u j q D' c bound receive :
    explains_with log rest i i D origin how -> GenericMiss.miss_roots files locate relocate V L extra i p u j q D origin how D' c bound receive ->
    child_account extra j c bound ->
    explains_with (into i p u j q :: log)
      ((Suspend i (S p) D origin receive,how) :: rest) j j D' c bound
| refused_call log rest i D origin how p u j q receive :
    explains_with log rest i i D origin how -> Refusal.refused_roots files locate relocate V L extra i p u j q D origin how receive ->
    explains_with (into i p u j q :: log)
      ((Suspend i (S p) D origin receive,how) :: rest) j i D origin how
| buffered_call log rest i D origin how p u j q D' c receive :
    explains_with log rest i i D origin how -> BufferedEvent.buffered_call_roots files locate units V L (extra:=extra) i p u j q D origin how D' c receive ->
    child_account extra j c BufferedOrigin.ordinary ->
    explains_with (into i p u j q :: log)
      ((Suspend i (S p) D origin receive,how) :: rest) j j D' c BufferedOrigin.ordinary
(** The caller received the packet. The getter receives no stack arguments. *)
| buffered_getter log rest i D origin how p u j q n receive :
    explains_with log rest i i D origin how -> getter_route files locate i j q n ->
    nth_error (code (files i)) p = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
    BufferedGetter.request files (active i D) origin how i j n u receive ->
    explains_with (into i p u j q :: log)
      ((Suspend i (S p) D origin receive,how) :: rest) j i D origin how
(** Only a checked table miss can take this edge. The helper borrows
    the caller's frame and returns to the same binding. *)
| relocated_getter log rest i D origin how p u j q receive :
    explains_with log rest i i D origin how ->
    ColdRequest.relocated files locate relocate V i j D origin loader how p q u receive ->
    explains_with (into i p u j q :: log)
      ((Suspend i (S p) D origin receive,how) :: rest) j i D origin how.
(** With a nonempty list, we consider explanations in which each function
    sees the private roots registered when it enters. The theorem must
    show that every reachable machine state has such an explanation. *)
Definition safe_with : Prop :=
  forall log i p u, reaches files locate relocate start first log i p u -> let A := files i in
    recognised (code A) p /\ progress files locate relocate i p u /\
    (exists rest caller D c how, explains_with log rest i caller D c how) /\
    forall rest caller D c how, explains_with log rest i caller D c how ->
      (forall op suf args h x v, nth_error (code A) p = Some (Ins op suf args) ->
        FunctionImage.step files locate relocate i p h (Ins op suf args) u = Some (done (Procedure (Returned x)),v) ->
        rest = [] /\ x = SelectReturn.caller_pc (call_machine first)) /\
      (forall op suf args h j q v, nth_error (code A) p = Some (Ins op suf args) ->
        FunctionImage.step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (back i j q v)),v) ->
        exists frame previous tail, rest = (frame,previous) :: tail /\ j = owner frame /\ q = resume frame /\ accepts frame v) /\
      exists ir, BufferedOrigin.reaches_from how (LinkedIR.E_link_roots extra L) (env (files caller)) c ir /\
      forall access, amd64_attempts (addr A) p u access ->
        owns BufferEntry.owned (rt A) (code A) c ir u access \/ capability_permits ir access.
End Roots.
Definition explains_extended_roots {extra} := @explains_with extra None.
Definition safe_extended_roots {extra} := @safe_with extra None.
Definition explains_extended := @explains_extended_roots [].
Definition safe_extended := @safe_extended_roots [].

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
  exact (FastEvent.guard_no_jump _ _ _ Next).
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
Theorem threaded {extra loader} log stack i caller D c how : explains_with (extra:=extra) (loader:=loader) log stack i caller D c how ->
  tied c how /\ Forall (fun fh => tied (parent (fst fh)) (snd fh)) stack.
Proof.
  induction 1; cbn zeta in *.
  1: split; [exact I|constructor].
  all: destruct IHexplains_with as [Now Saved].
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

End Accounts.
