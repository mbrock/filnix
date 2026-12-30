(** A call through a function pointer leaves a different instruction
    after the call than a [[thunk]] does. The extended account of a
    machine log includes that case. On logs that already have an
    explanation, it preserves every choice of caller and receipt. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEdge FunctionImage.
From Backend Require LinkedIR ImageViews PacketRoot FastEvent.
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

Inductive explains_extended : list (@event count) -> list (@suspended count) -> id -> id -> footprint -> function_call -> Prop :=
| start_at : explains_extended [] [] start start (registered_frame (ImageViews.at_file V start)) first
| override_call log rest i D origin p u j q site b xs m F thread D' name :
    let A := files i in let B := files j in let w := active i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    explains_extended log rest i i D origin -> overrides files units i name j q ->
    direct_ask w A origin site b xs m p u F thread D' name -> direct_route L A B site b q ->
    explains_extended (into i p u j q :: log)
      (Suspend i (S p) D origin (receives L A B w D' F c k site xs m) :: rest) j j D' c
| thunk_call log rest i D origin p u j q site b xs m F thread D' :
    let A := files i in let B := files j in let w := active i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    explains_extended log rest i i D origin -> ask w A origin site b xs m p u F thread D' ->
    routes L A B site b u -> label_pc (code B) (symbol_name b) = Some q ->
    explains_extended (into i p u j q :: log)
      (Suspend i (S p) D origin (receives L A B w D' F c k site xs m) :: rest) j j D' c
| generic_call log rest i D origin p u j q site b xs m F thread D' r :
    let A := files i in let B := files j in let w := active i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    explains_extended log rest i i D origin ->
    SelectLibrary.generic_ask w (program A) (addr A) (table A) origin site b xs m p u F thread D' ->
    getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
    explains_extended (into i p u j q :: log)
      (Suspend i (S p) D origin (generic_receives L A B w D' F c k site xs m) :: rest) j j D' c
| getter_call log rest i D origin p u j q n receive l :
    explains_extended log rest i i D origin -> getter_route files locate i j q n ->
    nth_error (code (files i)) p = Some l -> helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] ->
    getter_request files (active i D) origin i j n l u receive ->
    explains_extended (into i p u j q :: log) (Suspend i (S p) D origin receive :: rest) j i D origin
| resume_at log rest frame j caller D c v :
    explains_extended log (frame :: rest) j caller D c -> accepts frame v ->
    explains_extended (back j (owner frame) (resume frame) v :: log) rest (owner frame) (owner frame) (saved frame) (parent frame)
| fast_call log rest i D origin p u j q D' c receive :
    explains_extended log rest i i D origin -> FastEvent.fast files locate relocate V L i p u j q D origin D' c receive ->
    explains_extended (into i p u j q :: log)
      (Suspend i (S p) D origin receive :: rest) j j D' c.

(** Each reachable log must have an explanation. Every explanation
    must justify the return and every attempted memory access. *)
Definition safe_extended : Prop :=
  forall log i p u, reaches files locate relocate start first log i p u -> let A := files i in
    recognised (code A) p /\ progress files locate relocate i p u /\
    (exists rest caller D c, explains_extended log rest i caller D c) /\
    forall rest caller D c, explains_extended log rest i caller D c ->
      (forall op suf args h x v, nth_error (code A) p = Some (Ins op suf args) ->
        FunctionImage.step files locate relocate i p h (Ins op suf args) u = Some (done (Procedure (Returned x)),v) ->
        rest = [] /\ x = SelectReturn.caller_pc (call_machine first)) /\
      (forall op suf args h j q v, nth_error (code A) p = Some (Ins op suf args) ->
        FunctionImage.step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (back i j q v)),v) ->
        exists frame tail, rest = frame :: tail /\ j = owner frame /\ q = resume frame /\ accepts frame v) /\
      exists ir, ir_reaches (LinkedIR.E_link L) (env (files caller)) c ir /\
      forall access, amd64_attempts (addr A) p u access ->
        owns PacketRoot.image_owned (rt A) (code A) c ir u access \/ capability_permits ir access.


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

Lemma fast_separate i p u j q D origin D' c receive :
  FastEvent.fast files locate relocate V L i p u j q D origin D' c receive ->
  forall log rest z caller d req, ~ old (into i p u j q :: log) rest z caller d req.
Proof.
  intro X. destruct X as [i D origin p u j q s b xs ys m F thread D' A B w k c Route Ask].
  destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Off & Next & _).
  destruct Off as (_ & _ & _ & _ & Line & _). intros. apply old_refuses; [exact Line|].
  unfold A in Next. rewrite Next. discriminate.
Qed.

(** Could a pointer call change what we know about a caller that has
    already returned? We work backwards through the log. At each call,
    the next instruction rules out a second interpretation as a fast
    pointer call. *)
Theorem conservative log rest i caller D c : old log rest i caller D c ->
  forall rest' i' caller' D' c', explains_extended log rest' i' caller' D' c' <-> old log rest' i' caller' D' c'.
Proof.
  intros H rest' i' caller' D0 c'. split; intro X.
  2: clear -X; induction X; solve [econstructor; eassumption].
  revert rest i caller D c H. induction X; intros r0 i0 j0 d0 c0 Past.
  1: constructor.
  all: assert (Suffix : exists r i j d c, old log r i j d c) by
    (inversion Past; subst; do 5 eexists; eassumption).
  all: destruct Suffix as (rh & ih & jh & dh & ch & Hist); specialize (IHX _ _ _ _ _ Hist).
  - eapply direct; eassumption.
  - eapply FunctionImage.push; eassumption.
  - eapply generic_push; eassumption.
  - eapply FunctionImage.get; eassumption.
  - eapply FunctionImage.pop; eassumption.
  - exfalso. eapply fast_separate; [exact H|exact Past].
Qed.

Theorem upgrade : safe_execution files locate units relocate V L start first -> safe_extended.
Proof.
  intros Safe log i p u R. destruct (Safe log i p u R) as (K & P & (r & j & D & c & One) & All).
  split; [exact K|]. split; [exact P|]. split.
  - exists r,j,D,c. apply (conservative _ _ _ _ _ _ One). exact One.
  - intros r' j' D' c' X. apply (All r' j' D' c'). apply (conservative _ _ _ _ _ _ One). exact X.
Qed.
End Accounts.
