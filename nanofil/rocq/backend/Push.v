(** The machine records a single destination. Every call that explains
    it must justify entry there, even if the selector chose another call. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageExtended.
From Backend Require ImageViews LinkedIR BufferedOrigin StackWindow FastEvent GenericMiss Refusal BufferedEvent SelectLibrary.
From Backend Require Spine EntryCarry ColdRequest.
Import ListNotations.
Local Open Scope string_scope.
Section PrivateRoots.
Context {extra : list Values.ptr} {loader : option ColdRequest.snapshot}.
Section Cases.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Local Abbreviation binding := BufferedOrigin.binding.
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Variable stack_owner : function_call.
Variable invariant : list (@suspended count * binding) -> id -> id -> footprint -> function_call -> binding -> nat -> machine -> Prop.
Variable actual : @suspended count -> binding -> id -> id -> footprint -> function_call -> binding -> machine -> Prop.
Let account := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Let covered := Spine.covers_with (extra:=extra) (loader:=loader) files locate units relocate V L start first invariant.
Let run := reaches files locate relocate start first.
Let W := ImageViews.active_world V.
Definition crossing log i p u j q v := run log i p u /\ StackWindow.full stack_owner u /\ StackWindow.full stack_owner v /\
  exists op suf args h, nth_error (code (files i)) p = Some (Ins op suf args) /\
    step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v).

(** Every body push records its own account. A getter or a rejected
    packet retains the account of the caller that made the request. *)
Lemma every_entry log i p u j q v rest D c how :
  entry_account files V L first start first BufferedOrigin.ordinary ->
  crossing log i p u j q v -> account (into i p u j q :: log) rest j j D c how ->
  entry_account files V L first j c how.
Proof.
  intros Root _ Why. inversion Why; subst; clear Why.
  all: try match goal with H : child_account _ _ _ _ _ _ _ _ |- _ => apply child_facts in H; exact (proj1 H) end.
  all: exact (proj1 (EntryCarry.carried (extra:=extra) files V locate units relocate L start first _ _ _ _ _ _ _ Root ltac:(eassumption))).
Qed.

Section One.
Variables (i : id) (p : nat) (u : machine) (j : id) (q : nat) (v : machine).
Variables (rest : list (@suspended count * binding)) (D : footprint) (origin : function_call) (how : binding).
Let A := files i.
Let B := files j.
Let w := W i D.
Let k := address_of (addr A) (S p).
Let child receive who d c bound := invariant ((Suspend i (S p) D origin receive,how)::rest) j who d c bound q v.
Definition override := forall site b xs m F thread d name, let c := invoke b xs m u k in
  overrides files units i name j q -> direct_ask w A origin site b xs m p u F thread d name ->
  direct_route L A B site b q -> child_account files V L first extra j c BufferedOrigin.ordinary ->
  child (receives_roots L extra A B w d F c k site xs m) j d c BufferedOrigin.ordinary.
Definition thunk := forall site b xs m F thread d, let c := invoke b xs m u k in
  ask w A origin site b xs m p u F thread d -> routes L A B site b u ->
  label_pc (code B) (symbol_name b) = Some q -> child_account files V L first extra j c BufferedOrigin.ordinary ->
  child (receives_roots L extra A B w d F c k site xs m) j d c BufferedOrigin.ordinary.
Definition generic := forall site b xs m F thread d r, let c := invoke b xs m u k in
  SelectLibrary.generic_ask w (program A) (addr A) (table A) origin site b xs m p u F thread d ->
  getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
  child_account files V L first extra j c BufferedOrigin.ordinary -> child (generic_receives_roots L extra A B w d F c k site xs m) j d c BufferedOrigin.ordinary.
Definition getter := forall n receive l, getter_route files locate i j q n -> nth_error (code A) p = Some l ->
  helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] -> getter_request files w origin i j n l u receive ->
  child receive i D origin how.
Definition fast := forall d c receive, FastEvent.fast_roots (extra:=extra) files locate relocate V L i p u j q D origin how d c receive ->
  child_account files V L first extra j c BufferedOrigin.ordinary -> child receive j d c BufferedOrigin.ordinary.
Definition missed := forall d c bound receive, GenericMiss.miss_roots files locate relocate V L extra i p u j q D origin how d c bound receive ->
  child_account files V L first extra j c bound -> child receive j d c bound.
Definition refused := forall receive, Refusal.refused_roots files locate relocate V L extra i p u j q D origin how receive ->
  child receive i D origin how.
Definition buffered := forall d c receive, BufferedEvent.buffered_call_roots (extra:=extra) files locate units V L i p u j q D origin how d c receive ->
  child_account files V L first extra j c BufferedOrigin.ordinary -> child receive j d c BufferedOrigin.ordinary.
Definition buffered_getter := forall n receive, getter_route files locate i j q n ->
  nth_error (code A) p = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
  BufferedGetter.request files w origin how i j n u receive -> child receive i D origin how.
Definition handlers := override /\ thunk /\ generic /\ getter /\ fast /\ missed /\ refused /\ buffered /\ buffered_getter.

(** The loader enables one more visit, never a new body entry. The
    handler must cover every receipt that the checked table admits. *)
Definition relocated := forall receive,
  ColdRequest.relocated files locate relocate V i j D origin loader how p q u receive -> child receive i D origin how.
Definition handlers_with := match loader with None => handlers | Some _ => handlers /\ relocated end.

Lemma cases : handlers_with -> handlers /\ relocated.
Proof.
  unfold handlers_with,relocated. destruct loader; [exact (fun H => H)|].
  intro H. split; [exact H|]. intros receive Bad. contradiction.
Qed.
End One.

(** The caller picks one child whose result will let it resume. *)
Hypothesis Choose : forall log i p u j q v, crossing log i p u j q v -> covered log i p u ->
  Spine.suspend_with (extra:=extra) (loader:=loader) files locate units relocate V L start first stack_owner invariant actual log i p u j q.
(** Other calls might put the same words in the same registers. Each
    of them must also justify running the code at the destination. *)
Hypothesis Every : forall log i p u j q v rest D origin how, crossing log i p u j q v ->
  account log rest i i D origin how -> invariant rest i i D origin how p u -> handlers_with i p u j q v rest D origin how.
Theorem push_with log i p u op suf args h j q v : run log i p u -> covered log i p u ->
  StackWindow.full stack_owner u -> StackWindow.full stack_owner v -> nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  Spine.suspend_with (extra:=extra) (loader:=loader) files locate units relocate V L start first stack_owner invariant actual log i p u j q /\ covered (into i p u j q::log) j q v.
Proof.
  intros Run Cover Full Next At Step.
  assert (Move : crossing log i p u j q v) by (split; [exact Run|]; split; [exact Full|]; split; [exact Next|]; exists op,suf,args,h; now split).
  split; [exact (Choose _ _ _ _ _ _ _ Move Cover)|]. intros rest who d c bound Why.
  inversion Why; subst; match goal with Parent : @explains_with _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    pose proof (Every _ _ _ _ _ _ _ _ _ _ _ Move Parent (Cover _ _ _ _ _ Parent)) as Cases end.
  all: apply cases in Cases as [(Ovr & Th & Gen & Get & Fast & Miss & Ref & Buf & BufGet) Table].
  - eapply Ovr; eassumption.
  - eapply Th; eassumption.
  - eapply Gen; eassumption.
  - eapply Get; eassumption.
  - eapply Fast; eassumption.
  - eapply Miss; eassumption.
  - eapply Ref; eassumption.
  - eapply Buf; eassumption.
  - eapply BufGet; eassumption.
  - eapply Table; eassumption.
Qed.
End Cases.
End PrivateRoots.

Definition push {extra count} := @push_with extra None count.
