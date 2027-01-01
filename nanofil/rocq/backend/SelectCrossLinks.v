(** Linked files may call each other recursively. Each call pushes its
    return address below the current entry, so we can justify the
    imports of the callee before using its result in the caller. *)

From Stdlib Require Import List ZArith Lia Wf_nat.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Amd64Word Amd64Machine Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectImport SelectCrossEntry SelectCrossProtect SelectCrossExit SelectCrossEdge.
From Backend Require LinkedIR LinkedRows SelectFree SelectLibrary SelectWeak.
Local Open Scope Z_scope.

Definition admitted w A c := honest w (rt A) /\ ready_at_link w (program A) c (addr A) /\ returns_outside (addr A) c.
Definition defines A site := exists f, In (IFunc f) (program A) /\ fn_name f = site_name site.

(** Several files may define the same name. The address in the
    function object identifies which file the machine enters. *)
Definition lands B u := exists p, line_at (addr B) (word_at u (get_reg S64 RSI u)) = Some p.

Section Files.
Context {count : nat}.
Variable files : Fin.t count -> file.
Variable base : world.
Variable L : LinkedIR.links.

(** The linker's table covers each name in the caller's file. A name
    that no file defines still needs a library contract. For a
    compiled target the linker supplies the entry and the dispatch,
    leaving the proof of its return to the compiler. *)
Definition routing := forall i D origin,
  let A := files i in let w := rebind base D in
  admitted w A origin ->
  linked_imports w (program A) (addr A) (env A) (table A) /\
  SelectFree.free_links w (addr A) (program A) (env A) /\
  variadic_links w (program A) (addr A) /\
  SelectWeak.weak_links w (program A) (env A) /\
  stack_space w origin /\ overflow_backed w origin /\
  forall site b xs m pc u F thread D',
    let k := address_of (addr A) (S pc) in let c := invoke b xs m u k in let W := rebind w D' in
    ask w A origin site b xs m pc u F thread D' ->
    (exists j, let B := files j in i <> j /\ lands B u /\ defines B site /\ routes L A B site b u /\
      cross_file_entry w (program B) origin c /\ honest W (rt B) /\
      sites_for W (program B) c (addr B) /\ dispatches w A B b u k c) \/
    ((forall j, ~ defines (files j) site) /\ L (env A) (site_name site) = None /\
      answer (LinkedIR.E_link L) w A site b xs m pc u F D').

Definition separated_code := forall i j, i <> j -> forall x p, line_at (addr (files i)) x = Some p ->
  line_at (addr (files j)) x = None.

Lemma same_target i j u : separated_code -> lands (files i) u -> lands (files j) u -> i = j.
Proof.
  intros Apart [p One] [q Two]. destruct (Fin.eq_dec i j) as [Eq|Ne]; [exact Eq|].
  rewrite (Apart i j Ne _ p One) in Two. discriminate.
Qed.

(** The instruction after the call belongs to the caller's file. Its
    address therefore counts as an external return in the other file. *)
Lemma child_admitted i j w origin site b xs m pc u F thread D :
  let A := files i in let B := files j in
  let c := invoke b xs m u (address_of (addr A) (S pc)) in
  separated_code -> i <> j -> honest w (rt A) -> ask w A origin site b xs m pc u F thread D ->
  cross_file_entry w (program B) origin c -> honest (rebind w D) (rt B) ->
  sites_for (rebind w D) (program B) c (addr B) -> admitted (rebind w D) B c.
Proof.
  intros A B c Apart Ne Honest [[_ [Call [[out Jump] [Cont [_ [Wire [Context [Enter Source]]]]]]]] Reg] Entry Runtime Sites.
  destruct Source as (Valid & Ready & Base & Loan & Less & Links & Rows & Mapped & Args).
  split; [exact Runtime|]. split.
  - refine (cross_ready w (program A) (program B) origin F c thread D (rt A) (addr B)
      Valid Ready Honest Entry Base Loan Less Wire Enter Links Rows _ Args Reg Sites).
    split; [exact Mapped|]. destruct Context as (_ & _ & _ & _ & Words). now rewrite Base in Words.
  - change (line_at (addr B) (SelectReturn.caller_pc (call_machine c)) = None).
    unfold c. rewrite (proj1 Enter), Cont. apply (Apart i j Ne _ (S pc)). apply (Amd64File.returns_to _ _ _ _ _ _ Call).
    apply (proj1 (nth_error_Some (code A) (S pc))). rewrite Jump. discriminate.
Qed.

Theorem linked_imports_at : (forall i, good (files i)) ->
  (forall i, needs_dynamic (program (files i)) = false) ->
  LinkedRows.environments L -> separated_code -> routing ->
  forall i D origin, let A := files i in let w := rebind base D in
    admitted w A origin -> SelectLibrary.open_links (LinkedIR.E_link L) w (table A) (rt A) (code A) (addr A) (program A) (env A) origin.
Proof.
  intros Good Static Envs Apart Route i D origin.
  remember (Z.to_nat (stack (call_machine origin))) as n eqn:Height.
  revert i D origin Height. induction n using lt_wf_ind. intros i D origin Height A w Start.
  destruct (Route i D origin Start) as (Imports & Free & Variadic & Weak & Space & Overflow & Cases).
  split; [exact (SelectLibrary.fast_table _ _ _ _ _ Imports)|]. split.
  2: { split; [|exact (conj Free (conj Variadic Weak))]. split; intro Required; unfold A in Required; rewrite (Static i) in Required; discriminate. }
  split; [|exact (SelectLibrary.fast_library _ _ _ _ _ _ _ Imports)].
  intros site b xs m pc u F thread D' Offer k c Reg.
  assert (Ask : ask w A origin site b xs m pc u F thread D') by now split.
  destruct (Cases _ _ _ _ _ _ _ _ _ Ask) as [(j & Ne & _ & _ & Target & Entry & Runtime & Sites & Dispatch)|(_ & _ & Library)];
    [|exact Library].
  pose proof (child_admitted i j w origin site b xs m pc u F thread D' Apart Ne (proj1 Start) Ask Entry Runtime Sites)
    as Child.
  destruct Offer as (_ & _ & _ & _ & _ & _ & Context & Enter & Source).
  assert (Smaller : (Z.to_nat (stack (call_machine c)) < n)%nat).
  { destruct Source as (_ & _ & _ & _ & Less & _). change (stack (call_machine c) < stack (call_machine origin)) in Less.
    assert (0 <= stack (call_machine c)) by apply get_reg_range. lia. }
  pose proof (H _ Smaller j D' c eq_refl Child) as Link.
  destruct (Good j) as (Valid & Cover & Built & Env).
  refine (edge L w A (files j) origin site b xs m pc u F thread D' Envs Ask Target Dispatch _).
  exact (framed_outcomes (LinkedIR.E_link L) w (program A) _ origin c F thread D' _ _ _
    ltac:(intro Needed; rewrite (Static j) in Needed; discriminate)
    Valid Cover Built Runtime Env Link (proj1 (proj2 Child)) (proj2 (proj2 Child)) Space Overflow Context Enter Source Reg).
Qed.

(** A file runs from its own entry until the machine calls another
    file. The nested run starts with the bytes that the caller registered
    at that instruction. Neither rule requires the callee to return. *)
Variable initial : Fin.t count.
Variable first : function_call.
Inductive linked_reachable : Fin.t count -> footprint -> function_call -> nat -> machine -> Prop :=
| root pc v : amd64_reaches (addr (files initial)) first pc v ->
    linked_reachable initial (registered_frame base) first pc v
| nested i j D origin pc u site b xs m F thread D' q v :
    let A := files i in let B := files j in let c := invoke b xs m u (address_of (addr A) (S pc)) in
    linked_reachable i D origin pc u -> lands B u -> defines B site -> ask (rebind base D) A origin site b xs m pc u F thread D' ->
    amd64_reaches (addr B) c q v -> linked_reachable j D' c q v.

(** Each file runs separately. We rely on [dispatches] to connect a
    caller's helper to the state that the callee returns. This proof
    excludes dynamic imports and leaves names that no file defines to
    the library contract under [LinkedIR.E_link].
    The theorem covers links that keep the caller's thunk and excludes
    links where a definition in the same unit [exports the matching signature](https://filnix.org/stream/b-2026-12-29-weak-thunk-override.html). *)
Theorem linked_safety : (forall i, good (files i)) ->
  (forall i, needs_dynamic (program (files i)) = false) ->
  LinkedRows.environments L -> separated_code -> routing -> admitted base (files initial) first ->
  forall i D c pc v, linked_reachable i D c pc v -> let A := files i in
    recognised (code A) pc /\ amd64_can_step (addr A) pc v /\
    exists ir, ir_reaches (LinkedIR.E_link L) (env A) c ir /\ forall access, amd64_attempts (addr A) pc v access ->
      owns FileCall.owned (rt A) (code A) c ir v access \/ capability_permits ir access.
Proof.
  intros Good Static Envs Apart Route First i D c pc v Path A.
  assert (State : admitted (rebind base D) (files i) c /\ amd64_reaches (addr (files i)) c pc v).
  { clear A. induction Path as [pc v Reach|i j D origin pc u site b xs m F thread D' q v A B c Path [Start _] Land Defined Ask Reach].
    - replace (rebind base (registered_frame base)) with base by (destruct base; reflexivity).
      exact (conj First Reach).
    - split; [|exact Reach]. destruct (Route i D origin Start) as (_ & _ & _ & _ & _ & _ & Cases).
      destruct (Cases _ _ _ _ _ _ _ _ _ Ask) as [(t & Ne & Hit & _ & _ & Entry & Runtime & Sites & _)|(Missing & _)];
        [|now elim (Missing j Defined)].
      pose proof (same_target t j u Apart Hit Land) as Eq. subst t.
      exact (child_admitted i j _ origin site b xs m pc u F thread D' Apart Ne (proj1 Start) Ask Entry Runtime Sites). }
  destruct State as [Start Reach]. pose proof (linked_imports_at Good Static Envs Apart Route i D c Start) as Link.
  destruct Start as [Runtime [[Ready Sites] Outside]]. destruct (Good i) as (Valid & Cover & Built & Env).
  set (w := rebind base D). set (E := LinkedIR.E_link L).
  refine (GIMSO E (fun p => needs_dynamic p = false /\ SelectDriver.covered SelectFamilies.family p) (honest w) (SelectFamilies.at_entry_call w c)
    FileCall.owned (SelectFileExit.file_result E w (env A)) (SelectFamilies.linked_at E w (table A) (env A) c)
    (SelectFamilies.sites w) (fun _ H => conj (proj1 (proj2 H)) (proj1 (proj2 (proj2 H))))
    (fun p asm runtime addr hs env V H => SelectDriver.driver _ _ _ _ _ _ _ p
      (@SelectFamilies.sound_for E w (table A) p _ _ _ ltac:(intro Needed; rewrite (proj1 H) in Needed; discriminate) _)
      asm runtime addr hs env V (proj2 H))
    (program A) (code A) Valid (conj (Static i) Cover) Built (rt A) (addr A) (env A) c pc v Runtime Env (conj eq_refl Link)
    (conj (proj1 (proj1 (initial_call _ _ _ Ready))) (conj (conj Ready eq_refl) Outside)) Sites Reach).
  intros runtime' assembly a ge [-> Links]. split; [intros call [Ok ->]; now split|auto].
Qed.
End Files.
