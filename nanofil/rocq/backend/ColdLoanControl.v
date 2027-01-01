(** Does the runtime promise in [ColdLoan] ever apply, and can a runtime
    keep it? We compile two versions of a file that exports a pointer
    table. One also defines a function and the other holds only data. A
    caller in another file asks for the table, and we run the compiled
    code until the provider calls the relocation helper.

    The helper in this model always stops for lack of memory. The control
    therefore tests the permission to call, and says nothing about the
    contents of the table. The table is writable, so the checker in
    [ColdGetter] would refuse it. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require SelectHelper DirectManifest NextChoice DirectGrants Amd64GetterCold ViewHonest
  LockHelpers LockReady StackWindow BufferedOrigin ColdJoint ColdLoan ColdLoanLimit.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler Gimso SelectRep SelectTerms
  SelectRuntime SelectImportedExample SelectCrossEdge FunctionImage ImageViews ViewFiles ViewReady ViewCold LockHeap.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
(** ## Two providers

    The table holds one pointer, which names the table itself. We keep the
    addresses of the older example in [ViewFiles] for every label that both
    versions share, so that the older proofs about its heap still apply. *)
Definition table := IData key LExport 16 [Sym key 0; Zero 8].
Definition module (own : bool) : list item := List.app (if own then [IFunc ArenaEntry.f] else []) [text; table].
Definition pieces (own : bool) := match force_pieces (module_code_allocated (module own)) with Some os => os | None => [] end.
Definition listing_own := Eval vm_compute in output_lines (pieces true).
Definition listing_data := Eval vm_compute in output_lines (pieces false).
Definition listing (own : bool) := if own then listing_own else listing_data.

Definition address own p := let other := 90000 + 8 * Z.of_nat p in match (match p with O => None | S k => nth_error (listing own) k end) with
  | Some (Label (LSym n)) => match ViewFiles.symbols dst n with Some a => a | None => other end
  | _ => other end.
Definition symbols own i s := if consumer i then ViewFiles.symbols src s else
  match label_pc (listing own) s with Some p => Some (address own p) | None => ViewFiles.symbols dst s end.
Definition call n v := if String.eqb n SelectHelper.relocator then None else call_helper (ViewCold.rt src) n v.
Definition stop n v := if String.eqb n SelectHelper.relocator then Some Exhausted else helper_stop (ViewCold.rt src) n v.
Definition rt own i := mkLinkage (symbols own i) call stop.
Definition position own x := find (fun p => address own p =? x) (seq 0 (List.length (listing own))).
Definition layout own : addresses (rt own dst) (listing own).
Proof.
  refine (exact_addresses _ _ (address own) (position own) _ _ (fun _ => None) _ _).
  - intros i Bound. assert (All : forallb (fun k => (0 <=? address own k) && (address own k <? size_modulus S64))
      (seq 0 (List.length (listing own))) = true) by (destruct own; vm_compute; reflexivity).
    apply forallb_forall with (x:=i) in All; [now rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in All|rewrite in_seq; lia].
  - intros x i. split.
    + intro E. apply find_some in E. rewrite in_seq,Z.eqb_eq in E. intuition lia.
    + intros [Bound <-]. assert (All : forallb (fun p => match position own (address own p) with
        | Some k => Nat.eqb k p | None => false end) (seq 0 (List.length (listing own))) = true) by (destruct own; vm_compute; reflexivity).
      apply forallb_forall with (x:=i) in All; [|rewrite in_seq; lia].
      destruct (position _ _) as [k|]; [apply Nat.eqb_eq in All; now subst|discriminate].
  - discriminate.
  - intros name i At. cbn [rt symbol_address]. unfold symbols. cbn [consumer]. change (consumer dst) with false. cbn iota. now rewrite At.
Defined.
Definition caller_layout own : addresses (rt own src) (ViewFiles.listing src).
Proof.
  pose (a := ViewCold.layout src).
  refine (Build_addresses (rt own src) (ViewFiles.listing src) (@address_of _ _ a) (@line_at _ _ a) (@address_word _ _ a) (@located _ _ a) (@covers _ _ a)
    (@returns_to _ _ a) (@enters_at _ _ a) (fun _ => None) _ (@Amd64File.linked _ _ a)).
  discriminate.
Defined.
Definition locate own x := match index src x with
  | Some p => Some (src,p) | None => option_map (fun p => (dst,p)) (position own x) end.
Definition files own i := if consumer i then File (md src) (ViewFiles.listing src) (rt own src) (caller_layout own) (ge src) (fun _ => None)
  else File (module own) (listing own) (rt own dst) (layout own) (mkGenv (module own) (ge_globals (ge dst)) (fun _ _ => None)) (fun _ => None).
Definition relocate own i := symbol_address (rt own i).

(** ## A runtime that keeps both promises

    The lock helpers behave as in [ViewCold]. We add the relocation helper,
    which accepts any arguments and stops. The loan depends only on the
    machine of the caller, so it covers callers from either file. *)
Definition accept n v := LockHeap.permit n v \/ n = SelectHelper.relocator.
Definition views : @views 2 := Views (base false) (fun _ => accept) (fun _ c _ _ => high (call_machine c))
  (rows_of V) (imports_of V) (origins_of V) (same_rows V) (same_origins V).
Local Abbreviation image own := (NextChoice.image (files own) (DirectManifest.owner []) views).

Definition walk own n := replay (image own) (locate own) (relocate own) n [] src 5 cold.

Theorem runtime own i D : high_frame D -> honest (active_world views i D) (rt own i).
Proof.
  intro High.
  refine (ColdLoanLimit.still_honest (LockHeap.W i D) accept (fun c _ _ => high (call_machine c)) (fun _ _ _ H => H)
    (mkLinkage (symbols own i) (call_helper (ViewCold.rt i)) (helper_stop (ViewCold.rt i))) call stop _ _ _).
  - intros n v Other. unfold call. apply String.eqb_neq in Other. rewrite Other. both i; reflexivity.
  - intros n v Ok. unfold call,stop. destruct (String.eqb_spec n SelectHelper.relocator) as [->|Other]; [right; now split|left].
    destruct Ok as [Ok|Bad]; [|contradiction]. split; [exact Ok|]. both i; split; reflexivity.
  - rewrite ColdLoanLimit.unrevised.
    refine (LockHelpers.runtime_for false (imports_of V) i D (symbols own i) High _ _ _ _ _).
    + intros n g flag E. change (data_cache (w i) n = Some (g,flag)) in E.
      pose proof (ViewHonest.links i n g flag E) as Link. rows_cases i E; try exact Link; destruct own; vm_compute; easy.
    + intros n which o info E. change (In (Some (n,which),o,info) (origins i)) in E.
      both i; destruct E as [E|[E|[E|[E|[]]]]]; try discriminate; injection E as A B C F; subst; destruct own; vm_compute; easy.
    + both i; destruct own; vm_compute; reflexivity.
    + both i; destruct own; vm_compute; reflexivity.
    + discriminate.
Qed.

Lemma lends s : DirectGrants.frame origin s -> high s.
Proof.
  intros [->|(Lim & Thread & Bound & _)]; [exact LockReady.above|].
  change (call_machine origin) with cold in Lim,Thread,Bound. unfold high. rewrite Lim,Thread.
  change (80 <= 131072 - stack_slack /\ 128 = 128 /\ 80 <= stack s). split; [easy|]. split; [reflexivity|]. destruct Bound as [Floor _].
  change (98312 <= stack s) in Floor. lia.
Qed.

Lemma requests own i n : In n (DirectGrants.names (image own i) (at_file views i)) ->
  i = src /\ n = getter \/ n = Amd64GetterCold.begin_name \/ n = Amd64GetterCold.end_name \/ n = SelectHelper.relocator.
Proof.
  intro H. assert (All : forallb (fun k => consumer i && String.eqb k getter || (String.eqb k Amd64GetterCold.begin_name ||
      (String.eqb k Amd64GetterCold.end_name || String.eqb k SelectHelper.relocator)))%bool
    (DirectGrants.names (image own i) (at_file views i)) = true) by (both i; destruct own; vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) All n H) as Test. rewrite !orb_true_iff,andb_true_iff,!String.eqb_eq in Test.
  destruct Test as [[Here Name]|Name]; [left|now right]. split; [|exact Name]. both i; [reflexivity|discriminate].
Qed.

Lemma grants own : DirectGrants.guarded_grants (image own) views origin (locate own) (relocate own).
Proof.
  intros i c n v m W s _ Stay Names Frame _ Hist Site Clean Input.
  pose proof (lends _ Frame) as High. split; [|exact High]. change (accept n v).
  destruct (requests own i n Names) as [[-> ->]|Kind].
  { exfalso. revert Stay. destruct own; vm_compute; discriminate. }
  destruct Kind as [->|[->| ->]]; [left; left|left; right|now right].
  - split; [reflexivity|]. split; apply (low_map _ _ Hist); lia.
  - destruct High as (Low & Id & _).
    destruct Site as [(Range & _ & Thread & _)|[Bad _]]; [|discriminate].
    assert (Arg : reg64_at v RDI = tls s).
    { destruct Thread as [E|[Bad|Bad]]; [exact E| |]; unfold reporter in *; simpl in Bad; intuition discriminate. }
    split; [reflexivity|]. split; [now rewrite Arg|]. split.
    + change (limit s - 32 <= stack v <= stack s) in Range. unfold stack_slack in Low. lia.
    + specialize (Input eq_refl). destruct Input as [Input _]. rewrite Arg in Input.
      change (tls (call_machine c)) with (tls s) in Clean. rewrite Id in Input,Clean.
      change (active (ViewCold.lock (bytes v) 128) <> []) in Input.
      change (coherent v (ViewCold.lock (bytes v) 128)) in Clean.
      unfold ViewCold.lock in Input,Clean. destruct (bytes v 40 =? 1) eqn:E; [|contradiction].
      split; [now apply Z.eqb_eq|]. destruct Clean as (_ & _ & _ & Pairs).
      inversion Pairs; subst. tauto.
Qed.

Lemma loans own extra units crossing : ColdLoan.relocation_loans (extra:=extra) (files own) (locate own) units (relocate own)
  views [] src origin crossing.
Proof.
  intros i D c how j p q u r v _ Frame _ _ _ _. split; intros _; [now right|].
  change (high (call_machine (BufferedOrigin.lender c))). rewrite StackWindow.machine_of_lender. exact (lends _ Frame).
Qed.

(** ## The reached call

    Thirty-three steps lead from the caller's entry to the helper call in
    the provider. The lock is held there, and the caller's stack pointer
    and thread meet the rules for the call. *)
Definition stopped own := match walk own 33 with Some (_,_,_,v) => v | None => cold end.
Definition crossed own := match walk own 33 with Some (into _ _ u _ _::_,_,_,_) => u | _ => cold end.
Definition target (own : bool) := if own then (164%nat,183%nat) else (66%nat,85%nat).
Lemma walked own n log i p v : walk own n = Some (log,i,p,v) ->
  reaches (image own) (locate own) (relocate own) src origin log i p v.
Proof. apply ViewCold.replay_steps. apply begin_at. vm_compute. reflexivity. Qed.
Lemma asked own : ColdLoan.asks (files own) (locate own) (relocate own) views [] src origin dst 22 (fst (target own)) (crossed own)
  (snd (target own)) (stopped own).
Proof.
  unfold ColdLoan.asks. change (BufferedOrigin.lender origin) with origin.
  assert (T : match walk own 33 with
    | Some ([into a p u b q],i,r,_) => a = src /\ p = 22%nat /\ b = dst /\ q = fst (target own) /\ i = dst /\ r = snd (target own)
    | _ => False end) by (destruct own; vm_compute; repeat split).
  unfold crossed,stopped. destruct (walk own 33) as [[[[log i] r] v]|] eqn:Run; [|contradiction].
  destruct log as [|[a p u b q|] [|]]; try contradiction. destruct T as (-> & -> & -> & -> & -> & ->).
  exists []. split; [constructor|]. split; [|destruct own; vm_compute; reflexivity].
  exact (walked _ _ _ _ _ _ Run).
Qed.
Lemma held own : generation (bytes (stopped own)) 128 = LockHeap.held.
Proof. destruct own; vm_compute; reflexivity. Qed.
Lemma sound own : ColdLoan.sound views dst origin (stopped own).
Proof.
  split; [|split].
  - exists memory. change (history (stopped own) memory). apply (move cold (stopped own) memory LockReady.initial).
    + intros x X. destruct own; vm_compute; reflexivity.
    + assert (Same : forallb (fun i => bytes (stopped own) (Z.of_nat i) =? bytes cold (Z.of_nat i)) (seq 48 32) = true)
        by (destruct own; vm_compute; reflexivity).
      intros x X. apply forallb_forall with (x:=Z.to_nat x) in Same; [|rewrite in_seq; lia].
      rewrite Z2Nat.id in Same by lia. now apply Z.eqb_eq.
  - split; [destruct own; vm_compute; easy|]. split; [destruct own; vm_compute; reflexivity|].
    split; [left; destruct own; vm_compute; reflexivity|]. right; right. simpl. auto 8.
  - change (coherent (stopped own) (generation (bytes (stopped own)) 128)). rewrite held. apply LockHelpers.acquired.
    destruct own; vm_compute; easy.
Qed.

(** ## What the control shows

    The same honest runtime keeps the existing promise and the new one, and
    the compiled code reaches a call that needs them. A stricter runtime
    keeps the existing promise and refuses that call. *)
Theorem control own : (forall i D, high_frame D -> honest (active_world views i D) (rt own i)) /\
  DirectGrants.guarded_grants (image own) views origin (locate own) (relocate own) /\
  (forall extra units crossing, ColdLoan.relocation_loans (extra:=extra) (files own) (locate own) units (relocate own) views [] src origin crossing) /\
  exists p q r u v, ColdLoan.asks (files own) (locate own) (relocate own) views [] src origin dst p q u r v /\
    ColdLoan.sound views dst origin v /\ helper_stop (rt own dst) SelectHelper.relocator v = Some Exhausted.
Proof.
  split; [intros i D; apply runtime|]. split; [apply grants|]. split; [intros; apply loans|].
  exists 22%nat,(fst (target own)),(snd (target own)),(crossed own),(stopped own).
  split; [apply asked|]. split; [apply sound|reflexivity].
Qed.

(** The caller's function has a name that the provider never defines. *)
Lemma stranger own : ~ ColdLoanLimit.resident (files own) dst (BufferedOrigin.lender origin).
Proof.
  intros (c & Member & Same).
  assert (Name : fn_name address_of_g = fn_name (call_function c)).
  { change address_of_g with (call_function (BufferedOrigin.lender origin)). destruct Same as [->| ->]; [reflexivity|].
    unfold BufferedOrigin.lender. destruct (BufferedOrigin.buffered c); reflexivity. }
  change (In (IFunc (call_function c)) (module own)) in Member.
  assert (Kinds : In (IFunc (call_function c)) (@cons item (IFunc ArenaEntry.f) [text;table])) by (destruct own; [exact Member|now right]).
  destruct Kinds as [E|[E|[E|[]]]]; try discriminate. injection E as E. rewrite <- E in Name. discriminate Name.
Qed.
Theorem refused own : exists V', ColdLoanLimit.compatible (files own) (locate own) (relocate own) views [] origin V' /\
  (forall i D, high_frame D -> honest (active_world V' i D) (rt own i)) /\
  exists p q u, ~ ColdJoint.batch (files own) (locate own) (relocate own) V' [] src dst empty_frame origin q p u.
Proof.
  destruct (ColdLoanLimit.loan_undecided (files own) (locate own) (relocate own) views [] origin src dst empty_frame origin
    _ _ _ _ _ (grants own) (asked own) (sound own) (stranger own)) as (V' & Same & Bad).
  exists V'. split; [exact Same|]. split; [intros i D H; exact (proj1 (proj2 (proj2 Same)) i D _ (runtime own i D H))|].
  eauto.
Qed.
(** When the provider holds only data, the runtime may even reject the
    arguments without breaking the existing promise. *)
Theorem refused_data : ~ ColdLoan.defines (files false dst) /\ exists V',
  ColdLoanLimit.compatible (files false) (locate false) (relocate false) views [] origin V' /\
  exists p q u, ~ ColdJoint.batch (files false) (locate false) (relocate false) V' [] src dst empty_frame origin q p u.
Proof.
  assert (Data : ~ ColdLoan.defines (files false dst)) by (intros [f H]; repeat (destruct H as [H|H]; [discriminate|]); exact H).
  split; [exact Data|].
  destruct (ColdLoanLimit.input_undecided (files false) (locate false) (relocate false) views [] origin src dst empty_frame origin
    _ _ _ _ _ (grants false) (asked false) (sound false) Data) as (V' & Same & Bad). eauto 6.
Qed.
