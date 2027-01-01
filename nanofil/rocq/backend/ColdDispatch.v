(** A [[getter]] that the ordinary provider check refuses can still
    return a checked table. A cache hit returns the published pointer
    directly. Only a miss needs the table contents and runtime loans. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Amd64AuditRegisters
  Amd64AuditTransfer Amd64NativeHeap Located Gimso SelectTerms SelectRep SelectRuntime
  SelectRetained SelectHelper SelectCold SelectGetter SelectGetterRoots SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require ColdJoint ColdLocks ColdAlternative ColdGetter ColdPublication ColdProvider
  DirectManifest NextChoice DirectProvider DirectGetter DirectGrants JointInvariant GetterState GetterMatch
  BufferedOrigin BufferedVisit PacketTransfer ImagePolicy Push LinkedStack Frozen ImageEnvironment
  StackWindow ImageGetter ImageGetterRow Ownership.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Dispatch.
Context {count : nat} {extra : list Values.ptr}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable i j : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let B := files j.
Let w := active_world V i D.
Let d := BufferedOrigin.lender c.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.

(** A miss names the table in the provider that the processor called.
    The saved result uses the caller's own frame and its original
    binding. A hit still uses the ordinary published-pair rule. *)
Definition relocated how p q u receive := exists n l K ro arr g a its,
  nth_error (code A) p = Some (ins0 "call" [plt (DirectProvider.sym_of n)]) /\
  getter_route files locate i j q n /\ pushable files i p u /\ value_only_import (program A) n /\
  DirectGetter.provided files locate relocate V i n = false /\
  ColdGetter.request files locate relocate V T data hs s frames gs i n j q g a its l u /\
  BufferedOrigin.source w (program A) c how /\ room c u /\
  retained_on w (program A) c l u K ro arr /\ entry_roots w c l K u /\
  receive = ColdJoint.reply raw V providers i D c l K ro u g.

Definition receipt how p q u receive :=
  (exists n x, getter_route files locate i j q n /\ nth_error (code A) p = Some x /\
     helper_form x = ins0 "call" [plt (getter_symbol (name_text n))] /\ getter_request files w c i j n x u receive) \/
  relocated how p q u receive.

(** The suspended call and its continuation use the same result
    predicate. The entry supplies the caller's binding, while the
    crossing identifies the actual destination of the call. *)
Theorem visit how log rest n q p u v l K ro arr :
  built A -> built B -> JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  ImagePolicy.prefix files locate relocate i c p u ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  nth_error (code A) p = Some (ins0 "call" [plt (DirectProvider.sym_of n)]) -> pushable files i p u ->
  (value_only_import (program A) n \/ outside_name (program A) n) ->
  foreign files locate relocate i (ins0 "call" [plt (DirectProvider.sym_of n)]) u = Some (j,q) ->
  DirectGetter.provided files locate relocate V i n = false ->
  ColdAlternative.provided files locate relocate V T data hs s frames gs i n = true ->
  room c u -> retained_on w (program A) c l u K ro arr -> entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall x, ~ (limit (call_machine c) - stack_slack <= x < stack u) -> bytes t x = bytes u x) -> intact w d u t) ->
  LinkedStack.on_stack raw V providers start first -> image_linked files locate units relocate -> services_at files locate V j ->
  DirectGrants.guarded_grants files V first locate relocate ->
  (forall g a its, ColdGetter.check files locate relocate V T data hs s frames gs i n = Some (j,q,g,a,its) -> miss u g ->
    ColdPublication.contents (lc_mem l) (payload_base g) (ColdProvider.resolve T (Ownership.number count j) (program B)) its /\
    ColdLocks.locks raw locate relocate V providers i j D c q p u /\ ColdJoint.batch raw locate relocate V providers i j D c q p u) ->
  exists accept, receipt how p q u accept /\ JointInvariant.visit (extra:=extra) raw locate relocate V providers first
    ((Suspend i (S p) D c accept,how)::rest) j i D c how q v /\
    forall t, accept t -> getter_return w (program A) (env A) d n u l K ro t.
Proof.
  intros Caller Build Entry Prefix Cross At Push Kind Away Old New Room State Roots Preserve Runtime Linked Services Grants Need.
  pose proof Caller as (Valid & _ & _ & Env).
  pose proof Entry as (Called & _ & [Src _] & Honest & _ & _ & Frame & _).
  pose proof Old as Refused.
  unfold DirectGetter.provided in Old. unfold ColdAlternative.provided in New.
  destruct (DirectGetter.library files V i n); [discriminate|].
  apply andb_true_iff in New as [Agree Test]. rewrite Agree in Old.
  destruct (ColdAlternative.resolved files locate relocate V T data hs s frames gs i D n u j q Test Env Honest Kind Away)
    as (Route & Row & PC & _ & [Plain|[Value (g & a & its & Check & Bind & Import)]]).
  { rewrite Plain in Old. discriminate. }
  assert (Case : miss u g \/ (word_at u (address g) <> 0 /\ word_at u (address g+8) <> 0)).
  { unfold miss. destruct (Z.eq_dec (word_at u (address g)) 0), (Z.eq_dec (word_at u (address g+8)) 0); tauto. }
  destruct Case as [Miss|[Left Right]].
  - destruct (Need g a its Check Miss) as (Contents & Locks & Batch).
    pose proof (ColdLocks.pair raw locate units relocate V providers first i j D c q p u Build Linked Services Grants Frame Locks) as Pair.
    assert (Req : ColdGetter.request files locate relocate V T data hs s frames gs i n j q g a its l u)
      by (exact (conj Check (conj Away (conj Miss Contents)))).
    exists (ColdJoint.reply raw V providers i D c l K ro u g). split.
    { right. exists n,l,K,ro,arr,g,a,its. repeat first [assumption|reflexivity|split]. }
    split.
    + exact (ColdJoint.visit (extra:=extra) raw locate units relocate V providers start first i j D c T data hs s frames gs
        how log rest n q p u v l K ro arr g a its Caller Build Entry Prefix Cross At Push Value Req Room State Roots Runtime Linked Services Pair Batch).
    + intro t. exact (ColdJoint.resume raw locate relocate V providers i j D c T data hs s frames gs n q g a its l u K ro t Req Value Env Honest).
  - pose proof Bind as (_ & flag & _ & Other & _ & _ & Lookup).
    rewrite Import in Other. injection Other as <-.
    unfold imported_data in Import. destruct (existsb _ _) in Import; [|discriminate].
    destruct (ImageGetterRow.data_home files V i D _ _ _ _ _ _ _ _ _ State Import Left Right) as [Pub Root].
    pose proof Room as ([Low High] & _ & Limit & Bound & _).
    pose proof (Runtime j D (LinkedStack.reached (extra:=extra) raw units V providers locate relocate start first i D c how Called)) as Service.
    pose proof (proj1 (BufferedVisit.protected _ _ _ _ Src)) as Protected.
    destruct (ImageGetter.warm files locate relocate V i D (PacketTransfer.physical c) j q n p u (lc_mem l) (payload_base g) Build Service
      (fun key h bit Cache x Range Stack => entry_cache _ _ _ Protected key h bit Cache x Range (or_introl Stack))
      Route Row (history_at _ _ _ _ _ _ _ _ State) (or_intror (ex_intro _ g (conj Bind (conj Pub eq_refl))))
      (PC p At) Push Limit ltac:(unfold stack_slack; lia) High) as (state & Start & All).
    exists (fun t => mapped t = mapped u /\ (forall x, ~ (limit u - stack_slack <= x < stack u) -> bytes t x = bytes u x) /\
      kept_regs u t caller_saved /\ reg64_at t RAX = payload_base g /\ reg64_at t RDX = payload_base g). split.
    { left. exists n,(ins0 "call" [plt (DirectProvider.sym_of n)]).
      split; [exact Route|]. split; [exact At|]. split; [reflexivity|].
      apply getter_pair_request. right. exists g. now split. }
    split.
    + destruct Cross as (_ & _ & _ & op & suf & args & h & Line & Step).
      fold A in Line. assert (Eq : ins0 "call" [plt (DirectProvider.sym_of n)] = Ins op suf args) by congruence.
      rewrite <- Eq in Step. unfold step in Step. rewrite Away in Step. unfold enter_local in Step.
      destruct (_ && _)%bool; [|discriminate].
      assert (Entered : v = push_address u (address_of (addr A) (S p))) by (inversion Step; reflexivity). subst v.
      eapply (GetterState.package (extra:=extra) raw locate relocate V providers first i j D c how p _ rest q _ state);
        [exact (proj1 Route)|exact Valid|exact Src| |exact Start].
      intros r t Here. destruct (All _ _ Here) as (Rec & Prog & Own & Instr & Run).
      split; [exact Rec|]. split; [exact Prog|]. split; [intros; apply GetterMatch.physical; now apply Own|].
      split; [now left|]. intros op' suf' args' h' action z Line' Next.
      destruct (Run _ _ _ _ Line' Next); [now left|right; now left].
    + intros t (Mapped & Bytes & Saved & AX & DX). rewrite Limit in Bytes.
      pose proof (proj1 (ColdJoint.protect raw V providers i D c how Src)) as Stable.
      pose proof (BufferedVisit.retain _ _ c d _ _ _ _ _ (eq_sym (StackWindow.machine_of_lender c)) State) as Held.
      assert (Private : private_change (call_machine d) u t).
      { unfold d. rewrite StackWindow.machine_of_lender. intros x Outside. split; [apply Bytes; lia|now rewrite Mapped]. }
      pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Stable Held Mapped Private) as After.
      exists (payload_base g),(object_cap (global_id (payload_base g)) true),K,ro,arr.
      split; [exact Lookup|]. split; [now apply Preserve|]. split.
      * left. apply read_at_agree. intros k I. apply Bytes. pose proof (proj1 (proj2 (proj2 Roots))). cbn in I. lia.
      * split.
        { rewrite <- (proj1 (proj2 Roots)).
          pose proof (proj2 (entry_stable _ _ _ Stable _ _ _ (history_at _ _ _ _ _ _ _ _ Held) Private)) as Eq.
          unfold d in *. rewrite StackWindow.machine_of_lender in Eq |- *. exact Eq. }
        split; [exact AX|]. split; [exact DX|]. split; [split; auto|]. split; [exact After|].
        eapply home_change; [exact Root|reflexivity|auto|auto|auto|]. exact (intact_meta _ _ _ _ (Preserve t Saved Mapped Bytes)).
Qed.
End Dispatch.
