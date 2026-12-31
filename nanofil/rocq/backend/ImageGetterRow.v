(** When a copy calls a [[getter]] in another file, the caller must
    recover a pointer with the name from the IR instruction. The name
    printed on the call alone does not identify that pointer. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Amd64AuditRegisters
  Amd64AuditTransfer Amd64NativeHeap Located Gimso SelectTerms SelectRep SelectRuntime
  SelectRetained SelectHelper SelectCold SelectGetter SelectGetterRoots SelectCrossEdge FunctionImage ImageViews.
From Backend Require ImagePolicy FileCuts SelectRun LinkedIR ImageOrigin ImagePoint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.

(** Only a cache miss can run the initializer. The link can therefore
    supply a published object even when its payload needs relocations. *)
Definition resolution n := forall u j q,
  foreign files locate relocate i (ins0 "call" [plt (getter_symbol (name_text n))]) u = Some (j,q) ->
  getter_route files locate i j q n /\
  ((exists b, function_binding files w i j n b) \/
   exists g flag, data_binding files w i j n g /\ imported_data w n = Some (g,flag) /\
     (miss u g -> no_relocations files j n flag)).

Lemma function_lookup c : links_at files locate units relocate V L i ->
  entry files locate relocate w i c -> forall n, outside_name md n -> copies_global md n ->
  forall b, function_lower w n = Some b -> Term.lookup n (ge_globals ge) = Some (mkPtr b (Fn n)).
Proof.
  intros Links Entry n Outside. destruct (Links D c Entry) as ([[Rows Direct] _] & _).
  destruct (proj1 Outside) as (f & block & d & args & F & B & I).
  destruct (Direct n f block d args Outside F B I) as (b & sig & Row & _).
  exact (proj1 (proj2 (proj2 (proj2 (Rows n b Row))))).
Qed.

(** Both cache words must agree on a hit. The heap after a miss
    can retain additional objects, so we read its new root set. *)
Lemma data_home c l t K ro arrays n g flag : retained_on w md c l t K ro arrays ->
  data_cache w n = Some (g,flag) -> word_at t (address g) <> 0 -> word_at t (address g+8) <> 0 ->
  published t g /\ home_lower w K (lc_mem l) ro t (payload_base g) (object_cap (global_id (payload_base g)) flag).
Proof.
  intros State Row Left Right.
  destruct (SelectRetained.data_at _ _ _ _ _ _ _ _ State _ _ _ Row) as (First & Second & Hit).
  destruct (Hit Left Right) as (X & Y & Keep & RO & obj & Found & _).
  split; [unfold published,cache_pair; auto|]. left. left. rewrite <- RO.
  split; [exact (RegionRoot _ _ _ _ Found)|right; eexists; now split].
Qed.

(** A function and a published data object both return a register pair.
    An empty data cache instead needs the caller's live roots while the
    provider initializes the object. Both calling policies use this rule. *)
Theorem receive c l u K ro arrays n j :
  let s := call_machine c in let line := ins0 "call" [plt (getter_symbol (name_text n))] in
  ((exists b, function_binding files w i j n b) \/
   exists g flag, data_binding files w i j n g /\ imported_data w n = Some (g,flag) /\
     (miss u g -> no_relocations files j n flag)) ->
  (outside_name md n -> forall b, function_lower w n = Some b -> Term.lookup n (ge_globals ge) = Some (mkPtr b (Fn n))) ->
  honest w (rt A) -> ready w md c -> FunctionImage.room c u ->
  retained_on w md c l u K ro arrays -> SelectCold.entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall x, ~ (limit s - stack_slack <= x < stack u) -> bytes t x = bytes u x) -> intact w c u t) ->
  exists accept, getter_request files w c i j n line u accept /\ forall t, accept t ->
    getter_return w md ge c n u l K ro t.
Proof.
  intros s line Binding Function Honest Ready Room State Roots Preserve.
  pose proof Room as (Range & Align & Limit & Low & Sep & Access). fold s in Range,Limit,Low,Sep.
  assert (Pair : forall b cap, Term.lookup n (ge_globals ge) = Some (mkPtr b cap) ->
    (function_binding files w i j n b \/ exists g, data_binding files w i j n g /\ published u g /\ b = payload_base g) ->
    home_lower w K (lc_mem l) ro u b cap ->
    exists accept, getter_request files w c i j n line u accept /\ forall t, accept t ->
      getter_return w md ge c n u l K ro t).
  { intros b cap Lookup Bind Root. eexists. split; [apply getter_pair_request with (b:=b); exact Bind|].
    intros t (Mapped & Bytes & Saved & AX & DX). rewrite Limit in Bytes.
    assert (Private : private_change s u t) by (intros x Away; split; [apply Bytes; lia|now rewrite Mapped]).
    pose proof (retained_change _ _ _ _ _ _ _ _ _ Ready State Mapped Private) as After.
    exists b,cap,K,ro,arrays. split; [exact Lookup|]. split; [now apply Preserve|]. split.
    - left. apply read_at_agree. intros k I. apply Bytes. pose proof (proj1 (proj2 (proj2 Roots))). cbn in I. lia.
    - split; [exact (eq_trans (proj2 (private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ State) Private)) (proj1 (proj2 Roots)))|].
      split; [exact AX|]. split; [exact DX|]. split; [split; auto|]. split; [exact After|].
      eapply home_change; [exact Root|reflexivity|auto|auto|auto|].
      exact (intact_meta _ _ _ _ (Preserve t Saved Mapped Bytes)). }
  destruct Binding as [(b & Bind)|(g & flag & Bind & Row & Cold)].
  - pose proof Bind as (Kind & _ & _ & Lower & _).
    assert (Lookup : Term.lookup n (ge_globals ge) = Some (mkPtr b (Fn n))).
    { destruct Kind as [Outside|[_ Value]]; [exact (Function Outside b Lower)|exact Value]. }
    apply (Pair b (Fn n) Lookup (or_introl Bind)).
    right. left. exists n. split; [reflexivity|]. split; [exact Lower|].
    exact (proj2 (linked_functions _ _ Honest n b Lower) _ _ (history_at _ _ _ _ _ _ _ _ State)).
  - pose proof Bind as (_ & flag' & _ & Other & _ & _ & Lookup). rewrite Row in Other. injection Other as <-.
    assert (Cache : data_cache w n = Some (g,flag)) by (unfold imported_data in Row; destruct (existsb _ _) eqn:E; [exact Row|discriminate]).
    assert (Case : miss u g \/ (word_at u (address g) <> 0 /\ word_at u (address g+8) <> 0)).
    { unfold miss. destruct (Z.eq_dec (word_at u (address g)) 0), (Z.eq_dec (word_at u (address g+8)) 0); tauto. }
    destruct Case as [Miss|[Left Right]].
    + pose proof (ImagePoint.fixed_not_adapter _ _ _ Ready) as Fixed.
      eexists. split; [eapply getter_cold_request; [reflexivity| |exact Bind|exact Row|exact (Cold Miss)|exact Miss|exact Room|exact State|exact Roots]|].
      { unfold ImageOrigin.source. rewrite Fixed. exact Ready. }
      intros t (Keep & _ & Word & Lock & Pub & X & Y & K' & ro' & arr & Grow & After & _).
      unfold ImageOrigin.lender in Keep. rewrite Fixed in Keep.
      exists (payload_base g),(object_cap (global_id (payload_base g)) flag),K',ro',arr.
      split; [exact Lookup|]. split; [exact Keep|]. split; [now right|]. split; [exact Lock|].
      split; [exact X|]. split; [exact Y|]. split; [exact Grow|]. split; [exact After|].
      destruct Pub as (_ & _ & AX & DX). pose proof (linked_data _ _ Honest _ _ _ Cache) as Data.
      unfold imported_data in Row. destruct (existsb _ _) eqn:E; [|discriminate].
      destruct Data as [RangeData _].
      apply (proj2 (data_home _ _ _ _ _ _ _ _ _ After Cache ltac:(lia) ltac:(lia))).
    + destruct (data_home _ _ _ _ _ _ _ _ _ State Cache Left Right) as [Pub Root].
      eapply Pair; [exact Lookup|right; exists g; auto|exact Root].
Qed.

Theorem offer c l pc u K ro arrays n :
  let s := call_machine c in let line := ins0 "call" [plt (getter_symbol (name_text n))] in
  let policy := ImagePolicy.policy files locate units relocate w L i in
  resolution n -> copies_global md n -> links_at files locate units relocate V L i ->
  entry files locate relocate w i c -> ready w md c ->
  label_pc (code A) (getter_symbol (name_text n)) = None -> SelectRun.leaves policy line u = true ->
  (S pc < List.length (code A))%nat -> FunctionImage.room c u ->
  retained_on w md c l u K ro arrays -> SelectCold.entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall x, ~ (limit s - stack_slack <= x < stack u) -> bytes t x = bytes u x) -> intact w c u t) ->
  exists accept, SelectRun.request policy c pc line u accept /\ forall t, accept t ->
    getter_return w md ge c n u l K ro t.
Proof.
  intros s line policy Resolve Copy Links Entry Ready Label Leaves Bound Room State Roots Preserve.
  change (ImagePolicy.leaves files locate relocate i line u = true) in Leaves.
  unfold ImagePolicy.leaves in Leaves. destruct (foreign _ _ _ _ _ _) as [[j q]|] eqn:Foreign.
  2: { unfold outside_call in Leaves. cbn [line helper_form ins0 plt] in Leaves.
       unfold A in Label. rewrite Label in Leaves. discriminate. }
  destruct (Resolve u j q Foreign) as [Route Binding].
  destruct (receive c l u K ro arrays n j Binding (fun Out => function_lookup c Links Entry n Out Copy)
    (proj1 Entry) Ready Room State Roots Preserve) as (accept & Request & Return).
  exists accept. split; [|exact Return].
  destruct Room as (Range & Align & Limit & Low & Sep & Access). fold s in Range,Limit,Low,Sep.
  split.
  - split; [exact Bound|]. split; [lia|apply Access; now left].
  - eapply ImagePolicy.getter_call; [exact Label|reflexivity|exact Foreign|exact Route|exact Align|exact Limit|
      rewrite Limit; unfold stack_slack; lia|exact (proj2 Range)|exact (history_at _ _ _ _ _ _ _ _ State)|exact Request].
Qed.
End Image.
