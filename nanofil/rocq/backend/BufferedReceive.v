(** When a copy calls a [[getter]] in another file, the caller must
    recover a pointer with the name from the IR instruction. The name
    printed on the call alone does not identify that pointer. *)
From Backend Require BufferedGetter PacketTransfer ProviderLoan FixedSender BufferedOrigin LinkedIR
  ImageGetterRow.
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Amd64AuditRegisters
  Amd64AuditTransfer Amd64NativeHeap Located Gimso SelectTerms SelectRep SelectRuntime
  SelectRetained SelectHelper SelectCold SelectGetter SelectGetterRoots SelectCrossEdge FunctionImage ImageViews.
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

(** A function and a published data object both return a register pair.
    An empty data cache instead needs the caller's live roots while the
    provider initializes the object. Both calling policies use this rule. *)
Theorem receive_by c how l u K ro arrays n j :
  let s := call_machine c in let line := ins0 "call" [plt (getter_symbol (name_text n))] in
  ((exists b, function_binding files w i j n b) \/
   exists g flag, data_binding files w i j n g /\ imported_data w n = Some (g,flag) /\
     (miss u g -> no_relocations files j n flag)) ->
  (outside_name md n -> forall b, function_lower w n = Some b -> Term.lookup n (ge_globals ge) = Some (mkPtr b (Fn n))) ->
  honest w (rt A) -> BufferedOrigin.buffered c = true -> FixedSender.ready w md c how -> FunctionImage.room c u ->
  retained_on w md c l u K ro arrays -> SelectCold.entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall x, ~ (limit s - stack_slack <= x < stack u) -> bytes t x = bytes u x) -> intact w (PacketTransfer.physical c) u t) ->
  exists accept, (getter_request files w c i j n line u accept \/ (line = ins0 "call" [plt (getter_symbol (name_text n))] /\ BufferedGetter.request files w c how i j n u accept)) /\ forall t, accept t ->
    getter_return w md ge (PacketTransfer.physical c) n u l K ro t.
Proof.
  intros s line Binding Function Honest Test Ready Room State Roots Preserve.
  pose proof (FixedSender.preservation _ _ _ how Ready) as Stable.
  assert (Base : call_machine (PacketTransfer.physical c) = s) by reflexivity.
  pose proof (ProviderLoan.retained w md c l) as Held.
  pose proof Room as (Range & Align & Limit & Low & Sep & Access). fold s in Range,Limit,Low,Sep.
  assert (Pair : forall b cap, Term.lookup n (ge_globals ge) = Some (mkPtr b cap) ->
    (function_binding files w i j n b \/ exists g, data_binding files w i j n g /\ published u g /\ b = payload_base g) ->
    home_lower w K (lc_mem l) ro u b cap ->
    exists accept, (getter_request files w c i j n line u accept \/ (line = ins0 "call" [plt (getter_symbol (name_text n))] /\ BufferedGetter.request files w c how i j n u accept)) /\ forall t, accept t ->
      getter_return w md ge (PacketTransfer.physical c) n u l K ro t).
  { intros b cap Lookup Bind Root. eexists. split; [left; apply getter_pair_request with (b:=b); exact Bind|].
    intros t (Mapped & Bytes & Saved & AX & DX). rewrite Limit in Bytes.
    assert (Private : private_change s u t) by (intros x Away; split; [apply Bytes; lia|now rewrite Mapped]).
    pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Stable State Mapped Private) as After.
    exists b,cap,K,ro,arrays. split; [exact Lookup|]. split; [now apply Preserve|]. split.
    - left. apply read_at_agree. intros k I. apply Bytes. pose proof (proj1 (proj2 (proj2 Roots))). cbn in I. lia.
    - split; [rewrite Base; exact (eq_trans (proj2 (entry_stable _ _ _ Stable _ _ _ (history_at _ _ _ _ _ _ _ _ State) Private)) (proj1 (proj2 Roots)))|].
      split; [exact AX|]. split; [exact DX|]. split; [split; auto|]. split; [now apply Held|].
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
    + exists (BufferedGetter.result files w i c l K ro u g flag). split.
      { right. split; [reflexivity|]. split; [exact Test|]. split; [exact (proj1 Ready)|].
        exists l,K,ro,arrays,g,flag. split; [exact Bind|]. split; [exact Row|]. split; [exact (Cold Miss)|].
        split; [exact Miss|]. split; [exact Room|]. split; [exact State|]. now split. }
      intros t (Keep & _ & Word & Lock & Pub & X & Y & K' & ro' & arr & Grow & After & _).
      exists (payload_base g),(object_cap (global_id (payload_base g)) flag),K',ro',arr.
      split; [exact Lookup|]. split; [exact Keep|]. split; [now right|]. split; [now rewrite Base|].
      split; [exact X|]. split; [exact Y|]. split; [exact Grow|]. split; [now apply Held|].
      destruct Pub as (_ & _ & AX & DX). pose proof (linked_data _ _ Honest _ _ _ Cache) as Data.
      unfold imported_data in Row. destruct (existsb _ _) eqn:E; [|discriminate].
      destruct Data as [RangeData _].
      apply (proj2 (ImageGetterRow.data_home files V i D _ _ _ _ _ _ _ _ _ After Cache ltac:(lia) ltac:(lia))).
    + destruct (ImageGetterRow.data_home files V i D _ _ _ _ _ _ _ _ _ State Cache Left Right) as [Pub Root].
      eapply Pair; [exact Lookup|right; exists g; auto|exact Root].
Qed.
End Image.
