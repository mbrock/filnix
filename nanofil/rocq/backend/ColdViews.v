(** The provider can name private data differently from the caller.
    We transfer the caller's heap and roots to the provider's view
    for each helper call and recover them when the helper returns. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Dominance.
From Backend Require Plan Regs.
From Backend Require Import SelectFootprint Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode Amd64File Amd64Checks
  Amd64NativeHeap Amd64GetterLayout Amd64GetterCache Amd64GetterCold Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectRuntime SelectRetained SelectPoll SelectGetter SelectHelper SelectStack
  Amd64AuditTransfer Amd64AuditRegisters SelectReturn SelectMapKeep SelectAuxGetter.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
From Stdlib Require Fin.
From Backend Require Import SelectCold SelectCrossEdge ImageViews FunctionImage FileCuts ImageCold.
From Backend Require ViewTransport ImageOrigin ColdOrigin.
Section Cold.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable D : footprint.
Variable i : id.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let s := call_machine c.
Variable j : id.
Let B := files j.
Let W := active_world V j D.
Local Open Scope Z_scope.

Local Abbreviation F k := (active_world V k D).
Lemma rows a b K m ro v : cache_state (F a) K m ro v -> cache_state (F b) K m ro v.
Proof.
  intros Old n g flag E. destruct (ViewTransport.row V D b a _ _ E) as [k Row]. exact (Old k _ _ Row).
Qed.
Lemma apart a b K m arr v : protected_apart (F a) s K m arr v -> protected_apart (F b) s K m arr v.
Proof. intros Old x X. exact (Old x (ViewTransport.protect V D b a _ _ _ _ _ _ X)). Qed.
Lemma shadow a b K m arr v : shadow_rules (F a) s K m arr v -> shadow_rules (F b) s K m arr v.
Proof.
  intros (Data & Fn & Opaque & Auth & Apart). split.
  2: { split; [exact Fn|]. split; [exact Opaque|]. split; [exact Auth|]. intros x X Y. exact (Apart x X (ViewTransport.protect V D b a _ _ _ _ _ _ Y)). }
  intros lw h flag R. destruct (Data lw h flag R) as [Free Live].
  split; [exact Free|]. intro Eq. destruct (Live Eq) as [Read [Away Rest]].
  split; [exact Read|]. split; [|exact Rest]. intros x Range X. exact (Away x Range (ViewTransport.protect V D b a _ _ _ _ _ _ X)).
Qed.
Lemma storage name v t : In name [begin_name;end_name;relocator] ->
  borrowed_storage W c name v t -> borrowed_storage w c name v t.
Proof.
  intros Names (Map & Stack & Locks & Same & Meta & [Frame Aux] & Limit & Effect).
  assert (Hole : hole_at w name v = hole_at W name v) by (destruct Names as [<-|[<-|[<-|[]]]]; reflexivity).
  split; [exact Map|]. split; [destruct Names as [<-|[<-|[<-|[]]]]; exact Stack|]. split; [exact Locks|]. split; [exact Same|]. split.
  - intros x X. exact (Meta x (ViewTransport.meta V D i j x X)).
  - split.
    + split.
      * intros o p r Link Low. destruct (Frame _ _ _ Link Low) as (X & Y & C).
        split; [exact X|]. split; [now rewrite Hole|]. intro R. exact (C (ViewTransport.origin V D i j _ _ R)).
      * intros p o Link Low R. exact (Aux _ _ Link Low (ViewTransport.origin V D i j _ _ R)).
    + split; [exact Limit|]. unfold cache_effect in *.
      assert (SameEffect : may_publish w name = may_publish W name) by (destruct Names as [<-|[<-|[<-|[]]]]; reflexivity).
      rewrite SameEffect. destruct (may_publish W name).
      2: { intros n g flag E. destruct (ViewTransport.row V D i j _ _ E) as [k Row]. exact (Effect k _ _ Row). }
      intros K m ro arr H H' Data Heap Space Shadow.
        destruct (Effect _ _ _ _ H H' (rows i j _ _ _ _ Data) Heap (apart i j _ _ _ _ Space) (shadow i j _ _ _ _ Shadow))
          as (K' & ro' & arr' & More & Handles & Data' & Dead & Shadow' & Heap' & Space' & Sep & Back).
        exists (K' : tracked),ro',arr'. split; [exact More|]. split; [exact Handles|]. split; [exact (rows j i _ _ _ _ Data')|]. split; [exact Dead|].
        split; [exact (shadow j i _ _ _ _ Shadow')|]. split; [exact Heap'|]. split; [exact (apart j i _ _ _ _ Space')|]. now split.
Qed.

Hypothesis Ready : ColdOrigin.preservation_and_separation w (program A) c.
Hypothesis H : honest W (rt B).
Lemma held name v t K m ro arr K' ro' arr' :
  checked_input W name v -> borrows W (ImageOrigin.lender c) name v -> call_helper (rt B) name v = Some t ->
  borrowed_storage w c name v t -> helper_prefix c v -> metadata_kept w s v ->
  holds D w c m v K ro arr ->
  (separated D K m arr v -> separated D K' m arr' t) ->
  (forall b, hidden D b -> K' b -> K b) ->
  (forall lw cap, metadata_kept w v t -> home_lower w K m ro v lw cap -> home_lower w K' m ro' t lw cap) ->
  holds D w c m t K' ro' arr'.
Proof.
  intros Valid Loan Call (_ & _ & _ & _ & Meta & Frames & _) (SP & NZ & Low & ls & Prefix) Initial Held Space Back Move.
  pose proof (proj1 Ready) as Facts.
  apply (held_change_by w (program A) c v t K m ro arr K' m ro' arr' Facts Held);
    [apply (registered_ok _ _ H _ _ _ _ Valid Loan Call)| | |exact Back|].
  - exact (proj2 Ready).
  - eapply helper_surviving_by; [exact Facts|exact (links_held _ _ _ _ _ _ _ _ Held)|eassumption..].
  - apply Space. exact (space_held _ _ _ _ _ _ _ _ Held).
  - intros lw cap. now apply Move.
Qed.

Lemma begin_return l v t K ro arrays : helper_prefix c v ->
  valid_call W begin_name v -> borrows W c begin_name v -> borrows W (ImageOrigin.lender c) begin_name v ->
  call_helper (rt B) begin_name v = Some t ->
  retained_on w (program A) c l v K ro arrays -> rooted w K v (passed v) (lc_mem l) -> top v <> 0 ->
  thread_call 0 (Some (top v + 8)) v t /\ word_at t (top v + 8) = passed v /\
  retained_on w (program A) c l t K ro arrays.
Proof.
  intros Prefix Valid Loan Physical Call State Roots Frame.
  destruct (start_ok _ _ H v t Valid Call) as (Conv & _ & Origin & Survive).
  pose proof (storage _ _ _ (or_introl eq_refl) (borrowed_ok _ _ H _ begin_name _ _ Valid Loan Call)) as Storage.
  pose proof Storage as (_ & _ & Locks & _ & Saved & _ & _ & Caches).
  pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  destruct State as [Hist Lock Apart Private Data Meta Shadows Initial Held Hidden].
  assert (Trace : rooted W K v (passed v) (lc_mem l)).
  { destruct Roots as (Auth & Marks & Seen). split; [exact Auth|]. split.
    - intros k id P. exact (ViewTransport.mark V D i j _ _ _ _ _ _ (Marks k id P)).
    - intros b obj InK Found. exact (ViewTransport.trace V D i j _ _ _ _ _ (Seen _ _ InK Found)). }
  destruct (Survive K _ _ _ Hist Trace Heap) as (Next & _ & _ & _ & Rules & Protect & Space & Stable).
  destruct (Locks Lock Apart) as [Lock' Apart'].
  split; [exact Conv|]. split; [exact (Origin Frame)|].
  constructor; [exact Next|exact Lock'|exact Apart'|exact (Stable c Loan Private)|
    exact (cache_unchanged _ _ _ _ _ _ Data Caches)| | |eapply keep_metadata; eassumption| |exact Hidden].
  - exact (apart j i _ _ _ _ (Protect c Loan (apart i j _ _ _ _ Meta))).
  - exact (shadow j i _ _ _ _ (Rules c Loan (shadow i j _ _ _ _ Shadows))).
  - apply (held begin_name v t K _ ro arrays K ro arrays Valid Physical Call Storage Prefix Initial Held (Space c Loan)); [auto|].
    intros lw cap Same Lower. eapply home_change; [exact Lower|reflexivity|auto|auto|auto|exact Same].
Qed.

(** A nested leaf getter can publish more roots during the batch. The
    caller keeps its original IR memory and learns the new shadow map. *)
Lemma batch_return l v t K ro arrays : helper_prefix c v ->
  valid_call W relocator v -> borrows W c relocator v -> borrows W (ImageOrigin.lender c) relocator v ->
  call_helper (rt B) relocator v = Some t -> retained_on w (program A) c l v K ro arrays ->
  rooted w K v (word_at v (top v+8)) (lc_mem l) ->
  thread_call 0 (Some (top v+8)) v t /\ word_at t (top v+8) = word_at v (top v+8) /\
  SelectRuntime.active (lock_state w (bytes t) (reg64_at v RDI)) =
    SelectRuntime.active (lock_state w (bytes v) (reg64_at v RDI)) /\
  exists K' ro' arr, growth (lc_mem l) K K' ro ro' /\ retained_on w (program A) c l t K' ro' arr.
Proof.
  intros Prefix Valid Loan Physical Call State (Auth & Marks & Seen).
  destruct (relocations_ok _ _ H v t Valid Call) as (Conv & Origin & Survive & _ & _ & _ & Active & _).
  split; [exact Conv|]. split; [exact Origin|]. split; [exact Active|].
  assert (Trace : rooted W K v (word_at v (top v+8)) (lc_mem l)).
  { split; [exact Auth|]. split.
    - intros k id P. exact (ViewTransport.mark V D i j _ _ _ _ _ _ (Marks k id P)).
    - intros b obj InK Found. exact (ViewTransport.trace V D i j _ _ _ _ _ (Seen _ _ InK Found)). }
  pose proof (storage relocator _ _ ltac:(simpl; auto) (borrowed_ok _ _ H _ relocator _ _ Valid Loan Call)) as Storage.
  pose proof Storage as (_ & _ & Preserve & _ & Saved & _ & _ & Effect).
  destruct (Survive K _ _ _ (history_at _ _ _ _ _ _ _ _ State) Trace (retained_heap _ _ _ _ _ _ _ _ State))
    as (Next & _ & _ & _ & _ & _ & _ & Stable).
  destruct State as [Hist Locks Apart Old Data Meta Shadows Initial Held Hidden].
  destruct (Preserve Locks Apart) as [Locks' Apart'].
  destruct (Effect _ _ _ _ Hist Next Data (Stable c Loan Old) Meta Shadows)
    as (K' & ro' & arr & More & Handles & Data' & Dead & Shadows' & New & Meta' & Space & StackOld).
  exists (K' : tracked),ro',arr. split; [exact (conj More (conj Handles (conj Dead StackOld)))|].
  constructor; try assumption; [eapply keep_metadata; eassumption|].
  apply (held relocator v t K _ ro arrays K' ro' arr Valid Physical Call Storage Prefix Initial Held Space).
  - intros b Bad NewB. destruct (Hidden b Bad) as [e Fnd]. exact (StackOld b _ NewB Fnd eq_refl).
  - intros lw cap Keep Lower. eapply home_change; [exact Lower|reflexivity|exact More|exact Handles|exact Dead|exact Keep].
Qed.

Lemma end_return l v t K ro arrays n g flag : helper_prefix c v ->
  valid_call W end_name v -> borrows W c end_name v -> borrows W (ImageOrigin.lender c) end_name v ->
  call_helper (rt B) end_name v = Some t ->
  retained_on w (program A) c l v K ro arrays -> data_cache w n = Some (g,flag) ->
  data_cache W n = Some (g,flag) -> SelectRuntime.active (lock_state w (bytes v) (reg64_at v RDI)) = [g] ->
  stack_word v 0 None (top v+8) ->
  thread_call 0 None v t /\ word_at t (top v+8) = word_at v (top v+8) /\
  lock_state w (bytes t) (reg64_at v RDI) = released /\ published t g /\
  exists K' ro' arrays', growth (lc_mem l) K K' ro ro' /\ retained_on w (program A) c l t K' ro' arrays' /\
    K' (global_id (payload_base g)) /\ ro' (global_id (payload_base g)) = flag.
Proof.
  intros Prefix Valid Loan Physical Call State Entry Provider Active Word.
  destruct (end_ok _ _ H v t Valid Call) as (Conv & _ & Same).
  destruct (end_branch _ _ _ _ g [] H Valid Call Active) as (Free & Hit & _).
  split; [exact Conv|]. split; [exact (proj1 (stack_kept _ _ _ _ (proj1 Conv) _ Word))|].
  split; [exact Free|]. split; [exact Hit|].
  pose proof (storage end_name _ _ (or_intror (or_introl eq_refl)) (borrowed_ok _ _ H _ end_name _ _ Valid Loan Call)) as Storage.
  pose proof Storage as (_ & _ & Preserve & _ & Saved & _ & _ & Effect).
  destruct (Same K _ _ _ (history_at _ _ _ _ _ _ _ _ State) (proj1 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ State))))) (retained_heap _ _ _ _ _ _ _ _ State))
    as (Next & _ & _ & _ & _ & _ & _ & Stable).
  destruct State as [Hist Locks Apart Old Data Meta Shadows Initial Held Hidden].
  destruct (Preserve Locks Apart) as [Locks' Apart'].
  destruct (Effect _ _ _ _ Hist Next Data (Stable c Loan Old) Meta Shadows)
    as (K' & ro' & arr & More & Handles & Data' & Dead & Shadows' & New & Meta' & Space & StackOld).
  exists (K' : tracked),ro',arr. split; [exact (conj More (conj Handles (conj Dead StackOld)))|]. split.
  - constructor; try assumption; [eapply keep_metadata; eassumption|].
    apply (held end_name v t K _ ro arrays K' ro' arr Valid Physical Call Storage Prefix Initial Held Space).
    + intros b Bad NewB. destruct (Hidden b Bad) as [e Fnd]. exact (StackOld b _ NewB Fnd eq_refl).
    + intros lw cap Keep Lower. eapply home_change; [exact Lower|reflexivity|exact More|exact Handles|exact Dead|exact Keep].
  - destruct Hit as (_ & _ & Left & Right). pose proof (payload_range _ _ _ _ _ H Provider).
    destruct (Data' _ _ _ Entry) as (_ & _ & Pair).
    destruct (Pair ltac:(lia) ltac:(lia)) as (_ & _ & Kept & RO & _). now split.
Qed.
End Cold.
