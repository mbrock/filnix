(** The variadic adapter copies the entire packet, including arguments
    that the function never names. We connect the words in the thread
    buffer to the [[snapshot]] that the IR builds on entry. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics Identity.
From Backend Require Import SelectRouting Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File Amd64NativeHeap
  Amd64Procedure Amd64ProcedureLoop Amd64Checks Located Gimso SelectFile SelectGetter SelectHelper
  SelectRep SelectHeap SelectFootprint SelectRuntime SelectRetained SelectInline SelectGenericSend.
From Backend Require SelectVariadicStep SelectBankGrow.
Import ListNotations.
Local Open Scope Z_scope.

(** Each argument has a payload and a [[lower]] in parallel arrays.
    An integer uses a zero lower, even when its payload looks like
    an address. *)
Lemma packet_words w c K m ro v args xs :
  reg64_at v RDI = tls (call_machine c) -> (List.length args <= 32)%nat ->
  packet_at c (home_lower w K m ro v) v 0 args xs ->
  List.length xs = List.length args /\ forallb snapshot_word xs = true /\
  forall i x, nth_error xs i = Some x -> packet_word K m ro v i x.
Proof.
  intros Thread Size Given.
  enough (All : forall start, 0 <= start -> start + Z.of_nat (List.length args) <= 32 ->
    packet_at c (home_lower w K m ro v) v start args xs ->
    List.length xs = List.length args /\ forallb snapshot_word xs = true /\
    forall i x, nth_error xs i = Some x -> exists k data aux,
      cell_at (call_machine c) v (start + Z.of_nat i) data aux /\ describes (home_lower w K m ro v) k x data aux).
  { destruct (All 0 ltac:(lia) ltac:(lia) Given) as (Len & Words & Cells).
    split; [exact Len|]. split; [exact Words|]. intros i x At.
    destruct (Cells i x At) as (k & data & aux & [Raw Low] & Desc).
    assert (Bound : (i < List.length xs)%nat) by (apply nth_error_Some; congruence).
    assert (Inline : (8 * Z.of_nat i <? 256) = true) by (apply Z.ltb_lt; lia).
    unfold packet_word,FileCall.packet_word,FileCall.packet. rewrite Thread,Inline. unfold offset in Raw,Low.
    rewrite Z.add_0_l,Z.add_assoc in Raw,Low. rewrite Raw,Low.
    destruct k,x; try contradiction; destruct Desc as [Payload Root]; split; try assumption;
      first [apply Root|exact (proj1 (home_evidence _ _ _ _ _ _ _ Root))]. }
  clear Given Size. revert xs. induction args as [|[k src] args IH]; intros [|x xs] start Lower Upper P;
    try contradiction.
  - split; [reflexivity|]. split; [reflexivity|]. intros [|i] y H; discriminate.
  - destruct P as [(data & aux & Cell & Desc) Tail]. cbn [List.length] in Upper.
    destruct (IH xs (start+1) ltac:(lia) ltac:(lia) Tail) as (Len & Words & More).
    split; [cbn; congruence|]. split.
    + cbn [forallb]. rewrite Words. destruct k,x; contradiction || reflexivity.
    + intros [|i] y H.
      * injection H as <-. rewrite Z.add_0_r. now exists k,data,aux.
      * rewrite Nat2Z.inj_succ. replace (start + Z.succ (Z.of_nat i)) with (start + 1 + Z.of_nat i) by lia.
        now apply More.
Qed.

Definition visible w K v m xs i := traced w K v (saved_origin v) m i \/ carried K v m xs i.
Definition small w (K : SelectFootprint.tracked) v m xs := Track (fun i => K i /\ visible w K v m xs i)
  (fun k i => handles K k i /\ promoted w K v m xs k i).

Lemma small_plain w K v m xs :
  let J := small w (plain K) v m xs in
  (forall b, J b <-> K b /\ visible w (plain K) v m xs b) /\
  (forall k i, handles J k i <-> False).
Proof. cbn. intuition. Qed.

Lemma packet_cut w K m ro v xs :
  authorized w (small w K v m xs) ->
  (forall i x, nth_error xs i = Some x -> packet_word K m ro v i x) ->
  let J := small w K v m xs in packet_roots w J v m xs /\
  forall i x, nth_error xs i = Some x -> packet_word J m ro v i x.
Proof.
  intros Auth Cells J. split.
  - assert (TraceJ : forall i, traced w K v (saved_origin v) m i -> traced w J v (saved_origin v) m i).
    { intros i Path. induction Path as [b Slot|b Aux|n g f Cache Pub|b r a d target Trace IH Keep F Pos Cap Found Live].
      * now apply direct.
      * now apply auxiliary.
      * eapply registered; eassumption.
      * eapply through_shadow; [exact IH|split; [exact Keep|now left]|exact F|exact Pos|exact Cap|exact Found|exact Live]. }
    assert (CarryJ : forall i, carried K v m xs i -> carried J v m xs i).
    { intros i Path. induction Path as [n p b At Cap Word|b r a d target Trace IH Keep F Pos Cap Found Live].
      * eapply packet_root; eassumption.
      * eapply packet_edge; [exact IH|split; [exact Keep|now right]|exact F|exact Pos|exact Cap|exact Found|exact Live]. }
    split; [exact Auth|]. split.
    + intros k i [_ [[Slot|[Aux|(b & obj & a & Path & Held & Rest)]]|[Cell|(b & obj & a & Path & Held & Rest)]]].
      * left. now left.
      * left. right. now left.
      * left. right. right. exists b,obj,a. split; [now apply TraceJ|]. split; [split; [exact Held|now left]|exact Rest].
      * right. now left.
      * right. right. exists b,obj,a. split; [now apply CarryJ|]. split; [split; [exact Held|now right]|exact Rest].
    + intros i obj [_ [Path|Path]] _; [left; now apply TraceJ|right; now apply CarryJ].
  - intros n x At. pose proof (Cells _ _ At) as C. destruct x as [|p|]; try exact C.
    destruct C as [Raw Lower]. split; [exact Raw|]. destruct Lower as [[[Nat [Null|(i & Cap & Keep)]]|Free]|[Fn|[Opaque|(k & i & Cap & Word & Keep)]]];
      [left; left; auto| |left; now right|right; now left|right; right; now left|].
    2: { right. right. right. exists k,i. split; [exact Cap|]. split; [exact Word|]. split; [exact Keep|].
         right. left. exists n,p. auto. }
    left. left. split; [exact Nat|]. right. exists i. split; [exact Cap|]. split; [exact Keep|]. right.
    eapply packet_root; [exact At|rewrite Cap; unfold object_cap; destruct (ro i); auto|].
    inversion Nat as [|d obj F]; unfold object_cap in *; [destruct (ro i); congruence|].
    assert (i = d) by (destruct (ro i), (ro d); congruence). subst d. symmetry. assumption.
Qed.

(** The helper returns null for an empty packet. Otherwise it returns
    both halves of a read-only pointer to a fresh object. The same
    base address witnesses the allocation in the IR. *)
Lemma promote_packet w K m ro arrays v t xs :
  let b := reg64_at t RAX in let next := SelectVariadicStep.promoted m xs b in
  reg64_at v RSI = 8 * Z.of_nat (List.length xs) -> forallb snapshot_word xs = true ->
  (forall i x, nth_error xs i = Some x -> packet_word K m ro v i x) -> packet_roots w K v m xs ->
  represents_memory w v m -> heap_on K m ro arrays v -> promote w v t ->
  thread_call 0 None v t /\ reg64_at t RDX = b /\ forallb snapshot_word xs = true /\
  (xs <> [] -> fresh m (SelectVariadicStep.packet_request xs) b) /\
  (xs <> [] -> b + req_extent (SelectVariadicStep.packet_request xs) <= 2^48) /\
  (xs <> [] -> spares K m (SelectVariadicStep.packet_request xs) b) /\ represents_memory w t next /\
  exists array, let loan := loans w "filc_promote_args_to_heap"%string v in
  match xs with
  | [] => b = 0 /\ keeps_heap w K loan v t m ro arrays K next ro arrays
  | _ => keeps_heap w K loan v t m ro arrays (grow K (new_id m b)) next
    (fun x => if oid_eqb x (new_id m b) then true else ro x) (fun x => if oid_eqb x (new_id m b) then array else arrays x)
  end.
Proof.
  intros b next Size Words Cells Roots Hist Heap [Call [Pair Effect]].
  split; [exact Call|]. split; [exact Pair|]. split; [exact Words|].
  fold b in Effect. rewrite Size in Effect.
  destruct xs as [|x xs].
  - change (b = 0 /\ unchanged w "filc_promote_args_to_heap"%string v t) in Effect.
    destruct Effect as [Zero Same]. destruct (Same _ _ _ _ Hist (proj1 Roots) Heap) as [History Kept].
    do 3 (split; [contradiction|]). split; [exact History|]. exists 0. now split.
  - assert (Nonzero : (8 * Z.of_nat (List.length (x::xs)) =? 0) = false) by (apply Z.eqb_neq; cbn [List.length]; lia).
    rewrite Nonzero in Effect. destruct (Effect _ _ _ _ _ Hist Heap eq_refl Cells Roots) as (Fresh & End & Safe & History & Kept).
    split; [intros; exact Fresh|]. split; [intros; exact End|]. split; [intros; exact Safe|]. now split.
Qed.

(** The adapter reaches the helper with the byte count in RSI. The
    inline packet cannot exceed the maximum allocation size. Exhaustion
    is the only stop that the runtime contract allows here. *)
Definition helper := "filc_promote_args_to_heap"%string.

(** Promotion adds a read-only region. Old pointers still name the
    same regions, including pointers whose lower the collector has
    redirected to the free singleton. *)
Definition extends (K : SelectFootprint.tracked) m (ro : oid -> bool) (more : SelectFootprint.tracked) next (flags : oid -> bool) :=
  (forall d, K d -> more d) /\ (forall k i, handles K k i -> handles more k i) /\
  forall d obj, object_region d (m_regions m) = Some obj ->
    K d \/ r_life obj = Freed -> object_region d (m_regions next) = Some obj /\ flags d = ro d.

Lemma old_home w K m ro more next flags v t lw cap :
  extends K m ro more next flags -> metadata_kept w v t ->
  home_lower w K m ro v lw cap -> home_lower w more next flags t lw cap.
Proof.
  intros (Grow & Handles & Old) Meta Root.
  pose proof (home_change w K K m m ro ro v t lw cap Root eq_refl ltac:(auto) ltac:(auto) ltac:(auto) Meta) as Here.
  destruct Here as [Data|[Function|[Opaque|(k & i & Cap & Word & Keep)]]]; [left|right; now left|right; right; now left|].
  2: { right. right. right. exists k,i. auto. }
  destruct Data as [([|d r Found] & Keep)|(d & r & Found & Life & End & Cap & Ne & Name & Header)].
  - left. split; [constructor|now left].
  - assert (Kd : K d) by (destruct Keep as [Bad|(i & E & Ki)]; unfold object_cap in *; [destruct (ro d); discriminate|destruct (ro d),(ro i); congruence]).
    destruct (Old _ _ Found (or_introl Kd)) as [At Flag]. left. split; [rewrite <- Flag; econstructor; exact At|].
    right. exists d. rewrite Flag. split; [reflexivity|now apply Grow].
  - destruct (Old _ _ Found (or_intror Life)) as [At Flag]. right. exists d,r. rewrite Flag. tauto.
Qed.

Lemma retain w md rt c l v t K ro arrays more next flags arr :
  let m := lc_mem l in ready w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  helper_prefix c v -> valid_call w helper v -> loans w helper v c -> call_helper rt helper v = Some t ->
  borrowed_storage w c helper v t -> represents_memory w t next -> extends K m ro more next flags ->
  (forall d e, object_region d (m_regions m) = Some (mkRegion d e Stack Live) ->
    object_region d (m_regions next) = Some (mkRegion d e Stack Live) /\ (more d -> K d)) ->
  keeps_heap w K (loans w helper v) v t m ro arrays more next flags arr ->
  forall cfg, lc_mem cfg = next -> retained_on w md c cfg t more flags arr.
Proof.
  intros m R H [_ Lock Apart Heap Cache Protect Rules Meta Held Hidden] Prefix Valid Loan Run
    (_ & _ & Locks & _ & Saved & _ & _ & Caches) History Extension Stacks (_ & _ & _ & Shadow & Safe & Space & Private) cfg Eq.
  destruct (Locks Lock Apart) as [Lock' Apart']. constructor; try assumption; try rewrite Eq.
  - exact History.
  - exact (Private c Loan Heap).
  - pose proof (cache_unchanged _ _ _ _ v t Cache Caches) as Old.
    intros n g flag Row a b. destruct (Old _ _ _ Row) as (A & B & Hit).
    split; [exact A|]. split; [exact B|]. intros X Y.
    destruct (Hit X Y) as (Addr & Lower & Keep & Flag & obj & Found & Kind & Life).
    destruct (proj2 (proj2 Extension) _ _ Found (or_introl Keep)) as [At Same]. unfold b. rewrite Same. split; [exact Addr|].
    split; [exact Lower|]. split; [now apply Extension|]. split; [exact Flag|]. exists obj. tauto.
  - exact (Safe c Loan Protect).
  - exact (Shadow c Loan Rules).
  - eapply keep_metadata; eassumption.
  - eapply held_helper with (name:=helper); [exact R|exact H|exact Valid|exact Loan|exact Run|exact Prefix|exact Meta|exact Held|apply (Space c Loan)| |].
    + intros d D. destruct (Hidden d D) as [e F]. exact (proj2 (Stacks d e F)).
    + intros lw tag. now apply old_home.
  - intros d D. destruct (Hidden d D) as [e F]. exists e. exact (proj1 (Stacks d e F)).
Qed.

Theorem call {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc v args xs K ro arrays :
  let s := call_machine c in let m := lc_mem l in let run := run_by mode FileCall.owned result ge lo cut rep c in
  ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ services mode w md c ->
  reaches mode c pc v -> nth_error code pc = Some (ins0 "call" [plt helper]) ->
  limit s - 1072 <= stack v <= stack s -> stack v mod 16 = 0 ->
  reg64_at v RDI = tls s -> reg64_at v RSI = 8 * Z.of_nat (List.length args) ->
  (List.length args <= 32)%nat -> packet_at c (home_lower w K m ro v) v 0 args xs ->
  retained_on w md c l v (small w K v m xs) ro arrays -> helper_prefix c v -> Runtime.freed_empty (m_regions m) ->
  (forall t (more : tracked) flags arr, let b := reg64_at t RAX in let next := SelectVariadicStep.promoted m xs b in
    (stable w -> forall p n, fst (local_space w) <= p -> SelectLocalSpace.room (p,snd (local_space w)) m n -> SelectLocalSpace.room (p,snd (local_space w)) next n) -> borrowed_storage w c helper v t -> thread_call 0 None v t -> reg64_at t RDX = b ->
    forallb snapshot_word xs = true -> (xs <> [] -> fresh m (SelectVariadicStep.packet_request xs) b) ->
    (xs <> [] -> b + req_extent (SelectVariadicStep.packet_request xs) <= 2^48) ->
    (xs = [] -> b = 0) -> (xs <> [] -> more (new_id m b) /\ flags (new_id m b) = true) ->
    extends (small w K v m xs) m ro more next flags ->
    (forall d e, object_region d (m_regions m) = Some (mkRegion d e Stack Live) -> more d -> small w K v m xs d) ->
    (forall cfg, lc_mem cfg = next -> retained_on w md c cfg t more flags arr) ->
    reaches mode c (S pc) t -> exists cfg, lreachable ge lo l cfg /\ run (cut (S pc)) cfg (S pc) t) ->
  run false l pc v.
Proof.
  intros s m run R H Built Sites Reach Line Range Align Thread Size Count Packet State Prefix Empty Next.
  pose proof (history_at _ _ _ _ _ _ _ _ State) as History. pose proof (locks_at _ _ _ _ _ _ _ _ State) as Lock.
  pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  eapply (helper_line_by w md a mode ge lo cut rep c l pc v helper);
    [exact R|exact H|exact Built|exact Sites|exact Reach|exact Line|reflexivity|discriminate| | |exact History|exact Lock|intros Bad; discriminate| |].
  - unfold helper,reporter; simpl; intuition discriminate.
  - split; [exact Range|]. split; [exact Align|]. split; [now left|]. right. right. unfold helper,site_helpers. simpl. tauto.
  - intros why [->|[_ Large]]; [now left|]. unfold max_allocation_size in Large. lia.
  - intros t Valid Loan Run Storage At.
    destruct (packet_words _ _ _ _ _ _ _ _ Thread Count Packet) as (Len & W & Cells).
    destruct (shadows_at _ _ _ _ _ _ _ _ State) as (_ & _ & _ & Auth & _).
    destruct (packet_cut w _ _ _ _ _ Auth Cells) as [Roots Narrow]. rewrite <- Len in Size.
    set (J := small w K v m xs) in *.
    assert (Space : stable w -> forall p n, fst (local_space w) <= p -> SelectLocalSpace.room (p,snd (local_space w)) m n ->
      SelectLocalSpace.room (p,snd (local_space w)) (SelectVariadicStep.promoted m xs (reg64_at t RAX)) n).
    { intros Stable p n Start Room.
      exact (SelectBankGrow.promote_room w J m ro arrays v t xs _ _ n Stable Start eq_refl Room Empty Size W Narrow Roots History Heap (promote_ok _ _ H _ _ Valid Run)). }
    destruct (promote_packet w J m ro arrays v t xs Size W Narrow Roots History Heap (promote_ok _ _ H _ _ Valid Run))
      as (Call & Pair & Words & Fresh & End & Safe & Hist & array & Kept).
    pose proof (retain w md rt c l v t J ro arrays) as Keep.
    destruct xs as [|x xs].
    + destruct Kept as [Zero Same]. assert (Ext : extends J m ro J m ro) by (split; auto).
      exact (Next t J ro arrays Space Storage Call Pair Words Fresh End (fun _ => Zero) ltac:(contradiction) Ext (fun _ _ _ X => X)
        (Keep _ _ _ _ R H State Prefix Valid Loan Run Storage Hist Ext (fun _ _ F => conj F (fun X => X)) Same) At).
    + set (b := reg64_at t RAX) in *. set (more := grow J (new_id m b)).
      set (flags := fun d => if oid_eqb d (new_id m b) then true else ro d). set (arr := fun d => if oid_eqb d (new_id m b) then array else arrays d).
      assert (Ext : extends J m ro more (SelectVariadicStep.promoted m (x::xs) b) flags).
      { split; [intros; now left|]. split; [intros; assumption|]. intros d obj Found Protected.
        destruct (spared_region _ _ _ _ _ _ (Safe ltac:(discriminate)) Found Protected) as [At' Diff].
        unfold SelectVariadicStep.promoted,flags. rewrite snapshot_values_regions, Diff. auto. }
      refine (Next t more flags arr Space Storage Call Pair Words Fresh End ltac:(discriminate) _ Ext _
        (Keep _ _ _ _ R H State Prefix Valid Loan Run Storage Hist Ext _ Kept) At).
      * intro. split; [now right|unfold flags; now rewrite oid_eqb_refl].
      * intros d e F [Old|Eq]; [exact Old|]. subst d. now rewrite unused_id in F.
      * intros d e F. split.
        -- unfold SelectVariadicStep.promoted. rewrite snapshot_values_regions, (lookup_old _ _ _ _ _ F). reflexivity.
        -- intros [Old|Eq]; [exact Old|]. subst d. now rewrite unused_id in F.
Qed.
