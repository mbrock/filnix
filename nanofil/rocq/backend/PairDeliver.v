(** The helper returns nine for every admitted argument and leaves memory
    alone. The logical call writes a return address below the caller's
    stack. Neither the helper nor the collector needs to read that word. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64ProcedureLoop Amd64File Gimso SelectRep SelectRuntime SelectStack SelectRetained
  SelectContext SelectFramed SelectFramedSafety SelectImport SelectMap SelectMapKeep
  SelectFootprint ImageViews SelectCrossEdge DeliveryDesign.
From Backend Require SelectNine LibraryMixed SelectMapStack DirectGrants LibraryChoice LockHeap LockHelpers.
From Backend Require Import PairFiles PairLinks.
Import ListNotations.
Local Open Scope Z_scope.

Lemma base_frame input : DirectGrants.frame first input -> limit input = 131072 /\ tls input = 128 /\ 98312 <= stack input <= 131400.
Proof. intros [->|(L & T & R & _)]; [vm_compute; easy|]. change (98312 <= stack input < 131400) in R. split; [exact L|]. split; [exact T|lia]. Qed.
Section Return.
Variable shared : SelectRuntime.world.
Hypothesis Below : forall x, metadata shared x -> x < 81904.
Hypothesis NoCache : forall n, data_cache shared n = None.
Hypothesis Unlocked : forall bs p, lock_state shared bs p = released.
Hypothesis NoHandles : forall k id, ~ issued shared k id.
Hypothesis History : forall s t m, represents_memory shared s m -> mapped t = mapped s ->
  (forall x, x < 81904 -> bytes t x = bytes s x) -> m_regions m = [] /\ represents_memory shared t m.

Lemma pop u k : let s := push_address u k in stack s < 131400 ->
  stack (nine u) = stack s + 8 /\ forall x, x < stack s \/ stack s + 8 <= x -> bytes (nine u) x = bytes s x.
Proof.
  intros s Hi. assert (Sp : stack s = wrap S64 (stack u - 8)).
  { unfold s,stack,push_address. rewrite get_set_reg_same by easy. apply wrap_wrap. }
  split.
  - change (stack u = stack s + 8). transitivity (wrap S64 (stack s + 8)).
    + rewrite Sp,wrap_add_l,Z.sub_add. symmetry. apply wrap_small,get_reg_range.
    + apply wrap_small. pose proof (get_reg_range S64 RSP s). unfold stack in *.
      change (size_modulus S64) with 18446744073709551616. lia.
  - intros x Range. rewrite Sp in Range. symmetry. apply write_bytes_outside. exact Range.
Qed.

Lemma deliver b xs m k u F thread D : let c := invoke b xs m u k in let s := call_machine c in
  fn_ret (callee b) = RClass Syntax.W -> tls s = 128 -> continuation F = k -> 81904 <= stack s < 131400 ->
  valid_context shared F c -> entered F shared c -> registered_at shared thread c F D ->
  LibraryOffer.delivery F (rebind shared D) c k (nine u) (Ret (WInt 9)) m.
Proof.
  intros c s Ret Base Cont Hi' (Links & _ & _ & ((ls & End) & Frames) & Words & _)
    (Pc & Low & Align & Back & _ & Limit & TLS & Hi & Heap & Released & _)
    ((Bound & Number & _ & Roots & _ & Hide & _) & _ & _ & _ & Pins & HandlePins).
  change (limit s - stack_slack + 8 <= stack s) in Low.
  change (stack s mod 16 = 8) in Align.
  change (limit s = limit (outer F)) in Limit. change (tls s = tls (outer F)) in TLS.
  assert (T0 : tls (outer F) = 128) by congruence. rewrite T0 in TLS.
  destruct Hi' as [Height Hi'].
  set (t := nine u).
  destruct (pop u k Hi') as [SP Bytes].
  change (stack t = stack s + 8) in SP.
  change (forall x, x < stack s \/ stack s + 8 <= x -> bytes t x = bytes s x) in Bytes.
  assert (Meta : metadata_kept shared s t).
  { intros x X. split; [apply Bytes; pose proof (Below x X); lia|reflexivity]. }
  assert (High : forall x, stack s + 8 <= x -> word_at t x = word_at s x).
  { intros x X. apply read_at_agree. intros i I. apply Bytes. lia. }
  assert (T : word_at t 128 = limit s).
  { unfold limit. rewrite TLS. apply read_at_agree. intros i I. cbn in I. apply Bytes. lia. }
  set (h := top_link (outer F) s). set (a := word_at s (h+8)).
  assert (Head : top_link (outer F) t = h).
  { unfold h,top_link. rewrite T0. change (word_at t 144 = word_at s 144).
    apply read_at_agree. intros i I. cbn in I. apply Bytes. lia. }
  assert (H : top s = h) by (change (top_link s s = h); unfold h,top_link; now rewrite T0,TLS).
  assert (Floor : forall p o, frame_chain s h a p o -> stack s + 8 <= p)
    by (intros p o Path; exact (proj1 (Frames p o Path))).
  assert (Origin : h <> 0 -> word_at t (h+8) = a).
  { intros NZ. apply High. pose proof (Floor _ _ (current _ _ _ NZ)). lia. }
  destruct (same_chain s t h a ls End) as [Chain Lift].
  { intros p o Path. pose proof (Floor _ _ Path). split; [apply High|intros; apply High]; lia. }
  assert (Lift' : forall p o, frame_chain t h (word_at t (h+8)) p o -> frame_chain s h a p o).
  { intros p o Path. apply Lift. rewrite <- Origin; [exact Path|induction Path; assumption]. }
  exists (kept F),(readonly F),(arrays F). split; [now symmetry|]. split.
  { split; [now rewrite <- Cont|]. split; [rewrite SP; symmetry; apply wrap_small; change (size_modulus S64) with 18446744073709551616; lia|].
    split; [reflexivity|]. split; [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity|].
    change (top_link s t = top_link s s). unfold top_link. rewrite TLS. unfold h,top_link in Head. rewrite T0 in Head. exact Head. }
  split.
  { intros p o Path. change (frame_chain t (top s) (word_at t (top s+8)) p o) in Path.
    rewrite H in Path. apply Lift' in Path. pose proof (Floor _ _ Path) as P.
    destruct (Links p o ltac:(change (frame_chain s (top s) (word_at s (top s+8)) p o); now rewrite H)) as (A & B & C & E & G).
    change (listed shared o (word_at s o)) in C.
    split; [exact A|]. split; [exact B|]. split.
    - change (listed shared o (word_at t o)). now rewrite (proj1 (counts_kept _ _ _ _ Meta C)).
    - split; [exact E|]. rewrite High by lia. exact G. }
  split.
  { unfold words_on,FileCall.returned_words. cbn [c invoke call_function]. rewrite Ret. repeat split. }
  destruct Heap as [Hist Locks Caches Storage Published Apart Shadows Metadata].
  destruct Shadows as (_ & _ & _ & Authorized & _).
  pose proof (fun k id h => NoHandles k id (Authorized k id h)) as NoneIssued.
  destruct (History s t m Hist eq_refl ltac:(intros x X; apply Bytes; lia)) as [Region Keep].
  assert (Lock : lock_state shared (bytes t) (tls (outer F)) = released) by apply Unlocked.
  split.
  { constructor.
    - exact Keep.
    - change (coherent t (lock_state shared (bytes t) (tls (outer F)))). rewrite Lock. apply LockHelpers.clean.
    - change (caches_apart (outer F) (lock_state shared (bytes t) (tls (outer F)))). rewrite Lock. intros g Bad. contradiction.
    - intros v Map Change. constructor; try solve [intros b0 r K A; rewrite Region in A; discriminate].
      + intros b0 r d e K J A. rewrite Region in A. discriminate.
      + intros b0 a0 q K (obj & A & _). rewrite Region in A. discriminate.
      + intros kind id Held. contradiction (NoneIssued kind id Held).
      + intros kind id kind' id' Held. contradiction (NoneIssued kind id Held).
      + intros x (kind & id & Held & _). contradiction (NoneIssued kind id Held).
    - change (cache_state shared (kept F) m (readonly F) t). intros n g flag Cache. rewrite NoCache in Cache. discriminate.
    - intros x X b0 r K A. rewrite Region in A. discriminate.
    - split; [intros lw b0 flag|split; [intros lw n|split; [intros lw n|]]].
      1,2,3: intros (i & r & a0 & _ & A & _); rewrite Region in A; discriminate.
      split; [exact Authorized|]. intros x (kind & id & Held & _). contradiction (NoneIssued kind id Held).
    - intros x X. split; [rewrite (proj1 (Meta x X)); exact (proj1 (Metadata x X))|exact (proj2 (Metadata x X))]. }
  split; [exact Lock|]. split; [exact Back|]. split; [rewrite T0; exact (eq_trans T Limit)|].
  split.
  { split; [|split; [intros id Word j obj Eq Live At; split; [exact Live|now exists obj]|intros kind i _ Held; exact Held]].
    change (all_slots shared (kept F) m t (tls (outer F)) (stack t) (top_link (outer F) t)
      (word_at t (top_link (outer F) t+8))). rewrite Head,SP.
    split; [split; [now exists ls|]|].
    - intros p o Path. specialize (Frames p o (Lift' _ _ Path)).
      destruct Frames as (Lo & P & Q & Apart' & NZ & O & List & A & B & C & Size & Slots).
      destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Cnt).
      unfold frame_map. cbn zeta. rewrite Eq. unfold frame_apart_at,ordinary.
      rewrite (proj1 (Cnt 16 ltac:(auto))), (proj1 (Cnt 36 ltac:(auto))), (proj1 (Cnt 40 ltac:(auto))).
      exact (conj Lo (conj P (conj Q (conj Apart' (conj NZ (conj O (conj List (conj A (conj B (conj C (conj Size Slots))))))))))).
    - intros p o Path i I. apply Lift' in Path. pose proof (Floor _ _ Path).
      destruct (Frames p o Path) as (_ & _ & _ & _ & _ & _ & List & _).
      destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Cnt).
      unfold ordinary in I. rewrite Eq,(proj1 (Cnt 16 ltac:(auto))),(proj1 (Cnt 36 ltac:(auto))),(proj1 (Cnt 40 ltac:(auto))) in I.
      rewrite High by lia. eapply classified_more; [exact Meta| |intros k0 i0 h0; exact h0|exact (Words _ _ Path i I)].
      intros id obj Kept At. split; [exact Kept|now exists obj]. }
  constructor.
  - intros x X. split; [apply Bytes; right; exact (proj1 (proj1 (Bound x X)))|reflexivity].
  - intros p cap Root. rewrite High by (apply (proj1 (proj1 (Bound p (proj1 (Number p cap Root) p ltac:(lia)))))).
    exact (home_change shared _ _ _ _ _ _ s t _ _ (Roots p cap Root) eq_refl
      (fun _ Y => conj Y eq_refl) (fun _ _ Held => Held) (fun _ _ _ _ => eq_refl) Meta).
  - intros x X. split; [intros (kind & id & Held & _); contradiction (NoneIssued kind id Held)|].
    intros b0 r K A. rewrite Region in A. discriminate.
  - change (surviving s t). intros p o Path. unfold linked_frame,saved_origin in Path. rewrite H in Path.
    assert (NZ : h <> 0) by (induction Path; assumption).
    rewrite (proj2 (Z.eqb_neq _ _) NZ) in Path. pose proof (Floor _ _ Path) as P.
    split; [now apply High|]. split; [apply High; lia|]. intros q X. split; [|reflexivity].
    apply High. exact (storage_floor s (stack s+8) p o q (stack s+8) (Z.le_refl _) ltac:(lia) X).
  - intros id Pin. exact (proj2 (proj1 (Pins id) Pin)).
  - exact Hide.
  - intros kind id Pin. exact (proj2 (proj1 (HandlePins kind id) Pin)).
Qed.
End Return.
Theorem returning caller i origin how : DirectGrants.frame first (call_machine origin) ->
  per_entry (extra:=nil) (PairLinks.W caller) (SelectCrossEdge.addr (files i)) (env (files i)) (LibraryChoice.named library i (TAtom "inner")) (program (files i)) origin how.
Proof.
  intros Frame site b xs m k u F thread D ((r & Found & _ & Key & _ & Ret & _) & _ & _ & _ & _ & _ & Result & _ & Cont & _ & _ & Valid & Enter & Prov) c Reg.
  unfold LibraryChoice.named,library in Found. destruct (term_eqb (site_name site) (TAtom "inner")) eqn:E; [|discriminate].
  apply term_eqb_eq in E.
  injection Found as <-. rewrite E in Key. change (RClass Syntax.W = fn_ret (callee b)) in Ret.
  unfold DeliveryDesign.answer. rewrite Key. change (receive (extra:=nil) (PairLinks.W caller) (env (files i)) site xs m F D c k (nine u)).
  exists (Semantics.Ret (WInt 9)),m. split.
  - destruct Prov as [(_ & _ & Base & _ & Smaller & _) _].
    destruct (base_frame _ Frame) as (Lim & Tls & Height).
    pose proof Enter as (_ & Low & _ & _ & _ & Limit & TLS & _).
    rewrite Base in Limit,TLS. rewrite Lim in Limit. unfold stack_slack in Low.
    refine (deliver (PairLinks.W caller) (fun x X => proj2 (PairLinks.meta caller x X)) (fun _ => eq_refl) (fun _ _ => eq_refl)
      (fun _ _ h => h) _ b xs m k u F thread D (eq_sym Ret) (eq_trans TLS Tls) Cont _ Valid Enter Reg).
    + intros s t m' [Region Keep] Map Bytes. split; [exact Region|]. split; [exact Region|].
      intros x X. rewrite Bytes by (unfold fixed in X; lia). rewrite Map. now apply Keep.
    + split; [rewrite Limit in Low; lia|exact (Z.lt_le_trans _ _ _ Smaller (proj2 Height))].
  - apply SelectNine.effect_nine; [|congruence].
    destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canon & _). exact Canon.
Qed.
