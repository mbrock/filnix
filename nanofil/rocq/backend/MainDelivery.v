(** The logging function returns no C value, but its caller must still recover
    the return address and the pointers it saved. We follow the helper back
    to the caller and check the memory that the caller keeps across the call. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64ProcedureLoop Amd64File Gimso SelectRep SelectRuntime SelectStack SelectRetained
  SelectContext SelectFramed SelectFramedSafety SelectImport SelectMap SelectMapKeep
  SelectCrossRun SelectCrossImage SelectCrossCut LibraryPolarity SelectFootprint ImageViews SelectCrossEdge DeliveryDesign.
From Backend Require SelectNine LibraryMixed SelectMapStack DirectGrants LibraryChoice LockHeap LockHelpers.
From Backend Require Import SelectGenericSend SelectIndirectLink SelectLibrary OpenIR.
From Backend Require BufferedOrigin LibraryGeneric SelectRebind.
From Backend Require Import MainFiles MainReplay MainSpace MainTables MainLaws.
Import ListNotations.
Local Open Scope Z_scope.

Lemma base_frame input : DirectGrants.frame first input -> limit input = 131072 /\ tls input = 128 /\ 98312 <= stack input <= 132424.
Proof. intros [->|(L & T & R & _)]; [vm_compute; easy|]. change (98312 <= stack input < 132424) in R. split; [exact L|]. split; [exact T|lia]. Qed.
Section Return.
Variable caller : footprint.
Local Abbreviation shared := (active_world V MainFiles.root caller).

Lemma pop u k : let s := push_address u k in stack s < 132424 -> tls s = 128 ->
  stack (empty_result u) = stack s + 8 /\ forall x, (x < stack s \/ stack s + 8 <= x) -> (x < 256 \/ 520 <= x) -> bytes (empty_result u) x = bytes s x.
Proof.
  intros s Hi TLS. assert (Sp : stack s = wrap S64 (stack u - 8)).
  { unfold s,stack,push_address. rewrite get_set_reg_same by easy. apply wrap_wrap. }
  split.
  - change (stack u = stack s + 8). transitivity (wrap S64 (stack s + 8)).
    + rewrite Sp,wrap_add_l,Z.sub_add. symmetry. apply wrap_small,get_reg_range.
    + apply wrap_small. pose proof (get_reg_range S64 RSP s). unfold stack in *.
      change (size_modulus S64) with 18446744073709551616. lia.
  - intros x Range Away. rewrite Sp in Range. change (get_reg S64 RDI u = 128) in TLS.
    unfold empty_result. cbn [set_reg set_bytes bytes]. rewrite TLS.
    unfold write_at. rewrite !write_bytes_outside by (cbn;lia). symmetry. apply write_bytes_outside. exact Range.
Qed.

Lemma deliver b xs m k u F thread D site : let c := invoke b xs m u k in let s := call_machine c in
  site_result site = CVoid ->
  fn_ret (callee b) = RVoid -> DirectGrants.frame first (outer F) -> continuation F = k -> stack s < stack (outer F) ->
  valid_context shared F c -> entered_generic F shared c [] -> registered_generic shared thread c F D ->
  library_delivery F (rebind shared D) c k (empty_result u) site RetVoid m.
Proof.
  intros c s Result Return Base Cont Hi' (Links & _ & _ & ((ls & End) & Frames) & Words & _)
    (Pc & Low & Align & Back & Limit & TLS & Hi & Heap & Released & _ & _ & _ & _ & _ & _ & _ & _ & PacketSize & Packet)
    ((Bound & Number & _ & Roots & Sep & Hide & _) & _ & _ & _ & Pins & HandlePins).
  change (limit s - stack_slack + 8 <= stack s) in Low.
  change (stack s mod 16 = 8) in Align.
  change (limit s = limit (outer F)) in Limit. change (tls s = tls (outer F)) in TLS.
  destruct (base_frame _ Base) as (L0 & T0 & Height). rewrite L0 in Limit. rewrite T0 in TLS. unfold stack_slack in Low.
  change (stack s < stack (outer F)) in Hi'. assert (Upper : stack s < 132424) by lia.
  set (t := empty_result u).
  destruct (pop u k Upper TLS) as [SP Bytes].
  change (stack t = stack s + 8) in SP.
  change (forall x, (x < stack s \/ stack s + 8 <= x) -> (x < 256 \/ 520 <= x) -> bytes t x = bytes s x) in Bytes.
  assert (Meta : metadata_kept shared s t).
  { intros x X. split; [apply Bytes; pose proof (MainTables.meta x X); lia|reflexivity]. }
  assert (High : forall x, stack s + 8 <= x -> word_at t x = word_at s x).
  { intros x X. apply read_at_agree. intros i I. apply Bytes; lia. }
  assert (T : word_at t 128 = limit s).
  { unfold limit. rewrite TLS. apply read_at_agree. intros i I. cbn in I. apply Bytes; lia. }
  set (h := top_link (outer F) s). set (a := word_at s (h+8)).
  assert (Head : top_link (outer F) t = h).
  { unfold h,top_link. rewrite T0. change (word_at t 144 = word_at s 144).
    apply read_at_agree. intros i I. cbn in I. apply Bytes; lia. }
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
  split; [reflexivity|]. split.
  { exists RetVoid. split; [rewrite Result;exact I|]. exists 0,0,CNone. split.
    - unfold cell_at. change (call_machine c) with s. rewrite TLS. unfold t,empty_result. cbn [set_reg set_bytes bytes].
      change (get_reg S64 RDI u = 128) in TLS. rewrite TLS.
      split; [rewrite read_write_at_apart by (left;vm_compute;easy)|]; rewrite read_write_at_same; reflexivity.
    - split; [left; left; split; [constructor|auto]|]. cbn [c invoke call_function]. rewrite Return,Result. repeat split. }
  destruct Heap as [Hist Locks Caches Storage Published Apart Shadows Metadata].
  change (history s m) in Hist.
  assert (Change : private_change (outer F) s t).
  { intros x X. unfold cc,cc_at,stack_slack in X. rewrite L0,T0 in X.
    assert (Gap : stack s+8 <= stack (outer F)).
    { assert (A : stack (outer F) mod 16 = 8) by (destruct Base as [->|(_ & _ & _ & A)];[reflexivity|exact A]).
        pose proof (Z.div_mod (stack s) 16 ltac:(lia)). pose proof (Z.div_mod (stack (outer F)) 16 ltac:(lia)). lia. }
    split; [apply Bytes; lia|reflexivity]. }
  pose proof (Storage s eq_refl ltac:(intros; now split)) as Real.
  pose proof (private_shadow _ _ _ _ _ _ _ Apart Change) as Same.
  assert (Lock : lock_state shared (bytes t) (tls (outer F)) = released) by reflexivity.
  split.
  { constructor.
    - apply (MainLaws.stable s t m Hist). intros x X. change (~ (98304 <= x < 132424 \/ 144 <= x < 152 \/ 256 <= x < 768)) in X.
      apply Change. unfold cc,cc_at,stack_slack. rewrite L0,T0. lia.
    - apply LockHelpers.clean.
    - intros g Bad. contradiction.
    - intros v Map Move. apply Storage; [exact Map|]. intros x X. split; [exact (eq_trans (proj1 (Move x X)) (proj1 (Change x X)))|exact (proj2 (Move x X))].
    - intros n g flag E. discriminate.
    - apply SelectRebind.apart_same. eapply protected_transport; [exact Apart|exact Real|reflexivity|reflexivity|exact Same].
    - apply SelectRebind.rules_same. eapply shadow_transport; [exact Shadows|exact Real|auto|auto|reflexivity|reflexivity|reflexivity|reflexivity|exact Same].
    - intros x X. split; [rewrite (proj1 (Meta x X)); exact (proj1 (Metadata x X))|exact (proj2 (Metadata x X))]. }
  split; [exact Lock|]. split; [exact Back|]. split; [rewrite T0,L0; exact (eq_trans T Limit)|].
  split.
  { split; [|split; [intros id Word j obj Eq Live At; split; [exact Live|now exists obj]|intros k0 i _ Held; exact Held]].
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
  split; [|unfold SelectRuntime.preserves; auto]. constructor.
  - intros x X. pose proof (proj1 (proj1 (Bound x X))) as B. change (stack s+8 <= x) in B. split; [apply Bytes; lia|reflexivity].
  - intros p cap Root. rewrite High by (apply (proj1 (proj1 (Bound p (proj1 (Number p cap Root) p ltac:(lia)))))).
    exact (home_change shared _ _ _ _ _ _ s t _ _ (Roots p cap Root) eq_refl
      (fun _ Y => conj Y eq_refl) (fun _ _ Held => Held) (fun _ _ _ _ => eq_refl) Meta).
  - intros x X. destruct (Sep x X) as [NoHandle Objects]. split; [exact NoHandle|].
    intros b0 r K A. destruct (Objects b0 r K A) as (L & N & Box). split; [exact L|]. split; [exact N|].
    intros a0 q B. apply (Box a0 q). eapply same_box; [reflexivity| |exact B]. intros obj At y Y. apply (Same b0 obj K At y). now left.
  - change (surviving s t). intros p o Path. unfold linked_frame,saved_origin in Path. rewrite H in Path.
    assert (NZ : h <> 0) by (induction Path; assumption).
    rewrite (proj2 (Z.eqb_neq _ _) NZ) in Path. pose proof (Floor _ _ Path) as P.
    split; [now apply High|]. split; [apply High; lia|]. intros q X. split; [|reflexivity].
    apply High. exact (storage_floor s (stack s+8) p o q (stack s+8) (Z.le_refl _) ltac:(lia) X).
  - intros id Pin. exact (proj2 (proj1 (Pins id) Pin)).
  - exact Hide.
  - intros k0 i Pin. exact (proj2 (proj1 (HandlePins k0 i) Pin)).
Qed.
End Return.
