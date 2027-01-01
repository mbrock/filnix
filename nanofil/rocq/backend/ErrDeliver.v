(** A library call can expose the private cell even when no stack slot names it. The reply restores the caller and brings the cell into the retained heap. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Checks Amd64NativeHeap Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64ProcedureLoop Amd64File Gimso SelectRep SelectRuntime SelectStack SelectRetained
  SelectContext SelectFramed SelectFramedSafety SelectImport SelectMap SelectMapKeep
  SelectCrossRun SelectCrossImage SelectCrossCut LibraryPolarity SelectFootprint ImageViews SelectCrossEdge DeliveryDesign.
From Backend Require SelectNine LibraryMixed SelectMapStack DirectGrants LibraryChoice LockHeap LockHelpers.
From Backend Require Import SelectGenericSend SelectIndirectLink SelectLibrary OpenIR.
From Backend Require BufferedOrigin LibraryGeneric SelectRebind.
From Backend Require EchoScalar.
From Backend Require Import ErrFiles ErrLinks.
Import ListNotations.
Local Open Scope Z_scope.

Lemma base_frame input : DirectGrants.frame first input -> limit input = 131072 /\ tls input = 128 /\ 98312 <= stack input <= 131400.
Proof. intros [->|(L & T & R & _)]; [vm_compute; easy|]. change (98312 <= stack input < 131400) in R. split; [exact L|]. split; [exact T|lia]. Qed.
Section Return.
From Backend Require ErrSlot ErrEffects ProviderReply ProviderPacket.
From Nanofil Require Import ExternalCalls.
From Stdlib Require Import Bool.
Local Abbreviation caller := empty_frame.
Local Abbreviation shared := (ErrLinks.W caller).

Lemma pop u k : let s := push_address u k in stack s < 131400 ->
  stack u = stack s + 8 /\ forall x, x < stack s \/ stack s + 8 <= x -> bytes u x = bytes s x.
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

Definition after (get:bool) m := if get then m else store_bytes m 112 4 13.
Definition result (get:bool) := Ret (if get then WPtr cell else WInt 0).
Definition kind (get:bool) := if get then P else Syntax.W.
Lemma effect_of ge site xs m : Abi.result_ret (site_result site) = RClass (kind false) ->
  object_region slot (m_regions m) = Some live -> LocatedMemory.canonical_memory m ->
  E_roots [cell] ge site xs m (result false) (after false m).
Proof.
  unfold E_roots. destruct (site_result site) as [|n k|ds]; try discriminate. intros R At Canon. injection R as ->.
  - exists [],m,[],[mkSpan cell 4],[],[WInt 0]. split; [constructor|].
    split; [intros s [<-|[]]; apply global_cap; now left|]. split; [intros b []|]. split.
    + split; [intros b r H; now exists r|]. split; [intros b r H; exists r; auto|].
      split; [|intro; now left]. intros a Outside. split; [|reflexivity].
      cbn [after store_bytes m_bytes]. destruct ((112 <=? a) && (a <? 112+4))%bool eqn:B; [|reflexivity].
      exfalso. apply Outside. left. exists (mkSpan cell 4). split; [now left|]. split.
      * split; [cbn; lia|]. exists slot,live. repeat split; [exact At|unfold access_res,cap_access_res; cbn [span_ptr span_size cell ptr_addr]; try rewrite At; reflexivity].
      * apply andb_true_iff in B as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi. exact (conj Lo Hi).
    + split; [apply LocatedMemory.store_bound; exact Canon|]. split; [repeat split; cbn; lia|].
      constructor; [exact I|constructor].
Qed.

Lemma deliver get ge b xs m k u F thread D site : let c := invoke b xs m u k in let s := call_machine c in
  Abi.result_ret (site_result site) = RClass (kind get) -> fn_ret (callee b) = RClass (kind get) ->
  DirectGrants.frame first (outer F) -> continuation F = k -> stack s < 131400 -> bytes u 96 = 128 ->
  valid_context shared F c -> entered_generic F shared c [] -> registered_generic shared thread c F D ->
  E_roots [cell] ge site xs m (result get) (after get m) /\
  library_delivery F (rebind shared D) c k (reply get u) site (result get) (after get m).
Proof.
  intros c s Result Return Base Cont Hi' LiveTag Valid Enter Reg.
  pose proof Enter as (_ & Low & Align & _ & Limit & TLS & _ & Heap & _ & _ & _ & _ & Canon & _).
  pose proof Reg as ((Bound & _ & _ & _ & Space & _ & StackOnly) & _).
  change (limit s - stack_slack + 8 <= stack s) in Low.
  change (stack s mod 16 = 8) in Align.
  change (limit s = limit (outer F)) in Limit. change (tls s = tls (outer F)) in TLS.
  destruct (base_frame _ Base) as (L0 & T0 & Height). rewrite L0 in Limit. rewrite T0 in TLS. unfold stack_slack in Low.
  change (stack s < 131400) in Hi'.
  set (t := reply get u). set (out := after get m).
  destruct (pop u k Hi') as [SP Old]. change (stack t = stack s + 8) in SP.
  change (forall x, x < stack s \/ stack s + 8 <= x -> bytes u x = bytes s x) in Old.
  assert (Bytes : forall x, (x < 112 \/ 116 <= x) -> (x < 256 \/ 520 <= x) ->
      x < stack s \/ stack s + 8 <= x -> bytes t x = bytes s x).
  { intros x X Y Z. unfold t,reply. cbn [set_reg set_bytes bytes]. unfold write_at.
    rewrite !write_bytes_outside by (cbn; lia). destruct get; [|rewrite write_bytes_outside by (cbn; lia)]; auto. }
  pose proof Heap as [Hist Locks Caches Storage Published Apart (_ & _ & Auth & _) Metadata].
  change (history s m) in Hist. pose proof Hist as [Region [Keep Agree]].
  pose proof (Storage s eq_refl ltac:(intros; now split)) as Real.
  rewrite Old in LiveTag by lia.
  assert (AtSlot : object_region slot (m_regions m) = Some live).
  { destruct (proj1 Region) as [[_ Bad]|[[Eq _]|[_ Bad]]]; try congruence. rewrite Eq. reflexivity. }
  assert (Regions : m_regions out = m_regions m) by (unfold out,after; destruct get; reflexivity).
  assert (Next : history t out).
  { split; [eapply ErrLinks.phase_move; [exact Region|exact Regions|intros; apply Bytes; lia|reflexivity]|].
    split; [intros x X; split; [rewrite Bytes by (unfold fixed in X; lia)|]; apply Keep; exact X|].
    intros x X. destruct (Agree x X) as (Eq & Aux & Atomic).
    unfold out,after,t,reply. cbn [set_reg set_bytes bytes]. unfold write_at.
    rewrite !write_bytes_outside by (cbn;lia). destruct get; split; try exact (conj Aux Atomic).
    - now rewrite Old by lia.
    - unfold write_bytes,store_bytes. cbn [m_bytes]. rewrite Old by lia. now rewrite Eq. }
  set (J := SelectFootprint.grow (kept F) slot).
  set (flag := fun i => if oid_eqb slot i then false else readonly F i).
  assert (Flags : forall i, kept F i -> flag i = readonly F i).
  { intros i B. unfold flag. destruct (oid_eqb slot i) eqn:Test; [|reflexivity].
    apply oid_eqb_eq in Test. subst i. symmetry.
    rewrite <- (readonly_flag _ _ _ _ (headers_on _ _ _ _ _ Real _ _ B AtSlot)).
    exact (readonly_flag _ _ _ _ (proj1 (ErrSlot.header _ _ _ Hist AtSlot))). }
  assert (Dead : forall i r, object_region i (m_regions m) = Some r -> r_life r = Freed -> flag i = readonly F i).
  { intros i r A B. unfold flag. destruct (oid_eqb slot i) eqn:Test; [|reflexivity].
    apply oid_eqb_eq in Test. subst i. rewrite AtSlot in A. injection A as <-. discriminate. }
  assert (GlobalAt : object_region (global_id 64) (m_regions m) = Some PublishedData.obj).
  { destruct (proj1 Region) as [[E _]|[[E _]|[E _]]]; rewrite E; reflexivity. }
  pose proof (ErrLinks.warm _ _ Hist) as (_ & _ & A0 & A1).
  pose proof (Published PublishedData.key (Cache 16 64) false eq_refl) as (_ & _ & Pub).
  destruct (Pub ltac:(change (word_at s 16 <> 0); change (word_at s 16 = 64) in A0; rewrite A0;discriminate) ltac:(change (word_at s 24 <> 0); change (word_at s 24 = 64) in A1; rewrite A1;discriminate)) as (_ & _ & KG & RG & _).
  assert (Before : history u m).
  { split; [eapply ErrLinks.phase_move; [exact Region|reflexivity|intros; apply Old; lia|reflexivity]|].
    split; [intros x X; rewrite Old by (unfold fixed in X; lia); apply Keep; exact X|].
    intros x X. rewrite Old by lia. apply Agree; exact X. }
  assert (Joined : heap_on J m flag (fun _ => 0) u).
  { eapply ErrSlot.rebuild; [exact Hist|exact Real|exact Before|exact Auth|reflexivity|intros; apply Old;lia|auto|reflexivity| |intros;repeat split|intros;now split|auto].
    symmetry. exact (ErrLinks.plain _ _ _ _ _ Hist Real _ _ KG GlobalAt). }
  assert (Step : ProviderReply.helper (outer F) J flag m u out t).
  { exists (set_bytes (if get then bytes u else write_at S32 (bytes u) 112 13) u).
    split; [reflexivity|]. split; [reflexivity|]. split.
    - intros x X. unfold cc,cc_at in X. rewrite T0 in X. split; [|reflexivity].
      unfold t,reply. cbn [set_reg set_bytes bytes]. unfold write_at. rewrite !write_bytes_outside by (cbn; lia). reflexivity.
    - destruct get; [left; now split|]. right. exists slot,live,112,S32,13.
      split; [now right|]. split; [reflexivity|]. split; [exact AtSlot|]. repeat split; vm_compute; easy. }
  set (base := mkFunctionCall (call_label first) (call_function first) [] m (outer F)).
  assert (Meta : metadata_kept shared s t).
  { intros x X. split; [apply Bytes; pose proof (ErrLinks.meta caller x X); lia|reflexivity]. }
  assert (T : word_at t 128 = limit s).
  { unfold limit. rewrite TLS. apply read_at_agree. intros i I. cbn in I. apply Bytes; lia. }
  set (h := top_link (outer F) s). set (a := word_at s (h+8)).
  assert (Head : top_link (outer F) t = h).
  { unfold h,top_link. rewrite T0. change (word_at t 144 = word_at s 144).
    apply read_at_agree. intros i I. cbn in I. apply Bytes; lia. }
  enough (Reply : ProviderPacket.reply shared F D c u t out
    (if get then ProviderPacket.pointer s t m cell else fun _ _ => cell_at s t 0 0 0)).
  { destruct get.
    - apply and_comm. exact (ProviderPacket.receive [cell] ge shared F D b xs m u k t site cell thread []
        (or_introl eq_refl) Result Return Cont Valid Enter Reg Reply).
    - split; [exact (effect_of ge site xs m Result AtSlot Canon)|].
      refine (ProviderPacket.deliver shared F D b xs m u k t out site (result false) thread [] Cont Valid Enter Reg _ Reply _).
      intros K ro Cell. exists (result false). split; [apply exact_space; reflexivity|].
      exists 0,0,CNone. split; [exact Cell|]. split; [left; left; split; [constructor|auto]|].
      split; [cbn [invoke call_function]; rewrite Return; repeat split|].
      destruct (site_result site) as [|n cl|ds]; try discriminate. injection Result as ->. reflexivity. }
  exists (fun i => i = slot),flag,(fun _ => 0). split.
  { assert (Cell : cell_at s t 0 (if get then 112 else 0) (if get then 112 else 0)).
    { unfold cell_at. rewrite TLS.
      unfold t,reply. cbn [set_reg set_bytes bytes].
      change (128 + SelectInline.offset false 0) with 256. change (128 + SelectInline.offset true 0) with 512.
      rewrite read_write_at_apart by (cbn;lia). rewrite !read_write_at_same. destruct get; now split. }
    destruct get; [|exact Cell]. split; [reflexivity|]. exists slot,live.
    split; [now right|]. split; [exact AtSlot|]. split; [reflexivity|]. now split. }
  split; [exact Flags|]. split; [exact Dead|]. split.
  { intros id _ Hid. destruct (StackOnly id Hid) as [e Eq]. destruct (ErrLinks.one _ _ _ _ Hist Eq) as [[_ Bad]|[_ [Bad|Bad]]]; discriminate. }
  split.
  { intros x X. split; [exact (proj1 (Space x X))|].
    intros b0 r K A. pose proof (ErrLinks.range _ _ _ _ Next A).
    assert (BX : stack s + 8 <= x) by exact (proj1 (proj1 (Bound x X))). split; [right; lia|].
    split; [intros [NZ _]|intros a0 q (o & _ & _ & NZ & _)]; contradiction NZ; reflexivity. }
  split.
  { exists base. split; [reflexivity|]. exact (ErrEffects.keep s u m m (kept F) (readonly F) (arrays F) J flag (fun _ => 0) (fun d => d = base)
      ltac:(intros d ->; exact (ErrEffects.clear_frame _ Base)) Before Auth Auth Joined). }
  split; [exact Step|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Next|]. split.
  { intros n g f E. destruct (published_entry _ _ _ E) as (-> & -> & ->).
      destruct (ErrLinks.warm _ _ Next) as (A & B & C & Pair). split; [exact A|]. split; [exact B|].
      intros _ _. split; [exact C|]. split; [exact Pair|]. split; [now left|]. split; [exact RG|].
      exists PublishedData.obj. split; [rewrite Regions; exact GlobalAt|now split].
  }
  split; [exact Meta|]. split; [intros x X; change (stack s + 8 <= x) in X; apply Bytes; lia|]. split; [exact SP|].
  split; [reflexivity|]. split; [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity|].
  split; [change (top_link s t = top_link s s); unfold top_link; rewrite TLS; unfold h,top_link in Head; now rewrite T0 in Head|].
  split; [rewrite T0,L0; exact (eq_trans T Limit)|reflexivity].
Qed.
End Return.
From Backend Require ErrRuntime.
From Backend Require Joint LinkedIR PrivateHeap LibraryWords LinkedRequests.
Local Open Scope string_scope.
Definition service (get:bool) := if get then TAtom "location" else TAtom "inner".
Definition key_of (get:bool) := if get then "getcell" else impl.
Definition spec_of (get:bool) := if get then LibraryMixed.Spec 0 8212 8211 (RClass P) []
  else LibraryMixed.Spec 0 8194 8193 (RClass Syntax.W) [].
Local Abbreviation requests := (LinkedRequests.required raw units V providers locate relocate library below).
Lemma headers : LibraryWords.check V library requests s = true.
Proof. vm_compute. reflexivity. Qed.
Lemma preserved : LibraryWords.preserved V library requests s.
Proof.
  intros base pc InList a At v m H. apply (ErrLinks.word v m a H).
  vm_compute in InList. destruct InList as [Eq|[Eq|[]]]; injection Eq as <- <-; lia.
Qed.
Theorem returning get i origin how : DirectGrants.frame first (call_machine origin) ->
  In (LinkedRequests.Generic (service get)) (requests i) ->
  Joint.buffered_generic_roots (extra:=[cell]) raw V providers library i empty_frame origin how (service get).
Proof.
  intros Frame Used r obj key Spec Lower Key. split.
  { exact (LibraryWords.header V library requests s headers preserved i _ Used r obj Spec Lower). }
  clear Used Lower obj.
  assert (R : r = spec_of get) by (destruct get; injection Spec; auto). subst r.
  assert (K : key = key_of get) by (destruct get; destruct (ErrRuntime.indices i) as [->| ->]; injection Key; auto).
  subst key.
  intros site b xs m p u F thread D (Row & _ & (f & block & Fn & Block & Call) & _ & _ & _ & _ & _ & _ & _ & Cont & _ & Valid & [(_ & _ & Base & _ & Smaller & _) _] & Enter & Reg).
  unfold LibraryGeneric.only in Row. destruct (term_eqb _ _) eqn:Name; [|discriminate]. injection Row as <-.
  apply term_eqb_eq in Name. rewrite Name in Call.
  assert (Shape : Abi.result_ret (site_result site) = RClass (kind get) /\ site_args site = []).
  { destruct get; destruct (ErrRuntime.indices i) as [->| ->]; destruct Fn as [Eq|[]]; injection Eq as <-; destruct Block as [<-|[]];
      repeat destruct Call as [E|Call]; try contradiction; try discriminate; injection E as A C; rewrite <- A,<- C; split; reflexivity. }
  destruct Shape as [Result Args]. rewrite Args in Enter.
  set (binding := LibraryGeneric.binding_for (env (files i)) (service get) (spec_of get) (key_of get)).
  assert (Run : call_helper (ErrFiles.rt i) (key_of get) u = serve get u) by (destruct get; reflexivity).
  unfold library_answer. cbn zeta. change (call_helper _ _ u) with (call_helper (ErrFiles.rt i) (key_of get) u).
  rewrite Run. unfold serve. destruct (Z.eqb (bytes u 96) 128) eqn:Tag.
  - apply Z.eqb_eq in Tag.
    destruct (deliver get (env (files i)) binding xs m _ u F thread D site Result ltac:(destruct get; reflexivity) ltac:(now rewrite Base) Cont
      (Z.lt_le_trans _ _ _ Smaller (proj2 (proj2 (proj2 (base_frame _ Frame))))) Tag Valid Enter Reg) as [Effect Delivered].
    exists (result get),(after get m). split; [exact Delivered|]. split; [exact Effect|].
    exact (LinkedIR.E_safe_boundary _ _ _ _ _ _ (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Effect)).
  - exists LibraryAbort. destruct get; now split.
Qed.
