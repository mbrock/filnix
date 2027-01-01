(** The caller receives a read-only pointer even though it supplied only an error number. *)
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
From Backend Require Import LitFiles LitLinks.
Import ListNotations.
Local Open Scope Z_scope.

Lemma base_frame input : DirectGrants.frame first input -> limit input = 131072 /\ tls input = 128 /\ 98312 <= stack input <= 131400.
Proof. intros [->|(L & T & R & _)]; [vm_compute; easy|]. change (98312 <= stack input < 131400) in R. split; [exact L|]. split; [exact T|lia]. Qed.
Section Return.
From Backend Require LitSlot LitEffects ProviderReply ProviderPacket.
From Backend Require PrivateHeap PrivateLiteral LitEntry.

From Nanofil Require Import ExternalCalls.
Example registered : PrivateHeap.registered [cell] (call_memory first).
Proof. intros p [<-|[]]. exists slot,live. split; [reflexivity|right; now split]. Qed.

Example checked : PrivateLiteral.checked [cell] world first.
Proof.
  split.
  - exact registered.
  - intros p b [<-|[]] Cap. injection Cap as <-. exists live. split.
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact (proj1 (LitSlot.header _ _ live LitEntry.initial_history eq_refl)).
    + intros v m Hist. change (history v m) in Hist. assert (At : object_region slot (m_regions m) = Some live) by (rewrite (proj1 (proj1 (proj1 Hist))); reflexivity).
      exact (conj At (conj eq_refl (conj eq_refl (proj1 (LitSlot.header _ _ _ Hist At))))).
Qed.
From Stdlib Require Import Bool.
Local Abbreviation caller := empty_frame.
Local Abbreviation shared := (LitLinks.W caller).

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

Lemma deliver b xs m k u F thread D args : let c := invoke b xs m u k in let s := call_machine c in
  DirectGrants.frame first (outer F) -> stack s < 131400 -> bytes u 96 = 128 ->
  entered_generic F shared c args -> registered_generic shared thread c F D ->
  ProviderPacket.reply shared F D c u (reply u) m (ProviderPacket.pointer s (reply u) m cell).
Proof.
  intros c s Base Hi' LiveTag
    (_ & Low & Align & _ & Limit & TLS & _ & Heap & _ & _ & _ & _ & Canon & _)
    ((Bound & _ & _ & _ & Space & _ & StackOnly) & _).
  change (limit s - stack_slack + 8 <= stack s) in Low.
  change (stack s mod 16 = 8) in Align.
  change (limit s = limit (outer F)) in Limit. change (tls s = tls (outer F)) in TLS.
  destruct (base_frame _ Base) as (L0 & T0 & Height). rewrite L0 in Limit. rewrite T0 in TLS. unfold stack_slack in Low.
  change (stack s < 131400) in Hi'.
  set (t := reply u). pose (out := m).
  destruct (pop u k Hi') as [SP Old]. change (stack t = stack s + 8) in SP.
  change (forall x, x < stack s \/ stack s + 8 <= x -> bytes u x = bytes s x) in Old.
  assert (Bytes : forall x, (x < 112 \/ 116 <= x) -> (x < 256 \/ 520 <= x) ->
      x < stack s \/ stack s + 8 <= x -> bytes t x = bytes s x).
  { intros x X Y Z. unfold t,reply. cbn [set_reg set_bytes bytes]. unfold write_at.
    rewrite !write_bytes_outside by (cbn; lia). auto. }
  destruct (PrivateLiteral.delivery [cell] LitFiles.world first (outer F) m s (kept F) (readonly F) (arrays F) cell slot checked (or_introl eq_refl) eq_refl Heap) as (r0 & _ & _ & ReadOnly).
  pose proof Heap as [Hist Locks Caches Storage Published Apart (_ & _ & Auth & _) Metadata].
  change (history s m) in Hist. pose proof Hist as [Region [Keep Agree]].
  pose proof (Storage s eq_refl ltac:(intros; now split)) as Real.
  rewrite Old in LiveTag by lia.
  assert (AtSlot : object_region slot (m_regions m) = Some live).
  { rewrite (proj1 (proj1 Region)). reflexivity. }
  assert (Regions : m_regions out = m_regions m) by (unfold out; reflexivity).
  assert (Next : history t out).
  { split; [eapply LitLinks.phase_move; [exact Region|exact Regions|intros; apply Bytes; lia|reflexivity]|].
    split; [intros x X; split; [rewrite Bytes by (unfold fixed in X; lia)|]; apply Keep; exact X|].
    intros x X. destruct (Agree x X) as (Eq & Aux & Atomic).
    unfold out,t,reply. cbn [set_reg set_bytes bytes]. unfold write_at.
    rewrite !write_bytes_outside by (cbn;lia). split; try exact (conj Aux Atomic).
    - now rewrite Old by lia. }
  set (J := SelectFootprint.grow (kept F) slot).
  set (flag := fun i => if oid_eqb slot i then true else readonly F i).
  assert (Flags : forall i, kept F i -> flag i = readonly F i).
  { intros i B. unfold flag. destruct (oid_eqb slot i) eqn:Test; [|reflexivity].
    apply oid_eqb_eq in Test. subst i. symmetry.
    exact (ReadOnly B). }
  assert (Dead : forall i r, object_region i (m_regions m) = Some r -> r_life r = Freed -> flag i = readonly F i).
  { intros i r A B. unfold flag. destruct (oid_eqb slot i) eqn:Test; [|reflexivity].
    apply oid_eqb_eq in Test. subst i. rewrite AtSlot in A. injection A as <-. discriminate. }
  assert (GlobalAt : object_region (global_id 64) (m_regions m) = Some PublishedData.obj).
  { rewrite (proj1 (proj1 Region)). reflexivity. }
  pose proof (LitLinks.warm _ _ Hist) as (_ & _ & A0 & A1).
  pose proof (Published PublishedData.key (Cache 16 64) false eq_refl) as (_ & _ & Pub).
  destruct (Pub ltac:(change (word_at s 16 <> 0); change (word_at s 16 = 64) in A0; rewrite A0;discriminate) ltac:(change (word_at s 24 <> 0); change (word_at s 24 = 64) in A1; rewrite A1;discriminate)) as (_ & _ & KG & RG & _).
  assert (Before : history u m).
  { split; [eapply LitLinks.phase_move; [exact Region|reflexivity|intros; apply Old; lia|reflexivity]|].
    split; [intros x X; rewrite Old by (unfold fixed in X; lia); apply Keep; exact X|].
    intros x X. rewrite Old by lia. apply Agree; exact X. }
  assert (Joined : heap_on J m flag (fun _ => 0) u).
  { eapply LitSlot.rebuild; [exact Hist|exact Real|exact Before|exact Auth|reflexivity|intros; apply Old;lia|auto|reflexivity| |intros;repeat split|intros;now split|auto].
    symmetry. exact (LitLinks.plain _ _ _ _ _ Hist Real _ _ KG GlobalAt). }
  assert (Step : ProviderReply.helper (outer F) J flag m u out t).
  { exists u. split; [reflexivity|]. split; [reflexivity|]. split; [|left; now split].
    intros x X. unfold cc,cc_at in X. rewrite T0 in X. split; [|reflexivity].
    unfold t,reply. cbn [set_reg set_bytes bytes]. unfold write_at. rewrite !write_bytes_outside by (cbn; lia). reflexivity. }
  set (base := mkFunctionCall (call_label first) (call_function first) [] m (outer F)).
  assert (Meta : metadata_kept shared s t).
  { intros x X. split; [apply Bytes; pose proof (LitLinks.meta caller x X); lia|reflexivity]. }
  assert (T : word_at t 128 = limit s).
  { unfold limit. rewrite TLS. apply read_at_agree. intros i I. cbn in I. apply Bytes; lia. }
  set (h := top_link (outer F) s). set (a := word_at s (h+8)).
  assert (Head : top_link (outer F) t = h).
  { unfold h,top_link. rewrite T0. change (word_at t 144 = word_at s 144).
    apply read_at_agree. intros i I. cbn in I. apply Bytes; lia. }
  exists (fun i => i = slot),flag,(fun _ => 0). split.
  { split; [reflexivity|]. exists slot,live. split; [now right|]. split; [exact AtSlot|].
    split; [reflexivity|]. split; [reflexivity|]. unfold cell_at. change (call_machine c) with s. rewrite TLS.
      unfold t,reply. cbn [set_reg set_bytes bytes].
      change (128 + SelectInline.offset false 0) with 256. change (128 + SelectInline.offset true 0) with 512.
      rewrite read_write_at_apart by (cbn;lia). rewrite !read_write_at_same. now split.
  }
  split; [exact Flags|]. split; [exact Dead|]. split.
  { intros id _ Hid. destruct (StackOnly id Hid) as [e Eq]. destruct (LitLinks.one _ _ _ _ Hist Eq) as [[_ Bad]|[_ Bad]]; discriminate. }
  split.
  { intros x X. split; [exact (proj1 (Space x X))|].
    intros b0 r K A. pose proof (LitLinks.range _ _ _ _ Next A).
    assert (BX : stack s + 8 <= x) by exact (proj1 (proj1 (Bound x X))). split; [right; lia|].
    split; [intros [NZ _]|intros a0 q (o & _ & _ & NZ & _)]; contradiction NZ; reflexivity. }
  split.
  { exists base. split; [reflexivity|]. exact (LitEffects.keep s u m m (kept F) (readonly F) (arrays F) J flag (fun _ => 0) (fun d => d = base)
      ltac:(intros d ->; exact (LitEffects.clear_frame _ Base)) Before Auth Auth Joined). }
  split; [exact Step|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Next|]. split.
  { intros n g f E. destruct (published_entry _ _ _ E) as (-> & -> & ->).
      destruct (LitLinks.warm _ _ Next) as (A & B & C & Pair). split; [exact A|]. split; [exact B|].
      intros _ _. split; [exact C|]. split; [exact Pair|]. split; [now left|]. split; [exact RG|].
      exists PublishedData.obj. split; [exact GlobalAt|now split].
  }
  split; [exact Meta|]. split; [intros x X; change (stack s + 8 <= x) in X; apply Bytes; lia|]. split; [exact SP|].
  split; [reflexivity|]. split; [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity|].
  split; [change (top_link s t = top_link s s); unfold top_link; rewrite TLS; unfold h,top_link in Head; now rewrite T0 in Head|].
  split; [rewrite T0,L0; exact (eq_trans T Limit)|reflexivity].
Qed.
End Return.
From Backend Require LitRuntime.
From Backend Require Joint LinkedIR PrivateHeap.
Local Open Scope string_scope.
Definition service := TAtom "strerror".
Definition key_of := "message".
Definition spec_of := LibraryMixed.Spec 0 8212 8211 (RClass P) [Syntax.W].
Theorem returning i origin how : DirectGrants.frame first (call_machine origin) ->
  Joint.buffered_generic_roots (extra:=[cell]) raw V providers library i empty_frame origin how (service).
Proof.
  intro Frame. apply (ProviderPacket.getter [cell] raw V providers library i empty_frame origin how service cell); [now left|].
  intros r obj key Spec Lower Key.
  assert (R : r = spec_of) by (injection Spec; auto). subst r.
  assert (K : key = key_of) by (destruct (LitRuntime.indices i) as [->| ->]; injection Key; auto).
  subst key. split.
  { injection Lower as <-; split; [vm_compute; easy|intros v m H].
    - destruct (LitLinks.word v m 6160 H ltac:(lia)) as [A B], (LitLinks.word v m 6152 H ltac:(lia)) as [C E].
      exact (conj A (conj B (conj C E))). }
  split; [reflexivity|].
  intros binding site xs m p u F thread D Name (_ & _ & (f & block & Fn & Block & Call) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [(_ & _ & Base & _ & Smaller & _) _] & Enter & Reg).
  rewrite Name in Call.
  assert (Result : Abi.result_ret (site_result site) = RClass P).
  { destruct (LitRuntime.indices i) as [->| ->]; destruct Fn as [Eq|[]]; injection Eq as <-; destruct Block as [<-|[]];
      repeat destruct Call as [E|Call]; try contradiction; try discriminate; injection E as A C; now rewrite <- A. }
  assert (Run : call_helper (LitFiles.rt i) (key_of) u = serve u) by (reflexivity).
  cbn zeta. change (call_helper _ _ u) with (call_helper (LitFiles.rt i) (key_of) u).
  rewrite Run. unfold serve. destruct ((_ && _)%bool) eqn:Tag.
  - apply Bool.andb_true_iff in Tag as [Tag _]. apply Z.eqb_eq in Tag.
    split; [exact Result|]. exact (deliver binding xs m _ u F thread D _ ltac:(now rewrite Base)
      (Z.lt_le_trans _ _ _ Smaller (proj2 (proj2 (proj2 (base_frame _ Frame))))) Tag Enter Reg).
  - exists LibraryAbort. now split.
Qed.
