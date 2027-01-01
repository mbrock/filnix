(** The helper echoes the first word of the packet and leaves memory
    alone. The logical call writes a return address below the caller's
    stack. Neither the helper nor the collector needs to read that word. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64ProcedureLoop Amd64File Gimso SelectRep SelectRuntime SelectStack SelectRetained
  SelectContext SelectFramed SelectFramedSafety SelectImport SelectMap SelectMapKeep
  SelectFootprint ImageViews SelectCrossEdge DeliveryDesign.
From Backend Require SelectNine LibraryMixed SelectMapStack DirectGrants LibraryChoice LockHeap LockHelpers.
From Backend Require Import SelectGenericSend SelectIndirectLink SelectLibrary OpenIR.
From Backend Require BufferedOrigin LibraryGeneric SelectRebind.
From Backend Require EchoScalar.
From Backend Require Import LiveFiles LiveLinks.
Import ListNotations.
Local Open Scope Z_scope.

Lemma base_frame input : DirectGrants.frame first input -> limit input = 131072 /\ tls input = 128 /\ 98312 <= stack input <= 131400.
Proof. intros [->|(L & T & R & _)]; [vm_compute; easy|]. change (98312 <= stack input < 131400) in R. split; [exact L|]. split; [exact T|lia]. Qed.
Section Return.
Variable caller : footprint.
Local Abbreviation shared := (LiveLinks.W caller).

Lemma pop u k : let s := push_address u k in stack s < 131400 ->
  stack (echo u) = stack s + 8 /\ forall x, x < stack s \/ stack s + 8 <= x -> bytes (echo u) x = bytes s x.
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

Lemma deliver b xs m k u F thread D site arg : let c := invoke b xs m u k in let s := call_machine c in
  Abi.result_ret (site_result site) = RClass Syntax.W ->
  fn_ret (callee b) = RClass Syntax.W -> DirectGrants.frame first (outer F) -> continuation F = k -> stack s < 131400 ->
  valid_context shared F c -> entered_generic F shared c [Arg Syntax.W arg] -> registered_generic shared thread c F D ->
  exists z, 0 <= z < 2^32 /\ library_delivery F (rebind shared D) c k (echo u) site (Ret (WInt z)) m.
Proof.
  intros c s Result Return Base Cont Hi' (Links & _ & _ & ((ls & End) & Frames) & Words & _)
    (Pc & Low & Align & Back & Limit & TLS & Hi & Heap & Released & _ & _ & _ & _ & _ & _ & _ & _ & PacketSize & Packet)
    ((Bound & Number & _ & Roots & Space & Hide & _) & _ & _ & _ & Pins & Handles).
  change (call_arguments c) with xs in Packet.
  change (call_machine c) with s in Packet.
  destruct xs as [|[z|ptr|cap sz] xs]; try contradiction;
    destruct Packet as ((data & aux & Cell & Desc) & _); try contradiction.
  destruct Desc as (-> & -> & Canon). exists z. split.
  { rewrite <- Canon. apply wrap_range. }
  change (limit s - stack_slack + 8 <= stack s) in Low.
  change (stack s mod 16 = 8) in Align.
  change (limit s = limit (outer F)) in Limit. change (tls s = tls (outer F)) in TLS.
  destruct (base_frame _ Base) as (L0 & T0 & Height). rewrite L0 in Limit. rewrite T0 in TLS. unfold stack_slack in Low.
  change (stack s < 131400) in Hi'.
  set (t := echo u).
  destruct (pop u k Hi') as [SP Bytes].
  change (stack t = stack s + 8) in SP.
  change (forall x, x < stack s \/ stack s + 8 <= x -> bytes t x = bytes s x) in Bytes.
  assert (Meta : metadata_kept shared s t).
  { intros x X. split; [apply Bytes; pose proof (LiveLinks.meta caller x X); lia|reflexivity]. }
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
  split; [reflexivity|]. split.
  { exists (Ret (WInt z)). split; [apply exact_space; exact PacketSize|]. exists z,0,CNone. split.
    - destruct Cell as [Data Aux]. split; [etransitivity; [|exact Data]|etransitivity; [|exact Aux]];
        apply read_at_agree; intros j J; apply Bytes; left; change (call_machine c) with s; rewrite TLS;
        change (0 <= j < 8) in J; cbv [SelectInline.offset thread_cc_inline_buffer thread_cc_inline_aux_buffer]; lia.
    - split; [left; left; split; [constructor|auto]|]. split.
      + cbn [c invoke call_function]. rewrite Return. repeat split.
      + destruct (site_result site) as [|n kind|ds]; try discriminate. injection Result as ->.
        change (Ret (WInt z) = Ret (WInt (wrap S32 z))). now rewrite Canon. }
  destruct Heap as [Hist Locks Caches Storage Published Apart (_ & _ & _ & Auth & _) Metadata].
  change (history s m) in Hist. pose proof Hist as [Region Keep].
  pose proof (Storage s eq_refl ltac:(intros; now split)) as Real.
  pose proof (LiveLinks.plain _ _ _ _ _ Hist Real) as Zero.
  assert (Lock : lock_state shared (bytes t) (tls (outer F)) = released) by reflexivity.
  split.
  { constructor.
    - split; [eapply LiveLinks.phase_move; [exact Region|reflexivity|intros; apply Bytes; lia|reflexivity]|].
      intros x X. split; [rewrite Bytes by (unfold fixed in X; lia)|]; apply Keep; exact X.
    - change (coherent t (lock_state shared (bytes t) (tls (outer F)))). rewrite Lock. apply LockHelpers.clean.
    - change (caches_apart (outer F) (lock_state shared (bytes t) (tls (outer F)))). rewrite Lock. intros g Bad. contradiction.
    - intros v Map Change. eapply LiveLinks.move; [exact Hist|exact Real|exact Auth|exact Map|].
      intros x X. rewrite (proj1 (Change x ltac:(unfold cc,cc_at; rewrite L0,T0; unfold stack_slack; lia))). apply Bytes. lia.
    - eapply (cache_unchanged shared _ _ _ s t Published). intros n g flag E x X.
      destruct (published_entry _ _ _ E) as (_ & -> & _). change (16 <= x < 32) in X. split; [apply Bytes; lia|reflexivity].
    - apply SelectRebind.apart_same. exact (LiveLinks.apart_move _ _ _ _ _ shared _ t Hist Real eq_refl Apart).
    - eapply LiveLinks.no_shadow; [exact Hist|exact Real|exact Auth].
    - intros x X. split; [rewrite (proj1 (Meta x X)); exact (proj1 (Metadata x X))|exact (proj2 (Metadata x X))]. }
  split; [exact Lock|]. split; [exact Back|]. split; [rewrite T0,L0; exact (eq_trans T Limit)|].
  split.
  { split; [|split; [intros id Word j obj Eq Live At; split; [exact Live|now exists obj]|auto]].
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
  - intros x X. split; [apply Bytes; right; exact (proj1 (proj1 (Bound x X)))|reflexivity].
  - intros p cap Root. rewrite High by (apply (proj1 (proj1 (Bound p (proj1 (Number p cap Root) p ltac:(lia)))))).
    exact (home_change shared _ _ _ _ _ _ s t _ _ (Roots p cap Root) eq_refl
      (fun _ Y => conj Y eq_refl) (fun _ _ Held => Held) (fun _ _ _ _ => eq_refl) Meta).
  - intros x X. split; [exact (proj1 (Space x X))|].
    intros b0 r K A. pose proof (LiveLinks.range _ _ _ _ Hist A).
    assert (BX : stack s + 8 <= x) by exact (proj1 (proj1 (Bound x X))). split; [right; lia|].
    split; [intros [NZ _]|intros a0 q (o & _ & _ & NZ & _)]; contradiction (NZ (Zero _ _ K A)).
  - change (surviving s t). intros p o Path. unfold linked_frame,saved_origin in Path. rewrite H in Path.
    assert (NZ : h <> 0) by (induction Path; assumption).
    rewrite (proj2 (Z.eqb_neq _ _) NZ) in Path. pose proof (Floor _ _ Path) as P.
    split; [now apply High|]. split; [apply High; lia|]. intros q X. split; [|reflexivity].
    apply High. exact (storage_floor s (stack s+8) p o q (stack s+8) (Z.le_refl _) ltac:(lia) X).
  - intros id Pin. exact (proj2 (proj1 (Pins id) Pin)).
  - exact Hide.
  - intros kind id Pin. exact (proj2 (proj1 (Handles kind id) Pin)).
Qed.
End Return.
From Backend Require LiveRuntime.
From Backend Require Joint LinkedIR.
Theorem returning caller i origin how : DirectGrants.frame first (call_machine origin) ->
  Joint.buffered_generic raw V providers library i caller origin how (TAtom "inner").
Proof.
  intros Frame r obj key Spec Lower Key. injection Spec as <-. injection Lower as <-.
  assert (K : impl = key) by (destruct (LiveRuntime.indices i) as [->| ->]; injection Key; auto).
  subst key. split.
  { split; [vm_compute; easy|]. intros v m H.
    destruct (LiveLinks.word v m 4112 H ltac:(lia)) as [A B], (LiveLinks.word v m 4104 H ltac:(lia)) as [C E].
    exact (conj A (conj B (conj C E))). }
  intros site b xs m p u F thread D (Row & _ & (f & block & Fn & Block & Call) & _ & _ & _ & _ & _ & _ & _ & Cont & _ & Valid & [(_ & _ & Base & _ & Smaller & _) _] & Enter & Reg).
  unfold LibraryGeneric.only in Row. destruct (term_eqb _ _) eqn:Name; [|discriminate]. injection Row as <-.
  apply term_eqb_eq in Name. rewrite Name in Call.
  assert (Shape : Abi.result_ret (site_result site) = RClass Syntax.W /\ site_args site = [Arg Syntax.W (Const 0)]).
  { destruct (LiveRuntime.indices i) as [->| ->]; destruct Fn as [Eq|[]]; injection Eq as <-; destruct Block as [<-|[]];
      repeat destruct Call as [E|Call]; try contradiction; try discriminate; injection E as A C; rewrite <- A,<- C; split; reflexivity. }
  destruct Shape as [Result Args]. rewrite Args in Enter.
  pose proof Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canon & _).
  destruct (deliver caller (LibraryGeneric.binding_for (env (files i)) (TAtom "inner") (LibraryMixed.Spec 0 8194 8193 (RClass Syntax.W) [Syntax.W]) impl) xs m _ u F thread D site (Const 0) Result eq_refl ltac:(now rewrite Base) Cont
    (Z.lt_le_trans _ _ _ Smaller (proj2 (proj2 (proj2 (base_frame _ Frame))))) Valid Enter Reg) as (z & Range & Delivered).
  unfold library_answer. cbn zeta. destruct (LiveRuntime.indices i) as [->| ->]; change (call_helper _ _ u) with (Some (echo u)).
  all: exists (Ret (WInt z)),m; split; [exact Delivered|]; apply LinkedIR.accept_library;
    exact (EchoScalar.scalar_effect _ site xs m z Canon Result Range).
Qed.
