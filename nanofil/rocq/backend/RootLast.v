(** The return control checks the private frame against the actual machine at the addition and return. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Maps Evidence Single Identity Machine Steps.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled Amd64AuditCompiler
  Located LocatedAllocation SelectDriver SelectStack SelectReturn SelectInv SelectLiveness PacketBodyCut
  SelectFootprint SelectRouting Amd64Published Amd64Step.
From Backend Require PacketRoot SelectRetained OpenLocated OpenReplay LocatedReplay LocatedLive LocatedNeed
  ImageOriginBody ImageOrigin SelectMap SelectLocalState.
From Backend Require Import RootFixture.
From Backend Require RootKind RootCut PlainHandles.
Import ListNotations.
Local Open Scope Z_scope.

Definition mode := FileRun place (fun _ _ _ => false).

(** The only allocation in this control is the sixteen-byte snapshot.
    Its two integers need no auxiliary array. *)
From Backend Require Import Amd64Aux.
Definition history0 u0 m0 := forall i r, object_region i (m_regions m0) = Some r ->
  addr i = 4096 /\ r_end r = 4112 /\ aux_address (bytes u0) 4096 = 0.
Definition W0 := World (valid_call Wd) (borrows Wd) history0 (lock_state Wd) (getter_pair Wd)
  (data_cache Wd) origins 2064 (function_lower Wd) (outside_function Wd) (issued Wd) (fast_object Wd) (imported Wd) [] empty_frame (16,32).
Lemma zero_array u0 m0 K ro arr : history0 u0 m0 -> heap_on K m0 ro arr u0 ->
  forall i r, K i -> object_region i (m_regions m0) = Some r -> arr i = 0.
Proof.
  intros H Heap i r K0 R. destruct (H _ _ R) as [A [_ Z]].
  rewrite <- (proj2 (array_on _ _ _ _ _ Heap i r K0 R)), A. exact Z.
Qed.
Lemma secure : PacketRoot.stack_space W0 c.
Proof.
  intros u0 m0 H K ro arr Heap Auth x X. change (98304 <= x < 132432) in X.
  pose proof (zero_array _ _ _ _ _ H Heap) as Z. split; [|split].
  - intros i r Keep R. destruct (H i r R) as [A [B _]]. specialize (Z _ _ Keep R).
    split; [right; lia|]. split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; congruence.
  - intros lw cap (i & r & a & Keep & R & _ & Bad & _). exfalso. exact (Bad (Z _ _ Keep R)).
  - intros (k & i & Held & _). exact (Auth k i Held).
Qed.
Lemma prepared : PacketRoot.Generic.ready W0 md c.
Proof.
  constructor.
  - split; [now left|]. split; [reflexivity|]. split; [reflexivity|]. split; [right;right;now left|].
    split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute;reflexivity|].
    split; [intros f spec [Eq|[]] Spec; injection Eq as <-; vm_compute in Spec; injection Spec as <-; vm_compute; easy|].
    split; [vm_compute; reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; easy|].
    exists args. eexists. eexists. exists (plain (fun _ => False)),(fun _ => false).
    split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
    split; [vm_compute;easy|]. split; [vm_compute;easy|].
    split; [split; [vm_compute;easy|split; [left;vm_compute;easy|intros;reflexivity]]|].
    split; [intros t _ _;constructor;intros;contradiction|]. split; [intros;contradiction|].
    split; [apply PlainHandles.empty_callers;reflexivity|]. split.
    + split; [split;[vm_compute;lia|split;[reflexivity|do 2 (constructor;[right;now left|]);constructor]]|].
      split; [reflexivity|]. split.
      * split;[exists 4294967303,0;repeat split|split;[exists 8589934631,0;repeat split|exact I]].
      * split; [do 2 (constructor;[exact I|]);constructor|constructor;[vm_compute;easy|constructor]].
    + split; [intros;discriminate|]. split.
      * split.
        { intros fn [E|[]] which Kind. injection E as <-. destruct Kind as [<-|[<-|[]]];
            eexists; eexists; split; [left;reflexivity| |right;left;reflexivity|];
            intros pl Lower;vm_compute in Lower;injection Lower as <-;repeat split. }
        split; [intros o info (key & [E|[E|[]]]);injection E as _ <- <-;vm_compute;easy|].
        intros x Meta. split;[reflexivity|]. change (~ (98304 <= x < 132432 \/ 128 <= x < 152 \/ 256 <= x < 768)). pose proof (space x Meta);lia.
      * split; [apply PlainHandles.empty_shadows|].
        split; [intros x Meta b r Bad;contradiction|]. split;[intros x Bad;contradiction|].
        split; [intros p cap Bad;contradiction|]. split; [intros x Bad;contradiction|].
        split; [intros p cap Bad;contradiction|]. split;[intros i Bad;contradiction|].
        split; [intros k i Bad;contradiction|split;intros b Bad;contradiction].
  - intros i r Bad. discriminate.
  - intros n b x Row Range. injection Row as <-. unfold function_bytes in Range.
    change (~ (98304 <= x < 132432 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
  - intro x. change (0 <= 0 < 256). lia.
  - split;intros b obj Bad;discriminate.
  - reflexivity.
  - split;[intros n lk a items link flags [Bad|[]];discriminate|intros;discriminate].
  - intros. exists 13776. reflexivity.
  - intros n g sig (((h & b & d & [E|[]] & B & I) & _) & _). injection E as <-. destruct B as [<-|[]]. destruct I as [I|[I|[]]];discriminate.
  - intros n ((h & b & d & ar & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. destruct I as [I|[I|[]]];discriminate.
  - intros n ((h & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. destruct I as [I|[I|[]]];discriminate.
  - intros u0 u1 m0 Hist Change. split; [|reflexivity]. intros i r R.
    destruct (Hist i r R) as [Base [End Zero]]. split; [exact Base|]. split; [exact End|].
    rewrite <- Zero. unfold aux_address. f_equal. apply read_at_agree. intros k Bound.
    apply Change. change (0 <= k < 8) in Bound.
    change (~ (98304 <= 4088+k < 132424 \/ 144 <= 4088+k < 152 \/ 256 <= 4088+k < 768)). lia.
  - intros u0 u1 m0 K ro ar i r a z value Hist Heap Keep R _ Lo _ _ Write. split; [|reflexivity].
    intros j q Q. destruct (Hist j q Q) as [Base [End Zero]]. split; [exact Base|]. split; [exact End|].
    rewrite <- Zero. unfold aux_address. f_equal. apply read_at_agree. intros k Bound.
    rewrite Write. unfold write_at. apply write_bytes_outside. change (0 <= k < 8) in Bound.
    destruct (Hist i r R) as [B _]. lia.
  - intros u0 u1 m0 K ro ar i r a p lw Hist Heap Auth Keep R _ _ NZ.
    contradiction (NZ (zero_array _ _ _ _ _ Hist Heap _ _ Keep R)).
  - apply flat_locals; [reflexivity|intros g [Eq|[]]; injection Eq as <-; reflexivity].
  - apply sample_inline;reflexivity.
  - exists s. split;[apply Z.le_refl|intros x Bad;contradiction].
Qed.
Module Actual.
From Backend Require Import SelectMoves.
Lemma saved_at p x : saved rc b p x ->
  read_at S64 (bytes v) p = x /\ (p=132392 \/ p=132384 \/ p=132368 \/ p=144).
Proof.
  intros [[-> ->]|[[-> ->]|[(d & D & -> & ->)|[(r & d & Bad & _)|[(d & Buffer & _)|Link]]]]].
  - split;[vm_compute;reflexivity|left;vm_compute;reflexivity].
  - split;[vm_compute;reflexivity|right;left;vm_compute;reflexivity].
  - change (Some 16 = Some d) in D. injection D as <-. split;[vm_compute;reflexivity|right;right;left;vm_compute;reflexivity].
  - contradiction.
  - discriminate Buffer.
  - change (p = tls b+16 /\ x = read_at S64 (bytes b) (tls b+16)) in Link. destruct Link as [-> ->].
    split;[vm_compute;reflexivity|right;right;right;vm_compute;reflexivity].
Qed.
Lemma actual_frame : SelectRep.frame rc b v.
Proof.
  do 2 (split;[vm_compute;reflexivity|]). split;[exists 16;reflexivity|].
  split;[intros r [<-|[<-|[<-|[<-|[<-|[]]]]]] _;vm_compute;reflexivity|].
  intros p x H. exact (proj1 (saved_at p x H)).
Qed.
Lemma actual_slot d : d=8 \/ d=32 \/ d=40 -> slot_ok rc b v d.
Proof.
  intros [->|[->| ->]]; constructor;try solve [match goal with |- forall p x, saved _ _ _ _ -> _ => fail 1 | _ => vm_compute;easy end|discriminate].
  all:
    intros p x H; destruct (proj2 (saved_at p x H)) as [->|[->|[->| ->]]];vm_compute;intuition congruence.
Qed.
Lemma actual_area : exit_area rc b v.
Proof.
  constructor; [ | | | |left| |intros p _|intros r d Bad;contradiction|discriminate];vm_compute;easy.
Qed.
Ltac temps H := let ts := eval vm_compute in (pm_temps pm) in
  match type of H with In ?p _ => change (In p ts) in H end;
  destruct H as [H|[H|[H|[H|[]]]]]; injection H as <- <-.
Lemma actual_homes : homes pm rc b final_st v.
Proof.
  intros n k h H. temps H.
  all: intros [E|[P0 E]];try discriminate P0;subst h.
  all: vm_compute;intuition congruence.
Qed.
Lemma offsets n k d : In (n,k) (pm_temps pm) -> occupies pm n k (HSlot d) -> d=8 \/ d=32 \/ d=40.
Proof.
  intros H O. temps H.
  all: destruct O as [E|[P E]];try discriminate P;vm_compute in E;try discriminate E.
  all: injection E as ->;auto.
Qed.
Local Opaque b v.
Lemma run w : phase w md parts place inner last 22 v.
Proof.
  apply running.
  - split;[reflexivity|]. split;[intros;reflexivity|]. split;[vm_compute;easy|intros;discriminate].
  - exists b. constructor.
    + exists (lowered first),rc. split;[reflexivity|]. split;[reflexivity|]. constructor;[exact actual_homes|exact actual_frame].
    + intros (f & blk & g & d & ar & _ & _ & [Eq|[]] & Bad & _). injection Eq as <-. exfalso. apply Bad. reflexivity.
    + intros pl r P0 C. change (Some (lowered first) = Some pl) in P0. injection P0 as <-.
      change (Some rc = Some r) in C. injection C as <-. exact actual_area.
    + intros pl r n k d f placement P0 C H O. change (Some (lowered first) = Some pl) in P0. injection P0 as <-.
      change (Some rc = Some r) in C. injection C as <-. change (In (n,k) (pm_temps pm)) in H.
      change (occupies pm n k (HSlot d)) in O. exact (actual_slot d (offsets n k d H O)).
    + exists []. split;constructor.
    + intros p o H. exfalso. assert (T : top_link b b = 0) by (vm_compute;reflexivity).
      cbv zeta in H. rewrite T in H. induction H;[contradiction|assumption].
    + exact (eq_refl b).
    + vm_compute;reflexivity.
    + vm_compute;reflexivity.
    + intros pl r f P0 C. change (Some (lowered first) = Some pl) in P0. injection P0 as <-.
      change (Some rc = Some r) in C. injection C as <-. discriminate.
  - exists (nth 3 (items md) first). split; [apply nth_In;vm_compute;lia|vm_compute;reflexivity].
Qed.
End Actual. Include Actual.
From Backend Require LinkedIR.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma program : program_ok md ge.
Proof.
  split; [vm_compute;reflexivity|]. split; [intros f [E|[]]; injection E as <-; reflexivity|].
  split.
  - intros f pl r bs blk j [E|[]] _ _ _ Block Inst. injection E as <-. destruct Block as [<-|[]]. destruct Inst as [<-|[<-|[]]]; exact I.
  - split; [reflexivity|]. split; [intros n p Bad; contradiction|].
    intros x t0 r u0 Canon Step. destruct (free_res_frees x t0 r u0 Step) as [->|(_ & _ & _ & _ & _ & _ & Bytes & _)];
    [exact Canon|intro a;rewrite Bytes;apply Canon].
Qed.
Lemma start0 : starts (layout_of md) take xs m (-1) begin pre.
Proof.
  exists fr,st. split; [reflexivity|]. split; [|now split].
  intros n k x H. temps H;vm_compute;intros E;congruence.
Qed.
From Backend Require SelectVariadicStep.
Definition snap_cfg a := mkConfig (Semantics.mkFrame take (put va_snapshot (SelectVariadicStep.hidden m xs a) (view pm st)) [] None (Enter (TAtom "entry") None)) [] (SelectVariadicStep.promoted m xs a) (-1).
Definition fresh_cfg := snap_cfg 4096.
Definition advance0 l d store := lstep ge (layout_of md) l (mkLConfig (placed (c_frame d) store) [] (c_mem d) (c_fuel d)).
Ltac local0 old new d :=
  unfold advance0; eapply lstep_local with (s0:=old) (s1:=old) (s2:=new) (c':=d);
  [intros h _;reflexivity| |reflexivity|intros h _;reflexivity|split; [intros n k H;temps H;vm_compute;intuition congruence|]|intros h _;reflexivity].
Lemma snap : lstep ge (layout_of md) pre entered.
Proof.
  change (advance0 pre fresh_cfg st). local0 st st fresh_cfg.
  - eapply step_fresh with (q:=SelectVariadicStep.packet_request xs) (base:=4096) (k:=snap_cfg); [reflexivity|].
    repeat split;try (vm_compute;easy);intros i r Bad;discriminate.
  - intros;reflexivity.
Qed.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition body0 := Eval vm_compute in (lf_at (lc_frame cut)).
Definition body1 := Eval vm_compute in (lf_at (lc_frame mid)).
Definition at0 pt store := mkLConfig (mkLFrame take store [] None pt) [] t (-2).
Definition cfg0 pt e := mkConfig (Semantics.mkFrame take e [] None pt) [] t (-2).
Definition e1 := Eval vm_compute in (fr_env (c_frame (step_cfg cut))).
Definition e2 := Eval vm_compute in (fr_env (c_frame (step_cfg mid))).
Definition e0 := Eval vm_compute in (fr_env (c_frame (step_cfg entered))).
Lemma block0 : lstep ge (layout_of md) entered (at0 body0 st).
Proof.
  change (advance0 entered (cfg0 body0 e0) st). local0 st st (cfg0 body0 e0); [apply step_next;reflexivity|intros;reflexivity].
Qed.
Lemma va : lstep ge (layout_of md) (at0 body0 st) (at0 body1 after_va).
Proof.
  change (advance0 (at0 body0 st) (cfg0 body1 e1) after_va).
  local0 st after_va (cfg0 body1 e1); [apply step_next;reflexivity|].
  intros h Away. specialize (Away (TAtom "cursor") P ltac:(vm_compute;tauto) (or_introl (or_introl eq_refl))).
  assert (A : h <> HReg HR11) by (intros ->;apply Away;now left).
  assert (B : h <> HSlot 32) by (intros ->;apply Away;right;now split).
  destruct h as [r|z|]; [destruct r;try reflexivity;contradiction| |reflexivity].
  destruct z as [|p|p];try reflexivity. do 5 (destruct p;try reflexivity). destruct p;try reflexivity;contradiction.
Qed.
Lemma plus : lstep ge (layout_of md) (at0 body1 after_va) last.
Proof.
  change (advance0 (at0 body1 after_va) (cfg0 (lf_at (lc_frame last)) e2) final_st).
  local0 after_va final_st (cfg0 (lf_at (lc_frame last)) e2); [apply step_next;reflexivity|].
  intros h Away. specialize (Away (TAtom "out") L ltac:(vm_compute;tauto) (or_introl (or_introl eq_refl))).
  destruct h as [r| |];try reflexivity. destruct r;try reflexivity. exfalso. apply Away. now left.
Qed.
From Backend Require SelectForwardWindow.
Lemma one_region i r : object_region i (m_regions t) = Some r -> i = Oid 4096 0 /\ r_end r = 4112 /\ r_life r = Live.
Proof. intros H. destruct (lookup_id _ _ _ H) as [<- [<-|[]]]. repeat split. Qed.
Lemma resident0 : metadata_kept W0 s v -> SelectRetained.resident W0 md c last v.
Proof.
  intro Meta. exists (plain (fun _ => False)),(fun _ => false),(fun _ => 0). split.
  - constructor.
    + intros i r H. destruct (one_region _ _ H) as [-> [End _]]. split; [reflexivity|]. split; [exact End|vm_compute;reflexivity].
    + repeat split;try constructor;intros x Bad;contradiction.
    + intros x Bad;contradiction.
    + intros u0 _ _. constructor;intros;contradiction.
    + intros n g flag Bad. discriminate.
    + intros x _ i r Bad. contradiction.
    + apply PlainHandles.empty_shadows.
    + exact Meta.
    + constructor; [intros x Bad|intros p cap Bad|intros x Bad| |intros i Bad|intros i Bad|intros k i Bad];try contradiction.
      intros p o H. exfalso. change (frame_chain s 0 0 p o) in H. induction H; [contradiction|assumption].
    + intros i Bad; contradiction.
  - split; [apply SelectRetained.empty_locals;reflexivity|]. split.
    + split.
      * intros n p Member Need. exfalso. change (LocatedNeed.needed take (Exec (TAtom "entry"%string) [] (JRet (Tmp (TAtom "out"%string)))) n) in Need.
        inversion Need;subst.
        -- match goal with H : In n _ |- _ => destruct H as [<-|[]] end. vm_compute in Member. intuition discriminate.
        -- match goal with H : LocatedLive.route _ _ _ _ |- _ => inversion H;subst;contradiction end.
      * split;intros p q ptr (_ & _ & Bad & _);exfalso;vm_compute in Bad;destruct Bad as [Bad|[Bad|[Bad|[Bad|[]]]]];discriminate.
    + split; [exists [];split;[exact I|intro Bad;contradiction Bad;reflexivity]|]. split; [|reflexivity].
      assert (T : top_link s v = 0) by (vm_compute;reflexivity).
      unfold SelectMap.mapped_slots. cbv zeta. change (call_machine c) with s. rewrite T.
      split; [intros x _;reflexivity|]. split; [|split];intros p o H;exfalso;induction H;auto;contradiction.
Qed.
From Backend Require LinkedIR.
Lemma journey : reached md ge c last /\ LocatedReplay.replay md ge c last.
Proof.
  split.
  - exists (-1),begin,pre. split; [lia|]. split; [exact start0|]. apply OpenLocated.lift_run.
    eapply rt_trans; [apply rt_step;exact snap|]. eapply rt_trans; [apply rt_step;exact block0|].
    eapply rt_trans;apply rt_step; [exact va|exact plus].
  - destruct program as (V & Plain & Reads & Env).
    assert (M : In (IFunc (call_function c)) md) by now left.
    assert (Start : LocatedReplay.replay md ge c pre).
    { destruct (PacketRoot.Generic.initial_regions _ _ _ prepared) as [Fit Empty].
      split; [exact Fit|]. split; [exact Empty|]. intro Valid.
      exists begin,(-1),begin,pre. split; [exact start0|]. split; [apply rt_refl|]. split.
      - assert (Load : loaded pm (fr_env fr) st) by (intros n k x H;temps H;vm_compute;intros E;congruence).
        exact (LocatedLive.initial LocatedNeed.needed (layout_of md) md take (xs,xs) fr st [] [] m (-1)
          (needed_layout md V Plain Reads) V M eq_refl Load (LocatedLive.empty_stack _ _)).
      - exact (OpenReplay.justified_entry ge md take xs fr m (-1) Valid M eq_refl). }
    assert (Fit : objects_fit (m_regions t)).
    { intros i r H. destruct (one_region _ _ H) as [-> [End _]]. rewrite End. vm_compute;easy. }
    assert (Empty : freed_empty (m_regions t)).
    { intros i r H. destruct (one_region _ _ H) as [_ [_ Live0]]. congruence. }
    unfold LocatedReplay.replay.
    eapply OpenReplay.open_replay_member; [exact V|exact Plain|exact Reads|exact Env|exact M| |constructor;exact plus|apply persists_refl|exact Fit|exact Empty].
    eapply OpenReplay.open_replay_member; [exact V|exact Plain|exact Reads|exact Env|exact M| |constructor;exact va|apply persists_refl|exact Fit|exact Empty].
    eapply OpenReplay.open_replay_member; [exact V|exact Plain|exact Reads|exact Env|exact M| |constructor;exact block0|apply persists_refl|exact Fit|exact Empty].
    eapply OpenReplay.open_replay_member; [exact V|exact Plain|exact Reads|exact Env|exact M|exact Start|constructor;exact snap|intros i r Bad;discriminate|exact Fit|exact Empty].
Qed.
From Backend Require SelectSnapshotLines SelectVariadicStep.
Definition span (p:Z) n := map (fun i => p+Z.of_nat i) (seq 0 n).
Lemma inside x p n : p <= x < p + Z.of_nat n -> In x (span p n).
Proof. intros H. apply in_map_iff. exists (Z.to_nat (x-p)). rewrite in_seq. lia. Qed.
Definition meta := flat_map (fun p => span p 40) [2048;13760;14672;15360;15632;16320].
Lemma metadata_in x : metadata W0 x -> In x meta.
Proof.
  unfold meta. rewrite in_flat_map. intros [Free|[(o & info & (key & [E|[E|[]]]) & Range)|[(n & base & Row & Span)|(? & BadOpaque & _)]]]; try contradiction.
  - exists 2048. split; [now left|]. change (2048 <= x < 2064) in Free. apply inside. lia.
  - injection E as _ <- <-. destruct (Z_lt_ge_dec x 15360); [exists 14672|exists 15360]; split; [simpl;tauto|apply inside;lia|simpl;tauto|apply inside;lia].
  - injection E as _ <- <-. destruct (Z_lt_ge_dec x 16320); [exists 15632|exists 16320]; split; [simpl;tauto|apply inside;lia|simpl;tauto|apply inside;lia].
  - injection Row as <-. exists 13760. split; [right;now left|]. apply inside. unfold function_bytes in Span. lia.
Qed.
Lemma unchanged : metadata_kept W0 s b /\ metadata_kept W0 s v.
Proof.
  assert (C : forallb (fun x => (bytes b x =? bytes s x) && (bytes v x =? bytes s x)) meta = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in C. split; intros x X; specialize (C _ (metadata_in x X)); rewrite andb_true_iff,!Z.eqb_eq in C; split; tauto || reflexivity.
Qed.
Lemma resume : resume_at place c b 67.
Proof.
  split; [reflexivity|]. split.
  - unfold private_frame. do 8 (split; [vm_compute;easy|]). split; [intros r [<-|[<-|[<-|[]]]];vm_compute;reflexivity|vm_compute;easy].
  - split; [vm_compute;reflexivity|]. split; [vm_compute;lia|]. eexists. split; [reflexivity|].
    intros k l H. do 10 (destruct k as [|k]; [exact H|]). destruct k; discriminate.
Qed.
From Backend Require SelectHomes.
Lemma same_call (u0:machine) :
  mkFunctionCall (impl_symbol 135 "take"%string) (SelectHomes.private_body take) ys t u0 =
  mkFunctionCall (impl_symbol (pl_sig (lowered first)) (name_text (fn_name take))) (SelectHomes.private_body take)
    (firstn (List.length (fn_params take)) xs ++ [SelectVariadicStep.hidden m xs 4096])
    (SelectVariadicStep.promoted m xs 4096) u0.
Proof. reflexivity. Qed.
Lemma private_map : ImageOrigin.backed c b.
Proof. intros x _. change (mapped b x = true). vm_compute. reflexivity. Qed.
Lemma saved_bytes : forall x, stack b <= x < stack s+8 -> bytes v x = bytes b x.
Proof.
  intros x X. assert (SP : stack b = 132392) by (vm_compute;reflexivity). rewrite SP in X. change (132392 <= x < 132432) in X.
  assert (C : forallb (fun k => bytes v k =? bytes b k) (span 132392 40) = true) by (vm_compute;reflexivity).
  rewrite forallb_forall in C. exact (proj1 (Z.eqb_eq _ _) (C x ltac:(apply inside;lia))).
Qed.
Definition private0 u0 := mkFunctionCall (impl_symbol 135 "take"%string) (SelectHomes.private_body take) ys t u0.
Lemma anchor0 u0 v0 : resume_at place c u0 67 -> ImageOrigin.backed c u0 ->
  metadata_kept W0 s u0 -> top_link u0 u0 = 0 ->
  (forall x, stack u0 <= x < stack s + 8 -> bytes v0 x = bytes u0 x) ->
  RootKind.anchor W0 md parts place c (private0 u0) v0.
Proof.
  intros R0 Map Meta Top Keep.
  unfold RootKind.anchor. rewrite (proj1 resume). exists (lowered first),4096,67%nat.
  split; [reflexivity|]. split; [discriminate|]. split; [intro;split;[repeat split;try (vm_compute;easy);intros i r Bad;discriminate|vm_compute;easy]|].
  split; [exact (same_call u0)|]. split; [exact R0|]. split; [vm_compute;reflexivity|]. split.
  - intros res R j J. vm_compute in R. injection R as <-. change (67 <= j < 77)%nat in J.
    assert (C : forallb (fun k => negb (cuts parts md k)) (seq 67 10) = true) by (vm_compute;reflexivity).
    rewrite forallb_forall in C. exact (proj1 (negb_true_iff _) (C j ltac:(rewrite in_seq;lia))).
  - split.
    { right. intros i H. exfalso. vm_compute in H. destruct H as [H|[H|[H|[]]]];discriminate. }
    split; [exact Map|]. split.
    + intros p o H. exfalso. unfold linked_frame in H. change (frame_chain s 0 0 p o) in H. induction H; [contradiction|assumption].
    + split; [exact Meta|]. split.
      * intros p o H. exfalso. cbv zeta in H. change (call_machine (private0 u0)) with u0 in H. rewrite Top in H. induction H; [contradiction|assumption].
      * exact Keep.
Qed.
Lemma stronger : RootKind.anchor W0 md parts place c inner v.
Proof. exact (anchor0 b v resume private_map (proj1 unchanged) ltac:(vm_compute;reflexivity) saved_bytes). Qed.
Theorem unified : RootCut.current W0 md parts place ge false (RootKind.support W0 md parts place mode) [] c inner last 22 v.
Proof.
  constructor.
  - constructor; [exact prepared|exact secure|]. intros u0 m0 _ x X. change (132432 <= x < 132432) in X. lia.
  - split; [vm_compute;reflexivity|]. intros pc l name u0 m0 _ _ _ _ _ _ _ _ _. split;exact I.
  - exists 43%nat. vm_compute;reflexivity.
  - exact program.
  - exact (proj1 journey).
  - exact (proj2 journey).
  - intros x _. reflexivity.
  - exact stronger.
  - intros _ _. split;[reflexivity|]. split;[intros;reflexivity|]. split;[vm_compute;easy|intros;discriminate].
  - left. split; [|exact (Actual.run W0)].
    exists (nth 3 (items md) first). split; [apply nth_In;vm_compute;lia|vm_compute;reflexivity].
  - exact (resident0 (proj2 unchanged)).
  - intro Bad. contradiction Bad. reflexivity.
  - split; [constructor|]. intro High. change (2^47 <= 16) in High. lia.
Qed.
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Maps Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled Amd64AuditCompiler
  Located LocatedAllocation SelectDriver SelectStack SelectReturn SelectInv SelectLiveness PacketBodyCut
  SelectFootprint SelectRouting Amd64Published Amd64Step SelectFragment OpenLocated.
From Backend Require RootCut RootKind Ledger History SelectFamilies RootReturn BufferEntry ProviderDelivery.
Import RootFixture.
Import ListNotations.
Local Open Scope Z_scope.

Lemma paid0 : History.paid W0 m t.
Proof. split; [intros i r Bad;discriminate|]. intros d cells _ _ H. change (2^47 <= 16) in H. lia. Qed.
Lemma budget : Ledger.account W0 m t.
Proof. exact (Ledger.advance W0 m m t (Ledger.start W0 m) paid0). Qed.
Lemma actual E : open_reached E md ge c last.
Proof.
  exists (-1),begin,pre. split; [lia|]. split; [exact start0|]. apply lift_run.
  eapply rt_trans; [apply rt_step;exact snap|]. eapply rt_trans; [apply rt_step;exact block0|].
  eapply rt_trans;apply rt_step; [exact va|exact plus].
Qed.
Definition enditem := nth 3 (items md) first.
Theorem returning E rep : let result := ProviderDelivery.result E W0 ge in
  exists resume, cuts parts md resume = false /\ fragment_with BufferEntry.owned result place c ge (layout_of md)
    (fun dst next state => dst = Some (Resume resume) /\ next = last /\
      run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts parts md) rep c false last resume state)
    (emitted enditem) 22 last v.
Proof.
  intros result.
  assert (X : In enditem (items md)) by (apply nth_In;vm_compute;easy).
  assert (Ready : RootCut.at_root E W0 md parts place ge (o:=c) (RootKind.Adapter inner (proj1 resume)) false
    (RootKind.support W0 md parts place mode) [] last 22 v) by (left;destruct unified;constructor;assumption).
  assert (Built : force_pieces (module_code_allocated md) = Some parts) by (vm_compute;reflexivity).
  assert (Fn : fn enditem = call_function c) by (vm_compute;reflexivity).
  assert (Check : RootReturn.checked enditem (JRet (Tmp (TAtom "out"%string)))) by (vm_compute;reflexivity).
  pose proof (RootReturn.boundary E W0 md parts link place mode ge rep c inner enditem final_st (TAtom "entry"%string)
    (JRet (Tmp (TAtom "out"%string))) t fuel v false (RootKind.support W0 md parts place mode) (proj1 resume) Built X Fn Check) as Bound.
  cbv zeta in Bound. rewrite Fn in Bound.
  assert (Pc : start parts enditem = 22%nat) by (vm_compute;reflexivity). rewrite Pc in Bound.
  specialize (Bound Ready (actual E) budget).
  exact Bound.
Qed.
