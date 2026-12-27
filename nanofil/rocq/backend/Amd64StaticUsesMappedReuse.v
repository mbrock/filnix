(** We start at a [[raw-access|raw access]] that reuses a
    previous check. We follow this occurrence to the computed
    line index in the emitted function. The address and the
    earlier visits that justify its use refer to that index.

    A scalar move has one payload instruction. A pointer
    read can involve several reads of metadata. For an x87
    transfer we locate the ten-byte operand and recover its
    address before the x87 sequence starts. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate Walk.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Amd64Word
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64LoopOperand
  Amd64LoopAttempt Amd64LoopAccess Amd64NativeReuseSetup Amd64NativeReuse
  Amd64NativeReusePlan Amd64NativeReuseSites Amd64NativeReuseFlight
  Amd64NativeReusePointer Amd64PointerReadAttemptState Amd64PointerReadAttemptEntry
  Amd64PointerReadAttempt Amd64ScalarMove Amd64ReusePosition Amd64StaticUses
  Amd64StaticUsesKinds Amd64StaticUsesReuse Amd64StaticUsesHistory Amd64StaticUsesTransfer
  Amd64StaticUsesIndex Amd64StaticUsesSelect Amd64StaticUsesMap Amd64StaticUsesMappedX87.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Which transfer applies?

    Fusion preserves the type and the permission requested
    by the original instruction. We use both to distinguish
    ordinary moves from extended precision transfers and
    pointer reads. *)

Definition payload_kind ac :=
  match ac with
  | ALoadPointer _ _ _ _ => Some (XPtr,Read)
  | AStorePointer _ _ _ _ => Some (XPtr,Write)
  | _ => integer_kind ac
  end.

Lemma selected_payload_kind storage raw q dst ac x off need :
  Fuse.proven_access storage raw q dst = Some ac ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  payload_kind ac = Some (x,need).
Proof.
  unfold Fuse.proven_access.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t; try discriminate
  end; intros Found Raw; injection Found as <-; try discriminate;
    injection Raw as _ <- _ <-; reflexivity.
Qed.

Lemma reuse_cases ac p x need :
  reuse_family ac -> access_place ac = AtValue p -> payload_kind ac = Some (x,need) ->
  (exists z, scalar_payload ac = Some z) \/
  (exists d delta, ac = ALoadPointer d delta load_effects (AtValue p) /\ x = XPtr /\ need = Read) \/
  extended_payload ac x need.
Proof.
  intros Family Place Kind. destruct Family.
  - left. exists z. destruct ac as [d k t delta dst|w delta v dst| | | |]; try exact H.
    + destruct k,t; first [exact H|discriminate H].
    + destruct w; first [exact H|discriminate H].
  - right. left. exists d,off. change (place = AtValue p) in Place.
    subst place. now injection Kind as <- <-.
  - left. eexists. reflexivity.
  - left. eexists. reflexivity.
  - right. right. injection Kind as <- <-. constructor.
  - destruct H as [-> | [-> | ->]]; try (left; eexists; reflexivity).
    right. right. injection Kind as <- <-. constructor.
Qed.

(** ## Visits to this occurrence

    The computed line index determines where the address
    setup begins. We choose the runtime, the entry label and
    the particular visit only after fixing that index. *)

Inductive reuse_at_line code first em b i ac p x need raw q : Prop :=
| ScalarAtLine z :
    scalar_payload ac = Some z ->
    (forall rt hs entry s n t,
      arrives rt hs entry code s n (first + reuse_offset em p ac) t ->
      reuse_attempt rt hs entry code s first em ac p z n t /\
      scalar_after_history rt hs entry code s first em ac p x need raw q z n t) ->
    reuse_at_line code first em b i ac p x need raw q
| PointerAtLine d delta :
    ac = ALoadPointer d delta load_effects (AtValue p) ->
    x = XPtr -> need = Read ->
    (forall rt hs entry s part n v,
      let lo := lookup_first first em p delta in
      (read_entry code entry lo part \/
       private_read_labels code entry lo (reuse_context em) b (decimal i)) ->
      arrives rt hs entry code s n (lo + read_offset part) v ->
      reuse_read_attempt rt hs entry code s first em p delta part n v /\
      read_after_history rt hs entry code s first em p delta raw q part n v) ->
    reuse_at_line code first em b i ac p x need raw q
| ExtendedAtLine :
    extended_payload ac x need ->
    extended_reuse_at code first em ac p x need raw q ->
    reuse_at_line code first em b i ac p x need raw q.

Theorem transfers_at_line code first em b i ac p x need raw q :
  reuse_family ac -> access_place ac = AtValue p ->
  Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac ->
  Validate.raw_access raw = Some (q,x,Fuse.access_offset ac,need) ->
  placed_at code first (reuse_lines em b i ac) ->
  reuse_at_line code first em b i ac p x need raw q.
Proof.
  intros Family Place Selected Raw Lines.
  pose proof (selected_payload_kind _ _ _ _ _ _ _ _ Selected Raw) as Kind.
  destruct (reuse_cases _ _ _ _ Family Place Kind) as [(z & Width)|[(d & delta & -> & -> & ->)|Ext]].
  - eapply ScalarAtLine; [exact Width|]. intros rt hs entry s n t Seen.
    pose proof (scalar_attempted_reuse _ _ _ _ _ _ _ _ _ _ _ _ _ _ Place Width Lines Seen) as Try.
    split; [exact Try|].
    exact (scalar_history_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Place Selected Raw Width Lines Try).
  - eapply PointerAtLine; [reflexivity|reflexivity|reflexivity|].
    intros rt hs entry s part n v lo Safe Seen.
    assert (Try : reuse_read_attempt rt hs entry code s first em p delta part n v).
    { eapply attempted_reuse_read; [exact Lines| |exact Seen].
      destruct Safe as [Checked|Private]; [exact Checked|].
      destruct (reuse_read_lines em b i p d delta) as (tail & Setup).
      rewrite Setup in Lines. destruct (placed_split _ _ _ _ Lines) as [_ Body].
      destruct (placed_split _ _ _ _ Body) as [Region _].
      intros _. exact (private_read_entry _ _ _ _ _ _ Region Private). }
    split; [exact Try|]. exact (read_history_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ Raw Try).
  - apply ExtendedAtLine; [exact Ext|].
    exact (extended_reused_operand _ _ _ _ _ _ _ _ _ _ _ Place Ext Raw Lines).
Qed.

(** ## The selected pointer and proof

    The live fact fixes the pointer that fusion chose. The
    plan index identifies the instruction that reloads it
    in the selected block. This remains true when two uses
    of the same proof compile to identical code. *)

Lemma reused_selection_lines sy f pl pb j body ac :
  selected_lines sy f pl pb j (FReused ac) body ->
  exists em, reuse_emission f pl em /\
    body = reuse_lines em (pb_label pb) (Z.of_nat j) ac.
Proof.
  unfold selected_lines. destruct (setjmp_func f) eqn:Stack.
  - intros Lines. exists (ReuseStack (plan_ctx pl)). exact (conj (conj Stack eq_refl) Lines).
  - intros (rc & ei & _ & Homes & Id & Pick & Lines).
    exists (ReuseAllocated rc). split; [exact (conj Stack Homes)|].
    cbn [chosen_access] in Pick. rewrite Id in Pick. subst ei. exact Lines.
Qed.

Definition mapped_reuse sy md f pl code ordinal b k raw q x off need :=
  let i := Z.of_nat (plan_index (b_insts b) k) in
  exists live fa em ac first,
    let p := f_p fa in
    let once := s_once (fn_src md f) in
    let lines := reuse_lines em (b_label b) i ac in
    position_facts md f b k = Some (live,None) /\
    fact_of q live = Some fa /\
    (covered_access raw q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = true \/
     hull_covered raw q p (f_lo fa) (f_al fa) live once = true) /\
    Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac /\
    access_place ac = AtValue p /\ Fuse.access_offset ac = off /\
    reusable_kind ac /\ (-2147483648 <= off <= 2147483647)%Z /\
    reuse_emission f pl em /\
    located_lines sy f pl ordinal k = Some (first,lines) /\
    placed_at code first lines /\
    reuse_at_line code first em (b_label b) i ac p x need raw q.

Theorem reused_position sy md f pl code ordinal b k raw q x off need :
  lower_function sy f = Some pl ->
  pending_check (b_insts b) k = None ->
  standalone_kind raw q x off need ->
  static_reuse md f pl code b k raw q ->
  positioned_use sy md f pl code ordinal b k raw q ->
  mapped_reuse sy md f pl code ordinal b k raw q x off need.
Proof.
  intros Lower Pending (Raw & _ & _ & Supported) (live & fa & At & Fact & Covers & _)
    (pb & fi & first & body & Plan & Label & Inst & Use & Position & Selection & Lines).
  unfold fused_use in Use. rewrite Pending in Use.
  destruct Use as (live' & fa' & ac & At' & Fact' & -> & Selected).
  rewrite At in At'. injection At' as <-. rewrite Fact in Fact'. injection Fact' as <-.
  destruct (reused_selection_lines _ _ _ _ _ _ _ Selection) as (em & Emitter & Eq).
  rewrite Label in Eq. subst body.
  destruct (reused_access_fields _ _ _ _ _ _ _ Selected Raw) as (Place & Delta & _).
  destruct (Supported _ _ Selected) as (Kind & Family).
  destruct (planned_reuse _ _ _ _ _ Lower (nth_error_In _ _ Plan) (nth_error_In _ _ Inst))
    as (p & _ & _ & Range & _). rewrite Delta in Range.
  exists live,fa,em,ac,first.
  split; [exact At|]. split; [exact Fact|]. split; [exact Covers|].
  split; [exact Selected|]. split; [exact Place|]. split; [exact Delta|].
  split; [exact Kind|]. split; [exact Range|]. split; [exact Emitter|].
  split; [exact Position|]. split; [exact Lines|].
  rewrite <- Delta in Raw.
  exact (transfers_at_line _ _ _ _ _ _ _ _ _ _ _ Family Place Selected Raw Lines).
Qed.

Corollary classified_native_position sy md f pl code ordinal b k raw rest q x off need :
  Validate.valid md = Some true -> In (IFunc f) md ->
  nth_error (fn_blocks f) ordinal = Some b ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  positioned_use sy md f pl code ordinal b k raw q /\
  (required_pair f pl code b k raw rest q off \/
   (pending_check (b_insts b) k = None /\
    mapped_reuse sy md f pl code ordinal b k raw q x off need)).
Proof.
  intros Valid Fn Block Here Raw Lower Emit.
  pose proof (indexed_native_use _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Raw Lower Emit)
    as Position. split; [exact Position|].
  destruct (classified_position _ _ _ _ _ _ _ _ _ _ _ _ _
    Valid Fn (nth_error_In _ _ Block) Here Raw Lower Emit) as [Pair|(Pending & Kind & Reuse)].
  - now left.
  - right. split; [exact Pending|].
    exact (reused_position _ _ _ _ _ _ _ _ _ _ _ _ _ Lower Pending Kind Reuse Position).
Qed.
