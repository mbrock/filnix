(** Copying the arguments adds an object to the heap. We check that
    the pointers the caller saved before the copy still make sense
    when the function returns. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  SelectStack SelectMap SelectFramedSafety FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime
  PacketPlacement PacketSpace PacketLinks PacketFirst PacketStates PacketFacts PacketScan.
From Backend Require PacketRoot SelectLibrary SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import PacketReplay PacketInputs PacketHeld PacketSurvive PacketDelivery PacketIR Amd64NativeHeap.
From Backend Require SelectRetained SelectGenericSend SelectFramed OpenIR LinkedRows.
From Backend Require Import PacketAccounts PacketPost.
Lemma root_is_zero s D : frame_ok s -> top s = 132376 -> numbered_roots D shared s -> forall x c, roots D x c -> word_at s x = 0.
Proof.
  intros Ok Top Num x c Root. destruct (Z.eq_dec (word_at s x) 0) as [H|NZ]; [exact H|].
  assert (Only : forall a o, linked_frame s (saved_origin s) a o -> a = 132376 /\ o = 12672).
  { intros a o Path. unfold linked_frame,saved_origin in Path. rewrite Top in Path.
    change (frame_chain s 132376 (word_at s 132384) a o) in Path.
    rewrite (proj1 (proj2 (proj2 (proj2 Ok)))) in Path. exact (only_frame _ _ _ Ok Path). }
  destruct Ok as (Fix & Map & Z & O & R).
  assert (Origin : word_at s 12672 = 11968) by exact (proj2 (read_fixed s 12672 Fix ltac:(lia) ltac:(lia))).
  assert (Read : forall d, 0 <= d <= 40 -> read_at S32 (bytes s) (11968+d) = read_at S32 PacketImage.image (11968+d)).
  { intros d I. apply read_at_agree. intros j J. apply Fix. change (0 <= j < 4) in J. lia. }
  destruct (proj2 (proj2 (Num x c Root)) NZ) as [(a & o & i & Path & _ & Ord & Eq)|(a & o & i & j & Path & _ & Aux & _)];
    destruct (Only _ _ Path) as [-> ->].
  2: { unfold aux_index in Aux. cbn zeta in Aux. rewrite Origin,!Read in Aux by lia.
       destruct Aux as (_ & _ & Range). change (1 - 0 - 0 <= i < 1 - 0) in Range. lia. }
  unfold ordinary in Ord. cbn zeta in Ord. rewrite Origin,!Read in Ord by lia. change (0 <= i < 1 - 0 - 0) in Ord.
  replace x with 132392 by lia. exact R.
Qed.
Lemma outside hs ks D C th m0 : authorized shared (kept C) -> m_regions m0 = [] -> outer C = input ->
  registered_generic shared th (targetcall hs xs m0) C D ->
  SelectRetained.holds D (rebind shared D) (targetcall hs xs m0) (post m0) (answer ks) (kept F) (readonly F) (arrays F).
Proof.
  intros Auth Empty Base ((_ & Num & _ & Typed & _) & Private & _ & _ & Pins & HandlePins).
  assert (Keep : frame_unchanged D (pushed hs) (answer ks)).
  { intros x X. apply stack_ok. apply Private in X as [Bad|[Y _]]; [contradiction|]. rewrite Base in Y. change (stack (pushed hs)+8 <= x < 132432) in Y. rewrite sp_push in Y. exact Y. }
  constructor; [exact Keep| | |exact (survives _ _ (ok_push hs) (head_push hs) (ok_answer ks))| |intros b _ Bad; contradiction|].
  - intros x c Root. pose proof (root_is_zero _ D (ok_push hs) (head_push hs) Num _ _ Root) as Z.
    specialize (Typed x c Root). change (home_lower shared (kept C) m0 (readonly C) (pushed hs) (word_at (pushed hs) x) c) in Typed.
    rewrite Z in Typed. rewrite (zero_cap _ _ _ _ _ Auth Empty Typed).
    assert (Same : word_at (answer ks) x = word_at (pushed hs) x).
    { apply read_at_agree. intros i I. apply Keep. apply (proj1 (Num x c Root)). change (0 <= i < 8) in I. lia. }
    rewrite Same,Z. apply zero_lower.
  - apply PlainHandles.plain_separated. intros x X b obj Bad. contradiction.
  - intros i Pin. apply Pins in Pin as [_ [_ [r0 Row]]]. change (object_region i (m_regions m0) = Some r0) in Row. rewrite Empty in Row. discriminate.
  - intros kind i Pin. apply HandlePins in Pin as [_ Held]. contradiction (Auth kind i Held).
Qed.
Lemma retained_answer ks D m0 : m_regions m0 = [] -> retained (rebind shared D) input (post m0) (answer ks) (kept F) (readonly F) (arrays F).
Proof.
  intro Empty. constructor.
  - split; [intros x X; apply (proj1 (proj2 (ok_answer ks)))|]. split; [exact (proj1 (ok_answer ks))|right].
    split; [exact (proj1 (post_blank _ Empty))|]. assert (L : low_check (answer ks) = true) by (vm_compute; reflexivity).
    intros x X. apply low_bytes; [exact L|lia].
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros g Bad. contradiction.
  - intros a Map Change. constructor; intros; contradiction.
  - intros n g flag. discriminate.
  - intros x P b obj Bad. contradiction.
  - apply PlainHandles.empty_shadows.
  - exact (PacketDelivery.metadata D _ _ (proj1 (proj2 initial)) (proj1 (ok_answer ks))).
Qed.
