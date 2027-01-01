(** A stack argument sits above the saved frame pointer and the
    return address. The symbolic machine checks the displacement of
    each load. The object encoder writes four bytes even when the
    displacement does not fit. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Frame Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64AuditDecode Amd64AllocatedHome Amd64EmitFrame
  Amd64EmitStack Amd64File Amd64Xmm SelectRep SelectInstall.
From Backend Require Encode SelectImagePrefix SelectImageMoves SelectMixedBank.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition real l := forall msg, l <> ins0 todo_op [sym msg].
Definition executable rc f l := forall names im, exists out, transfer rc f names im l = Some out.
Definition possible rc f l := exists names im out, transfer rc f names im l = Some out.

Lemma execute rc f ls names im : Forall (executable rc f) ls -> exists out, compute rc f names im ls = Some out.
Proof.
  intro All. revert im. induction All as [|l ls One All IH]; intro im; [now exists im|].
  destruct (One names im) as [mid Step]. cbn [compute]. rewrite Step. apply IH.
Qed.

Lemma executed rc f ls names im out : compute rc f names im ls = Some out -> Forall (possible rc f) ls.
Proof.
  revert im. induction ls as [|l ls IH]; intros im Run; [constructor|].
  cbn [compute] in Run. destruct (transfer _ _ _ _ _) as [mid|] eqn:T; [|discriminate].
  constructor; [now exists names,im,mid|now apply (IH mid)].
Qed.

Definition size_of (half : bool) := if half then S32 else S64.
Definition source s := exists r, readable_reg r = true /\ spells s r /\
  register (reg32_of_full s) = Some (S32,r).

Lemma sources s : In s ["rax";"rsi";"rdx";"rcx";"r8";"r9"] -> source s.
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; unfold source; eexists; repeat split; reflexivity.
Qed.

Local Lemma copy rc f s half h : source s ->
  executable rc f (ins "mov" (class_suffix half)
    [reg (if half then reg32_of_full s else s);reg (hreg_at h half)]).
Proof.
  intros [r [Read [Full Half]]] names im. unfold spells in Full.
  assert (D : register (hreg_at h half) = Some (size_of half,home_register h)) by (destruct h,half; reflexivity).
  assert (M : movable (home_register h) = true) by (destruct h; reflexivity).
  destruct half; lazy -[register hreg_at reg32_of_full move]; rewrite D;
    [rewrite Half|rewrite Full]; cbn [move size_of]; rewrite Read,M; eexists; reflexivity.
Qed.

Definition fits l := match l with
  | LocStack i => fits_signed S32 (16 + 8*i) = true
  | _ => True end.

Lemma load rc f half i dst r : In (LocStack i) (inputs f) -> fits (LocStack i) ->
  register dst = Some (size_of half,r) -> movable r = true ->
  executable rc f (ins "mov" (class_suffix half) [mem (sixteen + eight*i) "rbp";reg dst]).
Proof.
  intros I Fit D M names im. cbn [fits] in Fit. unfold sixteen,eight.
  assert (Stack : stack_arg f (16+8*i) = true) by
    (apply existsb_exists; exists (LocStack i); split; [exact I|apply Z.eqb_refl]).
  destruct half; cbn [size_of] in D; lazy -[fits_signed sized_source sized_register move Z.add Z.mul];
    rewrite Fit; unfold sized_register; rewrite D; cbn [move read_source size_eqb]; rewrite M,Stack; eexists; reflexivity.
Qed.

Lemma loaded rc f half i dst : possible rc f (ins "mov" (class_suffix half)
  [mem (sixteen + eight*i) "rbp";reg dst]) -> fits (LocStack i).
Proof.
  intros (names & im & out & Run). unfold sixteen,eight in Run. cbn [fits].
  destruct (fits_signed _ _) eqn:Fit; [reflexivity|].
  destruct half; lazy -[fits_signed sized_source sized_register move Z.add Z.mul] in Run;
    rewrite Fit in Run; discriminate.
Qed.

Local Lemma lane rc f k i : 0 <= i < 8 -> Forall (executable rc f) (from_xmm k (xmm_reg i) "a").
Proof.
  intro I. destruct (SelectMixedBank.xmm_name _ I) as [r [R _]].
  constructor; [|constructor]. intros names im. destruct k;
    lazy -[xmm_register xmm_reg put_reg]; rewrite R; eexists; reflexivity.
Qed.

Section Frame.
Context (rc : rctx) (count : Z) (f : func).
Hypothesis Ready : frame_ready rc count.
Hypothesis Fits : frame_encodable (rc_cx rc).

Lemma store d s : frame_word (rc_cx rc) d -> source s ->
  executable rc f (ins "mov" "q" [reg s;mem (-d) "rbp"]).
Proof.
  intros B [r [R [D _]]] names im. destruct (SelectImagePrefix.word _ _ Ready Fits _ B) as [Fit Test].
  pose proof (decode_stack_store _ _ _ Fit D) as Dec. unfold ins in Dec |- *.
  cbn [transfer]. rewrite Dec. cbn [move store_source]. rewrite R,Z.opp_involutive,Test. eexists. reflexivity.
Qed.

(** Both entry paths spill the same two registers. The shim supplies
    stack words and a direct call supplies register words. Neither path
    has to clear the upper half of a [Single] before entry. *)
Lemma private_float names im n d i r (single : bool) :
  let w := Wf (if single then Single else Double) (SrcSlot (KTmp n)) in
  let lane := if i =? 0 then RSI else RAX in
  let src := registers im lane in
  private_reg w (LocStack i) = Some r ->
  Maps.nm_find n (rc_reg rc) = None -> slot (rc_cx rc) (KTmp n) = Some d ->
  compute rc f names im (rprivate_incoming rc r w) =
    Some (if single then put_slot (put_reg im lane (Low src)) d (Low src) else put_slot im d src).
Proof.
  cbv zeta. intros Lane Spilled Slot.
  destruct (SelectImagePrefix.word _ _ Ready Fits d (word_bounds _ _ Ready _ _ Slot)) as [Fit Test].
  unfold private_reg in Lane. destruct single; cbn [word_class class_half] in Lane;
    destruct (Z.eqb_spec i 0) as [->|N]; try (destruct (Z.eqb_spec i 1) as [->|M]; [|discriminate]);
    injection Lane as <-; cbn [rprivate_incoming word_class rincoming_word rstore_key];
    rewrite Spilled; unfold slot_store,with_slot; rewrite Slot;
    cbn [compute]; lazy -[fits_signed Z.opp move registers put_slot put_reg compute];
    rewrite Fit; cbn [move store_source]; rewrite Z.opp_involutive,Test; reflexivity.
Qed.

Local Lemma spill k s : source s -> Forall real (slot_store (rc_cx rc) s k) ->
  Forall (executable rc f) (slot_store (rc_cx rc) s k).
Proof.
  intro S. unfold slot_store,with_slot. destruct (slot _ _) as [d|] eqn:D; intro Lines.
  - constructor; [exact (store _ _ (word_bounds _ _ Ready _ _ D) S)|constructor].
  - exfalso. exact (Forall_inv Lines "no slot" eq_refl).
Qed.

Local Lemma receive k s : source s -> Forall real (rstore_key rc s k) ->
  Forall (executable rc f) (rstore_key rc s k).
Proof.
  intro S. destruct k; try (apply spill; exact S). cbn [rstore_key].
  destruct (Maps.nm_find _ _); [intro; constructor; [now apply copy|constructor]|now apply spill].
Qed.

Definition available l := match l with
  | LocReg r => source (reg64 r)
  | LocXmm x => exists i, 0 <= i < 8 /\ x = xmm_reg i
  | LocStack i => In (LocStack i) (inputs f) end.

Local Lemma stack k half i : In (LocStack i) (inputs f) -> fits (LocStack i) ->
  Forall real (slot_store (rc_cx rc) "rax" k) ->
  Forall (executable rc f) (ins "mov" (class_suffix half)
    [mem (sixteen + eight*i) "rbp";reg (reg_name "a" half)] :: slot_store (rc_cx rc) "rax" k).
Proof.
  intros I Fit S. constructor.
  - apply (load _ _ _ _ _ RAX I Fit); destruct half; reflexivity.
  - apply spill; [apply sources; now left|exact S].
Qed.

(** A missing home produces a diagnostic line instead of a store.
    Successful object encoding excludes that line. A stack load needs
    a separate bound even when the encoder accepted it. *)
Lemma incoming w l : available l -> fits l -> Forall real (rincoming_word rc l w) ->
  Forall (executable rc f) (rincoming_word rc l w).
Proof.
  intros A Fit. destruct w as [c src]. destruct src; try (intro Bad; exfalso; exact (Forall_inv Bad "incoming source" eq_refl)).
  destruct l as [s|x|i]; cbn [rincoming_word].
  - exact (receive _ _ A).
  - destruct A as (i & I & ->). rewrite !Forall_app. intros [_ S]. split; [now apply lane|].
    apply receive; [apply sources; now left|exact S].
  - destruct (class_half c) as [half|]; [|intro Bad; exfalso; exact (Forall_inv Bad "incoming class" eq_refl)].
    match goal with |- context [match ?k with KTmp _ => _ | _ => _ end] => destruct k end;
      try (intro S; apply stack; [exact A|exact Fit|exact (Forall_inv_tail S)]).
    destruct (Maps.nm_find _ _) as [h|]; intro S; [|apply stack; [exact A|exact Fit|exact (Forall_inv_tail S)]].
    constructor; [|constructor]. apply (load _ _ _ _ _ (home_register h) A Fit);
      destruct h; try reflexivity; destruct (half || _); reflexivity.
Qed.

Lemma required w l : Forall (possible rc f) (rincoming_word rc l w) -> fits l.
Proof.
  destruct l as [| |i]; try (intros; exact I). intro All.
  assert (Bad : forall msg, Forall (possible rc f) (todo msg) -> False).
  { intros msg X. destruct (Forall_inv X) as (names & im & out & Run). discriminate. }
  destruct w as [c src]. destruct src; try (exfalso; eapply Bad; exact All). cbn [rincoming_word] in All.
  destruct (class_half c); [|exfalso; eapply Bad; exact All].
  match type of All with context [match ?k with KTmp _ => _ | _ => _ end] => destruct k end;
    try destruct (Maps.nm_find _ _); exact (loaded _ _ _ _ _ (Forall_inv All)).
Qed.

Lemma zeroing skip : Forall (executable rc f) (rlowers_zeroing count (cx_base (rc_cx rc)) skip).
Proof.
  assert (Stores : forall n i, 0 <= i -> i + Z.of_nat n <= count ->
    Forall (executable rc f) (rlower_entry_stores n i (cx_base (rc_cx rc)) skip)).
  { induction n as [|n IH]; intros i Lo Hi; [constructor|]. cbn [rlower_entry_stores].
    apply Forall_app. split; [|apply IH; lia]. destruct (existsb _ _); [constructor|].
    constructor; [|constructor]. unfold sixteen,eight.
    replace (16 + 8*i - cx_base (rc_cx rc)) with (-(cx_base (rc_cx rc) - 16 - 8*i)) by lia.
    apply store; [exact (proj1 (SelectImageMoves.root _ _ Ready i ltac:(lia)))|apply sources; now left]. }
  pose proof (base_bounds _ _ Ready). specialize (Stores (Z.to_nat count) 0 ltac:(lia) ltac:(lia)).
  unfold rlowers_zeroing. destruct (rlower_entry_stores _ _ _ _); [constructor|].
  constructor; [|exact Stores]. intros names im. eexists. reflexivity.
Qed.
End Frame.
