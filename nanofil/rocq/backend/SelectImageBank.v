(** The public shim can put the first two stack arguments into
    registers. Every later stack argument needs a load from the frame
    pointer. Its displacement includes the caller's return address
    and the saved frame pointer. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Frame Amd64EmitFrame
  Amd64Survives Amd64AuditInterface SelectRep SelectInstall SelectHomes SelectImageOrdinary SelectImageLoad.
From Backend Require SelectPacket SelectMixedWire SelectImageMoves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma locations f : Forall (available f) (inputs f) /\
  List.length (fast_params (fn_params f)) = List.length (inputs f) /\
  (Forall fits (inputs f) <-> stack_words f <= 268435454).
Proof.
  set (ks := map word_class (fast_params (fn_params f))).
  pose proof (SelectMixedWire.distinct_lanes ks SelectPacket.bank 0 0 (incl_refl _)
    ltac:(repeat constructor; cbn; intuition discriminate) ltac:(lia)) as Bank.
  change (map fst SelectPacket.bank) with (form_short_regs Registers) in Bank.
  assert (Bound : forall kinds rs x s, 0 <= s -> s <= 268435454 ->
    let '(ls,n,_) := bank_locations kinds rs x s in Forall fits ls -> n <= 268435454).
  { induction kinds as [|k rest IH]; intros rs x s Lo Hi; [now intros|].
    cbn [bank_locations]. destruct (float_class k); [destruct (x <? eight)|destruct rs];
      match goal with |- context [bank_locations rest ?r ?a ?b] =>
        specialize (IH r a b); destruct (bank_locations rest r a b) as [[ls n] nx] end;
      intro All; apply IH; try lia; try exact (Forall_inv_tail All);
      pose proof (Forall_inv All) as Fit; cbn [fits] in Fit; apply fits_signed_iff in Fit;
      change (size_modulus S32 / 2) with 2147483648 in Fit; lia. }
  specialize (Bound ks (form_short_regs Registers) 0 0 ltac:(lia) ltac:(lia)).
  unfold inputs,stack_words,typed_locations. fold ks. destruct (bank_locations _ _ _ _) as [[ls n] nx] eqn:E.
  destruct Bank as (_ & _ & Typed & Shape). cbn [fst snd]. split.
  - apply Forall_forall. intros l I. specialize (Shape _ I). destruct l as [s|x|i]; [|exact Shape|].
    2: { cbn [available]. unfold inputs,typed_locations. fold ks. rewrite E. exact I. }
    destruct Shape as [<-|[<-|[<-|[<-|[]]]]]; apply sources; cbn; tauto.
  - split.
    + apply Forall2_length in Typed. unfold ks in Typed. now rewrite length_map in Typed.
    + split; [exact Bound|]. intro Limit. apply Forall_forall. intros l I. specialize (Shape _ I).
      destruct l; try exact Logic.I. cbn [fits]. apply fits_signed_iff.
      change (size_modulus S32 / 2) with 2147483648. lia.
Qed.

(** The emitter builds each group backwards. A property of every
    line splits into a property of the accumulator and one of the
    moves for each word. The public group skips the private words. *)
Definition one rc (mode : option bool) w l := match mode,private_reg w l with
  | Some true, Some r => rprivate_incoming rc r w
  | Some true, None | None, Some _ => []
  | _,_ => rincoming_word rc l w end.

Definition group rc mode ws ls acc := match mode with
  | Some b => rtyped_incoming_acc rc b ws ls acc
  | None => rpublic_incoming_acc rc ws ls acc end.

Local Lemma lines rc mode ws ls acc P : Forall P (group rc mode ws ls acc) <->
  Forall P acc /\ Forall (fun wl => Forall P (one rc mode (fst wl) (snd wl))) (combine ws ls).
Proof.
  assert (Back : forall xs, Forall P (rev xs) <-> Forall P xs).
  { intro xs. split; [intro A; apply Forall_rev in A; now rewrite rev_involutive in A|apply Forall_rev]. }
  revert ls acc. induction ws as [|w ws IH]; intros [|l ls] acc;
    try (destruct mode; cbn [group rtyped_incoming_acc rpublic_incoming_acc combine];
      unfold rev'; rewrite <- rev_alt,Back; intuition constructor).
  assert (Step : group rc mode (w::ws) (l::ls) acc = group rc mode ws ls (rev_append (one rc mode w l) acc))
    by (destruct mode as [[|]|]; reflexivity).
  rewrite Step,IH,rev_append_rev,Forall_app,Back. cbn [combine]. rewrite Forall_cons_iff. cbn [fst snd]. tauto.
Qed.

Local Lemma private w l s : private_reg w l = Some s -> source (reg64 s) /\ fits l.
Proof.
  destruct l as [| |i]; try discriminate. unfold private_reg. destruct (class_half _); [|discriminate].
  destruct (Z.eqb_spec i 0) as [->|N]; [|destruct (Z.eqb_spec i 1) as [->|M]]; try discriminate;
    intro E; injection E as <-; split; try reflexivity; apply sources; cbn; tauto.
Qed.

Section Function.
Context (rc : rctx) (f : func) (p : plan).
Hypothesis Words : pl_incoming p = fast_params (fn_params f).
Hypothesis Ready : frame_ready rc (root_count p).
Hypothesis Fits : frame_encodable (rc_cx rc).

Local Lemma forward mode : Forall fits (inputs f) ->
  Forall real (group rc mode (pl_incoming p) (inputs f) []) ->
  Forall (executable rc f) (group rc mode (pl_incoming p) (inputs f) []).
Proof.
  intro Size. rewrite !lines. intros [_ Real]. split; [constructor|].
  apply Forall_forall. intros [w l] I. apply Forall_forall with (x:=(w,l)) in Real; [|exact I].
  pose proof (in_combine_r _ _ _ _ I) as At. pose proof (proj1 (locations f)) as A.
  apply Forall_forall with (x:=l) in A,Size; [|exact At|exact At].
  cbn [fst snd] in Real |- *. unfold one in Real |- *.
  destruct mode as [[|]|], (private_reg w l) as [s|] eqn:R; try constructor;
    try exact (incoming _ _ _ Ready Fits _ _ A Size Real).
  pose proof (incoming _ _ f Ready Fits w (LocReg s) (proj1 (private _ _ _ R)) Logic.I) as Move.
  unfold rprivate_incoming in Real |- *. destruct (word_class w); try now apply Move.
  constructor; [|exact (Move (Forall_inv_tail Real))].
  destruct (SelectImageMoves.private_lane _ _ _ R) as [->| ->]; intros names im; eexists; reflexivity.
Qed.

Lemma start : stack_words f <= 268435454 -> Forall real (early rc p) -> Forall (executable rc f) (early rc p).
Proof.
  intro Bound. unfold early. rewrite !Forall_app. intros [Real _]. split.
  - destruct (has_private_entry p); [|constructor].
    pose proof (forward (Some true) (proj2 (proj2 (proj2 (locations f))) Bound)) as Run.
    unfold inputs in Run. rewrite <- Words in Run. destruct (typed_locations _ _) as [[ls n] x]. now apply Run.
  - destruct (rc_framed rc); [exact (zeroing _ _ _ Ready Fits _)|constructor].
Qed.

Local Lemma end_group : late rc p = group rc (if has_private_entry p then None else Some false)
  (pl_incoming p) (inputs f) [].
Proof.
  unfold late,inputs. rewrite <- Words. destruct (typed_locations _ _) as [[ls n] x],(has_private_entry p); reflexivity.
Qed.

Lemma finish : stack_words f <= 268435454 -> Forall real (late rc p) -> Forall (executable rc f) (late rc p).
Proof. intro Bound. rewrite end_group. apply forward. now apply (proj2 (proj2 (proj2 (locations f)))). Qed.

Lemma needed : Forall (possible rc f) (late rc p) -> stack_words f <= 268435454.
Proof.
  rewrite end_group,lines. intros [_ All]. destruct (locations f) as [_ [Len Bound]].
  apply Bound. rewrite <- Words in Len. apply Forall_forall. intros l At.
  apply In_nth_error in At as [j At].
  destruct (nth_error (pl_incoming p) j) as [w|] eqn:W.
  2: { apply nth_error_None in W. rewrite Len in W. apply nth_error_None in W. congruence. }
  apply Forall_forall with (x:=(w,l)) in All.
  - cbn [fst snd] in All. unfold one in All. destruct (has_private_entry p), (private_reg w l) eqn:R;
      try exact (required _ _ _ _ All). exact (proj2 (private _ _ _ R)).
  - clear -At W. revert At W. generalize (inputs f),(pl_incoming p).
    induction j as [|j IH]; intros [|a ls] [|b ws] At W; try discriminate.
    + injection At as <-. injection W as <-. now left.
    + right. exact (IH ls ws At W).
Qed.
End Function.
