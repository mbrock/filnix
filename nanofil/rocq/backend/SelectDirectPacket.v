(** A direct call can pass floating-point arguments in XMM registers.
    A private entry uses two extra integer registers for stack words.
    When the packet fits in registers, both entries read the same words. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64File Amd64AuditWorld Amd64AuditTransfer Amd64Xmm
  Amd64AllocatedHome Amd64StaticUsesLines Located Gimso SelectRep SelectFile SelectFragment
  SelectMoves SelectPacket SelectStack SelectSpill SelectReservation SelectCall SelectStubReload
  SelectMixed SelectMixedWire SelectMixedLoad SelectMixedSend SelectMixedCaller SelectWire SelectHomes SelectInstall.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma short_packet ws : (List.length ws <= 4)%nat -> reservation ws = 0.
Proof.
  unfold reservation,typed_locations. rewrite <- (length_map word_class ws) at 1.
  generalize (map word_class ws). intros ks.
  assert (Small : forall rs x, (List.length ks <= List.length rs)%nat -> x + Z.of_nat (List.length ks) <= 8 ->
    snd (fst (bank_locations ks rs x 0)) = 0).
  { induction ks as [|k ks IH]; intros rs x Len Bound; [reflexivity|].
    cbn [bank_locations]. destruct (float_class k).
    - rewrite (proj2 (Z.ltb_lt x eight) ltac:(unfold eight; cbn [List.length] in Bound; lia)).
      specialize (IH rs (x+1) ltac:(cbn in Len; lia) ltac:(cbn [List.length] in Bound; lia)).
      destruct (bank_locations ks rs (x+1) 0) as [[ls n] z]. exact IH.
    - destruct rs; [cbn in Len; lia|].
      specialize (IH rs x ltac:(cbn in Len; lia) ltac:(cbn [List.length] in Bound; lia)).
      destruct (bank_locations ks rs x 0) as [[ls n] z]. exact IH. }
  intro Len. rewrite (Small (form_short_regs Plan.Registers) 0 Len ltac:(lia)). reflexivity.
Qed.

Lemma mixed_bind rc s u e R args xs zs w all ps ls src env :
  mixed rc s u e R args xs zs -> map (@fst class name) ps = map arg_class args ->
  incl ps all -> (forall n k, In (k,n) all -> In (P,n) all -> k = P) ->
  Forall2 (fun wl z => arrived w (word_class (fst wl)) (snd wl) z) (combine (Abi.fast_args args) ls) zs ->
  paired_at w R all ps src env -> paired_at w R all [] (sources ps ls src)
    (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine ps xs) env).
Proof.
  intro Given. revert ps ls src env. induction Given; intros [|[q n] ps] ls src0 env Eq Sub Unique Lines Old; try discriminate.
  - exact Old.
  - injection Eq as -> Tail. pose proof (Sub _ (or_introl eq_refl)) as Member.
    destruct ls as [|loc ls]; destruct k; try discriminate; injection H as <-;
      inversion Lines as [|l z more zs' Word Rest]; subst; cbn [sources combine fold_left fst snd].
    all: eapply IHGiven; [exact Tail|intros a A; apply Sub; now right|exact Unique|exact Rest|eapply paired_next; [exact Old|]].
    all: split; [intro Bad; discriminate (Unique _ _ Member Bad)|]; try exact Word.
    cbn [describes]. cbn [arrived fst snd word_class] in Word. rewrite Word. cbn [option_map width]. now rewrite wrap_wrap.
  - injection Eq as -> Tail. destruct ls as [|addr [|low ls]]; inversion Lines as [|l z more zs' Word Rest]; subst;
      inversion Rest as [|l z tail ys Lower End]; subst. cbn [sources combine fold_left fst snd].
    eapply IHGiven; [exact Tail|intros a A; apply Sub; now right|exact Unique|exact End|].
    eapply paired_next; [exact Old|]. split; [apply Sub; now left|]. split; [exact Word|now exists lw].
Qed.

Lemma mixed_direct md rc s u e R args xs zs w g :
  mixed rc s u e R args xs zs -> map fst (fn_params g) = map arg_class args ->
  (forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P) ->
  (direct_mode md g = false \/ reservation (Abi.fast_args args) = 0) ->
  packet (Abi.fast_args args) zs (initial w) (stack (initial w) + 8) ->
  paired_at w R (fn_params g) [] (direct_args md g) (bindings g xs).
Proof.
  intros Given Params Unique Mode Packet.
  assert (Loc : map (direct_location (direct_mode md g)) (inputs g) = locations (Abi.fast_args args)).
  { unfold inputs,typed_locations. rewrite (mixed_classes _ _ _ _ _ _ _ _ _ Given Params).
    change (map (direct_location (direct_mode md g)) (locations (Abi.fast_args args)) = locations (Abi.fast_args args)).
    rewrite <- (map_id (locations (Abi.fast_args args))) at 2.
    apply map_ext_in. intros [r|r|i] At; try (destruct (direct_mode md g); reflexivity).
    destruct Mode as [->|Empty]; [reflexivity|]. destruct (wire_layout (Abi.fast_args args)) as (_ & _ & _ & _ & Range).
    specialize (Range i At). lia. }
  unfold direct_args,bindings. rewrite Loc. eapply mixed_bind; [exact Given|exact Params|apply incl_refl|exact Unique| |].
  - exact (SelectMixedCaller.received w _ _ (mixed_fit _ _ _ _ _ _ _ _ Given) _ (proj1 (proj2 (wire_layout _))) Packet).
  - intros n. exact (fun p => p).
Qed.

(** The extra registers of a private entry only replace stack words.
    Without stack words the private moves emit no instructions. *)
Lemma private_empty rc ws ls : (forall i, ~ In (LocStack i) ls) ->
  rprivate_stack_args_acc rc ws ls [] = rtyped_stack_args_acc rc ws ls [] /\
  rprivate_reg_args_acc rc ws ls [] = [].
Proof.
  revert ls. induction ws as [|[k src] ws IH]; intros [|loc ls] No; try now split.
  specialize (IH ls ltac:(intros i I; apply (No i); now right)).
  destruct loc as [r|x|i]; [exact IH|exact IH|apply False_ind; apply (No i); now left].
Qed.

Lemma private_lines rc ws target : reservation ws = 0 ->
  direct_lines rc true ws target = (setup rc ws ++ direct_lines rc true [] target) ++ release (reservation ws).
Proof.
  intro Zero. destruct (wire_layout ws) as (_ & _ & _ & _ & Bound).
  destruct (private_empty rc ws (locations ws) ltac:(intros i I; specialize (Bound i I); lia)) as [Stack Reg].
  destruct (caller_lines rc ws (locations ws) 0 []) as [Moves Bank].
  unfold setup,direct_lines,rprivate_call,reservation. unfold locations in *.
  destruct (typed_locations ws Plan.Registers) as [[ls ns] nx]. cbn [fst snd rev app] in *.
  rewrite Stack,Reg,Moves,Bank. unfold reserve,release. cbn [typed_locations bank_locations map]. now rewrite <- !app_assoc.
Qed.

Lemma integer_packet rc s u e R args xs zs : mixed rc s u e R args xs zs ->
  Forall (fun w => word_class w = W \/ word_class w = L) (Abi.fast_args args) -> packed rc s u e R args xs zs.
Proof.
  intro Given. induction Given; intro Types; [constructor| |].
  - destruct k; try discriminate; inversion Types as [|? ? Kind Rest]; subst;
      destruct Kind as [Eq|Eq]; try discriminate; injection H as <-;
      [apply (integer _ _ _ _ _ true)|apply (integer _ _ _ _ _ false)]; auto.
  - inversion Types as [|? ? _ Rest]; subst. inversion Rest; subst.
    eapply SelectPacket.pointer; eauto.
Qed.

Definition extra_moves private ws := andb private (negb (reservation ws =? 0)).
Definition supported private ws := extra_moves private ws = true ->
  Forall (fun w => word_class w = W \/ word_class w = L) ws.

Lemma ordinary_moves private ws : extra_moves private ws = false -> private = false \/ reservation ws = 0.
Proof. unfold extra_moves. destruct private; cbn; intro E; [right|now left]. now apply Bool.negb_false_iff, Z.eqb_eq in E. Qed.

Definition supports private ws := if extra_moves private ws then
  forallb (fun w => match word_class w with W | L => true | _ => false end) ws else true.

Lemma supports_ok private ws : supports private ws = true -> supported private ws.
Proof.
  unfold supports,supported. intros Test Extra. rewrite Extra in Test. apply Forall_forall.
  intros w Member. apply forallb_forall with (x:=w) in Test; [|exact Member]. destruct (word_class w); auto; discriminate.
Qed.
