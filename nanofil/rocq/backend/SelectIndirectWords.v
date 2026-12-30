(** A fast call can cross an integer width boundary without moving a
    register. The caller zeroes the upper half when it writes a W.
    The callee ignores the upper half when it reads a W. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64AuditWorld
  Located Gimso SelectRep SelectInstall SelectMoves SelectPacket SelectGenericWords SelectImport
  SelectReservation SelectMixedWire SelectWire SelectMixed.
From Backend Require SelectGenericRead SelectMixedCaller.
Import ListNotations.
Local Open Scope Z_scope.

Lemma kinds ks ts : same_words ks ts = true -> Forall2 (fun k t => same_words [k] [t] = true) ks ts.
Proof.
  revert ts. induction ks as [|k ks IH]; intros [|t ts] Match; [constructor|..].
  - unfold same_words in Match. cbn [map_option] in Match.
    destruct t, (map_option Semantics.word_class ts); discriminate.
  - unfold same_words in Match. cbn [map_option] in Match.
    destruct k, (map_option Semantics.word_class ks); discriminate.
  - constructor; [|apply IH]; unfold same_words in *; cbn [map_option] in *;
      destruct (map_option Semantics.word_class ks), (map_option Semantics.word_class ts); try discriminate;
      destruct k,t; try reflexivity; try exact Match; simpl in Match;
      try discriminate; now rewrite Bool.andb_false_r in Match.
Qed.

Definition supported args := Forall (fun a => In (arg_class a) [W;L;P;Double]) args.

Lemma converted_words rc s u e R args xs zs ps : mixed rc s u e R args xs zs -> supported args ->
  Forall2 (fun k t => same_words [k] [t] = true) (map (@fst class name) ps) (map arg_class args) ->
  exists ys, convert ps args xs = Some ys /\ SelectGenericRead.adapted R ps ys zs.
Proof.
  intros Given. revert ps. induction Given; intros [|[j n] ps] Ok Match; inversion Match as [|? ? ? ? Kind Tail]; subst.
  { exists []. split; [reflexivity|constructor]. }
  all: inversion Ok as [|? ? Head More]; subst; destruct (IHGiven _ More Tail) as (ys & Eq & Rest); unfold convert in *;
    cbn [length firstn map combine map2_option fst snd arg_class] in *; rewrite Eq.
  - destruct Head as [<-|[<-|[<-|[<-|[]]]]]; try discriminate; injection H as <-;
      destruct j; try discriminate; eexists; split; try reflexivity;
      cbn [generic_word width]; match goal with
      | |- SelectGenericRead.adapted _ ((?k,_)::_) _ (?z::_) =>
        pose proof (SelectGenericRead.number R n k ps ys zs z ltac:(simpl; auto) Rest) as Next;
        cbn in Next; rewrite ?wrap_wrap in Next; try change (z mod 2 ^ 64) with (wrap S64 z);
        rewrite ?wrap_wrap; exact Next end.
  - destruct j; try discriminate. eexists. split; [reflexivity|now constructor].
Qed.

Lemma fast_values rc s u e R args xs zs g r : mixed rc s u e R args xs zs -> supported args ->
  In (fn_ret g) [RVoid; RClass W; RClass L; RClass P; RClass Single; RClass Double] ->
  compatible_result (fn_ret g) (Abi.result_ret r) ->
  same_words (map fst (fn_params g)) (map arg_class args) = true ->
  exists ys, indirect_call_conv g r args xs = Some (Converted ys None) /\ SelectGenericRead.adapted R (fn_params g) ys zs.
Proof.
  intros Given Ok Allowed Ret Match. apply kinds in Match.
  destruct (converted_words _ _ _ _ _ _ _ _ _ Given Ok Match) as (ys & Eq & Sent). exists ys. split; [|exact Sent].
  pose proof (Forall2_length Match) as Len. rewrite !length_map in Len.
  unfold indirect_call_conv. rewrite length_map,Len,Nat.ltb_irrefl. unfold convert in Eq. rewrite Len in Eq.
  unfold arg_class in Eq. rewrite Eq. cbn beta iota.
  destruct Allowed as [T|[T|[T|[T|[T|[T|[]]]]]]]; rewrite <- T in Ret |- *;
    destruct r as [|d k|]; try destruct k; destruct Ret as [E|[[A B]|[A B]]]; discriminate || reflexivity.
Qed.

Lemma bank_match ps args : same_words (map (@fst class name) ps) (map arg_class args) = true ->
  forall rs x s, bank_locations (map Layout.word_class (Abi.fast_params ps)) rs x s =
    bank_locations (map Layout.word_class (Abi.fast_args args)) rs x s.
Proof.
  intro Match. apply kinds in Match. revert args Match.
  induction ps as [|[k n] ps IH]; intros [|[j v] args] Match rs x s; inversion Match as [|? ? ? ? Kind Tail]; subst.
  { reflexivity. }
  specialize (IH args Tail). unfold Abi.fast_params,Abi.fast_args in *.
  destruct k,j; try discriminate; cbn [flat_map app fst snd map Layout.word_class];
    destruct rs as [|r [|r' rs]]; cbn [bank_locations float_class]; now rewrite !IH.
Qed.

Lemma arrived_match ps args : same_words (map (@fst class name) ps) (map arg_class args) = true ->
  forall w ls zs i,
  Forall2 (fun wl z => arrived w (Layout.word_class (fst wl)) (snd wl) z) (combine (Abi.fast_args args) ls) zs ->
  Forall2 (fun wl z => arrived w (Layout.word_class (fst wl)) (snd wl) z) (combine (params i ps) ls) zs.
Proof.
  intro Match. apply kinds in Match. revert args Match.
  induction ps as [|[k n] ps IH]; intros [|[j v] args] Match w ls zs i Read; inversion Match as [|? ? ? ? Kind Tail]; subst.
  { exact Read. }
  specialize (IH args Tail w). unfold params,Abi.fast_args in *.
  destruct k,j; try discriminate; destruct ls as [|l ls]; inversion Read as [|? ? ? ? Word Rest]; subst; constructor; try exact Word.
  all: try exact (IH _ _ (i+1) Rest).
  destruct ls as [|low ls]; inversion Rest as [|? ? ? ? Lower End]; subst; constructor; [exact Lower|exact (IH _ _ (i+1) End)].
Qed.

(** Changing an integer's width leaves it in the same place. Both
    sides count a pointer twice and round the same number of stack
    words up to a multiple of sixteen bytes. *)
Lemma matching_layout ps args : same_words (map (@fst class name) ps) (map arg_class args) = true ->
  reservation (Abi.fast_params ps) = reservation (Abi.fast_args args) /\
  SelectMixedWire.locations (Abi.fast_params ps) = SelectMixedWire.locations (Abi.fast_args args).
Proof.
  intro Match. unfold reservation,SelectMixedWire.locations,typed_locations.
  rewrite (bank_match _ _ Match). now split.
Qed.

(** The caller writes the first stack word just above the return
    address. The receiver reads the same bytes at that offset. *)
Lemma packet_words w rc s u e R args xs zs g : mixed rc s u e R args xs zs ->
  same_words (map fst (fn_params g)) (map arg_class args) = true ->
  SelectMixedWire.packet (Abi.fast_args args) zs (initial w) (Amd64AuditWorld.sp w + 8) ->
  Forall2 (fun wl z => arrived w (Layout.word_class (fst wl)) (snd wl) z) (combine (params 0 (fn_params g)) (inputs g)) zs.
Proof.
  intros Given Match Packet. apply (arrived_match _ _ Match).
  change (inputs g) with (SelectMixedWire.locations (Abi.fast_params (fn_params g))).
  rewrite (proj2 (matching_layout _ _ Match)).
  exact (SelectMixedCaller.received w _ _ (mixed_fit _ _ _ _ _ _ _ _ Given) _
    (proj1 (proj2 (wire_layout (Abi.fast_args args)))) Packet).
Qed.

(** An integer parameter can be narrower than its register. We check
    that the callee reads the right bits and that each pointer still
    refers to a root the caller registered. *)
Lemma entry_words w R (T : Z -> cap -> Prop) g ys zs : SelectGenericRead.adapted R (fn_params g) ys zs ->
  (forall lw cap, R lw cap -> T lw cap) -> Forall (fun z => wrap S64 z = z) zs ->
  Forall2 (fun wl z => arrived w (Layout.word_class (fst wl)) (snd wl) z) (combine (params 0 (fn_params g)) (inputs g)) zs ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params g) ys /\
  paired w (fun low cap => exists lw, incoming w low = Some lw /\ T lw cap) (args_of g) (bindings g ys).
Proof.
  intros Sent Move Fits Lines. split.
  { clear Lines. revert Sent Fits. generalize (fn_params g). intros ps Given.
    induction Given; intros Fits; [constructor|..]; inversion Fits as [|? ? Head Tail]; subst; constructor; auto.
    - destruct H as [<-|[<-|[<-|[]]]]; cbn [fst word_at_class]; do 2 f_equal; try apply wrap_wrap; assumption.
    - inversion Tail; auto. }
  unfold args_of,bindings. set (root := fun low cap => exists lw, incoming w low = Some lw /\ T lw cap).
  enough (forall src env, paired w root src env -> paired w root (sources (fn_params g) (inputs g) src)
    (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine (fn_params g) ys) env)) as Bind
    by (apply Bind; now intros n).
  clear Fits. revert Sent Lines. generalize (fn_params g), (inputs g), 0. intros ps ls i Given. revert ls i.
  induction Given; intros ls i Lines src env Old; [exact Old|..].
  - destruct H as [<-|[<-|[<-|[]]]]; destruct ls as [|loc ls]; inversion Lines as [|? ? ? ? Word Rest]; subst.
    all: cbn [sources combine fold_left fst snd]; eapply IHGiven with (i:=i+1); [exact Rest|apply paired_put; [exact Old|]]; try exact Word.
    cbn [describes]. cbn [arrived fst snd Layout.word_class] in Word. now rewrite Word.
  - destruct ls as [|loc [|low ls]]; inversion Lines as [|? ? ? ? Word Rest]; subst;
      inversion Rest as [|? ? ? ? Lower End]; subst. cbn [sources combine fold_left fst snd].
    eapply IHGiven with (i:=i+1); [exact End|apply paired_put; [exact Old|]]. split; [exact Word|exists lw; auto].
Qed.
