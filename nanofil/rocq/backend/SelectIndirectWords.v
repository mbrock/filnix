(** A fast call can cross an integer width boundary without moving a
    register. The caller zeroes the upper half when it writes a W.
    The callee ignores the upper half when it reads a W. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64AuditWorld
  Located Gimso SelectRep SelectInstall SelectMoves SelectPacket SelectGenericWords SelectImport
  SelectReservation SelectMixedWire SelectWire.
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

Lemma converted_words rc s u e R args xs zs ps : packed rc s u e R args xs zs ->
  Forall2 (fun k t => same_words [k] [t] = true) (map (@fst class name) ps) (map arg_class args) ->
  exists ys, convert ps args xs = Some ys /\ delivered R ps ys zs.
Proof.
  intros Given. revert ps. induction Given; intros [|[j n] ps] Match; inversion Match as [|? ? ? ? Kind Tail]; subst.
  { exists []. split; [reflexivity|constructor]. }
  all: destruct (IHGiven _ Tail) as (ys & Eq & Rest); unfold convert in *;
    cbn [length firstn map combine map2_option fst snd arg_class] in *; rewrite Eq.
  - destruct half,j; try discriminate; eexists; split; try reflexivity; try now constructor.
    change (delivered R ((W,n)::ps) (WInt (wrap S32 x)::ys) (wrap S32 x::zs)).
    rewrite <- (wrap_wrap S32 x) at 1. now constructor.
  - destruct j; try discriminate. eexists. split; [reflexivity|now constructor].
Qed.

Lemma fast_values rc s u e R args xs zs g r : packed rc s u e R args xs zs ->
  In (fn_ret g) [RVoid; RClass W; RClass L; RClass P; RClass Single; RClass Double] ->
  compatible_result (fn_ret g) (Abi.result_ret r) ->
  same_words (map fst (fn_params g)) (map arg_class args) = true ->
  exists ys, indirect_call_conv g r args xs = Some (Converted ys None) /\ delivered R (fn_params g) ys zs.
Proof.
  intros Given Allowed Ret Match. apply kinds in Match.
  destruct (converted_words _ _ _ _ _ _ _ _ _ Given Match) as (ys & Eq & Sent). exists ys. split; [|exact Sent].
  pose proof (Forall2_length Match) as Len. rewrite !length_map in Len.
  unfold indirect_call_conv. rewrite length_map,Len,Nat.ltb_irrefl. unfold convert in Eq. rewrite Len in Eq.
  unfold arg_class in Eq. rewrite Eq. cbn beta iota.
  destruct Allowed as [T|[T|[T|[T|[T|[T|[]]]]]]]; rewrite <- T in Ret |- *;
    destruct r as [|d k|]; try destruct k; destruct Ret as [E|[[A B]|[A B]]]; discriminate || reflexivity.
Qed.

(** Changing an integer's width leaves it in the same place. Both
    sides count a pointer twice and round the same number of stack
    words up to a multiple of sixteen bytes. *)
Lemma matching_layout rc s u e R args xs zs ps ys : packed rc s u e R args xs zs ->
  delivered R ps ys zs ->
  reservation (Abi.fast_params ps) = reservation (Abi.fast_args args) /\
  SelectMixedWire.locations (Abi.fast_params ps) = SelectMixedWire.locations (Abi.fast_args args).
Proof.
  intros Given Sent.
  assert (Left : length (Abi.fast_params ps) = length zs /\
    Forall (fun w => float_class (Layout.word_class w) = false) (Abi.fast_params ps)).
  { clear Given. induction Sent; unfold Abi.fast_params in *; cbn; [split; constructor|..].
    all: destruct IHSent as [Len Rest]; split; [now rewrite Len|repeat constructor; assumption]. }
  assert (Right : Forall (fun w => float_class (Layout.word_class w) = false) (Abi.fast_args args)).
  { clear Left Sent. induction Given; [constructor|destruct half|]; unfold Abi.fast_args in *; cbn; repeat constructor; assumption. }
  destruct Left as [L Types]. pose proof (proj2 (packed_size _ _ _ _ _ _ _ _ Given)) as Len.
  split.
  - now rewrite (proj1 (reservation_size _ Types)),(proj1 (reservation_size _ Right)),L,Len.
  - unfold SelectMixedWire.locations,typed_locations. change (form_short_regs Registers) with (map fst bank).
    rewrite (wire_locations (map Layout.word_class (Abi.fast_params ps)) zs ltac:(now rewrite length_map,L) ltac:(now apply Forall_map) bank 0).
    now rewrite (wire_locations (map Layout.word_class (Abi.fast_args args)) zs ltac:(now rewrite length_map,Len) ltac:(now apply Forall_map) bank 0).
Qed.

(** The caller writes the first stack word just above the return
    address. The receiver reads the same bytes at that offset. *)
Lemma packet_words w rc s u e R args xs zs : packed rc s u e R args xs zs ->
  SelectMixedWire.packet (Abi.fast_args args) zs (initial w) (Amd64AuditWorld.sp w + 8) ->
  Forall2 (fun l z => incoming w l = Some z) (SelectMixedWire.locations (Abi.fast_args args)) zs.
Proof.
  intros Given Packet. pose proof (proj1 (proj2 (wire_layout (Abi.fast_args args)))) as Shape.
  assert (Types : Forall (fun k => float_class k = false) (map Layout.word_class (Abi.fast_args args))).
  { clear Packet Shape. induction Given; [constructor|destruct half|]; unfold Abi.fast_args in *; cbn; repeat constructor; assumption. }
  clear Given. unfold SelectMixedWire.packet in Packet. revert zs Packet Shape Types.
  generalize (SelectMixedWire.locations (Abi.fast_args args)). generalize (Abi.fast_args args).
  intros ws. induction ws as [|word ws IH]; intros ls zs Packet Shape Types;
    inversion Shape as [|? loc ? rest Lane Tail]; subst; inversion Packet as [|? z ? more First Rest]; subst; constructor.
  inversion Types as [|? ? Int Next]; subst. destruct loc as [name|x|i]; cbn [carried fst snd permitted_lane] in *.
  - destruct First as (q & [D|[D|[D|[D|[]]]]] & Eq); inversion D; subst; reflexivity.
  - destruct Lane as [Bad _]. congruence.
  - cbn [incoming]. now rewrite First.
  - inversion Types; subst. eapply IH; eassumption.
Qed.

(** An integer parameter can be narrower than its register. We check
    that the callee reads the right bits and that each pointer still
    refers to a root the caller registered. *)
Lemma entry_words w R (T : Z -> cap -> Prop) g ys zs : delivered R (fn_params g) ys zs ->
  (forall lw cap, R lw cap -> T lw cap) -> Forall (fun z => wrap S64 z = z) zs ->
  Forall2 (fun l z => incoming w l = Some z) (inputs g) zs ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params g) ys /\
  paired w (fun low cap => exists lw, incoming w low = Some lw /\ T lw cap) (args_of g) (bindings g ys).
Proof.
  intros Sent Move Fits Lines. split.
  { clear Lines. revert Sent Fits. generalize (fn_params g). intros ps Given.
    induction Given; intros Fits; [constructor|..]; inversion Fits as [|? ? Head Tail]; subst; constructor; auto.
    - cbn [fst word_at_class]. do 2 f_equal. apply wrap_wrap.
    - cbn [fst word_at_class]. do 2 f_equal. assumption.
    - inversion Tail; auto. }
  unfold args_of,bindings. set (root := fun low cap => exists lw, incoming w low = Some lw /\ T lw cap).
  enough (forall src env, paired w root src env -> paired w root (sources (fn_params g) (inputs g) src)
    (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine (fn_params g) ys) env)) as Bind
    by (apply Bind; now intros n).
  clear Fits. revert Sent Lines. generalize (fn_params g), (inputs g). intros ps ls Given. revert ls.
  induction Given; intros ls Lines src env Old; [exact Old|..].
  all: inversion Lines as [|loc z' more tail Word Rest]; subst.
  1,2: cbn [sources combine fold_left fst snd]; eapply IHGiven; [exact Rest|apply paired_put; [exact Old|]].
  - cbn [describes]. now rewrite Word.
  - exact Word.
  - inversion Rest as [|low lw' rest words Lower End]; subst. cbn [sources combine fold_left fst snd].
    eapply IHGiven; [exact End|apply paired_put; [exact Old|]]. split; [exact Word|exists lw; auto].
Qed.
