(** A floating-point argument starts in the same kind of home as an
    integer. The caller reads the same bits from that home, but the
    calling convention counts integer and floating-point registers
    separately. We keep the original classes until both packets have
    reached their destinations. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64File
  Amd64AllocatedHome Amd64StaticUsesLines Located Gimso SelectRep SelectMoves SelectReturn SelectPacket
  SelectReservation SelectInstall SelectHomes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive mixed rc s u e (R : Z -> cap -> Prop) : list arg -> list Values.word -> list Z -> Prop :=
| empty : mixed rc s u e R [] [] []
| scalar k half src x args xs zs : class_half k = Some half -> input_word half rc s u e src x ->
    mixed rc s u e R args xs zs ->
    mixed rc s u e R (Arg k src::args) (WInt (wrap (width half) x)::xs) (wrap (width half) x::zs)
| pointer src x lw cap args xs zs : pair_input rc s u src x lw ->
    (forall ge, value_x ge e P src = Some (WPtr (mkPtr (wrap S64 x) cap))) ->
    wrap S64 lw = lw -> R lw cap -> mixed rc s u e R args xs zs ->
    mixed rc s u e R (Arg P src::args) (WPtr (mkPtr (wrap S64 x) cap)::xs) (wrap S64 x::lw::zs).

Section Mixed.
Context (rc : rctx) (s u : machine) (e : env) (R : Z -> cap -> Prop)
  (args : list arg) (xs : list Values.word) (zs : list Z).

Lemma mixed_values ge : mixed rc s u e R args xs zs -> map_option (arg_x ge e) args = Some xs.
Proof.
  intro Given. induction Given; [reflexivity| |]; cbn [map_option arg_x].
  - assert (Value : value_x ge e k src = Some (WInt (wrap (width half) x))).
    { pose proof (input_value _ _ _ ge _ _ _ half H0) as V.
      destruct k; try discriminate; injection H as <-; try exact V;
        destruct src as [n|i|]; cbn [value_x] in V |- *; try exact V; try discriminate;
        destruct (lookup n e) as [[| |]|]; try discriminate; exact V. }
    now rewrite Value,IHGiven.
  - now rewrite H0,IHGiven.
Qed.

Lemma mixed_size : mixed rc s u e R args xs zs -> List.length xs = List.length args /\ List.length (Abi.fast_args args) = List.length zs.
Proof.
  intro Given. induction Given; [now split|destruct k; try discriminate|];
    unfold Abi.fast_args in *; cbn; destruct IHGiven as [A B]; now rewrite A,B.
Qed.

Lemma mixed_classes ps : mixed rc s u e R args xs zs -> map (@fst class name) ps = map arg_class args ->
  map word_class (Abi.fast_params ps) = map word_class (Abi.fast_args args).
Proof.
  intro Given. revert ps. induction Given; intros [|[k' n] ps] Eq; try discriminate; [reflexivity| |];
    injection Eq as -> Tail; specialize (IHGiven _ Tail); unfold Abi.fast_params,Abi.fast_args in *.
  - destruct k; try discriminate; cbn; now rewrite IHGiven.
  - cbn. now rewrite IHGiven.
Qed.

Lemma sent (ps : list (class * name)) : mixed rc s u e R args xs zs -> map fst ps = map arg_class args ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) ps xs.
Proof.
  intro Given. revert ps. induction Given; intros [|[q n] ps] E; try discriminate; [constructor| |].
  all: injection E as -> Tail; constructor; try now apply IHGiven.
  - destruct k; try discriminate; injection H as <-; cbn [fst width word_at_class]; do 2 f_equal; apply wrap_wrap.
  - reflexivity.
Qed.

Definition width_of k := match k with Single => S32 | _ => S64 end.
Definition fits_word (w : Plan.word) z := exists half, class_half (word_class w) = Some half /\ wrap (width_of (word_class w)) z = z.

Lemma mixed_fit : mixed rc s u e R args xs zs -> Forall2 fits_word (Abi.fast_args args) zs.
Proof.
  intro Given. induction Given; [constructor| |].
  - destruct k; try discriminate; injection H as <-; constructor; try assumption.
    all: eexists; split; [reflexivity|apply wrap_wider; cbn; lia].
  - constructor; [|constructor; [|assumption]]; exists false; split; try reflexivity; [apply wrap_wrap|assumption].
Qed.

Definition arrived w k loc z := match k with
  | Single => incoming_float w S32 loc = Some z
  | Double => incoming_float w S64 loc = Some z
  | _ => incoming w loc = Some z end.

Lemma mixed_received f w : mixed rc s u e R args xs zs -> map fst (fn_params f) = map arg_class args ->
  Forall2 (fun wl z => arrived w (word_class (fst wl)) (snd wl) z)
    (combine (Abi.fast_args args) (inputs f)) zs ->
  paired w (fun low cap => exists lw, incoming w low = Some lw /\ R lw cap) (args_of f) (bindings f xs).
Proof.
  intros Given Params All. unfold args_of,bindings.
  set (root := fun low cap => exists lw, incoming w low = Some lw /\ R lw cap).
  enough (forall src env, paired w root src env -> paired w root (sources (fn_params f) (inputs f) src)
    (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine (fn_params f) xs) env)) as Bind
    by (apply Bind; now intros n).
  revert Params All. generalize (fn_params f), (inputs f). induction Given;
    intros [|[k' n] ps] ls Eq Lines src0 env Old; try discriminate.
  - exact Old.
  - injection Eq as -> Tail. destruct ls as [|loc ls]; destruct k; try discriminate; injection H as <-;
      inversion Lines as [|l z more zs' Word Rest]; subst; cbn [sources combine fold_left fst snd].
    all: eapply IHGiven; [exact Tail|exact Rest|apply paired_put; [exact Old|]]; try exact Word.
    cbn [describes]. cbn [arrived fst snd word_class] in Word. rewrite Word. cbn [option_map width]. now rewrite wrap_wrap.
  - injection Eq as -> Tail. destruct ls as [|addr [|low ls]]; inversion Lines as [|l z more zs' Word Rest]; subst;
      inversion Rest as [|l z tail ys Lower End]; subst. cbn [sources combine fold_left fst snd].
    eapply IHGiven; [exact Tail|exact End|apply paired_put; [exact Old|]]. split; [exact Word|now exists lw].
Qed.
End Mixed.
