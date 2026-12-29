(** An adapter reads the prefix that its own parameters require.
    The caller chooses which words to write, but the callee chooses
    which words to treat as pointers and which integers to narrow. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AuditWorld Located Gimso SelectRep SelectPacket SelectInline SelectGenericSend SelectWire.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive delivered (R : Z -> cap -> Prop) : list (class * name) -> list Values.word -> list Z -> Prop :=
  | finish : delivered R [] [] []
  | narrow n ps ys zs z : delivered R ps ys zs ->
      delivered R ((W,n)::ps) (WInt (wrap S32 z)::ys) (z::zs)
  | wide n ps ys zs z : delivered R ps ys zs ->
      delivered R ((L,n)::ps) (WInt z::ys) (z::zs)
  | pair n ps ys zs z lw cap : R lw cap -> delivered R ps ys zs ->
      delivered R ((P,n)::ps) (WPtr (mkPtr z cap)::ys) (z::lw::zs).

Definition fetch s v w z := exists i shadow, 0 <= i < 32 /\
  (word_class w = W \/ word_class w = L) /\
  adapter_word false w = (word_class w, Some (AoMem (offset shadow i) "rbx")) /\
  read_at S64 (bytes v) (tls s + offset shadow i) = z.

Definition params i ps := flat_map (fun ik => match snd ik with
  | P => [Wf L (SrcData (fst ik)); Wf L (SrcAux (fst ik))]
  | k => [Wf k (SrcData (fst ik))] end) (Abi.indexed i (map (@fst class name) ps)).

Lemma classes ps i : map word_class (Abi.fast_params ps) = map word_class (params i ps).
Proof.
  revert i. induction ps as [|[k n] ps IH]; [reflexivity|].
  intros i. specialize (IH (i+1)). unfold Abi.fast_params,params in *. destruct k; cbn; now rewrite IH.
Qed.

Definition convert ps args xs := map2_option (fun ft x => generic_word (fst ft) (snd ft) x)
  (combine (map arg_class (firstn (List.length ps) args)) (map (@fst class name) ps))
  (firstn (List.length ps) xs).

Lemma one_conversion R k j x data aux n ps ys zs : R 0 CNone ->
  SelectGenericSend.describes R k x data aux -> In j [W;L;P] -> delivered R ps ys zs ->
  exists y, generic_word k j x = Some y /\
    delivered R ((j,n)::ps) (y::ys) (data::match j with P => aux::zs | _ => zs end).
Proof.
  intros Zero Desc Target Tail. destruct k,x; cbn [SelectGenericSend.describes] in Desc; try contradiction.
  - destruct Desc as [-> [-> Fits]]. destruct Target as [<-|[<-|[<-|[]]]]; eexists; split; try reflexivity.
    + rewrite <- Fits at 1. now constructor.
    + now constructor.
    + now constructor.
  - destruct Desc as [-> [-> Fits]]. destruct Target as [<-|[<-|[<-|[]]]]; eexists; split; try reflexivity.
    + exact (narrow _ _ _ _ _ n0 Tail).
    + now constructor.
    + now constructor.
  - destruct Desc as [-> Lower]. destruct p as [z cap]. destruct Target as [<-|[<-|[<-|[]]]]; eexists; split; try reflexivity.
    + exact (narrow _ _ _ _ _ z Tail).
    + now constructor.
    + now constructor.
Qed.

Lemma converted c R v ps : R 0 CNone -> Forall (fun p => In (fst p) [W;L;P]) ps ->
  forall i args xs, 0 <= i -> i + Z.of_nat (List.length ps) <= 32 ->
  (List.length ps <= List.length args)%nat -> packet_at c R v i args xs ->
  exists ys zs, convert ps args xs = Some ys /\ delivered R ps ys zs /\
    Forall2 (fetch (call_machine c) v) (params i ps) zs.
Proof.
  intros Zero Types. induction Types as [|[j n] ps Kind Types IH]; intros i args xs Low High Enough Sent.
  - exists [],[]. repeat constructor.
  - destruct args as [|[k src] args]; [cbn in Enough; lia|]. destruct xs as [|x xs]; [contradiction|].
    destruct Sent as [(data & aux & [Data Aux] & Desc) Sent]. cbn [List.length] in High,Enough.
    destruct (IH (i+1) args xs ltac:(lia) ltac:(lia) ltac:(lia) Sent) as (ys & zs & Eq & Tail & Reads).
    destruct (one_conversion R k j x data aux n ps ys zs Zero Desc Kind Tail) as (y & Value & Given).
    exists (y::ys),(data::match j with P => aux::zs | _ => zs end). split.
    + unfold convert in *. cbn [List.length firstn map combine map2_option fst snd arg_class].
      now rewrite Value,Eq.
    + split; [exact Given|]. cbn [fst] in Kind. unfold params in *. cbn [map fst Abi.indexed flat_map snd].
      destruct Kind as [<-|[<-|[<-|[]]]]; constructor; try exact Reads.
      all: try (exists i,false; split; [lia|]; split; [auto|]; now split).
      constructor; [exists i,true; split; [lia|]; split; [auto|]; now split|exact Reads].
Qed.

(** The adapter loads a full word even for a narrow integer. The
    compiled body and the IR both use only its low 32 bits. *)
Lemma bind_received w R all ps ys zs : delivered R ps ys zs ->
  incl ps all -> (forall n k, In (k,n) all -> In (P,n) all -> k = P) ->
  forall ls src env, Forall2 (fun l z => incoming w l = Some z) ls zs -> paired_at w R all ps src env ->
  paired_at w R all [] (sources ps ls src)
    (fold_left (fun e px => Term.put (snd (fst px)) (snd px) e) (combine ps ys) env).
Proof.
  intro Given. induction Given; intros Sub Unique ls src env Lines Old; [exact Old|..].
  all: inversion Lines as [|loc z' more tail Word Rest]; subst.
  1,2: cbn [sources combine fold_left fst snd]; eapply IHGiven;
    [intros p M; apply Sub; now right|exact Unique|exact Rest|eapply paired_next; [exact Old|]];
    split; [intro Bad; discriminate (Unique _ _ (Sub _ (or_introl eq_refl)) Bad)|].
  - cbn [SelectRep.describes]. now rewrite Word.
  - exact Word.
  - inversion Rest as [|low lw' rest words Lower End]; subst. cbn [sources combine fold_left fst snd].
    eapply IHGiven; [intros p M; apply Sub; now right|exact Unique|exact End|].
    eapply paired_next; [exact Old|]. split; [apply Sub; now left|]. split; [exact Word|now exists lw].
Qed.

Lemma locations R ps ys zs : delivered R ps ys zs ->
  List.length ys = List.length ps /\
  forall i rs, (List.length zs <= List.length rs)%nat ->
    map word_class (Abi.fast_params ps) = map word_class (params i ps) /\
    bank_locations (map word_class (params i ps)) (map fst rs) 0 0 =
      (map loc (firstn (List.length zs) rs),0,0).
Proof.
  intro Given. induction Given; [now split|..].
  all: destruct IHGiven as [Len IH]; split; [cbn; now rewrite Len|].
  1,2: intros i [|r rs] Fit; [cbn in Fit; lia|]; destruct (IH (i+1) rs ltac:(cbn in Fit; lia)) as [Eq Bank];
    unfold Abi.fast_params,params in *; cbn; now rewrite Eq,Bank.
  intros i [|r [|q rs]] Fit; try (cbn in Fit; lia).
  destruct (IH (i+1) rs ltac:(cbn in Fit; lia)) as [Eq Bank].
  unfold Abi.fast_params,params in *. cbn. now rewrite Eq,Bank.
Qed.

Theorem received md w R f ys zs s v u : delivered R (fn_params f) ys zs ->
  Forall2 (fetch s v) (params 0 (fn_params f)) zs -> overflow_words (direct_mode md f) (initial w) (skipn 4 zs) ->
  (forall n k, In (k,n) (fn_params f) -> In (P,n) (fn_params f) -> k = P) ->
  (forall r, In r (firstn (List.length zs) bank) ->
    get_reg S64 (snd r) (initial w) = get_reg S64 (snd r) (place bank zs u)) ->
  paired_at w R (fn_params f) [] (direct_args md f) (bindings f ys).
Proof.
  intros Given Fetch Extra Unique Read. unfold direct_args,bindings.
  eapply bind_received; [exact Given|apply incl_refl|exact Unique| |now intros n].
  assert (Int : Forall (fun k => float_class k = false) (map word_class (params 0 (fn_params f)))).
  { clear -Fetch. induction Fetch as [|op z xs zs (_ & _ & _ & K & _) Tail IH]; constructor; [destruct K as [->| ->]; reflexivity|exact IH]. }
  assert (Wide : Forall (fun z => wrap S64 z = z) zs).
  { clear -Fetch. induction Fetch as [|op z xs zs (i & shadow & _ & _ & _ & <-) Tail IH]; constructor; [apply wrap_small,read_at_range|exact IH]. }
  unfold inputs,typed_locations. rewrite (classes _ 0). change (form_short_regs Registers) with (map fst bank).
  rewrite (wire_locations (map word_class (params 0 (fn_params f))) zs ltac:(rewrite length_map; exact (Forall2_length Fetch)) Int bank 0),map_app,map_map.
  replace (fun r => direct_location (direct_mode md f) (loc r)) with loc by (destruct (direct_mode md f); reflexivity).
  rewrite <- (firstn_skipn 4 zs) at 3. apply Forall2_app; [|now apply overflow_received].
  assert (First : firstn (List.length (firstn 4 zs)) bank = firstn (List.length zs) bank).
  { rewrite length_firstn. destruct (List.length zs) as [|[|[|[|[|n]]]]]; reflexivity. }
  pose proof (placed_words bank (firstn 4 zs) u w) as Registers. rewrite First in Registers.
  apply Registers; [apply incl_refl|repeat constructor; cbn; intuition discriminate| | |].
  - rewrite length_firstn. apply Nat.le_min_l.
  - rewrite <- (firstn_skipn 4 zs) in Wide. now apply Forall_app in Wide as [Left Right].
  - intros r H. rewrite Read by assumption. destruct zs as [|x [|y [|z [|t [|q tail]]]]]; reflexivity.
Qed.
