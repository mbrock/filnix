(** A call through a [[fast-generic-convention|generic entry]] may narrow
    an integer or reinterpret a pointer. The converted arguments must
    still fit the parameter classes that the body reads. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Validate.
From Backend Require Import Amd64Machine Amd64Word Amd64AuditWorld SelectRep SelectRuntime SelectTerms Gimso
  SelectRetained LocatedMemory LocatedResult LocatedBindings BufferedOrigin.
From Backend Require PacketRoot ImageOrigin ColdOrigin BufferEntry BufferBody RootReadFacts SelectTyped LiveCut.
From Backend Require FixedSender FixedActivation.
Local Open Scope Z_scope.
Lemma bounded ks xs : Forall2 form ks xs -> forallb BufferEntry.supported ks = true -> Forall bounded_word xs.
Proof.
  intro T. induction T; intro Supported; [constructor|]. cbn in Supported. apply andb_true_iff in Supported as [A Rest].
  constructor; [destruct x,y; try discriminate; try contradiction; exact I || exact H|now apply IHT].
Qed.
Lemma inputs w md c how : validated md -> FixedSender.ready w md c how -> SelectTyped.inputs_ok md c.
Proof.
  intros Valid R. destruct (FixedSender.cases _ _ _ _ R) as [[S _]|(_ & site & xs & Entry & _)].
  { apply ColdOrigin.source_entry in S as [F|G]; [exact (SelectTyped.fixed_inputs _ _ _ Valid F)|exact (RootReadFacts.inputs _ _ _ G)]. }
  destruct Entry as (Fn & _ & _ & Body & _ & _ & _ & _ & _ & ws & K & ro & fr &
    (Check & _ & Conv & _ & Data & _ & Canon) & _).
  split; [exact Fn|]. split; [exact (BufferBody.memory_ok _ _ _ Body)|]. split; [|exact Canon].
  unfold BufferEntry.check in Check. repeat rewrite andb_true_iff in Check.
  destruct Check as [[[_ Supported] _] _].
  pose proof (LiveCut.sent _ _ _ _ _ _ Data) as Forms. cbn [with_arguments call_arguments] in Forms,Conv.
  unfold indirect_call_conv in Conv. destruct (Nat.ltb _ _) eqn:Len; [discriminate|].
  destruct (map2_option _ _ _) as [zs|] eqn:Map; [|discriminate]. injection Conv as Eq _. rewrite <- Eq.
  assert (Typed : Forall2 form (map fst (fn_params (call_function c))) zs).
  { eapply convert_words; [exact Forms|rewrite length_map with (f:=arg_class); now apply Nat.ltb_ge|rewrite firstn_map; exact Map]. }
  exact (bounded _ _ Typed Supported).
Qed.
Lemma limits w md c how : let s := call_machine c in
  FixedSender.ready w md c how -> buffered c = true ->
  0 <= limit s - stack_slack /\ (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) /\
  (forall x, limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24 -> mapped s x = true) /\
  origin_tables w md s /\ inline_space c /\ stack s + 8 <= size_modulus S64.
Proof.
  intros s R B. pose proof (entry_origins _ _ _ (FixedSender.preservation _ _ _ _ R)) as O.
  destruct (FixedSender.cases _ _ _ _ R) as [[S _]|F].
  - apply ColdOrigin.source_entry in S as [Fast|G].
    { pose proof (BufferedEvent.fixed _ _ _ Fast). congruence. }
    destruct (PacketRoot.Generic.initial_call _ _ _ G) as
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & Top & _ & args & pl & rc & K & ro & _ & _ & _ & _ & (Low & Sep & Map) & _).
    exact (conj Low (conj Sep (conj Map (conj O (conj (PacketRoot.Generic.initial_cc _ _ _ G) Top))))).
  - destruct (FixedSender.bounds _ _ _ _ F) as (Top & CC & Low & Sep & Map).
    exact (conj Low (conj Sep (conj (fun x X => proj2 (Map x X)) (conj O (conj CC Top))))).
Qed.
