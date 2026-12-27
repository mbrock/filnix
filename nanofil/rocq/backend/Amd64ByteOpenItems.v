(** We follow an unchecked function through promotion,
    copy propagation and [[pizlonate|pizlonation]] in a
    module with other items. The passes can remove context
    records, so we track membership rather than keeping a
    fixed source position. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics.
From Backend Require Import PizlonateEvidenceProof Amd64ByteOpenReuse.
From Backend Require PizlonateProof Promote Copy Pizlonate TermCfg.
From Nanofil Require Transport.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Tracking one item

    We do not restrict the rest of the source module.
    When a pass succeeds on the whole list, the image of
    the selected function must occur in the result. *)

Definition module_has it source :=
  exists items, source = TApp "module" [TList items] /\ In it items.

Definition byte_item nm n d :=
  PizlonateProof.enc_uitem (UIFunc
    (mkUFunc (TAtom nm) (TAtom "export") (RClass W) [(P,TAtom "p")]
      [mkUBlock (TAtom "entry") []
        [UStore Wl (Const n) (Tmp (TAtom "p"))]
        ir{ goto "next" };
       mkUBlock (TAtom "next") []
        [UCore ir{ %"a" : P = Add %"p", #d };
         ULoad (TAtom "y") W (LdNarrow Ub) (Tmp (TAtom "a"))]
        ir{ ret %"y" }])).

Lemma successful_item {A B : Type} (f : A -> option B) xs ys x y :
  map_option f xs = Some ys -> In x xs -> f x = Some y -> In y ys.
Proof.
  revert ys. induction xs as [|a rest IH]; intros ys Done Here At; [contradiction|].
  cbn [map_option] in Done. destruct (f a) as [b|] eqn:First; [|discriminate].
  destruct (map_option f rest) as [tail|] eqn:More; [|discriminate].
  injection Done as <-. destruct Here as [->|Here].
  - left. congruence.
  - right. exact (IH _ eq_refl Here At).
Qed.

Lemma byte_mode items nm n d :
  In (byte_item nm n d) items -> Pizlonate.module_filc items = true.
Proof.
  intro Here. unfold Pizlonate.module_filc. apply orb_true_iff. left.
  apply existsb_exists. exists (byte_item nm n d). now split.
Qed.

Lemma keep_byte items nm n d :
  In (byte_item nm n d) items ->
  In (byte_item nm n d) (filter (fun it => negb (Pizlonate.is_context it)) items).
Proof. intro Here. apply filter_In. now split. Qed.

(** ## The two middle-end passes

    Neither promotion nor copy propagation has anything
    to rewrite in the function. If another item makes the
    pass skip this module, the function also stays put. *)

Theorem passes_keep_byte pass source result nm n d :
  pass = Promote.promote_blocks \/ pass = Copy.copy_blocks ->
  module_has (byte_item nm n d) source ->
  TermCfg.pass_module pass source = Some result ->
  module_has (byte_item nm n d) result.
Proof.
  intros Choice (items & -> & Here) Done.
  unfold TermCfg.pass_module in Done.
  destruct (_ || _) eqn:Skip.
  - injection Done as <-. exists items. now split.
  - rewrite (byte_mode _ _ _ _ Here) in Done.
    destruct (map_option _ _) as [outputs|] eqn:Mapped; [|discriminate].
    injection Done as <-. exists outputs. split; [reflexivity|].
    eapply successful_item; [exact Mapped|exact (keep_byte _ _ _ _ Here)|].
    destruct Choice as [->| ->]; reflexivity.
Qed.

(** ## The checks inserted before optimization

    The function itself requires Fil-C mode. Whether the
    surrounding module causes the compiler to retain location
    records makes no difference to this body. Both accesses
    acquire their own explicit check. *)

Lemma instrument_byte nm n d drop :
  exists it, Pizlonate.pizlonated_item true drop (byte_item nm n d) = Some it /\
    Transport.ditem it = Some (Some (IFunc (before_reuse nm n d))).
Proof. destruct drop; eexists; split; reflexivity. Qed.

Theorem decoded_byte source checked md nm n d :
  module_has (byte_item nm n d) source ->
  Pizlonate.pizlonate_module source = Some checked ->
  Transport.decode_module checked = Some md ->
  In (IFunc (before_reuse nm n d)) md.
Proof.
  intros (items & -> & Here) Build Decode. unfold Pizlonate.pizlonate_module in Build.
  rewrite (byte_mode _ _ _ _ Here) in Build.
  destruct (map_option _ _) as [outputs|] eqn:Mapped; [|discriminate].
  injection Build as <-.
  destruct (instrument_byte nm n d (negb (Pizlonate.module_checked items)))
    as (it & Emit & Typed).
  pose proof (successful_item _ _ _ _ _ Mapped (keep_byte _ _ _ _ Here) Emit) as Member.
  unfold Transport.decode_module in Decode.
  destruct (map_option Transport.ditem outputs) as [typed|] eqn:Read; [|discriminate].
  injection Decode as <-. apply in_flat_map. exists (Some (IFunc (before_reuse nm n d))).
  split; [exact (successful_item _ _ _ _ _ Read Member Typed)|now left].
Qed.
