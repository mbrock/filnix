(** A function reads its arguments from registers and stack slots.
    We check both places because the pointer to the [[snapshot]]
    can straddle the boundary between them. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64AuditWorld
  SelectRep SelectPacket SelectGenericWords SelectOutgoing SelectWire SelectSnapshotKeep SelectSnapshotArgs.
Import ListNotations.
Local Open Scope Z_scope.

Lemma append_pair R ps ys zs b cap : delivered R ps ys zs -> R b cap ->
  delivered R (ps ++ [(P,va_snapshot)]) (ys ++ [WPtr (mkPtr b cap)]) (zs ++ [b;b]).
Proof.
  intros Given Root. induction Given; cbn [app]; constructor; auto. constructor.
Qed.

Lemma expanded R ps ys zs : delivered R ps ys zs ->
  List.length (Abi.fast_params ps) = length zs /\
  Forall (fun k => float_class k = false) (map word_class (Abi.fast_params ps)).
Proof.
  intro Given. induction Given; unfold Abi.fast_params in *; cbn [flat_map app fst length map];
    try destruct IHGiven as [Len Types].
  all: split; [congruence|repeat constructor; assumption].
Qed.

Lemma full_words v b m n ws zs : Forall2 (SelectSnapshotArgs.fetch v b m n) ws zs ->
  wrap S64 b = b -> Forall (fun z => wrap S64 z = z) zs.
Proof.
  intros Given Small. induction Given as [|w z ws zs Word Tail IH]; constructor; [|exact IH].
  destruct Word; [apply wrap_small; apply read_at_range| |exact Small].
  unfold lower. destruct (Amd64Aux.aux_address (Amd64Machine.bytes v) b =? 0); [reflexivity|apply wrap_small; apply read_at_range].
Qed.

Lemma received w R f ys zs u : delivered R (fn_params f) ys zs ->
  Forall (fun z => wrap S64 z = z) zs ->
  (forall n k, In (k,n) (fn_params f) -> In (P,n) (fn_params f) -> k = P) ->
  (forall r, In r bank -> get_reg S64 (snd r) (initial w) = get_reg S64 (snd r) (place bank (firstn 4 zs) u)) ->
  stack_values (initial w) (stack (initial w)+8) (skipn 4 zs) ->
  paired_at w R (fn_params f) [] (args_of f) (bindings f ys).
Proof.
  intros Given Wide Unique Read Extra. unfold args_of,bindings.
  eapply bind_received; [exact Given|apply incl_refl|exact Unique| |now intros n].
  destruct (expanded _ _ _ _ Given) as [Len Types]. unfold inputs,typed_locations.
  change (form_short_regs Registers) with (map fst bank).
  rewrite (wire_locations (map word_class (Abi.fast_params (fn_params f))) zs ltac:(now rewrite length_map) Types bank 0).
  rewrite <- (firstn_skipn 4 zs) at 3. apply Forall2_app.
  - assert (First : firstn (length (firstn 4 zs)) bank = firstn (length zs) bank).
    { rewrite length_firstn. destruct (length zs) as [|[|[|[|[|j]]]]]; reflexivity. }
    pose proof (placed_words bank (firstn 4 zs) u w) as Send. rewrite First in Send.
    apply Send; [apply incl_refl|repeat constructor; cbn; intuition discriminate| | |].
    + rewrite length_firstn. cbn [bank length]. lia.
    + rewrite <- (firstn_skipn 4 zs) in Wide. now apply Forall_app in Wide as [Left Right].
    + intros r Lane. apply Read. rewrite <- (firstn_skipn (length zs) bank). apply in_or_app. now left.
  - pose proof (overflow_received w false (skipn 4 zs) Extra) as Slots.
    change (direct_location false) with (fun x : location => x) in Slots. rewrite map_id in Slots. exact Slots.
Qed.
