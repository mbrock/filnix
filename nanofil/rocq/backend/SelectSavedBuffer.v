(** A buffered call passes the destination in RDI and the thread in
    RSI. The entry moves them to RAX and RDI. The saved words then
    refer to the shifted machine throughout the body. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64Survives Amd64Labels Amd64EmitListing SelectTerms SelectRep
  SelectEntry SelectInstall ResultArea.
Import ListNotations.
Local Open Scope Z_scope.

(** The entry checker uses the parameter list only to recognize stack
    reads. Consuming RDX leaves the three argument registers of the
    buffered convention and does not consume a floating point lane. *)
Definition shifted f := mkFunc (fn_name f) (fn_linkage f) (fn_ret f)
  ((L,fn_name f)::fn_params f) (fn_blocks f).

Lemma locations f n : inputs (shifted f) =
  LocReg "d" :: fst (fst (typed_locations (fast_params (fn_params f)) (Buffer n))).
Proof.
  unfold inputs,shifted,typed_locations,fast_params. cbn [fn_params flat_map fst app map word_class
    bank_locations form_short_regs float_class].
  destruct (bank_locations _ _ _ _) as [[ls ns] nx]. reflexivity.
Qed.

Definition moved e := set_reg S64 RDI (get_reg S64 RSI e)
  (set_reg S64 RAX (get_reg S64 RDI e) e).
Definition view c := mkFunctionCall (call_label c) (shifted (call_function c))
  (call_arguments c) (call_memory c) (moved (call_machine c)).

Lemma destination rc e u d : frame rc (moved e) u ->
  slot (rc_cx rc) KRetbuf = Some d -> 8 <= d <= depth rc ->
  read_at S64 (bytes u) (at_slot (moved e) d) = get_reg S64 RDI e.
Proof.
  intros (_ & _ & _ & _ & Words) Slot Range.
  replace (get_reg S64 RDI e) with (get_reg S64 RAX (moved e)).
  - apply Words. right. right. right. right. left. exists d. auto.
  - unfold moved. rewrite get_set_reg_other by discriminate.
    rewrite get_set_reg_same by reflexivity. apply wrap_small,get_reg_range.
Qed.

(** The buffered check requires a destination. The ordinary check
    accepts a frame without one. Both check every saved word that the
    context allocates. *)
Definition checked rc im := saved_image rc im &&
  match slot (rc_cx rc) KRetbuf with Some _ => true | None => false end.

Definition rows f pl rc := skipn 7 (rentry_lines rc (entry_plan f pl)).
Definition image_for f pl rc := compute rc (shifted f) (symbolic_labels (allocated_tail f pl rc))
  (start_image Original) (rows f pl rc).

Theorem install rt rc c pl n im u :
  let f := call_function c in let s := moved (call_machine c) in
  let stop := stack s + 8 + packet n (fast_params (fn_params f)) in
  pl_return pl = Buffer n -> 0 <= depth rc ->
  depth rc + 24 <= stack s -> stack s + 8 <= size_modulus S64 ->
  tls s + 24 <= size_modulus S64 ->
  (tls s + 24 <= stack s - depth rc - 24 \/ stack s + 8 <= tls s) ->
  stop <= size_modulus S64 -> (forall x, stack s + 8 <= x < stop -> ~ reserved s x) ->
  (forall name, In name (symbolic_labels (allocated_tail f pl rc)) -> exists p, symbol_address rt name = Some p) ->
  image_for f pl rc = Some im -> checked rc im = true -> opened rc s u ->
  installs rt rc (view c) (fun v => frame rc s v /\ exists d, slot (rc_cx rc) KRetbuf = Some d /\
    8 <= d <= depth rc /\ read_at S64 (bytes v) (at_slot s d) = get_reg S64 RDI (call_machine c))
    (rows f pl rc) u.
Proof.
  intros f s stop Ret Pos Low High Top Apart Limit Read Names Run Test Open.
  unfold checked in Test. apply andb_true_iff in Test as [Image Present].
  destruct (slot _ KRetbuf) as [d|] eqn:Slot; [|discriminate].
  assert (Bound : 8 <= d <= depth rc).
  { unfold saved_image in Image. rewrite Slot,!andb_true_iff in Image.
    destruct Image as [[[[ _ D] _] _] _]. exact (proj1 (saved_slot_spec _ _ _ _ D)). }
  assert (Range : depth rc + 24 <= stack s /\ stack s + 8 <= size_modulus S64 /\
    tls s + 24 <= size_modulus S64 /\ (tls s + 24 <= stack s - depth rc - 24 \/ stack s + 8 <= tls s)) by auto.
  refine (compute_correct rt rc (view c) Pos Range _ _ _ (start_image Original) im u _ Names Run _ _).
  - change (forall i, In (LocStack i) (inputs (shifted f)) -> let p := stack s + 8 + 8*i in
      0 <= i /\ p+8 <= size_modulus S64 /\ forall x, p <= x < p+8 -> ~ reserved s x).
    rewrite (locations f n). intros i [Bad|I]; [discriminate|].
    destruct (proj2 (packet_range n _) i I). unfold stop in *. split; [lia|]. split; [lia|].
    intros x X. apply Read. lia.
  - apply (opened_agrees rt rc (view c) Pos Range Original s u); [repeat split; reflexivity|exact Open].
  - intro v. intro A. pose proof (proj2 (saved_correct rt rc (view c) im Image Low High Apart) v A) as Frame.
    split; [exact Frame|]. exists d. split; [reflexivity|]. split; [exact Bound|].
    exact (destination rc _ _ d Frame Slot Bound).
Qed.
