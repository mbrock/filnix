(** The calling convention assigns integer and floating-point words
    to two independent banks. When either bank fills up, the caller
    puts the next word of that kind in the next free stack slot.
    The thunk uses the same assignments on both sides of the getter. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Xmm Amd64File
  Amd64AllocatedHome Amd64StaticUsesLines Located Gimso SelectRep SelectMoves SelectReturn SelectPacket
  SelectReservation SelectInstall SelectHomes SelectMixed.
From Backend Require PizlonatePollProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition locations ws := fst (fst (typed_locations ws Plan.Registers)).

Definition permitted_lane k loc := match loc with
  | LocReg r => Layout.float_class k = false /\ exists q, In (r,q) bank
  | LocXmm x => Layout.float_class k = true /\ exists i, 0 <= i < 8 /\ x = xmm_reg i
  | LocStack _ => True end.

Lemma distinct_lanes ks : forall rs nx ns, incl rs bank -> NoDup (map fst rs) -> 0 <= nx <= 8 ->
  let '(ls,top,_) := bank_locations ks (map fst rs) nx ns in
  ns <= top /\ NoDup ls /\ Forall2 permitted_lane ks ls /\
  forall loc, In loc ls -> match loc with
  | LocReg r => In r (map fst rs)
  | LocXmm x => exists i, nx <= i < 8 /\ x = xmm_reg i
  | LocStack i => ns <= i < top end.
Proof.
  induction ks as [|k ks IH]; intros rs nx ns Sub Unique Bounds.
  { cbn. split; [lia|]. split; [constructor|]. split; [constructor|contradiction]. }
  cbn [bank_locations]. destruct (Layout.float_class k) eqn:Float.
  - destruct (Z.ltb_spec nx eight); unfold eight in *.
    + specialize (IH rs (nx+1) ns Sub Unique ltac:(lia)).
      destruct (bank_locations ks (map fst rs) (nx+1) ns) as [[ls top] used].
      destruct IH as (Range & ND & OK & Inside). split; [exact Range|]. split.
      * constructor; [|exact ND]. intro Bad. destruct (Inside _ Bad) as (i & I & Eq).
        unfold xmm_reg in Eq. injection Eq as Eq. apply PizlonatePollProof.decimal_injective in Eq; lia.
      * split; [constructor; [split; [exact Float|exists nx; split; [lia|reflexivity]]|exact OK]|].
        intros loc [<-|Later]; [exists nx; split; [lia|reflexivity]|]. specialize (Inside _ Later).
        destruct loc; try assumption. destruct Inside as (i & R & E). exists i. split; [lia|exact E].
    + specialize (IH rs nx (ns+1) Sub Unique Bounds).
      destruct (bank_locations ks (map fst rs) nx (ns+1)) as [[ls top] used].
      destruct IH as (Range & ND & OK & Inside). split; [lia|]. split.
      * constructor; [|exact ND]. intro Bad. specialize (Inside _ Bad). cbn beta iota in Inside. lia.
      * split; [constructor; [exact I|exact OK]|]. intros loc [<-|Later]; [cbn beta iota; lia|]. specialize (Inside _ Later). destruct loc; auto; cbn beta iota in *; lia.
  - destruct rs as [|[r q] rs].
    + specialize (IH [] nx (ns+1) Sub Unique Bounds).
      cbn [map] in IH |- *. destruct (bank_locations ks [] nx (ns+1)) as [[ls top] used].
      destruct IH as (Range & ND & OK & Inside). split; [lia|]. split.
      * constructor; [|exact ND]. intro Bad. specialize (Inside _ Bad). cbn beta iota in Inside. lia.
      * split; [constructor; [exact I|exact OK]|]. intros loc [<-|Later]; [cbn beta iota; lia|]. specialize (Inside _ Later). destruct loc; auto; cbn beta iota in *; lia.
    + inversion Unique as [|? ? Fresh Rest]; subst.
      specialize (IH rs nx ns ltac:(intros t T; apply Sub; now right) Rest Bounds).
      cbn [map fst]. destruct (bank_locations ks (map fst rs) nx ns) as [[ls top] used].
      destruct IH as (Range & ND & OK & Inside). split; [exact Range|]. split.
      * constructor; [|exact ND]. intro Bad. exact (Fresh (Inside _ Bad)).
      * split; [constructor; [split; [exact Float|exists q; apply Sub; now left]|exact OK]|].
        intros loc [<-|Later]; [now left|]. specialize (Inside _ Later). destruct loc; auto. now right.
Qed.

Lemma wire_layout ws : NoDup (locations ws) /\ Forall2 permitted_lane (map word_class ws) (locations ws) /\
  reservation ws mod 16 = 0 /\ 0 <= reservation ws /\
  forall i, In (LocStack i) (locations ws) -> 0 <= i /\ 8*i + 8 <= reservation ws.
Proof.
  pose proof (distinct_lanes (map word_class ws) bank 0 0 (incl_refl _) ltac:(repeat constructor; cbn; intuition discriminate) ltac:(lia)) as Shape.
  change (map fst bank) with (form_short_regs Plan.Registers) in Shape.
  unfold reservation,locations,typed_locations. destruct (bank_locations _ _ _ _) as [[ls top] nx].
  destruct Shape as (Range & ND & OK & Inside). cbn [fst snd]. split; [exact ND|]. split; [exact OK|].
  unfold stack_bytes,sixteen. split; [apply Z.mod_mul; lia|].
  pose proof (Z.div_mod (top+1) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (top+1) 2 ltac:(lia)).
  split; [lia|]. intros i I. specialize (Inside _ I). cbn beta iota in Inside. lia.
Qed.

(** Each argument has the same location before the call and after the
    thunk reloads it. Only the base of the stack packet changes. *)
Definition carried v base (wl : Plan.word * location) z := match snd wl with
  | LocReg name => exists r, In (name,r) bank /\ get_reg S64 r v = z
  | LocXmm x => exists r, xmm_register x = Some r /\ wrap (width_of (word_class (fst wl))) (xmm_bits v r) = z
  | LocStack i => read_at S64 (bytes v) (base + 8*i) = z end.

Definition packet ws zs v base := Forall2 (carried v base) (combine ws (locations ws)) zs.

Lemma packet_change ws zs v u base : packet ws zs v base ->
  (forall r, In r bank -> get_reg S64 (snd r) u = get_reg S64 (snd r) v) ->
  xmm_bits u = xmm_bits v ->
  (forall q, base <= q -> q < base + reservation ws -> bytes u q = bytes v q) -> packet ws zs u base.
Proof.
  intros Packet Reg Xmm Bytes. destruct (wire_layout ws) as (_ & _ & _ & _ & Range).
  unfold packet in *. remember (locations ws) as ls. set (pop := reservation ws) in *.
  clear Heqls. clearbody pop. revert ls zs Packet Range. induction ws as [|w ws IH]; intros ls zs Packet Range;
    destruct ls as [|loc ls]; inversion Packet as [|? z ? tail Word Rest]; subst; constructor.
  - destruct loc as [r|x|i]; cbn [carried fst snd] in *.
    + destruct Word as (q & Lane & Val). exists q. split; [exact Lane|]. exact (eq_trans (Reg (r,q) Lane) Val).
    + now rewrite Xmm.
    + destruct (Range i (or_introl eq_refl)). rewrite <- Word. apply read_at_agree.
      intros j J. change (0 <= j < 8) in J. apply Bytes; lia.
  - apply IH; [exact Rest|intros; apply Range; now right].
Qed.
