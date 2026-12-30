(** The adapter owns the caller's stack, but the function body has
    its own return address. An instruction in the body must preserve
    both the active [[frame]] and the bytes the adapter saved. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Located
  SelectTerms SelectRep SelectFragment SelectStack SelectInv.
From Backend Require SelectRuntime ImageOrigin ImageOriginBody PacketRoot.
Import ListNotations.
Local Open Scope Z_scope.

(** Both calling conventions keep the thread record away from the
    stack and supply the table that describes the caller's roots. *)
Lemma source_facts w md o : let s := call_machine o in ImageOrigin.source w md o ->
  SelectRuntime.origin_tables w md s /\
  (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s).
Proof.
  intros s. unfold ImageOrigin.source. destruct (PacketRoot.adapter o); intro Ready.
  - destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ &
       _ & _ & (_ & Apart & _) & _ & _ & _ & _ & _ & Tables & _). now split.
  - split; [exact (SelectRuntime.initial_origins _ _ _ Ready)|].
    exact (limit_apart w md o s s [] [] Ready (chain_nil _ _ _)).
Qed.

Section Frames.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (o c : function_call).

(** The adapter can lower the stack pointer, but it cannot move the
    stack limit or switch to another thread. *)
Lemma anchor_bounds u : ImageOriginBody.anchor w md os a o c u -> stack (call_machine c) <= stack (call_machine o) /\
  limit (call_machine c) = limit (call_machine o) /\ tls (call_machine c) = tls (call_machine o).
Proof.
  unfold ImageOriginBody.anchor. destruct (PacketRoot.adapter o); [|intros ->; auto using Z.le_refl].
  intros (pl & b & pc & _ & _ & _ & _ & (_ & (D & _ & SP & _ & TLS & Limit & _) & _) & _).
  split; [lia|auto].
Qed.

(** A local write stays below the private return address. We use the
    public caller's stack limit to show that the write cannot change
    the collector's description of a frame. *)
Lemma keep_frame_local s l u next v : ImageOrigin.source w md o -> ImageOriginBody.anchor w md os a o c u ->
  active_frame w md os a c s l u ->
  active md s next v -> lc_callers next = lc_callers l -> mapped v = mapped u ->
  lf_fn (lc_frame next) = lf_fn (lc_frame l) -> local_bytes s u v -> active_frame w md os a c s next v.
Proof.
  intros Ready Base State Active CS Map Fn Bytes.
  destruct (source_facts _ _ _ Ready) as [Tables Apart].
  destruct (anchor_bounds _ Base) as (High & LimitEq & Same).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (SP & Lim & TLS).
  eapply keep_frame_metadata; try eassumption; [|lia].
  intros x Meta. apply (outer_change o s u v ltac:(unfold within; lia) Map Bytes).
  destruct (proj2 (proj2 Tables) x Meta) as [_ Away]. unfold reserved,cc,cc_at in *. lia.
Qed.

(** The same bound protects the return addresses and the intervening
    words even if the body has called another function. *)
Lemma keep_frame s l u next v : ImageOrigin.source w md o -> ImageOriginBody.anchor w md os a o c u ->
  active_frame w md os a c s l u -> active md s next v -> private_effect s l u next v ->
  active_frame w md os a c s next v /\ ImageOriginBody.anchor w md os a o c v.
Proof.
  intros Ready Base State Active (_ & CS & _ & Map & Fn & Bytes). split.
  - eapply keep_frame_local; eassumption.
  - destruct (bounds_at _ _ _ _ _ _ _ _ State) as [High Low].
    unfold ImageOriginBody.anchor in *. destruct (PacketRoot.adapter o); [|exact Base].
    destruct Base as (pl & b & pc & P & Z & F & C & R & B & M & S & T & L & Keep).
    exists pl,b,pc. repeat first [assumption | split].
    intros x X. rewrite Bytes by lia. now apply Keep.
Qed.
End Frames.
