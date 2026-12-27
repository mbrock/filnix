(** Which instruction reads or writes an extended precision
    value? Both emitters use an x87 instruction that addresses
    ten bytes through [%rax]. A store first pushes the value.
    A constant can require several instructions for that push.

    We locate the operand after those instructions. For an
    access that reuses a [[check]], we also recover the address
    and its permission at the start of the x87 sequence. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitOps EmitInst Regs Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard
  Amd64LoopAttempt Amd64NativePolicy Amd64NativeOperand Amd64NativeReuseSetup
  Amd64NativeReuse Amd64NativeReusePolicy Amd64LocalAccessKinds Amd64StaticUsesHistory.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The ten-byte transfer

    Ordinary and local extended precision transfers use the
    same setup and the same final instruction. A load puts
    its result into a stack slot after it reads the operand. *)

Inductive extended_payload : access -> access_type -> rights -> Prop :=
| ExtendedRead d delta dst :
    extended_payload (ALoad d Extended LdX delta dst) (XLoad LdX) Read
| ExtendedWrite delta v dst :
    extended_payload (AStore Wx delta v dst) (XWidth Wx) Write.

Definition extended_at code first em ac x need :=
  let moves := local_extended_setup em ac in
  let transfer := local_extended_line need in
  access_size_align x = (10,8)%Z /\
  placed_at code first (moves ++ [transfer]) /\
  nth_error code (first + List.length moves) = Some transfer.

Lemma extended_layout em b i ac x need :
  extended_payload ac x need ->
  exists post,
    reuse_body em b i ac =
      (local_extended_setup em ac ++ [local_extended_line need]) ++ post.
Proof.
  intro Extended. destruct Extended.
  - exists (x87_pop (reuse_context em) d). destruct em; reflexivity.
  - exists []. rewrite app_nil_r. destruct em; reflexivity.
Qed.

Lemma extended_body code first em b i ac x need :
  extended_payload ac x need ->
  placed_at code first (reuse_body em b i ac) ->
  extended_at code first em ac x need.
Proof.
  intros Extended Body.
  destruct (extended_layout em b i _ _ _ Extended) as (post & Layout).
  rewrite Layout in Body. destruct (placed_split _ _ _ _ Body) as [Here _].
  split; [destruct Extended; reflexivity|]. split; [exact Here|].
  apply Here. rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

(** ## The reused address

    The signed displacement belongs to the preparation of
    the address. It changes neither the width of the transfer
    nor the instructions that push the value. *)

Lemma extended_reuse_lines em b i ac p x need :
  access_place ac = AtValue p -> extended_payload ac x need ->
  reuse_lines em b i ac =
    reuse_setup em p (Fuse.access_offset ac) ++ reuse_body em b i ac.
Proof.
  intros Place Extended. destruct Extended; cbn [access_place] in Place; subst dst;
    destruct em as [rc|cx].
  all: try solve [cbn [reuse_lines inst_lines access_place]; now rewrite app_assoc].
  all: destruct p as [name|k|g]; try reflexivity.
  all: cbn [reuse_lines reinst_lines rpinst_lines access_place reuse_setup reuse_reg].
  all: destruct (nm_find name (rc_reg rc)); reflexivity.
Qed.

Definition extended_reuse_at code start em ac p x need raw q :=
  let delta := Fuse.access_offset ac in
  let steps := List.length (reuse_setup em p delta) in
  let first := start + steps in
  extended_at code first em ac x need /\
  forall rt hs entry s n v,
    arrives rt hs entry code s n first v ->
    exists k u a,
      n = k + steps /\ arrives rt hs entry code s k start u /\
      reuse_word rt em p u = Some a /\ get_reg S64 RAX v = raw_address a delta /\
      bytes v = bytes u /\ mapped v = mapped u /\
      forall old,
        supporting_history rt hs entry code s k u a raw q old ->
        native_policy (reloaded_pair old u (raw_address a delta)) None 10 need 8.

Theorem extended_reused_operand code start em b i ac p x need raw q :
  access_place ac = AtValue p -> extended_payload ac x need ->
  Validate.raw_access raw = Some (q,x,Fuse.access_offset ac,need) ->
  placed_at code start (reuse_lines em b i ac) ->
  extended_reuse_at code start em ac p x need raw q.
Proof.
  intros Place Extended Raw Lines.
  rewrite (extended_reuse_lines em b i _ _ _ _ Place Extended) in Lines.
  destruct (placed_split _ _ _ _ Lines) as [Setup Body].
  pose proof (extended_body _ _ _ _ _ _ _ _ Extended Body) as Site.
  split; [exact Site|]. intros rt hs entry s n v Seen.
  destruct (arrival_reuse_setup _ _ _ _ _ _ _ _ _ _ _ Setup Seen)
    as (k & u & a & Time & Before & Word & Address & Bytes & Map).
  exists k,u,a. split; [exact Time|]. split; [exact Before|]. split; [exact Word|].
  split; [exact Address|]. split; [exact Bytes|]. split; [exact Map|].
  intros old Prior.
  pose proof (history_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prior Raw) as Tests.
  unfold operand_tests in Tests. rewrite (proj1 Site) in Tests. exact Tests.
Qed.

(** ## Recognizing an extended precision access

    A valid raw load of this type has an extended precision
    result. A store records the width directly. The argument
    works for every address selected by fusion. *)

Lemma selected_extended md defs storage raw q dst ac x off need :
  Validate.valid_inst md defs raw = true ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  Fuse.proven_access storage raw q dst = Some ac ->
  x = XLoad LdX \/ x = XWidth Wx ->
  extended_payload ac x need.
Proof.
  intros Valid Raw Selected [-> | ->].
  all: unfold Fuse.proven_access in Selected;
    repeat match type of Selected with
    | (match ?t with _ => _ end) = _ => destruct t; try discriminate
    end.
  all: injection Selected as <-; injection Raw as _ -> _ <-; try constructor.
  all: cbn [Validate.valid_inst] in Valid; rewrite !andb_true_iff in Valid;
       destruct Valid as [[[_ Result] _] _]; discriminate Result.
Qed.
