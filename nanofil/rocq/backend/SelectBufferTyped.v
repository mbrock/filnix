(** A successful return must deliver each pointer with its own
    [[capability]]. We relate the source operands to the typed IR
    outcome before the stores run, then read the outcome back from
    the caller's area without assuming that any store succeeded. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate.
From Backend Require Import Plan Abi Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Frame SelectTerms SelectRep SelectFootprint SelectBuffer
  SelectBufferLoad SelectBufferStore.
From Backend Require SelectStoreHeap SetjmpExit SetjmpResult ResultRow.
Import ListNotations.
Local Open Scope Z_scope.

(** The header just before each [[lower]] must survive writes to the
    result. Function pointers also require the exact linked symbol. *)
Definition carries (T : FileCall.table) K ro m c n u p lw :=
  lower_on K m ro u lw (ptr_cap p) /\
  (forall x, lw-16 <= x < lw -> ~ area c n x) /\
  match ptr_cap p with Fn f => T f = Some lw | _ => True end.

Inductive encoding T K ro m c n u : list class -> outcome -> list Z -> Prop :=
| pointers p q a b : carries T K ro m c n u p a -> carries T K ro m c n u q b ->
    encoding T K ro m c n u [P;P] (Rets [WPtr p;WPtr q]) [ptr_addr p;a;ptr_addr q;b]
| pointer_long p a z : carries T K ro m c n u p a ->
    encoding T K ro m c n u [P;L] (Rets [WPtr p;WInt z]) [ptr_addr p;a;z]
| long_pointer z p a : carries T K ro m c n u p a ->
    encoding T K ro m c n u [L;P] (Rets [WInt z;WPtr p]) [z;ptr_addr p;a].

Lemma pointer_kept T K ro m c n u t p lw a : mapped t = mapped u ->
  (forall x, ~ area c n x -> bytes t x = bytes u x) ->
  carries T K ro m c n u p lw -> read_at S64 (bytes t) a = ptr_addr p ->
  read_at S64 (bytes t) (a+8) = lw -> pointer T K ro m t a p.
Proof.
  intros Map Keep (Low & Away & Name) Addr Word. unfold pointer. rewrite Word.
  split; [exact Addr|]. split; [|exact Name].
  eapply SelectStoreHeap.lower_same; [reflexivity|exact Map| |exact Low].
  intros x X. now apply Keep,Away.
Qed.

Lemma read_back T K ro m c n u ks o zs t lend :
  fn_ret (call_function c) = RTuple ks -> In (ks,n) ResultRow.large ->
  encoding T K ro m c n u ks o zs -> mapped t = mapped u ->
  (forall x, ~ area c n x -> bytes t x = bytes u x) ->
  deposited lend t (base c+8) zs -> payload T K ro m c n t o.
Proof.
  intros Ret Large E Map Out Words. unfold payload. rewrite Ret.
  assert (Offset : base c+24 = base c+8+8+8) by lia.
  assert (Second : base c+16 = base c+8+8) by lia.
  destruct E as [p q a b A B|p a z A|z p a A].
  - destruct Words as (_ & X & _ & Y & _ & Z & _ & W & _).
    split; [destruct Large as [H|[H|[H|[]]]]; congruence|]. rewrite Offset. split;
      eapply pointer_kept; eassumption.
  - destruct Words as (_ & X & _ & Y & _ & Z & _).
    split; [destruct Large as [H|[H|[H|[]]]]; congruence|]. rewrite Offset.
    split; [eapply pointer_kept; eassumption|exact Z].
  - destruct Words as (_ & X & _ & Y & _ & Z & _).
    split; [destruct Large as [H|[H|[H|[]]]]; congruence|]. rewrite Second.
    split; [exact X|eapply pointer_kept; eassumption].
Qed.

(** The compiler fixes the number and order of the words. The
    machine invariant supplies their current values in the allocated
    homes and keeps the saved address and the borrowed bytes live. *)
Definition inputs T K ro m c n u rt rc ws o := exists ks zs,
  fn_ret (call_function c) = RTuple ks /\ encoding T K ro m c n u ks o zs /\
  Forall2 (source_at rt rc u) ws zs.

Definition installed T K ro m c n u lend t o :=
  mapped t = mapped u /\ read_at S8 (bytes t) (base c) = 0 /\ payload T K ro m c n t o /\
  (forall x, area c n x -> lend x /\ mapped t x = true) /\
  (forall x, ~ area c n x -> bytes t x = bytes u x).

Theorem install md sy pl block ws T K ro m c n u lend rt hs rc o :
  valid md = Some true -> In (IFunc (call_function c)) md ->
  lower_function sy (call_function c) = Some pl -> pl_return pl = Buffer n ->
  In block (pl_blocks pl) -> pb_jump block = PReturnBuffer ws ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) ->
  loan lend c n -> SetjmpExit.returns_at rc (entry c) u (base c) ->
  (forall x, area c n x -> mapped u x = true) ->
  regs u RBP = stack (entry c) - 8 -> frame_placed (rc_cx rc) u ->
  inputs T K ro m c n u rt rc ws o ->
  exists t, forward rt hs (prefix rc ws) None u = Some (None,t,[]) /\
    installed T K ro m c n u lend t o.
Proof.
  intros V M Low Protocol Block Row Layout Fits Loan Cell Map Bp Frame (ks & zs & Ret & E & Words).
  destruct (ResultRow.row_in_plan _ _ _ _ _ _ V M Low Block Row)
    as (ks' & n' & v1 & v2 & Signature & Large & R & Code).
  rewrite Ret in Signature. injection Signature as <-. rewrite Protocol in R. injection R as <-.
  assert (Bound : 0 <= n <= 4) by (destruct Large as [H|[H|[H|[]]]]; injection H as _ <-; lia).
  assert (Len : Z.of_nat (List.length zs) = n).
  { apply Forall2_length in Words. rewrite <- Words, Code. exact (proj2 (ResultRow.row_made _ _ v1 v2 Large)). }
  destruct (execute rt hs rc lend c n u ws zs Layout Fits Loan Cell Map Bp Frame Bound Len Words)
    as (t & Run & Same & _ & Flag & Done & Outside).
  assert (Keep : forall x, ~ area c n x -> bytes t x = bytes u x).
  { intros x X. unfold area,SetjmpResult.space in X. apply Outside; lia. }
  exists t. split; [exact Run|]. split; [exact Same|]. split; [exact Flag|].
  split; [exact (read_back _ _ _ _ _ _ _ _ _ _ _ _ Ret Large E Same Keep Done)|].
  split; [|exact Keep]. intros x X. rewrite Same. split; [exact (granted _ _ _ Loan x X)|now apply Map].
Qed.
