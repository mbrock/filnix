(** Returning a tuple must leave the callee able to unlink its frame.
    The result sits above the saved return address. The caller keeps
    its frame links and the thread's top word outside that area. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64ProcedureFlow Amd64Frame
  Amd64AllocatedHome SelectRep SetjmpSites SetjmpExit SetjmpResult SelectBuffer SelectBufferStore.
From Backend Require SelectReturn ResultArea.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Each line of the prefix has the same meaning in the procedure
    interpreter as in the forward interpreter. *)
Lemma prefix_shared rc c n lend u ws :
  returns_at rc (entry c) u (base c) -> loan lend c n -> Z.of_nat (List.length ws) = n ->
  Forall shared_line (prefix rc ws).
Proof.
  intros (d & Slot & _) Loan Len.
  pose proof (ceiling _ _ _ Loan) as Top.
  assert (Pos : 0 <= base c) by apply (proj1 (get_reg_range S64 RDI (SelectTerms.call_machine c))).
  assert (Fill : fills (base c) n (rbuffer_words_acc rc ws eight [])).
  { apply fills_words; [unfold eight; lia|unfold eight; lia|exact Pos|exact Top|apply fills_loads; constructor]. }
  unfold prefix,stores,slot_load,with_slot. rewrite Slot.
  apply Forall_cons; [intros ? ? ?; reflexivity|]. apply Forall_app.
  split; [exact (proj1 Fill)|]. constructor; [intros ? ? ?; reflexivity|constructor].
Qed.

(** The unlink uses only RSI and RDI. In particular it cannot destroy
    the incoming value of a register with no reload. *)
Lemma pop_homes rt hs rc s t v : rc_framed rc = true -> at_exit rc s t ->
  run_flow rt hs (rframe_pop rc) t = Some (None,v,[]) ->
  forall r, get_reg S64 (home_register r) v = get_reg S64 (home_register r) t.
Proof.
  intros F [BP (d & Slot & Range & _) Base _ _ _ Area _] Run r.
  pose proof (SelectReturn.exit_disp _ _ _ Area) as Fit. apply fits_signed_iff in Fit.
  assert (Load : forall k name R, 8 <= k <= depth rc ->
    (name = "rsi" /\ R = RSI) \/ (name = "rdi" /\ R = RDI) ->
    decode_line (ins "mov" "q" [mem (-k) "rbp"; reg name]) = Some (ILoad S64 (mkAddress RBP (-k)) R)).
  { intros k name R K Names. assert (D : fits_signed S32 (-k) = true) by (apply fits_signed_iff; lia).
    destruct Names as [[-> ->]|[-> ->]]; lazy -[fits_signed Z.opp]; now rewrite D. }
  unfold run_flow,rframe_pop,frame_pop,slot_load,with_slot in Run. rewrite F,Slot in Run.
  cbn [app forward] in Run. unfold flow_step in Run. cbn [check_step ins] in Run.
  rewrite (Load _ _ _ Range (or_introl (conj eq_refl eq_refl))) in Run. cbn [step] in Run.
  destruct (accessible _ _ _) in Run; [|discriminate]. cbn [record_calls] in Run.
  rewrite (Load _ _ _ Base (or_intror (conj eq_refl eq_refl))) in Run. cbn [step] in Run.
  destruct (accessible _ _ _) in Run; [|discriminate]. cbn [record_calls] in Run.
  assert (Store : decode_line (ins "mov" "q" [reg "rdi"; mem thread_top_frame "rsi"]) =
    Some (IStore S64 RDI (mkAddress RSI 16))) by reflexivity. rewrite Store in Run.
  cbn [step] in Run. destruct (accessible _ _ _) in Run; [|discriminate]. injection Run as <-. destruct r; reflexivity.
Qed.

Definition off_top s x := x < tls s + 16 \/ tls s + 24 <= x.
Definition apart rc s u (W : Z -> Prop) := rc_framed rc = true -> at_exit rc s u /\
  (forall x, W x -> off_top s x) /\
  (forall q, linked_from u (top_link s s) q -> forall x, q <= x < q+16 -> ~ W x).

(** Only a linked frame needs a runtime update. Its parent and the saved
    thread live below the result, and the caller protects the rest of
    the list. No setjmp registry is needed to run the update. *)
Lemma pop rt hs rc s u t (W : Z -> Prop) :
  SelectReturn.exit_area rc s u -> get_reg S64 RBP u = stack s - 8 ->
  apart rc s u W -> (forall x, W x -> stack s + 8 <= x) ->
  (forall x, ~ W x -> bytes t x = bytes u x) -> mapped t = mapped u ->
  get_reg S64 RBP t = get_reg S64 RBP u ->
  exists v, forward rt hs (rframe_pop rc) None t = Some (None,v,[]) /\
    get_reg S64 RBP v = stack s - 8 /\ mapped v = mapped u /\
    (forall x, (rc_framed rc = true -> off_top s x) -> bytes v x = bytes t x) /\
    (forall r, get_reg S64 (home_register r) v = get_reg S64 (home_register r) t) /\
    top_link s v = (if rc_framed rc then top_link s s else top_link s t).
Proof.
  intros Area BP Apart Above Same Map Bp. destruct (rc_framed rc) eqn:F.
  2: { exists t. unfold rframe_pop. rewrite F. repeat split; auto. now rewrite Bp. }
  destruct (Apart F) as (Exit & ThreadAway & Links).
  destruct Exit as [_ (d & Slot & Range & Thread) Base Parent Top [Old Back] _ High].
  assert (Word : forall a, a+8 <= stack s + 8 \/ a = top_word (tls s) ->
    read_at S64 (bytes t) a = read_at S64 (bytes u) a).
  { intros a A. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. intro X.
    pose proof (Above _ X). pose proof (ThreadAway _ X). unfold off_top,top_word in *. lia. }
  assert (Exit : at_exit rc s t).
  { constructor.
    - now rewrite Bp.
    - exists d. split; [exact Slot|]. split; [exact Range|]. rewrite Word; [exact Thread|]. left. unfold at_slot. lia.
    - exact Base.
    - rewrite Word; [exact Parent|]. left. unfold frame_link,at_slot. lia.
    - rewrite Word; [exact Top|]. now right.
    - split; rewrite Word; try assumption; left; lia.
    - destruct Area as [P L Lim R A Fit Open Saves Link]. constructor; try assumption.
      intros q Q. unfold accessible. rewrite Map. now apply Open.
    - intros q Q. apply High. refine (proj2 (linked_moves u t _ _ q) Q).
      intros a A. split; apply read_at_agree; intros i I; change (0 <= i < 8) in I; apply Same, (Links a A); lia. }
  destruct (top_pop rt hs rc s t F Exit) as (v & Run & B & M & Bytes).
  exists v. split; [exact Run|]. split; [exact B|]. split; [congruence|].
  split.
  2: { split; [exact (pop_homes _ _ _ _ _ _ F Exit Run)|]. unfold top_link at 1. rewrite Bytes. apply unlinked_word. }
  intros x X. rewrite Bytes. apply unlinked_only. unfold top_word. specialize (X eq_refl). unfold off_top in X. lia.
Qed.
