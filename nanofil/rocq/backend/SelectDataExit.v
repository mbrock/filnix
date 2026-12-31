(** The empty path clears the byte count. The other path moves the
    helper's count to RDX. Both paths then restore the caller's frame
    without changing the packet. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64AllocatedHome Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Located Gimso
  SelectRep SelectReturn SelectInv SelectRuntime SelectRetained SelectMap SelectMapKeep
  SelectMapLocal SelectPollStep SelectFile SelectRouting SelectDataFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition scan w c v := let s := call_machine c in let h := top_link s v in
  scan_shape w v (tls s) (stack v) h (word_at v (h+8)).

Lemma same_scan w c v t K m : bytes t = bytes v -> mapped t = mapped v -> stack t = stack v ->
  mapped_slots w (call_machine c) K m v -> scan w c v -> scan w c t.
Proof.
  intros B M SP (_ & Words & _) Shape. unfold scan. cbn zeta. rewrite SP.
  assert (T : top_link (call_machine c) t = top_link (call_machine c) v) by (unfold top_link; now rewrite B).
  assert (Same : forall x, same_word v t x) by (intro; unfold same_word,word_at,accessible; now rewrite B,M).
  rewrite T,(proj1 (Same _)).
  refine (proj1 (helper_map w c v t K K m m _ (conj Shape Words) _ _ _ _ (fun _ _ H => H))).
  - intros x _. now rewrite B,M.
  - intros p o _. split; [apply Same|]. split; intros; apply Same.
  - intro NZ. rewrite (proj2 (Same _)). exact (proj1 (proj2 (proj2 (proj2 Shape _ _ (current _ _ _ NZ))))).
  - intros x obj X At. split; [exact X|now exists obj].
Qed.

Lemma moved w md c l rc K ro arr v t : ready w md c -> returning w md c l rc K ro arr v ->
  bytes t = bytes v -> mapped t = mapped v -> stack t = stack v -> get_reg S64 RBP t = get_reg S64 RBP v ->
  (forall r, get_reg S64 (home_register r) t = get_reg S64 (home_register r) v) ->
  returning w md c l rc K ro arr t.
Proof.
  intros Ready [Held (BP & SP & Slot & Rest & Words) Area Pages Links Limit Lock Map] B M Stack Base Saved.
  assert (Back : backed c t) by (intros x X; rewrite M; now apply Map).
  constructor.
  - eapply retained_change; [exact Ready|exact Held|exact M|intros x _; now rewrite B,M].
  - split; [congruence|]. split; [congruence|]. split; [exact Slot|]. split.
    + intros r R Miss. rewrite Saved. now apply Rest.
    + intros; rewrite B; now apply Words.
  - exact (proj1 (frame_mapping c _ v t rc Map Back (Z.le_refl _) eq_refl eq_refl Area)).
  - exact (same_words _ _ _ _ _ _ B M Pages).
  - exact (same_links _ _ _ _ _ B Links).
  - unfold word_at. now rewrite B.
  - now rewrite B.
  - exact Back.
Qed.

Definition ending rc := rframe_pop rc ++ rsuccess rc Registers.

Lemma local_end {rt code} {a : addresses rt code} (mode : routing a) rc s u :
  frame rc s u -> stays_on mode (ending rc).
Proof.
  intros (_ & _ & (d & Slot) & _). unfold ending,rframe_pop,frame_pop,slot_load,with_slot. rewrite Slot.
  intros line Member v. apply in_app_or in Member. destruct Member as [Pop|[<-|Tail]].
  - destruct (rc_framed rc); [destruct Pop as [<-|[<-|[<-|[]]]]; apply ordinary_here; discriminate|contradiction].
  - apply ordinary_here. discriminate.
  - apply in_app_or in Tail. destruct Tail as [Restore|[<-|[<-|[]]]]; try (apply ordinary_here; discriminate).
    apply in_map_iff in Restore as ([r off] & <- & _). apply ordinary_here. discriminate.
Qed.

Theorem finish {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code}
    (a : addresses rt code) (mode : routing a) ge lo cut rep w md c l rc K ro arr u pc xs :
  let s := call_machine c in let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  returns_outside a c -> returning w md c l rc K ro arr u -> fn_ret (call_function c) = RData ->
  lfinal ge lo l (RetData xs) ->
  (forall v, mapped v = mapped u -> (forall p, p < tls s+16 \/ tls s+24 <= p -> bytes v p = bytes u p) ->
    get_reg S64 RAX v = 0 -> get_reg S64 RDX v = get_reg S64 RDX u ->
    FileCall.data_result K ro (lc_mem l) (tls s) v xs) ->
  reports (function_lower w) result ge lo c l u K ro (RetData xs) (get_reg S64 RCX u) ->
  placed_at code pc (ending rc) -> (forall j, (pc < j < pc + List.length (ending rc))%nat -> cut j = false) ->
  run false l pc u.
Proof.
  intros s run Outside [Held Frame Area _ _ _ _ _] Sig Final Result Report Here Interior.
  assert (Nonempty : ending rc <> []).
  { intro Empty. apply app_eq_nil in Empty as [_ Bad]. discriminate. }
  replace false with (match ending rc with [] => cut pc | _ => false end) by (destruct (ending rc); easy).
  refine (placed_local mode c ge lo cut rep (fun _ _ _ => False) _ l _ (ending rc) pc l u
    (local_end mode rc s u Frame) (rt_refl _ _ _) Here eq_refl Interior _).
  - contradiction.
  - refine (packet_epilogue a c ge lo _ l rc u Area pc l (RetData xs) K ro arr Outside Frame
      (rt_refl _ _ _) Final (objects_at _ _ _ _ _ _ _ _ Held) I _ I Report).
    intros v M B A D _ _. unfold FileCall.returned_words. rewrite Sig. exact (Result v M B A D).
Qed.
