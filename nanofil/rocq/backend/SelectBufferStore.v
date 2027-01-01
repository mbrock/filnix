(** The callee writes the words of its result in order and then clears
    a single status byte. We run that code on the machine and check
    each destination against the bytes the caller lent. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Frame Amd64Flight
  Amd64AllocatedHome SelectRep SelectBuffer SelectBufferLoad.
From Backend Require SetjmpExit SetjmpResult ResultArea.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The accumulator in the emitter holds lines in reverse order.
    Removing it exposes one load and one store for each source. *)
Lemma unpack rc ws off acc : rbuffer_words_acc rc ws off acc =
  rev acc ++ rbuffer_words_acc rc ws off [].
Proof.
  revert off acc. induction ws as [|[k s] ws IH]; intros off acc; cbn [rbuffer_words_acc].
  - unfold rev'. rewrite <- !rev_alt. cbn [rev]. now rewrite app_nil_r.
  - rewrite IH, (IH _ (rev_append _ [])), !rev_append_rev, app_nil_r, rev_app_distr, rev_involutive.
    now rewrite app_assoc.
Qed.

Definition put_word w o := ins "mov" "q" [reg (spelling w); mem o "rax"].
Definition clear := ins "mov" "b" [imm 0; mem 0 "rax"].
Definition stores rc ws o := rbuffer_words_acc rc ws o [] ++ [clear].
Definition prefix rc ws := slot_load (rc_cx rc) KRetbuf "rax" ++ stores rc ws eight.

Lemma first_word rt rc u w z ws o : source_at rt rc u w z ->
  stores rc (w::ws) o = fetch rc w ++ put_word w o :: stores rc ws (o+8).
Proof.
  destruct w as [k src]. unfold stores. cbn [rbuffer_words_acc].
  rewrite unpack,rev_append_rev,app_nil_r,rev_involutive, <- app_assoc.
  destruct k; try contradiction. destruct src; try contradiction;
    try (destruct k; try contradiction); intro; now rewrite <- app_assoc.
Qed.

(** The readback includes permission for all eight bytes of each
    word. A repeated value cannot hide a store outside the grant. *)
Fixpoint deposited (lend : Z -> Prop) t a zs := match zs with
  | [] => True
  | z::rest => (forall x, a <= x < a+8 -> lend x) /\
      read_at S64 (bytes t) a = z /\ deposited lend t (a+8) rest end.

Lemma store rt h w o b z v : get_reg S64 RAX v = b -> 0 <= z < size_modulus S64 ->
  8 <= o <= 32 -> 0 <= b+o < size_modulus S64 -> accessible S64 (b+o) v = true ->
  let loaded := set_reg S64 (dest w) z v in
  flow_step rt h (put_word w o) loaded =
    Some (None,set_bytes (write_at S64 (bytes v) (b+o) z) loaded,[]).
Proof.
  intros A Z O R Map loaded.
  assert (D : decode_line (put_word w o) = Some (IStore S64 (dest w) (mkAddress RAX o))).
  { assert (Fit : fits_signed S32 o = true) by (apply fits_signed_iff; cbn; lia).
    destruct w as [k s]. destruct s; lazy -[fits_signed]; now rewrite Fit. }
  assert (Ea : effective_address (mkAddress RAX o) loaded = b+o).
  { unfold effective_address,loaded. cbn [address_base address_displacement].
    rewrite get_set_reg_other by (destruct w as [k s]; destruct s; discriminate).
    rewrite A. now apply wrap_small. }
  unfold flow_step. cbn [check_step put_word ins]. rewrite D. cbn [step]. rewrite Ea.
  change (accessible S64 (b+o) loaded) with (accessible S64 (b+o) v). rewrite Map.
  unfold loaded. rewrite get_set_reg_same by reflexivity. now rewrite wrap_small by exact Z.
Qed.

Lemma step_keeps b u v w z o : during b u v -> 8 <= o ->
  during b u (set_bytes (write_at S64 (bytes v) (b+o) z) (set_reg S64 (dest w) z v)).
Proof.
  intros [A B M H Bytes] O. constructor.
  - rewrite get_reg_set_bytes,get_set_reg_other by (destruct w as [k s]; destruct s; discriminate). exact A.
  - rewrite regs_set_bytes,regs_set_reg_other by (destruct w as [k s]; destruct s; discriminate). exact B.
  - exact M.
  - intro r. rewrite get_reg_set_bytes,get_set_reg_other by (destruct w as [k s]; destruct s,r; discriminate). apply H.
  - intros x X. rewrite bytes_set_bytes. unfold write_at. rewrite write_bytes_outside by (left; lia). now apply Bytes.
Qed.

Section Stores.
Variables (rt : linkage) (rc : rctx) (lend : Z -> Prop) (c : SelectTerms.function_call) (n : Z) (u : machine).
Let b := base c.
Hypothesis Layout : slots_laid_out (rc_cx rc).
Hypothesis Fits : frame_encodable (rc_cx rc).
Hypothesis Placed : frame_placed (rc_cx rc) u.
Hypothesis Loan : loan lend c n.
Hypothesis Bound : 0 <= n <= 4.
Hypothesis Map : forall x, area c n x -> mapped u x = true.
Hypothesis Before : regs u RBP <= b.

(** The recursive call leaves the earlier words alone. It can still
    change the status byte at the start of the area. *)
Lemma row ws zs : Forall2 (source_at rt rc u) ws zs -> forall hs o v,
  during b u v -> 8 <= o -> o + 8*Z.of_nat (List.length zs) <= 8+8*n ->
  exists t, forward rt hs (stores rc ws o) None v = Some (None,t,[]) /\
    during b u t /\ lend b /\ read_at S8 (bytes t) b = 0 /\ deposited lend t (b+o) zs /\
    (forall x, x <> b -> (x < b+o \/ b+8+8*n <= x) -> bytes t x = bytes v x).
Proof.
  pose proof (ceiling _ _ _ Loan) as Top. fold b in Top.
  assert (Pos : 0 <= b) by apply (proj1 (get_reg_range S64 RDI (SelectTerms.call_machine c))).
  intro Words. induction Words as [|w z ws zs W Rest IH]; intros hs o v Same Lo Hi.
  - assert (Hit : area c n b) by (unfold area,SetjmpResult.space; fold b; lia).
    assert (Ok : accessible S8 b v = true).
    { unfold accessible. rewrite (mapping _ _ _ Same). apply all_mapped_spec.
      intros i I. change (0 <= i < 1) in I. replace (b+i) with b by lia. now apply Map. }
    assert (Ea : effective_address (mkAddress RAX 0) v = b).
    { unfold effective_address. cbn [address_base address_displacement].
      rewrite (accumulator _ _ _ Same),Z.add_0_r. apply wrap_small. lia. }
    exists (set_bytes (write_at S8 (bytes v) b 0) v). split.
    + change (stores rc [] o) with [clear]. cbn [forward].
      change (flow_step rt (hs O) clear v) with
        (let q := effective_address (mkAddress RAX 0) v in if immediate_fits S8 0 && accessible S8 q v
         then Some (None : option string,set_bytes (write_at S8 (bytes v) q 0) v,[] : calls) else None).
      cbv zeta. now rewrite Ea,Ok.
    + split.
      { destruct Same. constructor; try assumption. intros x X. rewrite bytes_set_bytes. unfold write_at.
        rewrite write_bytes_outside by (left; exact X). auto. }
      split; [exact (granted _ _ _ Loan b Hit)|].
      split; [rewrite bytes_set_bytes,read_write_at_same; reflexivity|]. split; [exact I|].
      intros x X _. apply write_bytes_outside. change (x < b \/ b+1 <= x). lia.
  - cbn [List.length] in Hi. rewrite Nat2Z.inj_succ in Hi.
    destruct (load_word rt rc b u v Layout Fits Placed Before Same w z hs W) as [Load Range].
    assert (Hit : forall x, b+o <= x < b+o+8 -> area c n x).
    { intros x X. unfold area,SetjmpResult.space. fold b. lia. }
    assert (Ok : accessible S64 (b+o) v = true).
    { unfold accessible. rewrite (mapping _ _ _ Same). apply all_mapped_spec.
      intros i I. change (0 <= i < 8) in I. apply Map,Hit. lia. }
    set (v' := set_bytes (write_at S64 (bytes v) (b+o) z) (set_reg S64 (dest w) z v)).
    set (later := advance hs (fetch rc w)).
    destruct (IH (fun i => later (S i)) (o+8) v' (step_keeps _ _ _ w z o Same Lo) ltac:(lia) ltac:(lia))
      as (t & Run & M & G & Flag & Tail & Out).
    exists t. split.
    + rewrite (first_word _ _ _ _ _ _ _ W),forward_app,Load,record_empty. fold later. cbn [forward].
      rewrite (store rt (later O) w o b z v (accumulator _ _ _ Same) Range ltac:(lia) ltac:(lia) Ok).
      rewrite record_empty. exact Run.
    + split; [exact M|]. split; [exact G|]. split; [exact Flag|]. split.
      * split; [intros x X; apply (granted _ _ _ Loan),Hit; exact X|].
        split; [|now rewrite Z.add_assoc in Tail].
        transitivity (read_at S64 (bytes v') (b+o)).
        -- apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Out; lia.
        -- unfold v'. rewrite bytes_set_bytes,read_write_at_same. now apply wrap_small.
      * intros x X Y. rewrite Out by lia. unfold v'. apply write_bytes_outside.
        change (x < b+o \/ b+o+8 <= x). lia.
Qed.
End Stores.

(** The first load recovers the caller's grant from the saved slot.
    The prefix changes only the status byte and the words after it.
    In particular it preserves the seven padding bytes. *)
Theorem execute_held rt hs rc lend c n u ws zs :
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) ->
  loan lend c n -> SetjmpExit.returns_at rc (entry c) u (base c) ->
  (forall x, area c n x -> mapped u x = true) ->
  regs u RBP = stack (entry c) - 8 -> frame_placed (rc_cx rc) u ->
  0 <= n <= 4 -> Z.of_nat (List.length zs) = n -> Forall2 (source_at rt rc u) ws zs ->
  exists t, forward rt hs (prefix rc ws) None u = Some (None,t,[]) /\
    during (base c) u t /\ lend (base c) /\ read_at S8 (bytes t) (base c) = 0 /\
    deposited lend t (base c+8) zs /\
    (forall x, x <> base c -> (x < base c+8 \/ base c+8+8*n <= x) -> bytes t x = bytes u x).
Proof.
  intros Layout Fits Loan (d & Slot & _ & Cell) Map Bp Placed Bound Len Words.
  assert (Before : regs u RBP <= base c).
  { pose proof (placement _ _ _ Loan). pose proof (proj1 (ResultArea.packet_range n (incoming_words c))). lia. }
  set (v := set_reg S64 RAX (base c) u).
  assert (Same : during (base c) u v).
  { constructor; try reflexivity.
    - unfold v. rewrite get_set_reg_same by reflexivity. apply wrap_small,get_reg_range.
    - intros r. unfold v. apply get_set_reg_other. destruct r; discriminate. }
  destruct (row rt rc lend c n u Layout Fits Placed Loan Bound Map Before ws zs Words
    (fun i => hs (S i)) 8 v Same ltac:(lia) ltac:(lia)) as (t & Run & Facts).
  exists t. split; [|exact Facts]. unfold prefix,slot_load,with_slot. rewrite Slot.
  cbn [app forward]. unfold flow_step at 1.
  rewrite (load_pointer_word _ _ _ _ "rax" RAX _ Layout Fits Placed Slot eq_refl).
  unfold slot_address. rewrite Bp. unfold at_slot in Cell. rewrite Cell. now rewrite record_empty.
Qed.

(** Callers interested only in memory can forget the register facts. *)
Theorem execute rt hs rc lend c n u ws zs :
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) ->
  loan lend c n -> SetjmpExit.returns_at rc (entry c) u (base c) ->
  (forall x, area c n x -> mapped u x = true) ->
  regs u RBP = stack (entry c) - 8 -> frame_placed (rc_cx rc) u ->
  0 <= n <= 4 -> Z.of_nat (List.length zs) = n -> Forall2 (source_at rt rc u) ws zs ->
  exists t, forward rt hs (prefix rc ws) None u = Some (None,t,[]) /\
    mapped t = mapped u /\ lend (base c) /\ read_at S8 (bytes t) (base c) = 0 /\
    deposited lend t (base c+8) zs /\
    (forall x, x <> base c -> (x < base c+8 \/ base c+8+8*n <= x) -> bytes t x = bytes u x).
Proof.
  intros L F Loan Cell Map BP Placed Bound Len Words.
  destruct (execute_held rt hs rc lend c n u ws zs L F Loan Cell Map BP Placed Bound Len Words)
    as (t & Run & Held & Facts).
  exists t. split; [exact Run|]. split; [exact (mapping _ _ _ Held)|exact Facts].
Qed.
