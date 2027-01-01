(** A helper may restore the right 64 bits of RBP without restoring
    the integer that represents it. We run the return stores on the
    original machine. Only the proof that reads allocated homes uses
    a machine with a normalized frame pointer. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Checks Amd64Flow Amd64Frame Amd64ProcedureFlow Amd64AllocatedHome SelectRep
  SelectBuffer SelectBufferLoad SelectBufferStore.
From Backend Require SetjmpExit SelectBufferPop SelectBufferPreserve.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition normalize u := set_reg S64 RBP (get_reg S64 RBP u) u.
Record same (u v : machine) : Prop := {
  memory : bytes u = bytes v;
  maps : mapped u = mapped v;
  bits : forall r, get_reg S64 r u = get_reg S64 r v
}.

Lemma normalized u : same (normalize u) u.
Proof.
  constructor; [reflexivity|reflexivity|]. intro r. unfold normalize.
  destruct (gpr_eqb r RBP) eqn:E.
  - apply gpr_eqb_eq in E. subst r. rewrite get_set_reg_same by reflexivity. apply wrap_small,get_reg_range.
  - rewrite get_set_reg_other; [reflexivity|intro Eq; subst r; now rewrite gpr_eqb_refl in E].
Qed.

Lemma register u v z r x : same u v -> same (set_reg z r x u) (set_reg z r x v).
Proof.
  intros [B M G]. constructor; [exact B|exact M|]. intro q. unfold get_reg,set_reg in *. cbn [regs].
  assert (Low : wrap z (regs u r) = wrap z (regs v r)).
  { rewrite <- (wrap_narrower z S64 (regs u r)) by (destruct z; easy).
    rewrite G. apply wrap_narrower. destruct z; easy. }
  destruct (gpr_eqb q r); [destruct z; cbn [merge_reg]; now rewrite ?G,?Low|apply G].
Qed.

Lemma store_bytes u v b : same u v -> same (set_bytes b u) (set_bytes b v).
Proof. intros [B M G]. constructor; [reflexivity|exact M|exact G]. Qed.

Lemma address u v a : same u v -> effective_address a u = effective_address a v.
Proof. intro H. unfold effective_address. now rewrite (bits _ _ H). Qed.

Definition paired (left right : flow_result) := match left,right with
  | Some (None,u,[]),Some (None,v,[]) => same u v
  | None,None => True
  | _,_ => False end.
Definition replay l := forall rt h u v, same u v -> paired (flow_step rt h l u) (flow_step rt h l v).

Lemma run rt hs ls u v : Forall replay ls -> same u v ->
  paired (forward rt hs ls None u) (forward rt hs ls None v).
Proof.
  intros Lines. revert hs u v. induction Lines as [|l ls H Rest IH]; intros hs u v Same; [exact Same|].
  specialize (H rt (hs O) u v Same). cbn [forward].
  destruct (flow_step _ _ _ u) as [[[[d|] x] [|p ps]]|], (flow_step _ _ _ v) as [[[[e|] y] [|q qs]]|];
    try contradiction; [rewrite !record_empty; now apply IH|exact I].
Qed.

(** The prefix contains only moves and loads of symbol addresses.
    Even a failed decode or an unmapped address agrees on both sides. *)
Lemma load off r : replay (ins "mov" "q" [mem off "rbp";reg r]).
Proof.
  intros rt h u v H. unfold flow_step. cbn [check_step ins].
  change (decode_line _) with (decode_move S64 (mem off "rbp") (reg r)).
  unfold decode_move. change (memory_operand (reg r)) with (@None Amd64Step.address).
  destruct (memory_operand (mem off "rbp")) as [a|] eqn:A.
  - destruct (sized_register _ _) as [q|]; [|exact I]. cbn [step].
    rewrite (address _ _ a H). unfold accessible. rewrite (maps _ _ H),(memory _ _ H).
    destruct (all_mapped _ _ _); [apply register; exact H|exact I].
  - change (sized_source S64 (mem off "rbp")) with (@None source). exact I.
Qed.

Lemma save off r : replay (ins "mov" "q" [reg r;mem off "rax"]).
Proof.
  intros rt h u v H. unfold flow_step. cbn [check_step ins].
  change (decode_line _) with (decode_move S64 (reg r) (mem off "rax")).
  unfold decode_move. change (memory_operand (reg r)) with (@None Amd64Step.address).
  destruct (memory_operand (mem off "rax")) as [a|].
  - destruct (sized_register _ _) as [q|]; [|exact I]. cbn [step].
    rewrite (address _ _ a H),(bits _ _ H). unfold accessible. rewrite (maps _ _ H),(memory _ _ H).
    destruct (all_mapped _ _ _); [apply store_bytes; exact H|exact I].
  - change (sized_register S64 (mem off "rax")) with (@None gpr). destruct (sized_source _ _); exact I.
Qed.

Lemma clear_status : replay clear.
Proof.
  intros rt h u v H.
  change (paired (immediate_store "b" 0 (LInt 0) "rax" u) (immediate_store "b" 0 (LInt 0) "rax" v)).
  unfold immediate_store. change (suffix_size "b") with (Some S8). destruct (memory_operand _) as [a|]; [|exact I].
  rewrite (address _ _ a H). unfold accessible. rewrite (maps _ _ H),(memory _ _ H).
  destruct (all_mapped _ _ _); [apply store_bytes; exact H|exact I].
Qed.

Lemma copy r : replay (ins "mov" "q" [reg r;reg "rdx"]).
Proof.
  intros rt h u v H. unfold flow_step. cbn [check_step ins].
  change (decode_line _) with (decode_move S64 (reg r) (reg "rdx")).
  unfold decode_move. change (memory_operand (reg r)) with (@None Amd64Step.address).
  change (memory_operand (reg "rdx")) with (@None Amd64Step.address).
  change (sized_source S64 (reg r)) with
    (match sized_register S64 (reg r) with Some q => Some (SReg q) | None => None end).
  destruct (sized_register S64 (reg r)) as [q|]; [|exact I].
  change (sized_register S64 (reg "rdx")) with (Some RDX).
  cbn [step source_value]. rewrite (bits _ _ H). now apply register.
Qed.

Lemma constant rc x : Forall replay (rload rc (Const x) L "d").
Proof.
  cbn [rload class_half]. unfold load_const_reg.
  set (z := if x mod two64 >=? two63 then x mod two64 - two64 else x mod two64).
  destruct ((0 <=? z) && (z <? two31)); [|destruct ((-two31 <=? z) && (z <? 0))];
    constructor; [|constructor| |constructor| |constructor]; intros rt h u v H; unfold flow_step; cbn [check_step ins].
  - change (decode_line _) with (decode_move S32 (imm z) (reg "edx")).
    unfold decode_move. cbn [memory_operand sized_source imm reg].
    destruct (immediate_fits _ _); [now apply register|exact I].
  - change (decode_line _) with (decode_move S64 (imm z) (reg "rdx")).
    unfold decode_move. cbn [memory_operand sized_source imm reg].
    destruct (immediate_fits _ _); [now apply register|exact I].
  - change (decode_line _) with (if wide_immediate_fits z then Some (IMov S64 (SImm z) RDX) else None).
    destruct (wide_immediate_fits _); [now apply register|exact I].
Qed.

Lemma slot_read cx k r : Forall replay (slot_load cx k r).
Proof.
  unfold slot_load,with_slot. destruct (slot _ _); constructor; [|constructor| |constructor].
  - apply load.
  - intros rt h u v H. exact I.
Qed.

Lemma wide rc x : Forall replay (rload rc x L "d").
Proof.
  destruct x as [p|x|g]; [|apply constant|].
  - cbn [rload class_half]. destruct (nm_find _ _); [constructor; [apply copy|constructor]|apply slot_read].
  - constructor; [|constructor]. intros rt h u v H.
    change (paired (symbolic_address rt (name_text g) "rdx" u) (symbolic_address rt (name_text g) "rdx" v)).
    unfold symbolic_address. destruct (symbol_address _ _); [now apply register|exact I].
Qed.

Lemma lines rt rc u ws zs : Forall2 (source_at rt rc u) ws zs -> Forall replay (prefix rc ws).
Proof.
  intro Words. unfold prefix. apply Forall_app. split; [apply slot_read|]. generalize eight.
  induction Words as [|[k src] z ws zs W Rest IH]; intro off.
  - constructor; [apply clear_status|constructor].
  - rewrite (first_word _ _ _ _ _ _ _ W). apply Forall_app. split.
    + destruct k; try contradiction. destruct src; try contradiction; try apply wide.
      destruct v; [apply slot_read| |contradiction]. constructor; [|constructor].
      intros rt' h y t H. apply register. exact H.
    + constructor; [apply save|apply IH].
Qed.

(** The machine that names the slots may already have a canonical
    frame pointer. Otherwise we use the normalized machine for reads.
    In both cases the original machine executes the stores. *)
Lemma execute_from rt hs rc lend c n u src ws zs :
  same src u ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) ->
  loan lend c n -> SetjmpExit.returns_at rc (entry c) u (base c) ->
  (forall x, area c n x -> mapped u x = true) ->
  regs src RBP = stack (entry c) - 8 -> frame_placed (rc_cx rc) src ->
  0 <= n <= 4 -> Z.of_nat (List.length zs) = n -> Forall2 (source_at rt rc src) ws zs ->
  Forall shared_line (prefix rc ws) /\
  exists t, forward rt hs (prefix rc ws) None u = Some (None,t,[]) /\
    get_reg S64 RBP t = get_reg S64 RBP u /\ mapped t = mapped u /\
    (forall r, get_reg S64 (home_register r) t = get_reg S64 (home_register r) u) /\
    lend (base c) /\ read_at S8 (bytes t) (base c) = 0 /\ deposited lend t (base c+8) zs /\
    (forall x, x <> base c -> (x < base c+8 \/ base c+8+8*n <= x) -> bytes t x = bytes u x).
Proof.
  intros Same Layout Fits Loan Cell Map Raw Placed Bound Len Words. split.
  - apply (SelectBufferPop.prefix_shared rc c n lend u ws Cell Loan).
    assert (List.length ws = List.length zs) by (clear Len; induction Words; cbn; congruence).
    now rewrite H.
  - unfold SetjmpExit.returns_at in Cell. rewrite <- (memory _ _ Same) in Cell.
    rewrite <- (maps _ _ Same) in Map.
    destruct (execute_held rt hs rc lend c n src ws zs Layout Fits Loan Cell Map Raw Placed Bound Len Words)
      as (v & Run & Held & Grant & Zero & Data & Out).
    pose proof (run rt hs _ _ _ (lines _ _ _ _ _ Words) Same) as Pair. rewrite Run in Pair.
    destruct (forward _ _ _ _ u) as [[[[dst|] t] [|p ps]]|] eqn:Actual; try contradiction.
    change (same v t) in Pair. destruct Pair as [B M G]. exists t. split; [reflexivity|].
    split; [rewrite <- G; unfold get_reg; rewrite (frame_base _ _ _ Held); apply (bits _ _ Same)|].
    split; [now rewrite <- M,(mapping _ _ _ Held),(maps _ _ Same)|].
    split; [intro r; rewrite <- G,(homes _ _ _ Held); apply (bits _ _ Same)|].
    split; [exact Grant|]. split; [now rewrite <- B|]. split; [|rewrite <- B, <- (memory _ _ Same); exact Out].
    revert Data. generalize (base c+8). clear Words Len. induction zs; cbn [deposited]; intros; [exact I|].
    rewrite <- B. intuition eauto.
Qed.

Lemma raw u : regs (normalize u) RBP = get_reg S64 RBP u.
Proof. unfold normalize. rewrite regs_set_reg_64,wrap_small by apply get_reg_range. reflexivity. Qed.

Theorem execute rt hs rc lend c n u ws zs :
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) ->
  loan lend c n -> SetjmpExit.returns_at rc (entry c) u (base c) ->
  (forall x, area c n x -> mapped u x = true) ->
  get_reg S64 RBP u = stack (entry c) - 8 -> frame_placed (rc_cx rc) (normalize u) ->
  0 <= n <= 4 -> Z.of_nat (List.length zs) = n -> Forall2 (source_at rt rc (normalize u)) ws zs ->
  Forall shared_line (prefix rc ws) /\
  exists t, forward rt hs (prefix rc ws) None u = Some (None,t,[]) /\
    get_reg S64 RBP t = get_reg S64 RBP u /\ mapped t = mapped u /\
    (forall r, get_reg S64 (home_register r) t = get_reg S64 (home_register r) u) /\
    lend (base c) /\ read_at S8 (bytes t) (base c) = 0 /\ deposited lend t (base c+8) zs /\
    (forall x, x <> base c -> (x < base c+8 \/ base c+8+8*n <= x) -> bytes t x = bytes u x).
Proof.
  rewrite <- (raw u) at 1. exact (execute_from rt hs rc lend c n u _ ws zs (normalized u)).
Qed.

(** A nested call may change the integer behind RBP. The caller
    only needs its frame and loan to stay mapped and the saved
    address to survive. Other bytes may change. *)
Lemma resume rc c n u v : SelectBufferPreserve.ready rc c n u ->
  intact rc (entry c) u v -> get_reg S64 RBP v = get_reg S64 RBP u ->
  (forall x, SelectBufferPreserve.covered rc c n x -> mapped v x = mapped u x) ->
  SelectBufferPreserve.ready rc c n (normalize v) /\ get_reg S64 RBP v = stack (entry c) - 8.
Proof.
  intros [(d & Slot & Range & Word) [Map [BP [Bounds Placed]]]] Intact Reg M.
  assert (Raw : regs (normalize v) RBP = regs u RBP).
  { unfold normalize. rewrite regs_set_reg_64,wrap_small by apply get_reg_range.
    rewrite Reg. unfold get_reg. apply wrap_small. unfold depth in Range. lia. }
  split; [|rewrite <- BP, <- Raw; unfold normalize; rewrite regs_set_reg_64; symmetry; apply wrap_small,get_reg_range].
  split.
  - exists d. split; [exact Slot|]. split; [exact Range|]. rewrite <- Word. apply read_at_agree.
    apply Intact. left. exists KRetbuf,d. now split.
  - split.
    + intros x X. exact (eq_trans (M x (or_intror X)) (Map x X)).
    + split; [now rewrite Raw|]. unfold frame_placed. rewrite Raw. split; [exact Bounds|].
      intros x X. refine (eq_trans (M x (or_introl _)) (Placed x X)). unfold at_slot,depth. now rewrite <- BP.
Qed.
