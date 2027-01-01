(** Incoming arguments can overwrite the caller's registers only
    after the prologue has saved them. Their stack destinations must
    also leave the thread word and the [[frame]] header alone. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Frame Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64AuditDecode Amd64AllocatedHome Amd64EmitFrame
  Amd64StaticUsesLines Amd64Survives Amd64AllocatedState Amd64EmitAllocation
  Amd64File Amd64Xmm SelectRep SelectInstall.
From Backend Require RegsProof Amd64WordCompiler LocatedSlots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition accounted rc := forall n h, nm_find n (rc_reg rc) = Some h -> writable_register rc h.

Lemma allocated sy f pl rc : allocated_context sy f pl = Some rc -> accounted rc.
Proof.
  intro C. destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & _ & _ & _ & Eq).
  unfold accounted. rewrite Eq. cbn [assigned_context rc_reg]. rewrite build_rctx_regs.
  intros n h Hit Callee.
  assert (Found : forall names idx acc, nm_find n (build_name_reg_map names idx rm acc) = Some h ->
    nm_find n acc = Some h \/ exists i, zmap_find_nat i rm = Some h).
  { induction names as [|a names IH]; intros idx acc At; [now left|].
    cbn [build_name_reg_map] in At. apply IH in At as [At|At]; [|now right].
    destruct (zmap_find_nat idx rm) as [r|] eqn:R; [|now left].
    rewrite nm_find_add in At. destruct (name_eqb n a); [right; exists idx; congruence|now left]. }
  apply Found in Hit as [Hit|[i I]]; [now rewrite nm_find_empty in Hit|].
  exact (RegsProof.build_rctx_used_callee_saved (entry_plan f pl) (rev' ns) cm rm i h I Callee).
Qed.

Definition intact rc im out := link out = link im /\
  (forall d, ~ temporary_slot rc d -> slots out d = slots im d) /\
  (forall h, hreg_callee_saved h = true -> ~ saved_register rc h ->
    registers out (home_register h) = registers im (home_register h)).

Lemma join rc a b c : intact rc a b -> intact rc b c -> intact rc a c.
Proof.
  intros [L [S R]] [L' [S' R']]. split; [congruence|]. split.
  - intros d N. now rewrite S',S.
  - intros h H N. now rewrite R',R.
Qed.

Definition safe rc l := forall f names im out, transfer rc f names im l = Some out -> intact rc im out.

Lemma run rc ls f names im out : Forall (safe rc) ls -> compute rc f names im ls = Some out -> intact rc im out.
Proof.
  intro All. revert im. induction All as [|l ls One All IH]; intros im Run.
  - injection Run as <-. repeat split; auto.
  - cbn [compute] in Run. destruct (transfer _ _ _ _ _) as [mid|] eqn:T; [|discriminate].
    exact (join _ _ _ _ (One _ _ _ _ T) (IH _ Run)).
Qed.

Definition allowed rc r := forall h, hreg_callee_saved h = true -> ~ saved_register rc h -> home_register h <> r.

Local Lemma scratch rc : allowed rc RAX.
Proof. intros h. destruct h; discriminate. Qed.

Local Lemma home rc r : writable_register rc r -> allowed rc (home_register r).
Proof.
  intros W h H N E. assert (h = r) by (destruct h,r; reflexivity || discriminate). subst h. exact (N (W H)).
Qed.

Local Lemma put rc im r x : allowed rc r -> intact rc im (put_reg im r x).
Proof.
  intro A. split; [reflexivity|]. split; [reflexivity|]. intros h H N.
  cbn [registers put_reg]. now rewrite gpr_eqb_neq by (apply A; assumption).
Qed.

Local Lemma copy rc (half : bool) src dst r : allowed rc r ->
  sized_register (if half then S32 else S64) (reg dst) = Some r ->
  safe rc (ins "mov" (class_suffix half) [reg src;reg dst]).
Proof.
  intros A D f names im out Run. unfold reg in D. destruct half;
    lazy -[sized_register sized_source move] in Run; rewrite D in Run;
    destruct (sized_source _ _) as [[]|]; try discriminate;
    cbn [move] in Run; destruct (_ && _ && _); try discriminate;
    injection Run as <-; now apply put.
Qed.

Local Lemma load rc (half : bool) d dst r : allowed rc r ->
  sized_register (if half then S32 else S64) (reg dst) = Some r ->
  safe rc (ins "mov" (class_suffix half) [mem d "rbp";reg dst]).
Proof.
  intros A D f names im out Run. unfold reg in D. destruct half;
    lazy -[sized_register fits_signed sized_source move] in Run; rewrite D in Run;
    destruct (fits_signed _ _); try discriminate; cbn [move] in Run;
    destruct (_ && _); try discriminate; destruct (read_source _ _ _ _); try discriminate;
    injection Run as <-; now apply put.
Qed.

Lemma write rc d src : temporary_slot rc d -> safe rc (ins "mov" "q" [reg src;mem (-d) "rbp"]).
Proof.
  intros Temp f names im out Run. lazy -[sized_register fits_signed Z.opp move] in Run.
  destruct (fits_signed _ _); [|discriminate]. destruct (sized_register _ _) as [r|]; [|discriminate].
  cbn [move store_source] in Run. rewrite Z.opp_involutive in Run.
  destruct (_ && _); [|discriminate]. destruct (slot_test rc d); [|discriminate]. injection Run as <-.
  split; [reflexivity|]. split; [|reflexivity]. intros q N. cbn [put_slot slots].
  destruct (Z.eqb_spec q d); [congruence|reflexivity].
Qed.

(** A move that the symbolic machine rejects cannot contribute to a
    successful image. For every move that succeeds we need only its
    destination, independently of the argument's source. *)
Local Lemma rejected rc msg : Forall (safe rc) (todo msg).
Proof. constructor; [intros f names im out; discriminate|constructor]. Qed.

Local Lemma lane rc k x : Forall (safe rc) (from_xmm k x "a").
Proof.
  constructor; [|constructor]. intros f names im out Run. cbn [transfer ins0] in Run.
  destruct (_ || _); [|discriminate]. destruct (extra_decode _) as [op|]; [|discriminate].
  destruct op; try discriminate. match type of Run with context [match ?i with FromXmm _ _ _ => _ | _ => _ end] => destruct i end; try discriminate.
  match type of Run with context [match ?r with RAX => _ | _ => _ end] => destruct r end; try discriminate.
  destruct (transfer_size _); [|discriminate]. injection Run as <-. apply put,scratch.
Qed.

Lemma private_lane w l r : private_reg w l = Some r -> r = "si" \/ r = "a".
Proof.
  destruct l as [| |i]; try discriminate. unfold private_reg. destruct (class_half _); [|discriminate].
  destruct (i =? 0); [|destruct (i =? 1); [|discriminate]]; intro E; injection E as <-; auto.
Qed.

Section Incoming.
Context (rc : rctx) (count : Z).
Hypothesis Ready : frame_ready rc count.
Hypothesis Used : accounted rc.

Local Lemma spill k src : k <> KThread -> Forall (safe rc) (slot_store (rc_cx rc) src k).
Proof.
  intro K. unfold slot_store,with_slot. destruct (slot _ _) as [d|] eqn:S; [|apply rejected].
  constructor; [apply write; exact (slot_usable _ _ _ _ Ready K S)|constructor].
Qed.

Local Lemma receive k src : k <> KThread -> Forall (safe rc) (rstore_key rc src k).
Proof.
  intro K. destruct k; try (apply spill; exact K). cbn [rstore_key].
  destruct (nm_find _ _) as [h|] eqn:H; [|now apply spill]. constructor; [|constructor].
  eapply copy; [exact (home _ _ (Used _ _ H))|]. destruct (temp_is_w _ _),h; reflexivity.
Qed.

Local Lemma stack k half d : k <> KThread ->
  Forall (safe rc) (ins "mov" (class_suffix half) [mem d "rbp";reg (reg_name "a" half)] ::
    slot_store (rc_cx rc) "rax" k).
Proof.
  intro K. constructor; [eapply load; [apply scratch|destruct half; reflexivity]|now apply spill].
Qed.

Definition input w := exists c k, w = Wf c (SrcSlot k) /\ k <> KThread.

Local Lemma incoming w l : input w -> Forall (safe rc) (rincoming_word rc l w).
Proof.
  intros (c & k & -> & K). destruct l; cbn [rincoming_word].
  - now apply receive.
  - apply Forall_app. split; [apply lane|now apply receive].
  - destruct (class_half c) as [half|]; [|apply rejected]. destruct k; try (apply stack; exact K).
    destruct (nm_find _ _) as [h|] eqn:H; [|now apply stack]. constructor; [|constructor].
    eapply load; [exact (home _ _ (Used _ _ H))|]. destruct (half || _),h; reflexivity.
Qed.

Lemma moves ws ls acc : Forall input ws -> Forall (safe rc) acc ->
  (forall mode, Forall (safe rc) (rtyped_incoming_acc rc mode ws ls acc)) /\
  Forall (safe rc) (rpublic_incoming_acc rc ws ls acc).
Proof.
  intro All. revert ls acc. induction All as [|w ws W All IH]; intros [|l ls] acc A;
    cbn [rtyped_incoming_acc rpublic_incoming_acc]; try (unfold rev'; rewrite <- rev_alt; split; intros; now apply Forall_rev).
  assert (Next : forall cur, Forall (safe rc) cur -> Forall (safe rc) (rev_append cur acc)).
  { intros cur Good. rewrite rev_append_rev. apply Forall_app. split; [now apply Forall_rev|exact A]. }
  split.
  - intro mode. refine (proj1 (IH ls _ (Next _ _)) mode).
    destruct mode,(private_reg w l) as [r|] eqn:R; try constructor; try now apply incoming.
    unfold rprivate_incoming. destruct (word_class w); try now apply incoming.
    constructor; [|now apply incoming]. destruct (private_lane _ _ _ R) as [->| ->].
    + apply (copy rc true _ _ RSI); [intros h; destruct h; discriminate|reflexivity].
    + apply (copy rc true _ _ RAX); [apply scratch|reflexivity].
  - refine (proj2 (IH ls _ (Next _ _))). destruct (private_reg w l); [constructor|now apply incoming].
Qed.

(** The prologue clears a consecutive range of roots, except for
    incoming lowers. The first root follows every save slot. *)
Lemma root i : 0 <= i < count -> temporary_slot rc (cx_base (rc_cx rc) - 16 - 8*i).
Proof.
  intro I. pose proof (base_bounds _ _ Ready) as Bounds. pose proof (base_aligned _ _ Ready) as Align.
  pose proof (thread_before _ _ Ready) as T. unfold before_roots in T.
  split.
  - split; [lia|]. apply Z.mod_divide in Align as [n N]; [|lia].
    apply Z.mod_divide; [lia|]. exists (n-2-i). lia.
  - split; [lia|]. intros h S. pose proof (proj2 (save_bounds _ _ Ready _ _ S)) as Before.
    unfold before_roots in Before. lia.
Qed.

Lemma zeroing skip : Forall (safe rc) (rlowers_zeroing count (cx_base (rc_cx rc)) skip).
Proof.
  assert (Stores : forall n i, 0 <= i -> i + Z.of_nat n <= count ->
    Forall (safe rc) (rlower_entry_stores n i (cx_base (rc_cx rc)) skip)).
  { induction n as [|n IH]; intros i Lo Hi; [constructor|]. cbn [rlower_entry_stores].
    apply Forall_app. split; [|apply IH; lia]. destruct (existsb _ _); [constructor|].
    constructor; [|constructor]. unfold sixteen,eight.
    replace (16 + 8*i - cx_base (rc_cx rc)) with (-(cx_base (rc_cx rc) - 16 - 8*i)) by lia.
    apply write,root. lia. }
  pose proof (base_bounds _ _ Ready). specialize (Stores (Z.to_nat count) 0 ltac:(lia) ltac:(lia)).
  unfold rlowers_zeroing. destruct (rlower_entry_stores _ _ _ _); [constructor|].
  constructor; [|exact Stores]. intros f names im out Run. injection Run as <-. apply put,scratch.
Qed.
End Incoming.
