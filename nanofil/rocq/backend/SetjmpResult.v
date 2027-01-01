(** A C function can return more than fits in two registers. Its caller then
    reserves space on the stack and passes the address, and the function
    stores the result there. SetjmpExit.v covers such a function when it ends
    with an exception. In this file we cover the normal return.

    The order of the work differs. The stores come first, and the function
    removes its frame afterwards. The runtime could still find the buffers of
    this frame while the stores run, so each store must stay away from them.
    We prove that the emitted stores never leave the caller's space. We then
    derive what keeps that space apart from the running frame, and we follow
    the code to the return instruction. *)
From Stdlib Require Import String List ZArith Bool Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Jumps.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureFlow Amd64StaticUsesLines Amd64Frame Amd64Layout Amd64SetjmpLayout Amd64SetjmpWrites Amd64SetjmpRestore.
From Backend Require SetjmpContract SelectRuntime SelectRep SelectStack SelectReturn SelectInv Amd64Setjmp.
From Backend Require Import SetjmpSites SetjmpReturn SetjmpExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module J := SetjmpContract.
Module Rep := SelectRep.
Module Ret := SelectReturn.
Local Abbreviation rd s a := (read_at S64 (bytes s) a).

(** ## Loading one word of the result

    The compiler copies the result one word at a time. It first brings the
    word into %rdx or %rcx, from a register, a stack slot, a constant or the
    address of a name. None of these instructions may touch memory or the two
    registers that the later stores rely on, %rbp and %rax. *)
Definition same_base (s t : machine) := bytes t = bytes s /\ mapped t = mapped s /\
  get_reg S64 RBP t = get_reg S64 RBP s /\ get_reg S64 RAX t = get_reg S64 RAX s.
Definition loads l := shared_line l /\ forall rt h s dst t tr, flow_step rt h l s = Some (dst,t,tr) -> dst = None /\ tr = [] /\ same_base s t.
Lemma set_same r x s : r = RDX \/ r = RCX -> same_base s (set_reg S64 r x s) /\ same_base s (set_reg S32 r x s).
Proof. intros [->| ->]; repeat split; try reflexivity; now rewrite get_set_reg_other by discriminate. Qed.
Ltac plain_line := split; [intros ? ? ?; reflexivity|]; intros rt h s dst t tr.
Ltac settle := let R := fresh in intro R;
  repeat match type of R with context [match ?e with _ => _ end] => destruct e eqn:? end;
  first [discriminate R|injection R as <- <- <-; split; [reflexivity|]; split; [reflexivity|]; first [apply set_same; auto|split; [reflexivity|]; split; [reflexivity|split; reflexivity]]].
(** A load from a stack slot either runs as expected or does not run. *)
Lemma cell_load rt h k r R s : (r = "rdx" /\ R = RDX) \/ (r = "rcx" /\ R = RCX) ->
  flow_step rt h (ins "mov" "q" [mem k "rbp"; reg r]) s =
    if fits_signed S32 k && accessible S64 (effective_address (mkAddress RBP k) s) s
    then Some (None,set_reg S64 R (rd s (effective_address (mkAddress RBP k) s)) s,[]) else None.
Proof.
  intro Reg. destruct (fits_signed S32 k) eqn:Fit.
  - assert (D : decode_line (ins "mov" "q" [mem k "rbp"; reg r]) = Some (ILoad S64 (mkAddress RBP k) R))
      by (destruct Reg as [[-> ->]|[-> ->]]; lazy -[fits_signed]; now rewrite Fit).
    unfold flow_step. cbn [check_step ins]. rewrite D. cbn [step andb]. destruct (accessible _ _ _); [reflexivity|].
    destruct Reg as [[-> ->]|[-> ->]]; reflexivity.
  - assert (D : decode_line (ins "mov" "q" [mem k "rbp"; reg r]) = None)
      by (destruct Reg as [[-> ->]|[-> ->]]; lazy -[fits_signed]; now rewrite Fit).
    unfold flow_step. cbn [check_step ins]. rewrite D. destruct Reg as [[-> ->]|[-> ->]]; reflexivity.
Qed.
(** The compiler has three instructions for a constant, and it chooses by
    the constant's size. Each of them only sets %rdx. *)
Lemma constant_load rt h op sf k r R z s : (op = "mov" /\ sf = "l" /\ z = S32 /\ r = "edx" /\ R = RDX) \/
    (op = "mov" /\ sf = "q" /\ z = S64 /\ r = "rdx" /\ R = RDX) \/ (op = "movabs" /\ sf = "q" /\ z = S64 /\ r = "rdx" /\ R = RDX) ->
  exists b v, flow_step rt h (ins op sf [imm k; reg r]) s = if (b : bool) then Some (None,set_reg z R v s,[]) else None.
Proof.
  intros [(-> & -> & -> & -> & ->)|[(-> & -> & -> & -> & ->)|(-> & -> & -> & -> & ->)]].
  - exists (immediate_fits S32 k). eexists. unfold flow_step. cbn [check_step ins].
    assert (D : decode_line (ins "mov" "l" [imm k; reg "edx"]) = if immediate_fits S32 k then Some (IMov S32 (SImm k) RDX) else None)
      by (lazy -[immediate_fits]; destruct (immediate_fits S32 k); reflexivity).
    rewrite D. destruct (immediate_fits S32 k); reflexivity.
  - exists (immediate_fits S64 k). eexists. unfold flow_step. cbn [check_step ins].
    assert (D : decode_line (ins "mov" "q" [imm k; reg "rdx"]) = if immediate_fits S64 k then Some (IMov S64 (SImm k) RDX) else None)
      by (lazy -[immediate_fits]; destruct (immediate_fits S64 k); reflexivity).
    rewrite D. destruct (immediate_fits S64 k); reflexivity.
  - exists (wide_immediate_fits k). eexists. unfold flow_step. cbn [check_step ins].
    assert (D : decode_line (ins "movabs" "q" [imm k; reg "rdx"]) = if wide_immediate_fits k then Some (IMov S64 (SImm k) RDX) else None)
      by (lazy -[wide_immediate_fits]; destruct (wide_immediate_fits k); reflexivity).
    rewrite D. destruct (wide_immediate_fits k); reflexivity.
Qed.
(** These two lemmas cover the code for every operand. The first is about the
    word itself, and the second is about the lower bound of a pointer. *)
Lemma wide_loads rc v : Forall loads (rload rc v L "d").
Proof.
  unfold rload. cbn [class_half]. destruct v as [n|n|g].
  - destruct (nm_find n (rc_reg rc)) as [r|].
    + constructor; [|constructor]. plain_line. destruct r; cbn; settle.
    + unfold with_slot. destruct (slot _ _) as [o|]; (apply Forall_cons; [|apply Forall_nil]); plain_line.
      * change (flow_step rt h (ins "mov" "q" [mem (- o) "rbp"; reg "rdx"]) s = Some (dst,t,tr) -> dst = None /\ tr = [] /\ same_base s t).
        rewrite (cell_load rt h (- o) "rdx" RDX) by auto. settle.
      * cbn. settle.
  - unfold load_const_reg. cbv zeta. repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      (apply Forall_cons; [|apply Forall_nil]); plain_line;
      match goal with |- flow_step _ _ (ins ?op ?sf [imm ?k; reg ?r]) _ = _ -> _ =>
        first [destruct (constant_load rt h op sf k r RDX S32 s ltac:(tauto)) as (b & v & ->)|destruct (constant_load rt h op sf k r RDX S64 s ltac:(tauto)) as (b & v & ->)] end;
      destruct b; settle.
  - apply Forall_cons; [|apply Forall_nil]. plain_line.
    change (symbolic_address rt (name_text g) "rdx" s = Some (dst,t,tr) -> dst = None /\ tr = [] /\ same_base s t).
    unfold symbolic_address. replace (sized_register S64 (reg "rdx")) with (Some RDX) by reflexivity. settle.
Qed.
Lemma lower_loads rc v : Forall loads (rlower_load rc v "rcx").
Proof.
  unfold rlower_load,lower_load,slot_load,with_slot. destruct v as [n|n|g]; [destruct (slot _ _) as [o|]|..]; (apply Forall_cons; [|apply Forall_nil]); plain_line.
  - rewrite (cell_load rt h (- o) "rcx" RCX) by auto. settle.
  - cbn. settle.
  - cbn. settle.
  - cbn. settle.
Qed.

(** The next instruction stores the register at an offset from %rax. Only the
    eight bytes at that address change. *)
Lemma store_step rt h o r R s dst t tr b : (r = "rdx" /\ R = RDX) \/ (r = "rcx" /\ R = RCX) ->
  get_reg S64 RAX s = b -> 0 <= b + o < size_modulus S64 ->
  flow_step rt h (ins "mov" "q" [reg r; mem o "rax"]) s = Some (dst,t,tr) ->
  dst = None /\ tr = [] /\ (forall x, ~ b+o <= x < b+o+8 -> bytes t x = bytes s x) /\ mapped t = mapped s /\
    get_reg S64 RBP t = get_reg S64 RBP s /\ get_reg S64 RAX t = b.
Proof.
  intros Reg Ax Range.
  assert (D : decode_line (ins "mov" "q" [reg r; mem o "rax"]) = if fits_signed S32 o then Some (IStore S64 R (mkAddress RAX o)) else None)
    by (destruct Reg as [[-> ->]|[-> ->]]; lazy -[fits_signed]; destruct (fits_signed S32 o); reflexivity).
  assert (Ea : effective_address (mkAddress RAX o) s = b + o).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Ax. now apply wrap_small. }
  unfold flow_step. cbn [check_step ins]. rewrite D. destruct (fits_signed S32 o).
  - cbn [step]. rewrite Ea. destruct (accessible S64 (b+o) s); [|destruct Reg as [[-> ->]|[-> ->]]; discriminate].
    intro E. injection E as <- <- <-. do 2 (split; [reflexivity|]). split.
    { intros x X. cbn [set_bytes bytes]. apply write_bytes_outside. change (x < b+o \/ b+o+8 <= x). lia. }
    split; [reflexivity|]. split; [reflexivity|exact Ax].
  - destruct Reg as [[-> ->]|[-> ->]]; discriminate.
Qed.

(** ## The stores of a large result

    The caller's space starts with eight bytes for the exception flag, and
    the words of the result follow. We say that a piece of code fills the
    space when every run of it that ends has changed no other byte. This
    property holds for each word, and it passes from two pieces to their
    sequence. *)
Definition space b n x := b <= x < b + 8 + 8*n.
Definition filled b n s t := (forall x, ~ space b n x -> bytes t x = bytes s x) /\ mapped t = mapped s /\
  get_reg S64 RBP t = get_reg S64 RBP s /\ get_reg S64 RAX t = b.
Definition fills b n ls := Forall shared_line ls /\ forall rt hs s dst t tr, get_reg S64 RAX s = b ->
  forward rt hs ls None s = Some (dst,t,tr) -> dst = None /\ tr = [] /\ filled b n s t.
Lemma fills_app b n xs ys : fills b n xs -> fills b n ys -> fills b n (xs ++ ys).
Proof.
  intros [Sx X] [Sy Y]. split; [now apply Forall_app|]. intros rt hs s dst t tr Ax. rewrite forward_app.
  destruct (forward rt hs xs None s) as [[[d u] e]|] eqn:Rx; [|discriminate].
  destruct (X _ _ _ _ _ _ Ax Rx) as (-> & -> & Bx & Mx & Px & Rx'). intro Run.
  destruct (forward rt (advance hs xs) ys None u) as [[[d' v] e']|] eqn:Ry; [|discriminate]. cbn in Run. injection Run as <- <- <-.
  destruct (Y _ _ _ _ _ _ Rx' Ry) as (-> & -> & By & My & Py & Ry'). split; [reflexivity|]. split; [reflexivity|].
  split; [intros x W; rewrite By,Bx by exact W; reflexivity|]. split; [congruence|]. split; [congruence|exact Ry'].
Qed.
Lemma fills_loads b n ls : Forall loads ls -> fills b n ls.
Proof.
  intro L. split; [revert L; apply Forall_impl; intros l [S _]; exact S|].
  intros rt hs s dst t tr Ax. revert hs s dst t tr Ax. induction L as [|l ls [_ L] _ IH]; intros hs s dst t tr Ax.
  - intro E. injection E as <- <- <-. repeat split; auto.
  - cbn [forward]. destruct (flow_step rt (hs O) l s) as [[[d u] e]|] eqn:St; [|discriminate].
    destruct (L _ _ _ _ _ _ St) as (-> & -> & B & M & P & A). intro Run.
    destruct (forward _ _ ls None u) as [[[d' v] e']|] eqn:R'; [|discriminate]. cbn in Run. injection Run as <- <- <-.
    destruct (IH _ _ _ _ _ (eq_trans A Ax) R') as (-> & -> & B' & M' & P' & A'). split; [reflexivity|]. split; [reflexivity|].
    split; [intros x X; rewrite B' by exact X; now rewrite B|]. split; [congruence|]. split; [congruence|exact A'].
Qed.
Lemma fills_word b n o r : (r = "rdx" \/ r = "rcx") -> 8 <= o -> o + 8 <= 8 + 8*n -> 0 <= b -> b + 8 + 8*n <= size_modulus S64 ->
  fills b n [ins "mov" "q" [reg r; mem o "rax"]].
Proof.
  intros Reg Lo Hi Pos Top. split; [apply Forall_cons; [|apply Forall_nil]; intros ? ? ?; destruct Reg as [->| ->]; reflexivity|].
  intros rt hs s dst t tr Ax. cbn [forward]. destruct (flow_step rt (hs O) _ s) as [[[d u] e]|] eqn:St; [|discriminate].
  assert (Reg' : exists R, (r = "rdx" /\ R = RDX) \/ (r = "rcx" /\ R = RCX)) by (destruct Reg; eauto). destruct Reg' as [R Reg'].
  assert (Rg : 0 <= b + o < size_modulus S64) by lia.
  destruct (store_step _ _ _ _ _ _ _ _ _ _ Reg' Ax Rg St) as (-> & -> & B & M & P & A).
  cbn. intro E. injection E as <- <- <-. do 2 (split; [reflexivity|]). split; [|auto]. intros x X. apply B. unfold space in X. lia.
Qed.
(** The emitter writes a line that is no instruction for a word that it cannot
    place. Such a line never runs, so it has no run to describe. *)
Lemma bad_word b n w : fills b n (todo w).
Proof.
  split; [apply Forall_cons; [|apply Forall_nil]; intros ? ? ?; reflexivity|]. intros rt hs s dst t tr _. discriminate.
Qed.
(** The emitter's own loop over the words fills the space, for every list of
    words that fits. *)
Lemma fills_words rc b n ws o acc : 8 <= o -> o + 8*Z.of_nat (List.length ws) <= 8 + 8*n -> 0 <= b -> b + 8 + 8*n <= size_modulus S64 ->
  fills b n (rev acc) -> fills b n (rbuffer_words_acc rc ws o acc).
Proof.
  intros Lo Hi Pos Top. revert o acc Lo Hi. induction ws as [|[k s] ws IH]; intros o acc Lo Hi Ok; cbn [rbuffer_words_acc].
  - unfold rev'. now rewrite <- rev_alt.
  - cbn [List.length] in Hi. apply IH; [unfold eight; lia|unfold eight; lia|]. rewrite rev_append_rev,rev_app_distr,rev_involutive.
    apply fills_app; [exact Ok|].
    destruct s; try apply bad_word;
      (apply fills_app; [apply fills_loads; first [apply wide_loads|apply lower_loads]|apply fills_word; auto; lia]).
Qed.

(** ## The frame during the stores

    The exit needs the facts of [at_exit] after the stores, and the invariant
    of the run gives them before. We show that stores in the caller's space
    keep these facts. We also show that the space stays away from the running
    frame, which is still on the thread's list at this point. *)

(** The list consists of the running frame and the frames above it. *)
Lemma listed_now rc s u : at_exit rc s u -> forall q, on_list u (Rep.tls s) q <-> q = Rep.frame_link rc s \/ linked_from u (Rep.top_link s s) q.
Proof.
  intros [_ _ Base Par Top _ Area _] q. unfold on_list. change (J.rd u (top_word (Rep.tls s))) with (rd u (top_word (Rep.tls s))). rewrite Top.
  rewrite linked_head by (pose proof (Ret.exit_low _ _ _ Area); unfold Rep.frame_link,Rep.at_slot; lia).
  change (J.rd u (Rep.frame_link rc s)) with (rd u (Rep.frame_link rc s)). now rewrite Par.
Qed.
(** Every word that [at_exit] mentions lies outside the space, so the facts
    hold again after the stores. *)
Lemma exit_kept w W rc s u t : at_exit rc s u -> caller_space w s u W -> (forall x, ~ W x -> bytes t x = bytes u x) ->
  mapped t = mapped u -> get_reg S64 RBP t = get_reg S64 RBP u -> at_exit rc s t.
Proof.
  intros Exit Space Same Map Bp. pose proof (listed_now _ _ _ Exit) as List. destruct Exit as [BP (d & Slot & Range & Thread) Base Par Top [Old Back] Area High].
  destruct Area as [Pos Low Lim Room Apart Fit Open Saves Link] eqn:AreaE. clear AreaE.
  assert (Word : forall a, a+8 <= Rep.stack s + 8 \/ a = top_word (Rep.tls s) -> rd t a = rd u a).
  { intros a A. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. intro X.
    pose proof (space_above _ _ _ _ Space _ X). pose proof (space_thread _ _ _ _ Space _ X). unfold top_word in A. lia. }
  assert (Frames : forall q, linked_from u (Rep.top_link s s) q -> rd t q = rd u q /\ rd t (q+8) = rd u (q+8)).
  { intros q Q. assert (On : on_list u (Rep.tls s) q) by (apply List; now right).
    split; apply read_at_agree; intros i I; change (0 <= i < 8) in I; apply Same; intro X; pose proof (space_frames _ _ _ _ Space _ _ X On); lia. }
  constructor.
  - congruence.
  - exists d. split; [exact Slot|]. split; [exact Range|]. rewrite Word; [exact Thread|]. left. unfold Rep.at_slot. lia.
  - exact Base.
  - rewrite Word; [exact Par|]. left. unfold Rep.frame_link,Rep.at_slot. lia.
  - rewrite Word; [exact Top|]. now right.
  - split; rewrite Word; try assumption; left; lia.
  - constructor; try assumption. intros q Q. unfold accessible. rewrite Map. now apply Open.
  - intros q Q. apply High. exact (proj2 (linked_moves u t _ Frames q) Q).
Qed.

(** The running frame is on the list as well. Its hidden cells lie below the
    return address, because the compiler counts the roots when it lays out
    the frame. The runtime reads that count from the frame's description. *)
Lemma roots_inside md sy f p d rc : Validate.valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some p -> In d (pl_sites p) ->
  allocated_context sy f p = Some rc -> 16 + 8*Zlength (fr_roots (pl_frame p)) <= cx_base (rc_cx rc).
Proof.
  intros Valid Fn Low Site Chosen. pose proof (optimized_snapshot_fits _ _ _ _ _ Valid Fn Low Site _ Chosen) as Fits.
  destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (Cx & _). destruct (site_roots _ _ _ _ Low Site) as [_ [pre Roots]].
  destruct (exists_last (l:=pl_sites p) ltac:(intro E; rewrite E in Site; contradiction)) as (init & e & Last).
  assert (E : In e (pl_sites p)) by (rewrite Last; apply in_or_app; right; now left).
  destruct (hidden_root_index _ _ _ (kept_payload p) _ Low E) as (i & Lt & Nth & S & _). rewrite <- Cx in S.
  pose proof (proj1 (fits_laid _ _ _ _ Fits _ _ S)) as [Lo _].
  assert (I : i = List.length init).
  { pose proof (proj2 (Amd64Setjmp.distinct_setjmp_sites _ _ _ Low)) as ND. rewrite <- (proj1 (Amd64Setjmp.distinct_setjmp_sites _ _ _ Low)) in ND.
    apply (proj1 (NoDup_nth_error _) ND); [exact Lt|]. rewrite Nth,Last. now rewrite nth_error_app2,Nat.sub_diag by lia. }
  unfold ordinary_roots in S,Lo. rewrite Zlength_correct. rewrite Roots in *. rewrite Last in *. subst i.
  rewrite ?length_app,?length_map in *. cbn [List.length] in *. lia.
Qed.
Section Own.
Variables (w : J.world) (md : Syntax.module) (c : SelectTerms.function_call) (rt : linkage) (f : func) (p : plan) (d : name) (rc : rctx) (s u : machine).
Let outer := SelectTerms.call_machine c.
Hypothesis Ready : SelectRuntime.ready (J.base w) md c.
Hypothesis Honest : SelectRuntime.honest (J.base w) rt.
Hypothesis Valid : Validate.valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Low : lower_function (module_symbols md) f = Some p.
Hypothesis Site : In d (pl_sites p).
Hypothesis Chosen : allocated_context (module_symbols md) f p = Some rc.
Hypothesis Origin : exists which, In which ["n"%string;"c"%string] /\
  symbol_address rt (origin_label (name_text (fn_name f)) which) = Some (rd u (Rep.frame_link rc s + 8)).
Hypothesis Tables : SelectRuntime.metadata_kept (J.base w) outer u.
(** The frame names its own description, and the count in that description is
    the number of roots that the compiler laid out. *)
Lemma own_description : SelectRuntime.listed (J.base w) (rd u (Rep.frame_link rc s + 8)) (rd u (rd u (Rep.frame_link rc s + 8))) /\
  counted u (Rep.frame_link rc s) 16 = Zlength (fr_roots (pl_frame p)).
Proof.
  destruct Origin as (which & Kind & Sym). destruct (SelectRuntime.initial_origins _ _ _ Ready) as (Each & Words & _).
  destruct (Each f Fn which ltac:(destruct Kind as [<-|[<-|[]]]; cbn; auto)) as (o & info & Entry & Counts).
  destruct (SelectRuntime.linked_origins _ _ Honest _ _ _ _ Entry) as [Sym' _]. rewrite Sym in Sym'. injection Sym' as Word.
  assert (Listed : SelectRuntime.listed (J.base w) o info) by (eexists; exact Entry).
  assert (Info : rd u o = info).
  { rewrite <- (proj2 (Words _ _ Listed)). apply read_at_agree. intros i I. change (0 <= i < 8) in I.
    apply Tables. right. left. exists o,info. split; [exact Listed|left; lia]. }
  unfold counted. rewrite Word,Info. split; [exact Listed|].
  destruct (setjmp_func f) eqn:Calls.
  2: { rewrite (Amd64Setjmp.no_setjmp_sites _ _ _ Low Calls) in Site. contradiction. }
  destruct (Counts p Low) as (Count & _). rewrite <- Count. apply read_at_agree. intros i I. change (0 <= i < 4) in I.
  apply Tables. right. left. exists o,info. split; [exact Listed|right; left; lia].
Qed.

(** The space of a call inside the file stays away from the running frame
    too. The premises repeat those of [inner_space], and the last two now
    speak about the buffers that are registered before the exit. *)
Theorem own_space (W : Z -> Prop) : at_exit rc s u -> SelectInv.callers_linked (J.base w) outer s u ->
  Rep.tls s = Rep.tls outer -> Rep.limit s = Rep.limit outer -> Rep.limit s <= Rep.stack s + 8 + Rep.stack_slack ->
  (Rep.tls s + 24 <= Rep.stack s + 8 \/ Rep.stack outer + 8 <= Rep.tls s) ->
  (forall x, W x -> Rep.stack s + 8 <= x < Rep.stack outer + 8) ->
  (forall x, W x -> Rep.top_link s s <> 0 -> x < Rep.top_link s s) ->
  (forall x z, W x -> J.registered w u z \/ offered u (Rep.tls s) z -> ~ J.private_buffer w z x) ->
  (forall x z, W x -> J.registered w u z -> ~ in_snapshot z x) ->
  caller_space w s u W.
Proof.
  intros Exit Links Th Lim Lo Apart Within Below Buffers Snaps. pose proof (listed_now _ _ _ Exit) as List.
  pose proof (proj2 (proj2 (SelectRuntime.initial_origins _ _ _ Ready))) as Off. fold outer in Off.
  assert (Tab : forall x, W x -> ~ SelectRuntime.metadata (J.base w) x).
  { intros x X M. apply Off in M as [_ M]. apply Within in X. apply M. unfold Rep.reserved. left. lia. }
  destruct own_description as [Mine Count]. pose proof (roots_inside _ _ _ _ _ _ Valid Fn Low Site Chosen) as Room.
  constructor; try assumption.
  - intros x X. apply Within in X. lia.
  - intros x X. apply Within in X. lia.
  - intros x q X Q. apply List in Q as [->|[o C]].
    + right. rewrite Count. rewrite Z.max_r by (rewrite Zlength_correct; lia). apply Within in X. unfold Rep.frame_link,Rep.at_slot. lia.
    + left. induction C as [Nz|q o C IH Nz]; [exact (Below x X Nz)|].
      destruct (Links _ _ C) as (_ & _ & _ & _ & Up). specialize (Up Nz). apply Within in X. unfold outer in *. lia.
  - intros q Q. apply List in Q as [->|[o C]]; [exact Mine|].
    pose proof (chain_origin _ _ _ _ C) as ->. exact (proj1 (proj2 (proj2 (Links _ _ C)))).
Qed.
End Own.

(** ## A normal return with a large result

    We follow the whole exit. The function loads the caller's address, stores
    the words, clears the exception flag, removes its frame and returns. The
    law [search_law] keeps the match during the stores, and [chain_law]
    accounts for the frame that leaves. We assume that the stores ran to
    their end, because the machine has no step for a store to an unmapped
    address. *)
Theorem result_exit w ground rest a p rs rt hs rc from next ws s u b dst t0 tr : chain_law w (Rep.tls s) ground -> search_law w (Rep.tls s) ->
  ground <= Rep.limit s -> rc_framed rc = true -> rc_saves rc = [] -> at_exit rc s u -> at_frame p = Rep.frame_link rc s ->
  mirrors w (Rep.tls s) rest ((a,p)::rs) u ->
  let n := Z.of_nat (List.length ws) in let W := space b n in
  returns_at rc s u b -> b + 8 + 8*n <= size_modulus S64 -> caller_space w s u W ->
  let stores := slot_load (rc_cx rc) KRetbuf "rax" ++ rbuffer_words_acc rc ws eight [] ++ [ins "mov" "b" [imm 0; mem 0 "rax"]] in
  forward rt hs stores None u = Some (dst,t0,tr) ->
  mirrors w (Rep.tls s) rest ((a,p)::rs) t0 /\
  exists t events, run_from rt hs (rpjump_lines rc from next (PReturnBuffer ws)) 0 None u = Some (Returned (Ret.caller_pc s),t,events) /\
    Rep.stack t = wrap S64 (Rep.stack s + 8) /\ get_reg S64 RBP t = get_reg S64 RBP s /\
    (forall x, ~ W x -> x < top_word (Rep.tls s) \/ top_word (Rep.tls s) + 8 <= x -> bytes t x = bytes u x) /\
    mirrors w (Rep.tls s) rest rs t.
Proof.
  intros Law Search Lim Framed Saves Exit At M n W (o & Slot & Range & Word) Room Space stores Run.
  pose proof (own_area _ _ _ Exit) as Area. pose proof (base_pointer _ _ _ Exit) as BP.
  pose proof (Ret.exit_low _ _ _ Area) as Low. pose proof (get_reg_range S64 RBP u) as Rb. rewrite BP in Rb.
  assert (Pos : 0 <= b) by (rewrite <- Word; apply read_at_range).
  set (v := set_reg S64 RAX b u).
  assert (Load : flow_step rt (hs O) (ins "mov" "q" [mem (- o) "rbp"; reg "rax"]) u = Some (None,v,[])).
  { assert (D : forall k, fits_signed S32 k = true -> decode_line (ins "mov" "q" [mem k "rbp"; reg "rax"]) = Some (ILoad S64 (mkAddress RBP k) RAX))
      by (intros k K; lazy -[fits_signed]; now rewrite K).
    pose proof (Ret.exit_disp _ _ _ Area) as Fit. apply fits_signed_iff in Fit.
    unfold flow_step. cbn [check_step ins]. rewrite (D (- o)) by (apply fits_signed_iff; lia). cbn [step].
    assert (Ea : effective_address (mkAddress RBP (- o)) u = Rep.at_slot s o).
    { unfold effective_address. cbn [address_base address_displacement]. rewrite BP. unfold Rep.at_slot. rewrite wrap_small; lia. }
    assert (Ok : accessible S64 (Rep.at_slot s o) u = true) by (apply (Ret.exit_map _ _ _ Area); left; unfold Rep.at_slot; lia).
    rewrite Ea,Ok,Word. reflexivity. }
  assert (Ax : get_reg S64 RAX v = b) by (unfold v; rewrite get_set_reg_same by reflexivity; apply wrap_small; lia).
  assert (Mark : fills b n [ins "mov" "b" [imm 0; mem 0 "rax"]]).
  { split; [apply Forall_cons; [|apply Forall_nil]; intros ? ? ?; reflexivity|]. intros rt' hs' x dst' y tr' X. cbn [forward].
    change (flow_step rt' (hs' O) (ins "mov" "b" [imm 0; mem 0 "rax"]) x) with
      (let q := effective_address (mkAddress RAX 0) x in if immediate_fits S8 0 && accessible S8 q x then Some (None : option string,set_bytes (write_at S8 (bytes x) q 0) x,[] : calls) else None).
    cbv zeta. assert (Ea : effective_address (mkAddress RAX 0) x = b).
    { unfold effective_address. cbn [address_base address_displacement]. rewrite X,Z.add_0_r. apply wrap_small. lia. }
    rewrite Ea. destruct (immediate_fits S8 0 && accessible S8 b x); [|discriminate]. cbn. intro E. injection E as <- <- <-. do 2 (split; [reflexivity|]).
    split; [|split; [reflexivity|split; [reflexivity|exact X]]]. intros y Y. cbn [set_bytes bytes]. apply write_bytes_outside. change (y < b \/ b+1 <= y). unfold space in Y. lia. }
  assert (Fill : fills b n (rbuffer_words_acc rc ws eight [] ++ [ins "mov" "b" [imm 0; mem 0 "rax"]])).
  { apply fills_app; [|exact Mark]. apply fills_words; [unfold eight; lia|unfold eight,n; lia|exact Pos|lia|apply fills_loads; constructor]. }
  pose proof Run as Whole. unfold stores,slot_load,with_slot in Run. rewrite Slot in Run. cbn [app forward] in Run. rewrite Load in Run. cbn [record_calls] in Run.
  destruct (forward rt _ (rbuffer_words_acc _ _ _ _ ++ _) None v) as [[[d' v'] e']|] eqn:Rest in Run; [|discriminate]. cbn [app] in Run. injection Run as -> -> ->.
  destruct (proj2 Fill _ _ _ _ _ _ Ax Rest) as (-> & -> & Out & Map & Bp & _).
  assert (Out' : forall x, ~ W x -> bytes t0 x = bytes u x) by (intros x X; rewrite Out by exact X; reflexivity).
  assert (Bp' : get_reg S64 RBP t0 = get_reg S64 RBP u) by (rewrite Bp; unfold v; now rewrite get_set_reg_other by discriminate).
  pose proof (exit_kept _ _ _ _ _ _ Exit Space Out' Map Bp') as Exit0.
  pose proof (mirrors_quiet _ _ _ _ _ _ (space_keeps _ _ _ _ _ Search Space Out') M) as M0. split; [exact M0|].
  destruct (framed_return _ _ _ _ _ _ rt (advance hs stores) _ _ _ Law Lim Framed Exit0 At M0) as (t1 & Pop & _ & _ & Any).
  destruct (top_pop rt (advance hs stores) rc s t0 Framed Exit0) as (t1' & Pop' & B1 & M1 & Mem). assert (t1' = t1) as -> by congruence. clear Pop'.
  assert (Full : forward rt hs (stores ++ rframe_pop rc) None u = Some (None,t1,[])).
  { rewrite forward_app,Whole. unfold run_flow in Pop. rewrite Pop. reflexivity. }
  assert (Shared : Forall shared_line (stores ++ rframe_pop rc)).
  { apply Forall_app. split.
    - unfold stores,slot_load,with_slot. rewrite Slot. apply Forall_cons; [intros ? ? ?; reflexivity|exact (proj1 Fill)].
    - unfold rframe_pop,frame_pop,slot_load,with_slot. rewrite Framed. destruct (slot (rc_cx rc) KThread); cbn [app todo]; repeat constructor; intros rt' h' s'; reflexivity. }
  assert (After : forall x, x < top_word (Rep.tls s) \/ top_word (Rep.tls s) + 8 <= x -> bytes t1 x = bytes t0 x) by (intros x X; rewrite Mem; now apply unlinked_only).
  destruct (own_return _ _ _ Exit) as [Old Back]. pose proof (Ret.exit_apart _ _ _ Area) as Apart. pose proof (Ret.exit_nonneg _ _ _ Area) as Nn.
  destruct (leave_frame rt hs (stores ++ rframe_pop rc) rc s u t1 Shared Full B1 (eq_trans M1 Map) Area) as (t & events & Go & Sp & Bp2 & Mt & _); [|exact Old|exact Back|].
  { intros x X. rewrite After by (unfold top_word,Rep.at_slot in *; lia). apply Out'. intro In0. apply (space_above _ _ _ _ Space) in In0. lia. }
  exists t,events. split.
  { rewrite <- Go. f_equal. cbn [rpjump_lines]. unfold rleave_ret. rewrite Saves. cbn [callee_save_restores map app]. unfold stores. now rewrite <- !app_assoc. }
  split; [exact Sp|]. split; [exact Bp2|]. split; [|exact (Any t Mt)].
  intros x X T. rewrite Mt,After by exact T. now apply Out'.
Qed.

(** ## A compiled function that calls [setjmp]

    The section combines the theorem with the facts that the compiler
    guarantees. The function returns through the caller's space, and the last
    premise says that the stores ran to their end. *)
Theorem setjmp_result md sy f p d rc w ground rest a label rs rt hs from next ws s u b dst t0 tr :
  Validate.valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some p -> In d (pl_sites p) -> allocated_context sy f p = Some rc ->
  chain_law w (Rep.tls s) ground -> search_law w (Rep.tls s) -> ground <= Rep.limit s -> at_exit rc s u ->
  mirrors w (Rep.tls s) rest ((a,compiled_place (rc_cx rc) p (Rep.stack s - 8) label)::rs) u ->
  let n := Z.of_nat (List.length ws) in returns_at rc s u b -> b + 8 + 8*n <= size_modulus S64 -> caller_space w s u (space b n) ->
  forward rt hs (slot_load (rc_cx rc) KRetbuf "rax" ++ rbuffer_words_acc rc ws eight [] ++ [ins "mov" "b" [imm 0; mem 0 "rax"]]) None u = Some (dst,t0,tr) ->
  exists t events, run_from rt hs (rpjump_lines rc from next (PReturnBuffer ws)) 0 None u = Some (Returned (Ret.caller_pc s),t,events) /\
    Rep.stack t = wrap S64 (Rep.stack s + 8) /\ get_reg S64 RBP t = get_reg S64 RBP s /\ mirrors w (Rep.tls s) rest rs t.
Proof.
  intros Valid Fn Low Site Chosen Law Search Lim Exit M n At Room Space Run.
  destruct (setjmp_frame _ _ _ _ _ _ Valid Fn Low Chosen Site) as [_ Framed]. destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (_ & _ & Saves).
  destruct (result_exit _ _ _ _ (compiled_place (rc_cx rc) p (Rep.stack s - 8) label) _ rt hs rc from next ws s u b _ _ _ Law Search Lim Framed Saves Exit eq_refl M At Room Space Run)
    as (_ & t & ev & Go & Sp & Bp & _ & N). eauto 6.
Qed.
