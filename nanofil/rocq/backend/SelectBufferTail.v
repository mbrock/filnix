(** The prologue saves the destination before it installs arguments
    and links the frame. We check the lines after that save and the
    ordinary instructions of the body against the same slot. The
    body may reuse RDI once the prologue publishes the frame. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64File Amd64AuditWorld Amd64AuditInterface
  Amd64AuditDecode Amd64AuditEffect Amd64AuditEffectProof Amd64EmitPrivate Amd64Survives
  Amd64StaticUsesLines Amd64Frame Amd64EmitFrame Amd64AllocatedHome SelectTerms SelectRep ResultArea ResultExit.
From Backend Require SelectBuffer SelectBufferPreserve.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module B := SelectBuffer.
Module P := SelectBufferPreserve.

(** The only permitted store outside the frame during setup is the
    publication of the new top link. We check the whole width, so a
    store starting one byte below the saved slot can still fail. *)
Definition safe_write setup size d addr width :=
  let off := address_displacement addr in
  match address_base addr with
  | RBP => (-size <=? off) && (off <? 0) && (off + width <=? 0) && ((off + width <=? -d) || (-d+8 <=? off))
  | RDI => setup && (off =? 16) && (width <=? 8)
  | _ => false end.

Definition check_op setup rc d op :=
  forallb (fun r => existsb (fun p => hreg_eqb r (fst p)) (rc_saves rc) ||
    avoids_reg (home_register r) op) callee_saved_hregs &&
  (avoids_reg RBP op && (negb setup || avoids_reg RDI op) &&
  match touches op with
  | Registers | Operand _ _ Read => true
  | Operand a w Write => safe_write setup (depth rc) d a w &&
      forallb (fun p => safe_write setup (depth rc) (snd p) a w) (rc_saves rc)
  | _ => false end).

Definition check_line code setup rc d l := negb (is_ret l) &&
  match file_decode code l with Some (Basic op) => check_op setup rc d op | _ => false end.
Definition check code setup rc ls := match slot (rc_cx rc) KRetbuf with
  | Some d => forallb (check_line code setup rc d) ls
  | None => false end.

Lemma raw_kept r op rt h u v dst : avoids_reg r op = true ->
  audit_step rt h op u = Some (Continue dst,v) -> regs v r = regs u r.
Proof.
  destruct op; cbn [avoids_reg audit_step]; intros OK Run; try discriminate.
  - destruct (step h i u) as [t|] eqn:E; [|discriminate]. injection Run as _ <-.
    apply (step_frame _ _ _ _ _ E). apply negb_true_iff in OK. intro I.
    assert (existsb (gpr_eqb r) (Amd64Step.writes i) = true) by
      (apply existsb_exists; exists r; split; [exact I|apply gpr_eqb_refl]).
    congruence.
  - destruct (accessible _ _ _); [|discriminate]. injection Run as _ <-.
    rewrite regs_set_reg_other; [reflexivity|now apply avoids_other].
  - destruct (accessible _ _ _); [|discriminate]. injection Run as _ <-.
    rewrite negb_orb,andb_true_iff in OK. rewrite !regs_set_reg_other; try reflexivity; apply avoids_other; tauto.
  - destruct (accessible _ _ _); discriminate.
  - now injection Run as _ <-.
  - now injection Run as _ <-.
  - destruct (accessible _ _ _); [|discriminate]. now injection Run as _ <-.
  - destruct (_ && _); [|discriminate]. now injection Run as _ <-.
  - injection Run as _ <-. apply regs_set_reg_other. now apply avoids_other.
  - destruct (symbol_address _ _); [|discriminate]. injection Run as _ <-. apply regs_set_reg_other. now apply avoids_other.
  - destruct (_ && _); [|discriminate]. now injection Run as _ <-.
Qed.

Section Lines.
Context {rt code} (a : addresses rt code) (rc : rctx) (c : function_call) (n : Z).
Let s := B.entry c.
Context (setup : bool).
Hypothesis Room : depth rc + 8 <= stack s.
Hypothesis Top : tls s + 24 <= size_modulus S64.
Hypothesis Apart : tls s + 24 <= at_slot s (depth rc) \/ stack s + 8 <= tls s.

Definition thread_ok u := setup = true -> get_reg S64 RDI u = tls s.

Lemma out d u addr w : 8 <= d <= depth rc -> get_reg S64 RBP u = stack s - 8 -> thread_ok u ->
  safe_write setup (depth rc) d addr w = true -> forall i, 0 <= i < 8 ->
  at_slot s d+i < effective_address addr u \/ effective_address addr u + w <= at_slot s d+i.
Proof.
  intros Bounds BP Thread. destruct addr as [r off]. unfold safe_write,effective_address,at_slot.
  cbn [address_base address_displacement]. destruct r; try discriminate;
    rewrite !andb_true_iff; intros [[A D] E] i I.
  - destruct A as [A Neg]. apply Z.leb_le in A. apply Z.ltb_lt in Neg. rewrite BP,wrap_small.
    + apply orb_true_iff in E. rewrite !Z.leb_le in E. lia.
    + pose proof (get_reg_range S64 RSP s). unfold stack in *. lia.
  - apply Z.eqb_eq in D. apply Z.leb_le in E. rewrite (Thread A),wrap_small.
    + unfold at_slot in Apart. lia.
    + pose proof (get_reg_range S64 RDI s). unfold tls in *. lia.
Qed.

Context (d : Z).
Hypothesis Slot : slot (rc_cx rc) KRetbuf = Some d.
Hypothesis Bounds : 8 <= d <= depth rc.
Hypothesis Saves : forall r k, In (r,k) (rc_saves rc) -> 8 <= k <= depth rc.

Lemma scan ls u v : forallb (check_line code setup rc d) ls = true ->
  passes a ls u v -> get_reg S64 RBP u = stack s - 8 -> thread_ok u ->
  held_saves rc (call_machine c) u -> clos_refl_trans _ (P.effect rc c n) u v /\ held_saves rc (call_machine c) v /\
  (setup = false -> top_link s v = top_link s u).
Proof.
  intros OK Run. revert OK. induction Run as [u|h pc op l ls u t v Dec Step Rest IH]; intros OK BP Thread Held;
    [split; [apply rt_refl|split; [exact Held|reflexivity]]|].
  cbn [forallb] in OK. unfold check_line at 1 in OK. rewrite Dec,!andb_true_iff,negb_true_iff in OK.
  destruct OK as [[Ret Good] Tail]. destruct op as [op| |]; try discriminate.
  destruct (basic_step a _ _ _ _ _ _ _ Dec Ret Step) as [dst Run].
  unfold check_op in Good. rewrite !andb_true_iff in Good. destruct Good as [Regs [[Keep Th] Touch]].
  pose proof (raw_kept _ _ _ _ _ _ _ Keep Run) as R.
  pose proof (audit_effect _ _ _ _ _ _ Run) as E. unfold instruction_effect in E.
  assert (Next : held_saves rc (call_machine c) t).
  { destruct Held as [Saved Live]. split.
    - intros r k Hit. rewrite <- (Saved r k Hit). apply read_at_agree. intros i I.
      destruct (touches op) as [|addr w [|]| | |]; try discriminate.
      + now rewrite (proj2 E).
      + now rewrite (proj2 (proj2 E)).
      + apply (proj2 (proj2 E)). apply andb_true_iff in Touch as [_ All].
        apply forallb_forall with (x:=(r,k)) in All; [|exact Hit].
        unfold at_slot. rewrite <- (proj1 (taken_facts (call_machine c))).
        exact (out k _ _ _ (Saves r k Hit) BP Thread All i I).
    - intros r InR Free. rewrite <- (Live r InR Free). apply forallb_forall with (x:=r) in Regs; [|exact InR].
      apply orb_true_iff in Regs as [Hit|Avoid].
      + apply existsb_exists in Hit as [[q k] [Hit Eq]]. assert (r = q) by (destruct r,q; easy). subst q. now destruct (Free k Hit).
      + unfold get_reg. now rewrite (raw_kept _ _ _ _ _ _ _ Avoid Run). }
  assert (Th' : thread_ok t).
  { intros On. specialize (Thread On). rewrite On in Th. cbn in Th.
    unfold get_reg in *. now rewrite (raw_kept _ _ _ _ _ _ _ Th Run). }
  destruct (IH Tail ltac:(unfold get_reg; now rewrite R) Th' Next) as [Steps [Last Link]].
  split; [|split; [exact Last|]].
  - apply rt_trans with t; [apply rt_step|exact Steps].
    destruct (touches op) as [|addr w [|]| | |]; try discriminate.
    + exact (P.unchanged _ _ _ _ _ R (proj1 E) (proj2 E)).
    + exact (P.unchanged _ _ _ _ _ R (proj1 (proj2 E)) (proj2 (proj2 E))).
    + destruct E as (_ & M & W). constructor; [exact R|now rewrite M|].
      intros q Q i I. rewrite Slot in Q. injection Q as <-. apply W. apply andb_true_iff in Touch as [Safe _].
      exact (out d _ _ _ Bounds BP Thread Safe i I).
  - intro Off. rewrite (Link Off). unfold top_link. apply read_at_agree. intros i I. change (0 <= i < 8) in I.
    destruct (touches op) as [|[r off] w [|]| | |]; try discriminate.
    + now rewrite (proj2 E).
    + now rewrite (proj2 (proj2 E)).
    + apply (proj2 (proj2 E)). apply andb_true_iff in Touch as [Safe _]. rewrite Off in Safe.
      destruct r; try discriminate. cbn [safe_write address_base address_displacement] in Safe.
      rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt,Z.leb_le in Safe.
      unfold effective_address. cbn [address_base address_displacement]. rewrite BP,wrap_small.
      * unfold at_slot in Apart. lia.
      * pose proof (get_reg_range S64 RSP s). unfold stack in *. lia.
Qed.
End Lines.

(** The last two stores save the thread and the destination. Reading
    back the thread slot identifies RDI at the start of the tail. *)
Lemma thread_after {rt code} (a : addresses rt code) rc n e u :
  slots_laid_out (rc_cx rc) -> slot (rc_cx rc) KThread <> slot (rc_cx rc) KRetbuf ->
  depth rc + 8 <= stack e -> area_kept rc e u -> passes a (entry_start rc n) e u ->
  get_reg S64 RDI u = get_reg S64 RSI e.
Proof.
  intros Layout Ne Room Kept Run.
  destruct (kept_thread _ _ _ Kept) as (d & D & Range & Cell).
  destruct (kept_area _ _ _ Kept) as (q & Q & Bound & _).
  pose proof (slots_apart _ _ _ _ _ Layout D Q ltac:(congruence)) as Separate.
  pose proof (kept_base _ _ _ Kept) as BP.
  unfold entry_start in Run. do 4 (apply passes_app in Run as (? & _ & Run)).
  apply passes_app in Run as (v & T & F). unfold slot_store,with_slot in T,F. rewrite D in T. rewrite Q in F.
  pose proof (store_run a _ "rax" RAX "rbp" RBP _ _ eq_refl eq_refl F) as Final.
  rewrite Final in BP. change (get_reg S64 RBP v = stack e - 8) in BP.
  pose proof (store_run a _ "rdi" RDI "rbp" RBP _ _ eq_refl eq_refl T) as First.
  rewrite (frame_store a q "rax" RAX (stack e) _ _ eq_refl BP ltac:(lia) ltac:(lia) F) in Cell |- *.
  rewrite bytes_set_bytes,read_write_at_apart in Cell by (unfold at_slot; cbn; lia).
  rewrite First,get_reg_set_bytes in BP.
  rewrite (frame_store a d "rdi" RDI (stack e) _ _ eq_refl BP ltac:(lia) ltac:(lia) T) in Cell |- *.
  unfold at_slot in Cell. rewrite bytes_set_bytes,read_write_at_same,wrap_small in Cell by apply get_reg_range. exact Cell.
Qed.

Definition tail rc p n := skipn (List.length (entry_start rc n)) (rentry_lines rc p).

(** We split the actual entry at the two saves. The same scan then
    runs on a straight stretch of the body without reserving RDI.
    Taking an empty stretch gives the invariant at the first instruction. *)
Theorem through {rt code} (a : addresses rt code) T lend md c n K ro pl rc body v :
  B.admit T lend md c n K ro ->
  lower_function (module_symbols md) (call_function c) = Some pl ->
  allocated_context (module_symbols md) (call_function c) pl = Some rc ->
  let ep := entry_plan (call_function c) pl in
  check code (rc_framed rc) rc (tail rc ep n) = true -> check code false rc body = true ->
  passes a (rentry_lines rc ep ++ body) (call_machine c) v ->
  (B.loan lend c n /\ P.ready rc c n v) /\ held_saves rc (call_machine c) v /\
  (rc_framed rc = false -> top_link (B.entry c) v = top_link (B.entry c) (B.entry c)).
Proof.
  intros Admit L Alloc ep Checked Body Run. pose proof Admit as Facts.
  destruct Facts as (V & Member & _ & _ & _ & _ & _ & p & r & auth & Low & C & Ret & _ & Place & _).
  assert (p = pl) by congruence. subst p. assert (r = rc) by congruence. subst r.
  assert (Return : pl_return ep = Buffer n).
  { unfold ep,entry_plan,share_param_lowers. destruct (shared_flights _); exact Ret. }
  destruct (entry_split rc ep n Return) as [ls Split]. unfold tail in Checked.
  rewrite Split,skipn_app,skipn_all,Nat.sub_diag in Checked. cbn [skipn app] in Checked.
  rewrite Split, <- app_assoc in Run. apply passes_app in Run as (u & Start & Run).
  apply passes_app in Run as (t & Setup & Rest).
  pose proof (call_extent _ _ Place) as Size. pose proof (call_thread_top _ _ Place) as Top.
  pose proof (call_apart _ _ Place) as Apart. set (s := B.entry c) in *.
  change (8 <= depth rc + 8 + 16 <= stack s) in Size.
  change (tls s + 24 <= stack s - (depth rc + 8 + 16) \/ stack s + 8 <= tls s) in Apart.
  assert (Away : tls s + 24 <= at_slot s (depth rc) \/ stack s + 8 <= tls s) by (unfold at_slot; lia).
  assert (Stack : stack s = stack (call_machine c)) by exact (proj1 (taken_facts (call_machine c))).
  assert (Room : depth rc + 8 <= stack (call_machine c)) by lia.
  pose proof (context_frame _ _ _ _ _ V Member L Alloc) as Frame.
  destruct (area_and_saves a rc _ n _ _ Frame Room Start) as [Kept Held].
  assert (Saves : forall r k, In (r,k) (rc_saves rc) -> 8 <= k <= depth rc).
  { intros r k Hit. destruct (base_bounds _ _ Frame) as [_ Base]. fold (depth rc) in Base.
    destruct (save_bounds _ _ Frame _ _ Hit) as [[W _] _]. lia. }
  destruct (kept_area _ _ _ Kept) as (d & D & Bounds & _).
  destruct (P.isolated _ _ _ _ _ V Member L Alloc) as [Layout Distinct].
  assert (Ne : slot (rc_cx rc) KThread <> slot (rc_cx rc) KRetbuf).
  { rewrite D. intro E. exact (Distinct KThread d E ltac:(discriminate) D). }
  assert (BP : get_reg S64 RBP u = stack s - 8) by (rewrite Stack; exact (kept_base _ _ _ Kept)).
  assert (Th : thread_ok c (rc_framed rc) u).
  { intros _. rewrite (thread_after a _ _ _ _ Layout Ne Room Kept Start). symmetry.
    exact (proj1 (proj2 (taken_facts (call_machine c)))). }
  unfold check in Checked,Body. rewrite D in Checked,Body.
  destruct (scan a rc c n _ ltac:(fold s; lia) Top Away d D Bounds Saves _ _ _ Checked Setup BP Th Held) as [First [Mid Link]].
  assert (BT : get_reg S64 RBP t = stack s - 8).
  { unfold get_reg. rewrite (P.bp _ _ _ _ _ (P.sequence _ _ _ _ _ First)). exact BP. }
  destruct (scan a rc c n false ltac:(fold s; lia) Top Away d D Bounds Saves _ _ _ Body Rest BT
    ltac:(intros Bad; discriminate) Mid) as [Last [Final EndLink]].
  split; [|split; [exact Final|]].
  - apply (P.before_stores a _ _ _ _ _ _ _ _ _ _ _ Admit L Alloc Start). now apply rt_trans with t.
  - intro Off. unfold s in *. rewrite (EndLink eq_refl),(Link Off). unfold top_link.
    apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply (kept_bytes _ _ _ Kept).
    unfold at_slot in *. lia.
Qed.
