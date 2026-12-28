(** The prologue moves arguments, saves registers and publishes a
    frame link. We follow the source of each word through the actual
    instructions so the entry proof can check the final layout without
    predicting the order of the stores. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64AuditDecode Amd64AuditEffect Amd64AllocatedHome Amd64AuditWorld
  Located Gimso SelectRep SelectEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A frame offset counts down from the saved frame pointer. Offset
    zero names that pointer and minus eight names the return address. *)
Inductive word_source :=
| Original (r : gpr) | OldSlot (d : Z) | OldTop | Address (d : Z)
| Origin (name : string) | Zero | Low (src : word_source).

Record image := Image {
  registers : gpr -> word_source;
  slots : Z -> word_source;
  link : word_source
}.

Definition start_image := Image Original (fun d => if d =? 0 then Original RBP else OldSlot d) OldTop.
Definition put_reg im r src := Image (fun q => if gpr_eqb q r then src else registers im q) (slots im) (link im).
Definition put_slot im d src := Image (registers im) (fun off => if off =? d then src else slots im off) (link im).
Definition put_link im src := Image (registers im) (slots im) src.
Definition narrow z src := match z with S32 => Low src | _ => src end.
Definition transfer_size z := match z with S32 | S64 => true | _ => false end.
Definition movable r := match r with RBP | RSP | RDI => false | _ => true end.
Definition slot_test rc d := (8 <=? d) && (d <=? depth rc) && (d mod 8 =? 0).

Section Machine.
Context (rt : linkage) (rc : rctx) (c : function_call).
Let s := call_machine c.

Fixpoint value_of src := match src with
  | Original r => get_reg S64 r s
  | OldSlot d => contents s s d
  | OldTop => top_link s s
  | Address d => wrap S64 (at_slot s d)
  | Origin name => wrap S64 (match symbol_address rt name with Some p => p | None => 0 end)
  | Zero => 0
  | Low x => wrap S32 (value_of x)
  end.

Lemma fits_word src : wrap S64 (value_of src) = value_of src.
Proof.
  destruct src; cbn [value_of]; try apply wrap_wrap; try apply wrap_wider; try easy.
  all: apply wrap_small,read_at_range.
Qed.

Record agrees im u : Prop := {
  bp : get_reg S64 RBP u = stack s - 8;
  sp : stack u = at_slot s (depth rc);
  thread : get_reg S64 RDI u = tls s;
  regs_at : forall r, movable r = true -> get_reg S64 r u = value_of (registers im r);
  slot_at : forall d, -8 <= d <= depth rc -> d mod 8 = 0 -> contents s u d = value_of (slots im d);
  top_at : top_link s u = value_of (link im);
  above : forall p, stack s + 8 <= p -> p < tls s + 16 \/ tls s + 24 <= p -> bytes u p = bytes s p
}.

Hypothesis Depth : 0 <= depth rc.
Hypothesis Range : depth rc + 24 <= stack s /\ stack s + 8 <= size_modulus S64 /\
  tls s + 24 <= size_modulus S64 /\ (tls s + 24 <= stack s - depth rc - 24 \/ stack s + 8 <= tls s).

Lemma opened_agrees u : opened rc s u -> agrees start_image u.
Proof.
  intros [Bytes Map BP SP Reg]. destruct Range as (Bot & High & Top & Apart).
  constructor; try assumption.
  - apply Reg; discriminate.
  - intros r Test. apply Reg; destruct r; discriminate.
  - intros d Bounds Align. unfold contents. rewrite Bytes. unfold pushed. cbn [slots start_image].
    destruct (d =? 0) eqn:D.
    + apply Z.eqb_eq in D. subst d. unfold at_slot. rewrite Z.sub_0_r,read_write_at_same. apply wrap_small,get_reg_range.
    + apply Z.eqb_neq in D. apply Z.mod_divide in Align as [k Eq]; [|lia].
      rewrite read_write_at_apart by (unfold at_slot; cbn; lia). reflexivity.
  - unfold top_link. rewrite Bytes. unfold pushed. rewrite read_write_at_apart by (cbn; lia). reflexivity.
  - intros p P _. rewrite Bytes. unfold pushed. apply write_bytes_outside. cbn. lia.
Qed.

Definition source_reg im r := if gpr_eqb r RDI then Original RDI else registers im r.
Definition readable_reg r := match r with RBP | RSP => false | _ => true end.

Lemma get_source im u r : agrees im u -> readable_reg r = true -> get_reg S64 r u = value_of (source_reg im r).
Proof.
  intros A B. unfold source_reg. destruct (gpr_eqb r RDI) eqn:E.
  - apply gpr_eqb_eq in E as ->. exact (thread _ _ A).
  - apply (regs_at _ _ A). destruct r; discriminate || reflexivity.
Qed.

Lemma agree_put im u r z src v : agrees im u -> movable r = true -> transfer_size z = true ->
  wrap z v = value_of (narrow z src) -> agrees (put_reg im r (narrow z src)) (set_reg z r v u).
Proof.
  intros [B S T R M L H] D Size V. constructor; try assumption.
  - rewrite get_set_reg_other by (intro E; subst; discriminate). exact B.
  - unfold stack. rewrite get_set_reg_other by (intro E; subst; discriminate). exact S.
  - rewrite get_set_reg_other by (intro E; subst; discriminate). exact T.
  - intros q Q. cbn [put_reg registers]. destruct (gpr_eqb q r) eqn:E.
    + apply gpr_eqb_eq in E as ->. unfold get_reg. destruct z; try discriminate;
        rewrite ?regs_set_reg_32,?regs_set_reg_64,wrap_wider by easy; exact V.
    + rewrite get_set_reg_other; [now apply R|intro Eq; subst; now rewrite gpr_eqb_refl in E].
Qed.

Lemma agree_slot im u d src : agrees im u -> slot_test rc d = true ->
  agrees (put_slot im d src) (set_bytes (write_at S64 (bytes u) (at_slot s d) (value_of src)) u).
Proof.
  intros [B S T R M L H] Bounds. unfold slot_test in Bounds. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Bounds.
  destruct Range as (Bot & High & Top & Apart). constructor; try assumption.
  - intros off P Align. cbn [slots put_slot]. unfold contents. cbn [bytes set_bytes].
    destruct (off =? d) eqn:E.
    + apply Z.eqb_eq in E as ->. rewrite read_write_at_same. apply fits_word.
    + apply Z.eqb_neq in E. destruct Bounds as [_ Mod].
      rewrite read_write_at_apart by (apply Z.mod_divide in Align as [i A]; try lia;
        apply Z.mod_divide in Mod as [j J]; unfold at_slot; cbn; lia). now apply M.
  - unfold top_link. cbn [bytes set_bytes]. rewrite read_write_at_apart by (unfold at_slot; cbn; lia). exact L.
  - intros p P A. transitivity (bytes u p); [apply write_bytes_outside; unfold at_slot; cbn; lia|now apply H].
Qed.

Lemma agree_link im u src : agrees im u ->
  agrees (put_link im src) (set_bytes (write_at S64 (bytes u) (tls s + 16) (value_of src)) u).
Proof.
  intros [B S T R M L H]. destruct Range as (Bot & High & Top & Apart). constructor; try assumption.
  - intros d P Align. unfold contents. cbn [bytes set_bytes]. rewrite read_write_at_apart by (unfold at_slot; cbn; lia). now apply M.
  - unfold top_link. cbn [bytes set_bytes]. rewrite read_write_at_same. apply fits_word.
  - intros p P A. transitivity (bytes u p); [apply write_bytes_outside; cbn; lia|now apply H].
Qed.
(** ## Checking the emitted moves

    The checker distinguishes a stack argument above the frame from
    a spill below it. A load from the thread record reads its current
    link, which a later store may replace. *)
Definition stack_arg f off := existsb (fun loc => match loc with
  | LocStack i => off =? 16 + 8*i | _ => false end) (inputs f).

Definition read_source f im z addr := match addr with
  | mkAddress RDI off => if (off =? 16) && size_eqb z S64 then Some (link im) else None
  | mkAddress RBP off => if stack_arg f off then Some (OldSlot (-off)) else None
  | _ => None end.

Definition store_source im addr src := match addr with
  | mkAddress RBP off => if slot_test rc (-off) then Some (put_slot im (-off) src) else None
  | mkAddress RDI off => if off =? 16 then Some (put_link im src) else None
  | _ => None end.

Definition move f im suf op := match op with
  | IMov z (SReg r) dst => if readable_reg r && movable dst && transfer_size z
      then Some (put_reg im dst (narrow z (source_reg im r))) else None
  | ILoad z addr dst => if movable dst && transfer_size z
      then option_map (fun src => put_reg im dst (narrow z src)) (read_source f im z addr) else None
  | IStore S64 r addr => if String.eqb suf "q" && readable_reg r then store_source im addr (source_reg im r) else None
  | _ => None end.

Definition transfer f names im line := match line with
  | Ins op (Some suf) args =>
    if String.eqb op "mov" then match audit_decode line with Some (Ordinary i) => move f im suf i | _ => None end
    else if String.eqb op "lea" && String.eqb suf "q" then match audit_decode line with
      | Some (Lea (mkAddress RBP off) RAX) => Some (put_reg im RAX (Address (-off)))
      | Some (Rip name RAX) => if existsb (String.eqb name) names then Some (put_reg im RAX (Origin name)) else None
      | _ => None end
    else if String.eqb op "xor" && String.eqb suf "l" then match args with
      | [OReg x;OReg y] => if String.eqb x "eax" && String.eqb y "eax" then Some (put_reg im RAX (Low Zero)) else None
      | _ => None end
    else None
  | _ => None end.

Fixpoint compute f names im lines := match lines with
  | [] => Some im
  | l :: rest => match transfer f names im l with Some mid => compute f names mid rest | None => None end
  end.

Hypothesis Stack : forall i, In (LocStack i) (inputs (call_function c)) ->
  let p := stack s + 8 + 8*i in 0 <= i /\ p+8 <= size_modulus S64 /\
  forall x, p <= x < p+8 -> ~ reserved s x.

Lemma top_address im u : agrees im u -> effective_address (mkAddress RDI 16) u = tls s + 16.
Proof.
  intro A. unfold effective_address. cbn [address_base address_displacement]. rewrite (thread _ _ A).
  apply wrap_small. pose proof (get_reg_range S64 RDI s). unfold tls in *. lia.
Qed.

Lemma read_correct im u addr src z : agrees im u -> read_source (call_function c) im z addr = Some src ->
  transfer_size z = true -> readable rc c (effective_address addr u) (operand_size z) /\
  wrap z (read_at z (bytes u) (effective_address addr u)) = value_of (narrow z src).
Proof.
  intros A Read Size. assert (Width : operand_size z <= 8) by (destruct z; discriminate || easy).
  assert (Word : readable rc c (effective_address addr u) (operand_size z) /\
    read_at S64 (bytes u) (effective_address addr u) = value_of src).
  { destruct addr as [base off]. destruct (gpr_eqb base RDI) eqn:T.
    - apply gpr_eqb_eq in T as ->. cbn [read_source] in Read. destruct (_ && _) eqn:E; [|discriminate].
      apply andb_true_iff in E as [E Full]. apply Z.eqb_eq in E as ->. injection Read as <-.
      rewrite (top_address _ _ A). split; [|exact (top_at _ _ A)].
      unfold readable. right. left. split; [reflexivity|]. destruct z; try discriminate; reflexivity.
    - assert (base = RBP) by (destruct base; discriminate || reflexivity). subst base.
      cbn [read_source] in Read. destruct (stack_arg _ _) eqn:E; [|discriminate]. injection Read as <-.
      unfold stack_arg in E. apply existsb_exists in E as ([r|r|i] & At & Eq); try discriminate.
      apply Z.eqb_eq in Eq. destruct (Stack _ At) as (Pos & Hi & Clear).
      assert (Addr : effective_address (mkAddress RBP off) u = stack s + 8 + 8*i).
      { unfold effective_address. cbn [address_base address_displacement]. rewrite (bp _ _ A).
        rewrite wrap_small; lia. }
      rewrite Addr. split; [right; right; exists i; auto|].
      cbn [value_of]. unfold contents,at_slot. replace (stack s - 8 - -off) with (stack s + 8 + 8*i) by lia.
      apply read_at_agree. intros j J. cbn in J. apply (above _ _ A); [lia|].
      specialize (Clear (stack s + 8 + 8*i + j) ltac:(lia)). unfold reserved in Clear. lia. }
  destruct Word as [Access W]. split; [exact Access|]. rewrite (read_at_narrower z S64) by (destruct z; easy).
  rewrite wrap_wrap,W. destruct z; try discriminate; [reflexivity|apply fits_word].
Qed.

Lemma store_correct im u addr src mid : agrees im u -> store_source im addr src = Some mid ->
  writable rc s (effective_address addr u) /\
  agrees mid (set_bytes (write_at S64 (bytes u) (effective_address addr u) (value_of src)) u).
Proof.
  intros A Test. destruct addr as [base off]. destruct (gpr_eqb base RDI) eqn:T.
  - apply gpr_eqb_eq in T as ->. cbn [store_source] in Test. destruct (off =? 16) eqn:E; [|discriminate].
    apply Z.eqb_eq in E as ->. injection Test as <-. rewrite (top_address _ _ A). split; [now right|now apply agree_link].
  - assert (base = RBP) by (destruct base; discriminate || reflexivity). subst base.
    cbn [store_source] in Test. destruct (slot_test _ _) eqn:Slot; [|discriminate]. injection Test as <-.
    pose proof Slot as Bounds. unfold slot_test in Bounds. rewrite !andb_true_iff,!Z.leb_le in Bounds.
    assert (Addr : effective_address (mkAddress RBP off) u = at_slot s (-off)).
    { unfold effective_address,at_slot. cbn [address_base address_displacement]. rewrite (bp _ _ A),wrap_small; lia. }
    rewrite Addr. split; [left; unfold area,at_slot; lia|now apply agree_slot].
Qed.

Lemma move_correct im u suf args i mid tail done : agrees im u ->
  audit_decode (ins "mov" suf args) = Some (Ordinary i) -> move (call_function c) im suf i = Some mid ->
  (forall v, agrees mid v -> installs rt rc c done tail v) -> installs rt rc c done (ins "mov" suf args :: tail) u.
Proof.
  intros A Decode Test Next. destruct i; try discriminate.
  - match type of Decode with context [IMov _ ?arg _] => destruct arg as [|r] end; [discriminate|].
    cbn [move] in Test. destruct (_ && _) eqn:E; [|discriminate]. injection Test as <-.
    rewrite !andb_true_iff in E. destruct E as [[Src Dst] Size].
    eapply copy_in; [exact Decode|]. apply Next,agree_put; try assumption.
    unfold get_reg. rewrite wrap_wrap, <- (wrap_narrower z S64 (regs u r)) by (destruct z; easy).
    fold (get_reg S64 r u). rewrite (get_source im u r A Src).
    destruct z; try discriminate; [reflexivity|apply fits_word].
  - cbn [move] in Test. destruct (_ && _) eqn:E; [|discriminate]. apply andb_true_iff in E as [Dst Size].
    destruct (read_source _ _ _ _) as [src|] eqn:Read; [|discriminate]. injection Test as <-.
    destruct (read_correct _ _ _ _ _ A Read Size) as [Access V].
    eapply read_in; [exact Decode|exact Access|]. apply Next. now apply agree_put.
  - destruct z; try discriminate. cbn [move] in Test. destruct (_ && _) eqn:E; [|discriminate].
    apply andb_true_iff in E as [Suffix Src]. apply String.eqb_eq in Suffix as ->.
    destruct (store_correct _ _ _ _ _ A Test) as [Access V].
    eapply save_in; [exact Decode|exact Access|]. apply Next. now rewrite (get_source _ _ _ A Src).
Qed.

(** A successful run supplies the installation proof for every
    machine state that agrees with its starting image. The caller
    need only check the saved words and homes in the final image. *)
Theorem compute_correct names lines im last u (done : machine -> Prop) :
  (forall name, In name names -> exists p, symbol_address rt name = Some p) ->
  compute (call_function c) names im lines = Some last -> agrees im u ->
  (forall v, agrees last v -> done v) -> installs rt rc c done lines u.
Proof.
  intros Linked. revert im u. induction lines as [|line tail IH]; intros im u Run A End.
  - injection Run as ->. constructor. now apply End.
  - cbn [compute] in Run. destruct (transfer _ _ _ _) as [mid|] eqn:Op; [|discriminate].
    assert (Next : forall v, agrees mid v -> installs rt rc c done tail v) by (intros; eapply IH; eassumption).
    destruct line as [| |op [suf|] args|]; try discriminate. cbn [transfer] in Op.
    destruct (String.eqb op "mov") eqn:M.
    + apply String.eqb_eq in M as ->. destruct (audit_decode _) as [o|] eqn:D; [|discriminate].
      destruct o; try discriminate. eapply move_correct; eassumption.
    + destruct (String.eqb op "lea" && _) eqn:L.
      * rewrite andb_true_iff,!String.eqb_eq in L. destruct L as [-> ->].
        destruct (audit_decode _) as [o|] eqn:D; [|discriminate]. destruct o; try discriminate.
        -- match type of D with context [Lea ?addr ?r] => destruct addr as [base off]; destruct base; try discriminate; destruct r end;
             try discriminate. injection Op as <-. eapply link_in; [exact D|]. apply Next.
           apply (agree_put im u RAX S64 (Address (-off)) _ A eq_refl eq_refl).
           unfold effective_address. cbn [address_base address_displacement].
           rewrite wrap_wrap,(bp _ _ A). change (wrap S64 (stack s - 8 + off) = wrap S64 (stack s - 8 - -off)).
           f_equal. lia.
        -- match type of D with context [Rip ?name ?r] => destruct r end; try discriminate.
           destruct (existsb _ _) eqn:E; [|discriminate]. injection Op as <-.
           apply existsb_exists in E as (nm & Member & Eq). apply String.eqb_eq in Eq as ->.
           destruct (Linked nm Member) as [p P]. eapply origin_in; [exact D|exact P|]. apply Next.
           apply (agree_put im u RAX S64 (Origin nm) _ A eq_refl eq_refl). cbn [narrow value_of]. now rewrite P.
      * destruct (String.eqb op "xor" && _) eqn:X; [|discriminate].
        rewrite andb_true_iff,!String.eqb_eq in X. destruct X as [-> ->].
        destruct args as [|arg args]; [discriminate|]. destruct arg; try discriminate.
        destruct args as [|arg args]; [discriminate|]. destruct arg; try discriminate. destruct args; [|discriminate].
        clear L M. match type of Op with context [if ?test then _ else _] => destruct test eqn:E end; [|discriminate].
        rewrite andb_true_iff,!String.eqb_eq in E. destruct E as [-> ->].
        injection Op as <-. apply zero_in. intro h. apply Next.
        pose proof (agree_put im u RAX S32 Zero 0 A eq_refl eq_refl eq_refl) as Z.
        destruct Z. constructor; assumption.
Qed.
End Machine.
