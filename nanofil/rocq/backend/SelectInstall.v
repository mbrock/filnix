(** The prologue moves arguments, saves registers and publishes a
    frame link. We follow the source of each word through the actual
    instructions so the entry proof can check the final layout without
    predicting the order of the stores. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64AuditDecode Amd64AuditEffect Amd64AllocatedHome Amd64AuditWorld
  Located Gimso SelectRep SelectEntry SelectMoves SelectFragment Amd64ProcedureLoop Amd64File SelectFile Amd64Xmm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A frame offset counts down from the saved frame pointer. Offset
    zero names that pointer and minus eight names the return address. *)
Inductive word_source :=
| Original (r : gpr) | OldSlot (d : Z) | OldTop | Address (d : Z)
| Origin (name : string) | Zero | Low (src : word_source) | Lane (r : xmm_index).

Record image := Image {
  registers : gpr -> word_source;
  slots : Z -> word_source;
  link : word_source
}.

Definition start_image rs := Image rs (fun d => if d =? 0 then Original RBP else OldSlot d) OldTop.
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
  | Lane r => wrap S64 (xmm_bits s r)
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
  above : forall p, stack s + 8 <= p -> p < tls s + 16 \/ tls s + 24 <= p -> bytes u p = bytes s p;
  lanes_at : xmm_bits u = xmm_bits s
}.

Hypothesis Depth : 0 <= depth rc.
Hypothesis Range : depth rc + 24 <= stack s /\ stack s + 8 <= size_modulus S64 /\
  tls s + 24 <= size_modulus S64 /\ (tls s + 24 <= stack s - depth rc - 24 \/ stack s + 8 <= tls s).

Definition before_setup rs pre := same_base s pre /\ xmm_bits pre = xmm_bits s /\
  forall r, movable r = true -> get_reg S64 r pre = value_of (rs r).

Lemma opened_agrees rs pre u : before_setup rs pre -> opened rc pre u -> agrees (start_image rs) u.
Proof.
  intros [(B & M & StackEq & FrameEq & ThreadEq) [Lanes Inputs]] [Bytes Map BP SP Reg Xmm].
  unfold pushed,at_slot,stack in Bytes,BP,SP. rewrite B,StackEq,FrameEq in Bytes. rewrite StackEq in BP,SP.
  fold (stack s) in Bytes,BP,SP. change (bytes u = pushed s) in Bytes.
  destruct Range as (Bot & High & Top & Apart).
  constructor; try assumption.
  - rewrite Reg by discriminate. exact ThreadEq.
  - intros r Test. rewrite Reg by (destruct r; discriminate). now apply Inputs.
  - intros d Bounds Align. unfold contents. rewrite Bytes. unfold pushed. cbn [slots start_image].
    destruct (d =? 0) eqn:D.
    + apply Z.eqb_eq in D. subst d. unfold at_slot. rewrite Z.sub_0_r,read_write_at_same. apply wrap_small,get_reg_range.
    + apply Z.eqb_neq in D. apply Z.mod_divide in Align as [k Eq]; [|lia].
      rewrite read_write_at_apart by (unfold at_slot; cbn; lia). reflexivity.
  - unfold top_link. rewrite Bytes. unfold pushed. rewrite read_write_at_apart by (cbn; lia). reflexivity.
  - intros p P _. rewrite Bytes. unfold pushed. apply write_bytes_outside. cbn. lia.
  - now rewrite Xmm,Lanes.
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
  intros [B S T R M L H X] D Size V. constructor; try assumption.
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
  intros [B S T R M L H X] Bounds. unfold slot_test in Bounds. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Bounds.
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
  intros [B S T R M L H X]. destruct Range as (Bot & High & Top & Apart). constructor; try assumption.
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

(** The public shim reads the stack before the push of RBP. Its
    displacements are eight bytes smaller than the offsets that the
    prologue uses for the same arguments. *)
Definition shim_load args := match audit_decode (ins "mov" "q" args) with
  | Some (Ordinary (ILoad S64 (mkAddress RSP d) r)) => Some (d,r)
  | _ => None end.

Fixpoint shim_regs f (rs : gpr -> word_source) lines := match lines with
  | [] => Some rs
  | Label (LSym _) :: tail => shim_regs f rs tail
  | Ins op (Some suf) args :: tail =>
      if String.eqb op "mov" && String.eqb suf "q" then match shim_load args with
      | Some (d,r) => if movable r && stack_arg f (d+8)
                      then shim_regs f (fun q => if gpr_eqb q r then OldSlot (-(d+8)) else rs q) tail
                      else None
      | None => None end else None
  | _ => None end.

Lemma shim_decode args d r : shim_load args = Some (d,r) ->
  audit_decode (ins "mov" "q" args) = Some (Ordinary (ILoad S64 (mkAddress RSP d) r)).
Proof.
  unfold shim_load. repeat match goal with |- context [match ?x with _ => _ end] => destruct x; try discriminate end.
  now intros [= -> ->].
Qed.

Lemma shim_correct {functions : FileCall.table} {code} (a : addresses rt code) ge lo l lines rs last pc u :
  entry_inputs (call_function c) s ->
  before_setup rs u -> shim_regs (call_function c) rs lines = Some last ->
  fragment (FileCall.result functions) a c ge lo (fun dst next v => dst = None /\ next = l /\ before_setup last v) lines pc l u.
Proof.
  clear Depth Range. intros Stack. revert rs pc u. induction lines as [|line tail IH]; intros rs pc u Before Test.
  - injection Test as ->. split; [reflexivity|now split].
  - destruct line as [[|name]| |op [suf|] args|]; try discriminate.
    + now apply IH with rs.
    + cbn [shim_regs] in Test. destruct (_ && _) eqn:E; [|discriminate].
      rewrite andb_true_iff,!String.eqb_eq in E. destruct E as [-> ->].
      destruct (shim_load args) as [[d r]|] eqn:D; [|discriminate]. apply shim_decode in D.
      destruct (_ && _) eqn:K; [|discriminate]. apply andb_true_iff in K as [Mov Slot].
      apply existsb_exists in Slot as ([reg|reg|i] & Inp & Eq); try discriminate. apply Z.eqb_eq in Eq.
      destruct Before as [(Bytes & Map & SP & BP & DI) [Lanes Regs]].
      assert (Addr : effective_address (mkAddress RSP d) u = stack s + 8 + 8*i).
      { destruct (Stack i Inp) as (Pos & Hi & _). unfold effective_address. cbn [address_base address_displacement].
        rewrite SP. fold (stack s).
        pose proof (get_reg_range S64 RSP s). fold (stack s) in H. rewrite wrap_small; lia. }
      assert (Own : FileCall.owned c (lc_mem l) u (effective_address (mkAddress RSP d) u) 8 Read).
      { right. right. left. split; [reflexivity|]. exists i. split; [exact Inp|]. rewrite Addr. fold s. lia. }
      assert (Mapped : accessible S64 (effective_address (mkAddress RSP d) u) u = true).
      { unfold accessible. rewrite Map,Addr. apply all_mapped_spec. intros j J. change (0 <= j < 8) in J.
        apply (proj2 (proj2 (Stack i Inp))). lia. }
      destruct (decoded_move a c lo l u (set_reg S64 r (read_at S64 (bytes u) (effective_address (mkAddress RSP d) u)) u)
        "mov" "q" args _ (or_introl eq_refl) D ltac:(intros p n req T; injection T as <- <- <-; exact Own)
        ltac:(intro h; cbn [Amd64Step.step]; now rewrite Mapped)) as (op & z & xs & Line & Safe & Step).
      injection Line as <- <- <-. split; [exact Safe|]. intro h. rewrite Step.
      exists l. split; [apply rt_refl|]. left. split; [reflexivity|]. eapply IH; [|exact Test].
      split.
      * unfold same_base. repeat split; try assumption; rewrite get_set_reg_other by (destruct r; discriminate); assumption.
      * split; [exact Lanes|]. intros q Q. destruct (gpr_eqb q r) eqn:C.
        -- apply gpr_eqb_eq in C as ->. rewrite get_set_reg_same by easy. rewrite wrap_small by apply read_at_range.
           rewrite Bytes,Addr. cbn [value_of]. unfold contents,at_slot. f_equal. lia.
        -- rewrite get_set_reg_other; [now apply Regs|intro E; subst; now rewrite gpr_eqb_refl in C].
Qed.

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
  | Ins op None args => if String.eqb op "movd" || String.eqb op "movq" then
      match extra_decode line with
      | Some (Scalar (FromXmm z r RAX)) => if transfer_size z then Some (put_reg im RAX (narrow z (Lane r))) else None
      | _ => None end else None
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
    2: { cbn [transfer] in Op. destruct (_ || _) eqn:M; [|discriminate].
         destruct (extra_decode _) as [o|] eqn:D; [|discriminate]. destruct o; try discriminate.
         match type of D with context [Scalar ?i] => destruct i end; try discriminate.
         match type of D with context [FromXmm ?z ?r ?dst] => destruct dst; try discriminate;
           destruct (transfer_size z) eqn:Size; [|discriminate]; injection Op as <-;
           eapply lane_in with (src:=r) (z:=z) end.
         - intro code. unfold file_decode,ins0. rewrite D. apply orb_true_iff in M as [M|M];
             apply String.eqb_eq in M as ->; reflexivity.
         - apply Next,agree_put; try assumption; try reflexivity. rewrite (lanes_at _ _ A).
           destruct z; try discriminate; [symmetry; apply wrap_narrower; easy|reflexivity]. }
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

(** ## Checking the saved words

    A return restores the caller from the saved words. The checker
    requires each such word to retain its source and keeps the origin
    field separate so a later call can update it. *)
Fixpoint same_source x y := match x,y with
  | Original r,Original q => gpr_eqb r q
  | OldSlot d,OldSlot e | Address d,Address e => d =? e
  | OldTop,OldTop | Zero,Zero => true
  | Origin a,Origin b => String.eqb a b
  | Low a,Low b => same_source a b
  | Lane a,Lane b => if xmm_eq a b then true else false
  | _,_ => false end.

Lemma same_source_eq x y : same_source x y = true -> x = y.
Proof.
  revert y. induction x; destruct y; cbn [same_source]; try discriminate; try reflexivity;
    rewrite ?gpr_eqb_eq,?Z.eqb_eq,?String.eqb_eq; intros; f_equal; auto.
  destruct (xmm_eq r r0); congruence.
Qed.

Definition saved_slot rc im d r := slot_test rc d && same_source (slots im d) (Original r) &&
  (negb (rc_framed rc) || (d + 16 <=? cx_base (rc_cx rc)) || (cx_base (rc_cx rc) <=? d)).

Definition saved_image rc im :=
  same_source (slots im (-8)) (OldSlot (-8)) && same_source (slots im 0) (Original RBP) &&
  match slot (rc_cx rc) KThread with Some d => saved_slot rc im d RDI | None => false end &&
  forallb (fun rd => saved_slot rc im (snd rd) (home_register (fst rd))) (rc_saves rc) &&
  forallb (fun r => existsb (fun rd => hreg_eqb r (fst rd)) (rc_saves rc) ||
    same_source (registers im (home_register r)) (Original (home_register r))) callee_saved_hregs &&
  (if rc_framed rc then let base := cx_base (rc_cx rc) in
     (16 <=? base) && slot_test rc base && same_source (slots im base) OldTop && same_source (link im) (Address base)
   else same_source (link im) OldTop).

Lemma saved_slot_spec rc im d r : saved_slot rc im d r = true ->
  8 <= d <= depth rc /\ d mod 8 = 0 /\ slots im d = Original r /\
  (rc_framed rc = true -> d + 16 <= cx_base (rc_cx rc) \/ cx_base (rc_cx rc) <= d).
Proof.
  unfold saved_slot,slot_test. rewrite !andb_true_iff,!orb_true_iff,negb_true_iff,!Z.leb_le,Z.eqb_eq.
  intros [[[[Lo Hi] Align] Src] Apart]. apply same_source_eq in Src. intuition congruence.
Qed.

Theorem saved_correct rt rc c im : saved_image rc im = true ->
  let s := call_machine c in
  depth rc + 24 <= stack s -> stack s + 8 <= size_modulus S64 ->
  (tls s + 24 <= stack s - depth rc - 24 \/ stack s + 8 <= tls s) ->
  saved_layout rc s /\ forall u, agrees rt rc c im u -> frame rc s u.
Proof.
  unfold saved_image. destruct (slot _ _) as [d|] eqn:Slot; [|now rewrite !andb_false_r].
  intros Test Range High Apart. set (s := call_machine c) in *. rewrite !andb_true_iff in Test. destruct Test as [[[[[RA BP] Thread] Saves] Regs] Link].
  apply same_source_eq in RA,BP. apply saved_slot_spec in Thread as (D & Al & T & Diff).
  assert (Base : rc_framed rc = true -> 16 <= cx_base (rc_cx rc) <= depth rc).
  { intro F. rewrite F in Link. unfold slot_test in Link. rewrite !andb_true_iff,!Z.leb_le in Link. lia. }
  split.
  - intros p x Saved. unfold saved in Saved. rewrite Slot in Saved. unfold at_slot in *.
    destruct Saved as [[-> _]|[[-> _]|[(q & Eq & -> & _)|[(r & q & Member & -> & _)|L]]]]; try (split; [left; lia|intro F; specialize (Base F); lia]).
    + injection Eq as <-. split; [left; lia|intro F; specialize (Diff F); lia].
    + apply forallb_forall with (x:=(r,q)) in Saves; [|exact Member]. apply saved_slot_spec in Saves.
      cbn [snd] in Saves. split; [left; lia|intro F; destruct Saves as (_ & _ & _ & Sep); specialize (Sep F); lia].
    + destruct (rc_framed rc); cbn zeta in L; [specialize (Base eq_refl); destruct L as [[-> _]|[-> _]]|destruct L as [-> _]].
      all: split; [lia|intros; lia || discriminate].
  - intros u A. split; [exact (bp _ _ _ _ _ A)|]. split; [exact (sp _ _ _ _ _ A)|]. split; [now exists d|]. split.
    + intros r CS NotSaved. apply forallb_forall with (x:=r) in Regs; [|exact CS]. apply orb_true_iff in Regs as [Found|R].
      * apply existsb_exists in Found as ([q off] & Member & Eq). assert (r = q) by (destruct r,q; discriminate || reflexivity).
        subst q. now elim (NotSaved off).
      * apply same_source_eq in R. rewrite (regs_at _ _ _ _ _ A (home_register r) ltac:(destruct r; reflexivity)),R. reflexivity.
    + intros p x Saved. unfold saved in Saved. rewrite Slot in Saved.
      pose proof (slot_at _ _ _ _ _ A) as M. pose proof (top_at _ _ _ _ _ A) as L.
      destruct Saved as [[-> ->]|[[-> ->]|[(q & Eq & -> & ->)|[(r & q & Member & -> & ->)|Last]]]].
      * specialize (M (-8) ltac:(lia) eq_refl). rewrite RA in M. cbn [value_of] in M. unfold contents,at_slot in M.
        now replace (stack (call_machine c) - 8 - -8) with (stack s) in M by (unfold s; lia).
      * specialize (M 0 ltac:(lia) eq_refl). rewrite BP in M. unfold contents,at_slot in M. now rewrite Z.sub_0_r in M.
      * injection Eq as <-. specialize (M d ltac:(lia) Al). now rewrite T in M.
      * apply forallb_forall with (x:=(r,q)) in Saves; [|exact Member]. apply saved_slot_spec in Saves as (Q & Align & Src & _).
        cbn [snd fst] in Q,Align,Src. specialize (M q ltac:(lia) Align). now rewrite Src in M.
      * destruct (rc_framed rc) eqn:F.
        -- unfold slot_test in Link. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Link.
           destruct Link as [[[Lo [[_ Hi] Align]] Prev] Top]. apply same_source_eq in Prev,Top.
           destruct Last as [[-> ->]|[-> ->]].
           ++ specialize (M _ ltac:(split; [|exact Hi]; lia) Align). now rewrite Prev in M.
           ++ rewrite Top in L. cbn [value_of] in L. rewrite wrap_small in L by (unfold at_slot; fold s; lia). exact L.
        -- destruct Last as [-> ->]. apply same_source_eq in Link. now rewrite Link in L.
Qed.
Local Open Scope Z_scope.

(** ## Binding the parameters

    The IR binds a name to each argument. We run the same sequence
    of bindings with the argument locations, so that even a repeated
    name selects the same argument on both sides. *)
Inductive argument := Integer (k : class) (loc : location) | Pointer (addr lower : location).
Fixpoint sources (ps : list (class * name)) ls (acc : list (name * argument)) :=
  match ps, ls with
  | (P,n)::rest, addr::lower::tail => sources rest tail (put n (Pointer addr lower) acc)
  | (k,n)::rest, loc::tail => sources rest tail (put n (Integer k loc) acc)
  | _,_ => acc end.

Definition describes w (root : location -> cap -> Prop) arg x := match arg,x with
  | Integer L loc, WInt v => incoming w loc = Some v
  | Integer W loc, WInt v => option_map (wrap S32) (incoming w loc) = Some v
  | Integer Single loc, WInt v => incoming_float w S32 loc = Some v
  | Integer Double loc, WInt v => incoming_float w S64 loc = Some v
  | Pointer addr lower, WPtr p => incoming w addr = Some (ptr_addr p) /\ root lower (ptr_cap p)
  | _,_ => False end.

Definition paired w root src e := forall n, match lookup n src,lookup n e with
  | None,None => True | Some arg,Some x => describes w root arg x | _,_ => False end.

Lemma paired_put w root src e n arg x : paired w root src e -> describes w root arg x -> paired w root (put n arg src) (put n x e).
Proof. intros Old New m. rewrite !lookup_put_name. destruct (name_eqb m n); [exact New|exact (Old m)]. Qed.

Lemma sources_correct {T} w ps xs ls src e : arguments T w ps xs ls -> paired w (incoming_cap T w) src e ->
  paired w (incoming_cap T w) (sources ps ls src) (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine ps xs) e).
Proof.
  revert xs ls src e. induction ps as [|[k n] ps IH]; intros [|x xs] ls src e H Old;
    try contradiction; try solve [destruct k; contradiction]; [now destruct ls|].
  destruct k,x,ls as [|loc ls]; try contradiction;
    try solve [apply IH; [exact (proj2 H)|apply paired_put; [assumption|exact (proj1 H)]]].
  - destruct ls; [contradiction|]. destruct H as (A & B & R). apply IH; [exact R|apply paired_put; [assumption|exact (conj A B)]].
Qed.

Definition from_location loc := match loc with
  | LocReg short => option_map Original (sized_register S64 (reg (reg64 short)))
  | LocStack i => Some (OldSlot (-(16 + 8*i)))
  | LocXmm _ => None end.

Lemma location_value rt c w loc src : initial w = call_machine c -> from_location loc = Some src ->
  incoming w loc = Some (value_of rt c src).
Proof.
  intros Init. destruct loc; cbn [from_location incoming]; try discriminate.
  - destruct (sized_register _ _); [|discriminate]. intros [= <-]. unfold root_word. now rewrite Init.
  - intros [= <-]. change (incoming w (LocStack i) = Some (contents (call_machine c) (call_machine c) (-(16 + 8*i)))).
    cbn [incoming].
    unfold contents,at_slot,Amd64AuditWorld.sp,stack. rewrite Init. f_equal. f_equal. lia.
Qed.

Definition lower_ok roots loc := match from_location loc with
  | Some (Original r) => existsb (gpr_eqb r) roots
  | Some (OldSlot _) => true
  | _ => false end.

Lemma lower_value {T} rt c w bounds loc src cap : initial w = call_machine c ->
  (forall r, In r (root_registers bounds) -> SelectFunctionRoot.selection_root T (objects w) (read_only w) (root_word w r) (authority w r)) ->
  from_location loc = Some src -> lower_ok (root_registers bounds) loc = true -> incoming_cap T w loc cap ->
  entry_encoding T (CCap cap) (value_of rt c src).
Proof.
  intros Init Well. unfold lower_ok. destruct loc as [short|x|i]; cbn [from_location incoming_cap]; try discriminate.
  - destruct (sized_register _ _) as [r|]; [|discriminate]. intros [= <-] Test ->.
    apply existsb_exists in Test as (q & Member & Eq). apply gpr_eqb_eq in Eq as <-.
    cbn [value_of]. rewrite <- Init. exact (root_bits _ _ _ _ (Well _ Member)).
  - intros [= <-] _ Root. change (entry_encoding T (CCap cap)
      (contents (call_machine c) (call_machine c) (-(16 + 8*i)))).
    unfold contents,at_slot,stack. rewrite <- Init. fold (Amd64AuditWorld.sp w).
    replace (Amd64AuditWorld.sp w - 8 - - (16 + 8*i)) with (Amd64AuditWorld.sp w + 8 + 8*i) by lia. exact (root_bits _ _ _ _ Root).
Qed.
