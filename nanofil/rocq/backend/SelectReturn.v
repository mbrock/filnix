(** The last two instructions read the caller's frame pointer and
    return address. The file runner resumes a local caller when the
    popped address belongs to the file. An external call therefore
    needs an explicit promise about its return address. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines
  Amd64File Located LocatedAllocation Gimso SelectHeap SelectRep SelectFile SelectFragment SelectCopy SelectMoves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition caller_pc s := read_at S64 (bytes s) (stack s).

Lemma pop_address {rt code} (addrs : addresses rt code) h pc u :
  accessible S64 (stack u) u = true ->
  file_step addrs h pc (ins0 "ret" []) u = Some
    (match line_at addrs (caller_pc u) with
     | Some j => Go j
     | None => Halt (Procedure (Returned (caller_pc u))) end,
     set_reg S64 RSP (stack u + 8) u).
Proof.
  intro Read. unfold file_step. cbn [ins0 local_call helper_form is_ret extra_decode].
  rewrite (audit_decode_sound _ _ (Ins "ret" None []) Return _ eq_refl). cbn [audit_step].
  unfold caller_pc, stack in *. rewrite Read. now destruct (line_at addrs _).
Qed.

Section Exit.
Context {rt code} (addrs : addresses rt code) (c : function_call) (ge : genv) (lo : layout)
  (post : option target -> lconfig -> machine -> Prop) (l : lconfig).
Let s := call_machine c.
Hypothesis external : line_at addrs (caller_pc s) = None.
Hypothesis room : limit s <= stack s.

(** The frame pointer selects the saved word regardless of the
    current stack depth. Only the final return advances past the
    caller's return address. *)
Lemma leave_file pc u :
  get_reg S64 RBP u = stack s - 8 -> accessible S64 (stack s - 8) u = true ->
  accessible S64 (stack s) u = true -> read_at S64 (bytes u) (stack s - 8) = get_reg S64 RBP s ->
  read_at S64 (bytes u) (stack s) = caller_pc s ->
  let v := set_reg S64 RSP (stack s) (set_reg S64 RBP (get_reg S64 RBP s) u) in
  finished FileCall.result ge lo c l (Procedure (Returned (caller_pc s))) (set_reg S64 RSP (stack s + 8) v) ->
  fragment addrs c ge lo post leave_ret pc l u.
Proof.
  intros BP Link RA Saved Word v Done. split.
  - exists (Basic Leave). split; [reflexivity|]. intros p n r Touch.
    rewrite file_attempted_basic in Touch.
    change (Some (wrap S64 (get_reg S64 RBP u + 0),8,Read) = Some (p,n,r)) in Touch.
    rewrite Z.add_0_r in Touch. unfold get_reg in Touch. rewrite wrap_wrap in Touch.
    injection Touch as <- <- <-. left. left. fold (get_reg S64 RBP u). fold s. rewrite BP.
    split; [lia|]. split; [lia|discriminate].
  - intro h. assert (Step : file_step addrs h pc (ins0 "leave" []) u = Some (Go (S pc),v)).
    { unfold file_step. cbn [ins0 local_call helper_form is_ret extra_decode].
      rewrite (audit_decode_sound _ _ (Ins "leave" None []) Leave _ eq_refl). cbn [audit_step]. rewrite BP, Link, Saved.
      replace (stack s - 8 + 8) with (stack s) by lia. reflexivity. }
    rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    assert (SP : stack v = stack s).
    { unfold v,stack. rewrite get_set_reg_same by easy. apply wrap_wrap. }
    split.
    + exists (Basic Return). split; [reflexivity|]. intros p n r Touch.
      rewrite file_attempted_basic in Touch.
      change (Some (wrap S64 (stack v + 0),8,Read) = Some (p,n,r)) in Touch.
      rewrite SP, Z.add_0_r in Touch. unfold stack,get_reg in Touch. rewrite wrap_wrap in Touch.
      injection Touch as <- <- <-. left. left. fold (get_reg S64 RSP s). fold (stack s). fold s.
      split; [lia|]. split; [lia|discriminate].
    + intro h'. rewrite pop_address by (rewrite SP; exact RA).
      assert (Back : caller_pc v = caller_pc s) by (unfold caller_pc at 1; rewrite SP; exact Word).
      now rewrite Back, external, SP.
Qed.
End Exit.

(** ## Returning a scalar

    The result travels in RDX. The caller reads the low byte of RAX
    to distinguish success from an exception, so the callee clears
    EAX before it restores the caller's registers. *)
Section Scalar.
Context {rt code} (addrs : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.

Lemma return_load rc u e src x (half : bool) :
  input_word half rc s u e src x -> get_reg S64 RBP u = stack s - 8 ->
  moves addrs c lo l u (rload rc src (if half then W else L) "d")
    (set_reg S64 RDX (wrap (width half) x) u).
Proof.
  intros Input BP. unfold rload. replace (class_half (if half then W else L)) with (Some half)
    by (destruct half; reflexivity).
  destruct src as [n|v|]; [|unfold input_word in Input; subst x; apply constant; reflexivity|contradiction].
  destruct Input as [_ Loc]. destruct (nm_find n (rc_reg rc)) as [a|].
  - subst x. eapply decoded_move with (i:=IMov (width half) (SReg (home_register a)) RDX);
      [auto|destruct a,half; reflexivity|intros; discriminate|].
    intro h. unfold get_reg. rewrite wrap_narrower by (destruct half; cbn; lia).
    rewrite <- zero_upper. reflexivity.
  - destruct Loc as (off & At & Slot & ->). unfold with_slot. rewrite At.
    exact (reload addrs c lo l rc u off half "rdx" "edx" RDX Slot BP eq_refl eq_refl).
Qed.

Definition cleared h u := set_flags h (binary_flags BXor S32 (get_reg S32 RAX u) (get_reg S32 RAX u))
  (set_reg S32 RAX 0 u).

Lemma success_flag ge post pc u tail :
  (forall h, fragment addrs c ge lo post tail (S pc) l (cleared h u)) ->
  fragment addrs c ge lo post (ins "xor" "l" [reg "eax"; reg "eax"] :: tail) pc l u.
Proof.
  intro Rest. split.
  - exists (Basic (Ordinary (IBinary BXor S32 (SReg RAX) RAX))). split; [reflexivity|].
    intros p n need Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. assert (Run : file_step addrs h pc (ins "xor" "l" [reg "eax";reg "eax"]) u = Some (Go (S pc),cleared h u)).
    { unfold cleared. rewrite <- (Z.lxor_nilpotent (get_reg S32 RAX u)) at 1. reflexivity. }
    rewrite Run. exists l. split; [apply rt_refl|]. left. split; [reflexivity|apply Rest].
Qed.
End Scalar.

(** A void return has no move into RDX. The instruction that clears
    the exception flag can also step past erased source locations. *)
Theorem void_return md c {rt code} (addrs : addresses rt code) ge lo rc f st b m fuel u prefix :
  let s := call_machine c in let sy := Abi.module_symbols md in
  (exists pl, Abi.lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc) ->
  rc_framed rc = false -> rc_saves rc = [] -> returns_outside addrs c -> limit s <= stack s ->
  accessible S64 (stack s - 8) u = true -> accessible S64 (stack s) u = true ->
  lreachable ge lo (at_inst f st [] b prefix JRetVoid m fuel) (at_inst f st [] b [] JRetVoid m fuel) ->
  implements md c addrs ge lo (rejump_lines rc b None (EJumpPlain (PReturnVoid Plan.Registers)))
    (at_inst f st [] b prefix JRetVoid m fuel) u (fun _ _ => False).
Proof.
  intros s sy (pl & Plan & Ctx) Leaf Saves External Room Link RA Path _ (_ & p & r & ro & P & R & State) post.
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some r) in R. rewrite Ctx in R. injection R as <-.
  destruct State as [Heap Homes (BP & SP & TP & Rest & Words) Space Saved].
  unfold rejump_lines,rpjump_lines,rframe_pop,rsuccess,rleave_ret. rewrite Leaf,Saves.
  intros pc Here. apply success_flag. intro h.
  apply leave_file; [exact External|exact Room|exact BP|exact Link|exact RA| | |].
  - apply (Words (stack s - 8) (get_reg S64 RBP s)). right; left; auto.
  - apply (Words (stack s) (caller_pc s)). left; auto.
  - exists (at_inst f st [] b [] JRetVoid m fuel),RetVoid. split; [exact Path|]. split.
    + exists st. split; [apply loses_same|reflexivity].
    + split; [exact I|]. split.
      * exists ro,(arrays_of s). split; [apply (heap_outside _ _ _ u); auto|reflexivity].
      * split; [reflexivity|]. split; [unfold stack at 1; now rewrite get_set_reg_same by easy|].
        split; [change (wrap S64 (wrap S64 (get_reg S64 RBP s)) = get_reg S64 RBP s); unfold get_reg; now rewrite !wrap_wrap|].
        split.
        -- intros r CS. specialize (Rest r CS ltac:(rewrite Saves; tauto)). destruct r; exact Rest.
        -- apply (Words (tls s + 16) (read_at S64 (bytes s) (tls s + 16))).
           right; right; right; right. now rewrite Leaf.
Qed.

Theorem scalar_return md c {rt code} (addrs : addresses rt code) ge lo rc f st b m fuel u src x (half : bool) prefix :
  let s := call_machine c in let k := if half then W else L in
  let sy := Abi.module_symbols md in let pm := lo_place lo f in
  (exists pl, Abi.lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc) ->
  rc_framed rc = false -> rc_saves rc = [] -> fn_ret f = RClass k ->
  returns_outside addrs c -> limit s <= stack s ->
  accessible S64 (stack s - 8) u = true -> accessible S64 (stack s) u = true ->
  input_word half rc s u (view pm st) src x ->
  lreachable ge lo (at_inst f st [] b prefix (JRet src) m fuel) (at_inst f st [] b [] (JRet src) m fuel) ->
  implements md c addrs ge lo (rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Plan.Registers)))
    (at_inst f st [] b prefix (JRet src) m fuel) u (fun _ _ => False).
Proof.
  intros s k sy pm (pl & Plan & Ctx) Leaf Saves RetType External Room Link RA Input Path.
  set (l := at_inst f st [] b [] (JRet src) m fuel).
  set (y := wrap (width half) x).
  assert (Final : lfinal ge lo l (Ret (WInt y))).
  { exists st. split; [apply loses_same|].
    change (Semantics.step ge (mkConfig (Semantics.mkFrame f (view pm st) [] None (Exec b [] (JRet src))) [] m fuel) =
      Done (Ret (WInt y))). cbn -[value_x view]. rewrite RetType. unfold k. cbn -[value_x view].
    rewrite (input_value _ _ _ ge _ _ _ half Input). reflexivity. }
  intros _ (_ & pl' & rc' & ro & Plan' & Ctx' & State) post.
  change (Abi.lower_function sy f = Some pl') in Plan'. rewrite Plan in Plan'. injection Plan' as <-.
  change (allocated_context sy f pl = Some rc') in Ctx'. rewrite Ctx in Ctx'. injection Ctx' as <-.
  destruct State as [Heap Homes (BP & SP & TP & Rest & Words) Space Saved].
  change (get_reg S64 RBP u = stack s - 8) in BP.
  assert (Lines : rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Plan.Registers)) =
    rload rc src k "d" ++ ins "xor" "l" [reg "eax";reg "eax"] :: leave_ret).
  { unfold k. destruct half; unfold rejump_lines, rpjump_lines, rframe_pop, rsuccess, rleave_ret;
      now rewrite Leaf, Saves. }
  rewrite Lines. destruct (return_load addrs c lo (at_inst f st [] b prefix (JRet src) m fuel) rc u _ src x half Input BP)
    as (op & suf & args & Load & Safe & Step).
  unfold k. rewrite Load. intros pc Here. split; [exact Safe|]. intro h. rewrite Step.
  exists l. split; [exact Path|]. left. split; [reflexivity|]. apply success_flag. intro h'.
  apply leave_file; [exact External|exact Room|exact BP|exact Link|exact RA| | |].
  - apply (Words (stack s - 8) (get_reg S64 RBP s)). right; left; auto.
  - apply (Words (stack s) (caller_pc s)). left; auto.
  - exists l, (Ret (WInt y)). split; [apply rt_refl|]. split; [exact Final|]. split; [exact I|].
    split.
    + exists ro,(arrays_of s). split; [apply (heap_outside _ _ _ u); auto|]. split; [reflexivity|].
      change (wrap S64 (wrap S64 y) = y). rewrite wrap_wrap. apply wrap_wider. destruct half; cbn; lia.
    + split; [reflexivity|]. split; [unfold stack at 1; now rewrite get_set_reg_same by easy|].
      split; [change (wrap S64 (wrap S64 (get_reg S64 RBP s)) = get_reg S64 RBP s); unfold get_reg; now rewrite !wrap_wrap|].
      split.
      * intros r CS. specialize (Rest r CS ltac:(rewrite Saves; tauto)). destruct r; exact Rest.
      * apply (Words (tls s + 16) (read_at S64 (bytes s) (tls s + 16))).
        right; right; right; right. now rewrite Leaf.
Qed.
