(** The compiler omits a jump when the chosen block comes next.
    Both paths must reach the same located block entry. We handle
    edges that require neither a poll nor moves for phi nodes. *)

From Stdlib Require Import List String ZArith Relations Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AllocatedHome SelectHeap
  Amd64File Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectCopy SelectMoves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition enter_at f st locals b t m fuel :=
  mkLConfig (mkLFrame f st locals None (Enter (edge_label t) (Some b))) [] m fuel.

Definition edge_name rc t := block_label (rc_cx rc) (edge_label t).

Lemma jump_line {rt code} (addrs : addresses rt code) c ge lo post pc l u name last :
  (exists j, label_pc code name = Some j) -> lreachable ge lo l last -> post (Some (Named name)) last u ->
  fragment addrs c ge lo post [ins0 "jmp" [sym name]] pc l u.
Proof.
  intros [j Label] Reach End. split.
  - exists (Basic (Jump None name)). split; [reflexivity|].
    intros p n need Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. assert (Step : file_step addrs h pc (ins0 "jmp" [sym name]) u = Some (Go j,u)).
    { change (option_map (fun next => (Go next,u)) (label_pc code name) = Some (Go j,u)). now rewrite Label. }
    rewrite Step. exists last. split; [exact Reach|]. right. exists (Named name). now split.
Qed.

(** The located jump records the predecessor even when the emitter
    drops the instruction. The next block will use that predecessor
    to choose the appropriate phi operands. *)
Theorem direct_goto md c {rt code} (addrs : addresses rt code) ge lo rc f st locals b t next m fuel u :
  redge_moves rc b t "j" = [] -> (exists j, label_pc code (edge_name rc t) = Some j) ->
  implements md c addrs ge lo (rejump_lines rc b next (EJumpPlain (PJump (JGoto t))))
    (at_inst f st locals b [] (JGoto t) m fuel) u
    (fun dst l => dst = (if to_next t next then None else Some (Named (edge_name rc t))) /\
                  l = enter_at f st locals b t m fuel).
Proof.
  intros Plain Label _ Rep.
  assert (Reach : lreachable ge lo (at_inst f st locals b [] (JGoto t) m fuel)
                                    (enter_at f st locals b t m fuel)).
  { apply rt_step. eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
      (c':=mkConfig (Semantics.mkFrame f (view (lo_place lo f) st) locals None
                         (Enter (edge_label t) (Some b))) [] m fuel);
      try apply loses_same; try reflexivity; [apply step_next; destruct t; reflexivity|apply writes_same]. }
  unfold rejump_lines, rpjump_lines, rselected_edge, redge. rewrite Plain.
  destruct (to_next t next).
  - exists (enter_at f st locals b t m fuel). split; [exact Reach|]. split; [auto|exact Rep].
  - intros pc Here. eapply jump_line; [exact Label|exact Reach|]. split; [auto|exact Rep].
Qed.

(** ## Conditional edges

    A branch tests the low word of its operand. When the true
    destination comes next, the compiler inverts the test and
    jumps to the false destination instead. *)
Section Edges.
Context {rt code} (addrs : addresses rt code) (c : function_call) (ge : genv) (lo : layout)
  (post : option target -> lconfig -> machine -> Prop).

Lemma conditional_line pc l u name (zero : bool) tail last :
  (exists j, label_pc code name = Some j) ->
  lreachable ge lo l last ->
  (if Bool.eqb (flags u ZF) zero then post (Some (Named name)) last u
   else fragment addrs c ge lo post tail (S pc) last u) ->
  fragment addrs c ge lo post (jump_if (if zero then Eq else Ne) name ++ tail) pc l u.
Proof.
  intros [j Label] Reach Case.
  assert (Run : forall h, file_step addrs h pc (ins0 (if zero then "je" else "jne") [sym name]) u =
    Some (Go (if Bool.eqb (flags u ZF) zero then j else S pc),u)).
  { intro h. destruct zero.
    - change (option_map (fun next => (Go next,u)) (resume_pc code (S pc) (if flags u ZF then Some name else None)) =
        Some (Go (if Bool.eqb (flags u ZF) true then j else S pc),u)).
      destruct (flags u ZF); [unfold resume_pc; now rewrite Label|reflexivity].
    - change (option_map (fun next => (Go next,u)) (resume_pc code (S pc) (if negb (flags u ZF) then Some name else None)) =
        Some (Go (if Bool.eqb (flags u ZF) false then j else S pc),u)).
      destruct (flags u ZF); [reflexivity|cbn [negb resume_pc]; now rewrite Label]. }
  replace (jump_if (if zero then Eq else Ne) name) with [ins0 (if zero then "je" else "jne") [sym name]]
    by (destruct zero; reflexivity).
  split.
  - exists (Basic (Jump (Some (if zero then CondE else CondNE)) name)).
    split; [destruct zero; reflexivity|].
    intros p n need Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. unfold ins0 in Run. rewrite Run. destruct (Bool.eqb (flags u ZF) zero).
    + exists last. split; [tauto|]. right. exists (Named name). now split.
    + exists last. split; [exact Reach|]. now left.
Qed.

Definition branch_exit rc t f next (zero : bool) :=
  if to_next t next then (if zero then Some (Named (edge_name rc f)) else None)
  else if zero then (if to_next f next then None else Some (Named (edge_name rc f)))
       else Some (Named (edge_name rc t)).

Lemma choose_edge rc b next t f pc l u last :
  redge_moves rc b t "t" = [] -> redge_moves rc b f "f" = [] ->
  (exists j, label_pc code (edge_name rc t) = Some j) ->
  (exists j, label_pc code (edge_name rc f) = Some j) ->
  lreachable ge lo l last -> post (branch_exit rc t f next (flags u ZF)) last u ->
  fragment addrs c ge lo post (rselected_branch rc Ne t f b next) pc l u.
Proof.
  intros T F Yes No Reach Done. unfold rselected_branch. rewrite T,F.
  unfold branch_exit in Done. destruct (to_next t next).
  - apply (conditional_line pc l u (edge_name rc f) true [] last No Reach).
    now destruct (flags u ZF).
  - apply (conditional_line pc l u (edge_name rc t) false
      (if to_next f next then [] else [ins0 "jmp" [sym (edge_name rc f)]]) last Yes Reach).
    destruct (flags u ZF); [|exact Done]. destruct (to_next f next); [exact Done|].
    eapply jump_line; [exact No|apply rt_refl|exact Done].
Qed.

Lemma test_word pc l u name r tail :
  audit_decode (ins "test" "l" [reg name; reg name]) = Some (Ordinary (IBinary BTest S32 (SReg r) r)) ->
  (forall v, flags v ZF = (get_reg S32 r u =? 0) ->
    bytes v = bytes u -> mapped v = mapped u ->
    (forall md s, represents md s l u -> represents md s l v) ->
    fragment addrs c ge lo post tail (S pc) l v) ->
  fragment addrs c ge lo post (ins "test" "l" [reg name; reg name] :: tail) pc l u.
Proof.
  intros Decode Continue. split.
  - exists (Basic (Ordinary (IBinary BTest S32 (SReg r) r))). split.
    + change (option_map Basic (audit_decode (ins "test" "l" [reg name; reg name])) =
        Some (Basic (Ordinary (IBinary BTest S32 (SReg r) r)))). now rewrite Decode.
    + intros p n need Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. set (v := set_flags h (binary_flags BTest S32 (get_reg S32 r u) (get_reg S32 r u)) u).
    assert (Step : file_step addrs h pc (ins "test" "l" [reg name; reg name]) u = Some (Go (S pc),v)).
    { unfold file_step. cbn [ins local_call helper_form is_ret extra_decode].
      unfold ins in Decode. now rewrite (audit_decode_sound _ _ _ _ _ Decode). }
    rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    apply Continue; try reflexivity.
    + change ((Z.land (get_reg S32 r u) (get_reg S32 r u) =? 0) = (get_reg S32 r u =? 0)).
      now rewrite Z.land_diag.
    + intros md s. assert (Keep : forall entry, active md entry l u -> active md entry l v).
      { intros entry (pl & rc & ro & Plan & Ctx & State).
        exists pl,rc,ro. split; [exact Plan|]. split; [exact Ctx|].
        destruct State as [Heap Homes Frame Space Saved]. constructor; try assumption.
        apply (heap_outside _ _ _ u); auto. }
      unfold represents. destruct (lc_callers l); [intros [E A]; split; [exact E|auto]|].
      intros (entry & links & Chain & A). exists entry,links. split; [eapply chain_bytes; eauto|auto].
Qed.
End Edges.

(** A slot or a constant first moves into EAX. A register operand
    goes straight to the test. In both cases the IR reads a word,
    even when the original argument occupies a long register. *)
Theorem direct_branch md c {rt code} (addrs : addresses rt code) ge lo rc f st locals b xs t other next m fuel u src x :
  lreachable ge lo (at_inst f st locals b xs (JBranch src t other) m fuel)
    (at_inst f st locals b [] (JBranch src t other) m fuel) ->
  redge_moves rc b t "t" = [] -> redge_moves rc b other "f" = [] ->
  (exists j, label_pc code (edge_name rc t) = Some j) ->
  (exists j, label_pc code (edge_name rc other) = Some j) ->
  input_word true rc (call_machine c) u (view (lo_place lo f) st) src x ->
  let zero := wrap S32 x =? 0 in let j := JBranch src t other in
  private_impl md c addrs ge lo (rejump_lines rc b next (EJumpPlain (PJump j)))
    (at_inst f st locals b xs j m fuel) u
    (fun dst l => dst = branch_exit rc t other next zero /\
      l = enter_at f st locals b (if zero then other else t) m fuel).
Proof.
  intros Skip T F Yes No Input zero j _ Rep post.
  set (first := at_inst f st locals b xs j m fuel).
  set (last := enter_at f st locals b (if zero then other else t) m fuel).
  assert (Reach : lreachable ge lo first last).
  { eapply rt_trans; [exact Skip|]. apply rt_step. eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
      (c':=mkConfig (Semantics.mkFrame f (view (lo_place lo f) st) locals None
        (Enter (edge_label (if zero then other else t)) (Some b))) [] m fuel);
      try apply loses_same; try reflexivity; [|apply writes_same].
    apply step_next. pose proof (input_value _ _ _ ge _ _ _ true Input) as Value.
    cbn [width] in Value. unfold j. cbn -[value_x view edge_step]. rewrite Value.
    unfold zero. destruct (wrap S32 x =? 0); [destruct other|destruct t]; reflexivity. }
  set (tail := rselected_branch rc Ne t other b next).
  assert (Test : forall pc v name r, represents md (call_machine c) first v ->
      bytes v = bytes u -> mapped v = mapped u ->
      get_reg S32 r v = wrap S32 x ->
      audit_decode (ins "test" "l" [reg name; reg name]) = Some (Ordinary (IBinary BTest S32 (SReg r) r)) ->
      fragment addrs c ge lo post (ins "test" "l" [reg name;reg name] :: tail) pc first v).
  { intros pc v name r State B M Bits Decode. eapply test_word; [exact Decode|].
    intros w Flag Bw Mw Preserve. eapply choose_edge; [exact T|exact F|exact Yes|exact No|exact Reach|].
    rewrite Flag, Bits. split; [split; [split; reflexivity|exact (Preserve _ _ State)]|].
    split; [reflexivity|]. split; [reflexivity|]. split; [intros h cap At; now exists h|].
    split; [congruence|intros; split; congruence]. }
  assert (Scratch : forall pc, fragment addrs c ge lo post
      (rload_into rc src true "rax" "eax" ++ ins "test" "l" [reg "eax";reg "eax"] :: tail) pc first u).
  { intro pc. destruct Rep as (Empty & pl & ctx & ro & Plan & Ctx & State).
    pose proof (proj1 (body_frame _ _ _ _ _ _ _ _ State)) as BP.
    destruct (scratch_load addrs c lo rc u _ src x true first Input BP) as (op & suf & args & -> & Safe & Step).
    split; [exact Safe|]. intro h. rewrite Step. exists first. split; [apply rt_refl|].
    left. split; [reflexivity|]. apply Test with (r:=RAX); try reflexivity.
    - split; [exact Empty|]. exists pl,ctx,ro. split; [exact Plan|]. split; [exact Ctx|]. apply scratch_body; auto.
    - rewrite get_set_reg_same by easy. apply wrap_wrap.
    }
  unfold j, rejump_lines, rpjump_lines. destruct src as [n|v|]; [| |contradiction].
  2: { rewrite <- app_assoc. change (rload rc (Const v) W "a") with (rload_into rc (Const v) true "rax" "eax").
       destruct (rload_into rc (Const v) true "rax" "eax"); intros pc Here; exact (Scratch pc). }
  unfold rload_into in Scratch. destruct (nm_find n (rc_reg rc)) as [r|] eqn:At.
  - destruct Input as [_ Loc]. rewrite At in Loc. intros pc Here. apply Test with (r:=home_register r); try reflexivity.
    + exact Rep.
    + rewrite Loc. unfold get_reg. symmetry. apply wrap_narrower. easy.
    + destruct r; reflexivity.
  - rewrite <- app_assoc. unfold rload. rewrite At. unfold with_slot in Scratch |- *.
    destruct (slot (rc_cx rc) (KTmp n)); intros pc Here; exact (Scratch pc).
Qed.
