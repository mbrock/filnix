(** A jump records which block the processor just left. A conditional
    jump also tests a word. We show how the test picks the same
    destination as the IR before either arm moves any values. *)

From Stdlib Require Import List String ZArith Relations Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AllocatedHome SelectHeap SelectSpill SelectCompare SelectFlight
  Amd64File Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectCopy SelectMoves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition enter_at f st locals cs b t m fuel :=
  mkLConfig (mkLFrame f st locals None (Enter (edge_label t) (Some b))) cs m fuel.

Definition edge_name rc t := block_label (rc_cx rc) (edge_label t).

Lemma jump_line {functions : FileCall.table} {rt code} (addrs : addresses rt code) c ge lo post pc l u name last :
  (exists j, label_pc code name = Some j) -> lreachable ge lo l last -> post (Some (Named name)) last u ->
  fragment (FileCall.result functions) addrs c ge lo post [ins0 "jmp" [sym name]] pc l u.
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
Theorem direct_goto {functions : FileCall.table} md c {rt code} (addrs : addresses rt code) ge lo rc f st locals cs b t next m fuel u :
  redge_moves rc b t "j" = [] -> (exists j, label_pc code (edge_name rc t) = Some j) ->
  implements (FileCall.result functions) md c addrs ge lo (rejump_lines rc b next (EJumpPlain (PJump (JGoto t))))
    (at_inst f st locals cs b [] (JGoto t) m fuel) u
    (fun dst l => dst = (if to_next t next then None else Some (Named (edge_name rc t))) /\
                  l = enter_at f st locals cs b t m fuel).
Proof.
  intros Plain Label _ Rep.
  assert (Reach : lreachable ge lo (at_inst f st locals cs b [] (JGoto t) m fuel)
                                    (enter_at f st locals cs b t m fuel)).
  { apply rt_step. eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
      (c':=mkConfig (Semantics.mkFrame f (view (lo_place lo f) st) locals None
                         (Enter (edge_label t) (Some b))) (callers_of lo cs) m fuel);
      try apply loses_same; try reflexivity; [apply step_next; destruct t; reflexivity|apply writes_same]. }
  unfold rejump_lines, rpjump_lines, rselected_edge, redge. rewrite Plain.
  destruct (to_next t next).
  - exists (enter_at f st locals cs b t m fuel). split; [exact Reach|]. split; [auto|exact Rep].
  - intros pc Here. eapply jump_line; [exact Label|exact Reach|]. split; [auto|exact Rep].
Qed.

(** ## Conditional edges

    A branch tests the low word of its operand. The processor can
    test a register directly, but it first loads a constant or a
    spilled word into EAX. Both paths leave the decision in ZF. *)

Definition test_lines rc src :=
  let test name := ins "test" "l" [reg name; reg name] in
  let scratch := rload rc src W "a" ++ [test "eax"] in
  match src with Tmp n => match nm_find n (rc_reg rc) with
    | Some r => [test (hreg32 r)] | None => scratch end
  | _ => scratch end.

Lemma test_prefix md c s {rt code} (a : addresses rt code) ge lo rc f st locals cs b xs t other m fuel u src x :
  let j := JBranch src t other in let first := at_inst f st locals cs b xs j m fuel in
  let zero := wrap S32 x =? 0 in let last := enter_at f st locals cs b (if zero then other else t) m fuel in
  local_path ge lo [] first (at_inst f st locals cs b [] j m fuel) ->
  input_word true rc s u (view (lo_place lo f) st) src x -> within c s -> active md s first u ->
  local_path ge lo [] first last /\ test_lines rc src <> [] /\
  trace a c lo first (test_lines rc src) u (fun v => flags v ZF = zero /\ bytes v = bytes u /\
    active md s last v /\ private_effect s first u last v).
Proof.
  intros j first zero last Skip Input Bounds Rep. split.
  { eapply rt_trans; [exact Skip|]. apply rt_step. split; [|split; [reflexivity|split; [reflexivity|intros n _ []]]].
    eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
      (c':=mkConfig (Semantics.mkFrame f (view (lo_place lo f) st) locals None
        (Enter (edge_label (if zero then other else t)) (Some b))) (callers_of lo cs) m fuel);
      try apply loses_same; try reflexivity; [|apply writes_same].
    apply step_next. pose proof (input_value _ _ _ ge _ _ _ true Input) as Value.
    cbn [width] in Value. unfold j. cbn -[value_x view edge_step]. rewrite Value.
    unfold zero. destruct (wrap S32 x =? 0); [destruct other|destruct t]; reflexivity. }
  set (post := fun v => flags v ZF = zero /\ bytes v = bytes u /\ active md s last v /\ private_effect s first u last v).
  assert (Test : forall v name r, active md s first v -> bytes v = bytes u -> mapped v = mapped u ->
    get_reg S32 r v = wrap S32 x -> audit_decode (ins "test" "l" [reg name;reg name]) = Some (Ordinary (IBinary BTest S32 (SReg r) r)) ->
    trace a c lo first [ins "test" "l" [reg name;reg name]] v post).
  { intros v name r (pl & ctx & Plan & Ctx & Body) B M Bits Decode.
    set (effect := fun h w => set_flags h (binary_flags BTest S32 (get_reg S32 r w) (get_reg S32 r w)) w).
    assert (Line : register_line a (ins "test" "l" [reg name;reg name]) effect).
    { apply ordinary_register with (i:=IBinary BTest S32 (SReg r) r); try reflexivity; exact Decode. }
    split; [apply Line|]. intros h pc. exists (effect h v). split; [exact (proj1 (proj2 Line h pc v))|].
    split; [change ((Z.land (get_reg S32 r v) (get_reg S32 r v) =? 0) = zero); now rewrite Z.land_diag,Bits|].
    split; [exact B|]. split.
    - exists pl,ctx. split; [exact Plan|]. split; [exact Ctx|]. now apply flags_body.
    - split; [reflexivity|]. split; [reflexivity|]. split; [intros h' cap At _; now exists h'|].
      split; [exact M|split; [reflexivity|intros p Outside; exact (f_equal (fun bs => bs p) B)]]. }
  assert (Scratch : let lines := rload_into rc src true "rax" "eax" ++ [ins "test" "l" [reg "eax";reg "eax"]] in
    lines <> [] /\ trace a c lo first lines u post).
  { destruct Rep as (pl & ctx & Plan & Ctx & State).
    pose proof (proj1 (body_frame _ _ _ _ _ State)) as BP.
    destruct (scratch_load a c lo s Bounds rc u _ src x true first Input BP) as (op & suf & args & -> & Safe & Step).
    split; [discriminate|]. split; [exact Safe|]. intros h pc. eexists. split; [apply Step|].
    apply Test with (r:=RAX); try reflexivity.
    - exists pl,ctx. split; [exact Plan|]. split; [exact Ctx|]. apply scratch_body; auto.
    - rewrite get_set_reg_same by easy. apply wrap_wrap. }
  unfold test_lines. destruct src as [n|v|]; [|exact Scratch|contradiction].
  unfold rload_into in Scratch. destruct (nm_find n (rc_reg rc)) as [r|] eqn:At.
  - destruct Input as [_ Loc]. rewrite At in Loc. split; [discriminate|]. apply Test with (r:=home_register r); try reflexivity.
    + exact Rep.
    + rewrite Loc. unfold get_reg. symmetry. apply wrap_narrower. easy.
    + destruct r; reflexivity.
  - unfold rload. rewrite At. unfold with_slot in Scratch |- *. destruct (slot (rc_cx rc) (KTmp n)); exact Scratch.
Qed.
