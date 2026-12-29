(** A store from a register writes exactly the low bytes selected by
    its width. The guard may have checked a larger span, but it must
    grant write access through the source pointer's [[capability]]. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64File Amd64LoopGuard Amd64RawStore Located LocatedAllocation
  SelectTerms SelectRep SelectFile SelectLet SelectFootprint SelectScalar Gimso
  Fuse SelectCompare SelectWindows LocatedTyped SelectSpill SelectLiteral SelectMoves SelectLiveness.
From Backend Require Amd64IntegerPair.
Import ListNotations.
Local Open Scope Z_scope.

Lemma store_decode rc d w z r : integer_store_size w = Some z -> nm_find d (rc_reg rc) = Some r ->
  let op := IStore z (home_register r) (mkAddress RAX 0) in
  exists line, rraw_store rc w (Tmp d) = [line] /\ audit_decode line = Some (Ordinary op) /\
    (forall code, local_call code line = None) /\ extra_decode line = None /\ is_ret line = false /\
    helper_form line = line /\ instruction_only line.
Proof.
  intros Width Reg op. unfold rraw_store,op. rewrite Reg.
  destruct w; try discriminate Width; injection Width as <-; destruct r; eexists; repeat split; intros; reflexivity.
Qed.

Theorem store_line {rt code} (a : addresses rt code) c lo l u rc d w z r
    K ro arrays v lw cap p raw n al :
  integer_store_size w = Some z -> nm_find d (rc_reg rc) = Some r ->
  let x := get_reg S64 RAX u in let lf := lc_frame l in
  heap_on K (lc_mem l) ro arrays v -> lower_on K (lc_mem l) ro v lw cap ->
  mapped u = mapped v -> In p (next_uses (lf_at lf)) ->
  lookup p (view (lo_place lo (lf_fn lf)) (lf_store lf)) = Some (WPtr (mkPtr raw cap)) ->
  operand_size z <= n -> access_res (lc_mem l) x cap n Write al = Some ok ->
  access_res (lc_mem l) x cap (operand_size z) Write 1 = Some ok /\
  exists line, rraw_store rc w (Tmp d) = [line] /\ instruction_only line /\
    permitted FileCall.owned a lo c l u line /\
    forall h pc, file_step a h pc line u = Some (Go (S pc),
      set_bytes (write_at z (bytes u) x (get_reg z (home_register r) u)) u).
Proof.
  intros Width Home x lf Heap Root Map Use Value Size Pass.
  pose proof (Amd64IntegerPair.integer_access_ok _ _ _ _ Write _ _ Write Size eq_refl Pass) as Allowed.
  destruct (retained_load _ _ _ _ _ _ _ _ _ _ _ z Heap Root Size Pass) as [Access _].
  unfold accessible in Access. rewrite <- Map in Access. fold (accessible z x u) in Access.
  destruct (store_decode _ _ _ _ _ Width Home) as (line & Lines & Decode & Call & Extra & Ret & Form & Inst).
  assert (Addr : effective_address (mkAddress RAX 0) u = x).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r. apply wrap_small, get_reg_range. }
  split; [exact Allowed|]. exists line. split; [exact Lines|]. split; [exact Inst|]. split.
  - exists (Basic (Ordinary (IStore z (home_register r) (mkAddress RAX 0)))).
    split; [unfold file_decode; now rewrite Call,Extra,Form,Decode|].
    intros addr len need A. rewrite file_attempted_basic in A.
    change (Some (effective_address (mkAddress RAX 0) u,operand_size z,Write) = Some (addr,len,need)) in A.
    rewrite Addr in A.
    injection A as <- <- <-. right. right. split; [apply Call|]. split; [exact Ret|].
    exists p,raw,cap. auto.
  - intros h pc. unfold file_step. rewrite Call,Extra,Ret,Form,(audit_decode_sound _ _ _ _ _ Decode).
    cbn [audit_step Amd64Step.step]. now rewrite Addr,Access.
Qed.

Definition store_operand pm rc k value := match value with
  | Tmp d => exists r, nm_find d (rc_reg rc) = Some r /\ In (d,k) (pm_temps pm) /\ pm_home pm d = HReg r
  | Const _ => True
  | Global _ => False end.

(** A constant needs no home. A temporary must still have a readable
    register after the check has bound its proof. In either case the
    machine writes the low bytes of the value that the IR reads. *)
Lemma store_trace {rt code} (a : addresses rt code) c lo l u rc d w z k pm st s ge
    K ro arrays v lw cap p raw n al :
  let x := get_reg S64 RAX u in let lf := lc_frame l in
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k -> store_operand pm rc k d ->
  body pm rc s st u -> (forall name, d = Tmp name -> In (name,k) (pm_temps pm) -> exists v,
    lookup name (view pm st) = Some v /\ read_temp pm st name k = Some v /\ word_at_class k v = Some v) ->
  heap_on K (lc_mem l) ro arrays v -> lower_on K (lc_mem l) ro v lw cap ->
  mapped u = mapped v -> In p (next_uses (lf_at lf)) ->
  lookup p (view (lo_place lo (lf_fn lf)) (lf_store lf)) = Some (WPtr (mkPtr raw cap)) ->
  operand_size z <= n -> access_res (lc_mem l) x cap n Write al = Some ok ->
  access_res (lc_mem l) x cap (operand_size z) Write 1 = Some ok /\
  exists val, value_x ge (view pm st) k d = Some (WInt val) /\
    trace a c lo l (rraw_store rc w d) u (stored u z val).
Proof.
  intros x lf Width Kind Operand Body Read Heap Root Map Use Input Size Pass.
  destruct d as [d|num|]; [| |contradiction].
  - destruct Operand as (r & Reg & Member & Home).
    destruct (store_line a c lo l u rc d w z r K ro arrays v lw cap p raw n al Width Reg Heap Root Map Use Input Size Pass)
      as (Allowed & line & Lines & Inst & Permit & Step).
    destruct (Read d eq_refl Member) as (word & Lookup & Readback & Class).
    destruct Body as [Homes _]. destruct (Homes d k (HReg r) Member (or_introl (eq_sym Home))) as [_ Bits].
    rewrite <- Home in Bits. assert (Int : k = W \/ k = L) by (destruct w; try discriminate; injection Kind as <-; auto).
    pose proof (integer_read _ _ _ _ _ _ Int Readback Bits) as E. subst word.
    set (val := integer_bits k (get_reg S64 (home_register r) u)).
    split; [exact Allowed|]. exists val. split; [cbn [value_x]; now rewrite Lookup,Class|].
    rewrite Lines. destruct line; try contradiction. split; [exact Permit|]. intros h pc. rewrite Step.
    eexists. split; [reflexivity|]. exists u,(get_reg z (home_register r) u). repeat split; auto.
    unfold val,get_reg. destruct w; try discriminate; injection Width as <-; injection Kind as <-;
      cbn [integer_bits]; now rewrite !wrap_narrower by (cbv [size_bits]; lia).
  - pose proof (Amd64IntegerPair.integer_access_ok _ _ _ _ Write _ _ Write Size eq_refl Pass) as Allowed.
    destruct (retained_load _ _ _ _ _ _ _ _ _ _ _ z Heap Root Size Pass) as [Access _].
    unfold accessible in Access. rewrite <- Map in Access.
    assert (Eval : exists val, value_x ge (view pm st) k (Const num) = Some (WInt val))
      by (destruct w; try discriminate; injection Kind as <-; eexists; reflexivity).
    destruct Eval as [val Eval]. split; [exact Allowed|]. exists val. split; [exact Eval|].
    exact (literal_trace a c lo l p raw cap rc u z w k num ge _ val Width Kind Eval Use Input Access Allowed).
Qed.

Lemma raw_store_path ge lo f st locals cs b locs rest j m fuel w z d q k u cap val :
  let pm := lo_place lo f in let x := get_reg S64 RAX u in
  let i := RawStore w 0 d (Tmp q) in
  let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  prepared_insts locs = [] -> integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  value_x ge (view pm st) k d = Some (WInt val) ->
  lookup q (view pm st) = Some (WPtr (mkPtr x cap)) -> access_res m x cap (operand_size z) Write 1 = Some ok ->
  local_path ge lo [] l (cursor f st locals cs b rest j (store_bytes m x (operand_size z) val) fuel).
Proof.
  intros pm x i l Skip Width K Eval ProofWord Access.
  - eapply rt_trans; [|exact (local_locations ge lo [] f st locals cs b locs rest j _ fuel Skip)].
    apply rt_step. split; [|split; [reflexivity|split; [reflexivity|intros name _ []]]]. eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
      (c':=mkConfig (Semantics.mkFrame f (view pm st) locals None (Exec b (locs ++ rest) j))
        (callers_of lo cs) (store_bytes m x (operand_size z) val) fuel); try apply loses_same; try reflexivity.
    + apply step_next. unfold l,i,cursor. cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem
        lc_frame lc_mem lf_at lf_doomed inst_step fr_env value_x lf_store lf_fn].
      fold pm. rewrite K,Eval,ProofWord. cbn [word_at_class ptr_addr ptr_cap].
      assert (Exact : raw_address x 0 = x) by (unfold raw_address; rewrite Z.add_0_r; apply Z.mod_small, get_reg_range).
      rewrite Exact,(integer_store_result _ _ _ _ _ _ _ Width Access). reflexivity.
    + apply writes_same.
Qed.
