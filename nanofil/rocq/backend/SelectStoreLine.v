(** A store from a register writes exactly the low bytes selected by
    its width. The guard may have checked a larger span, but it must
    grant write access through the source pointer's [[capability]]. *)

From Stdlib Require Import String List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64File Amd64LoopGuard Amd64RawStore Located LocatedAllocation
  SelectTerms SelectRep SelectFile SelectLet SelectFootprint SelectScalar SelectFragment Gimso
  Fuse SelectCompare SelectWindows LocatedTyped SelectSpill SelectLiteral SelectMoves SelectLiveness.
From Backend Require Amd64IntegerPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma store_decode rc d w z r : scalar_store_size w = Some z -> nm_find d (rc_reg rc) = Some r ->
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
  scalar_store_size w = Some z -> nm_find d (rc_reg rc) = Some r ->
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

Definition store_operand pm rc c s u k value := match value with
  | Tmp d => (exists src, In (d,src) (pm_temps pm) /\ (src = k \/ (src = L /\ k = W))) /\
    match nm_find d (rc_reg rc) with
      | Some r => pm_home pm d = HReg r
      | None => exists off, slot (rc_cx rc) (KTmp d) = Some off /\ pm_home pm d = HSlot off /\
          within c s /\ slot_ok rc s u off end
  | Const _ => True
  | Global _ => False end.

(** A store can read the low word of a long integer. The IR narrows
    the value when it reads the operand. The processor can instead
    narrow it when it reloads the slot or writes the destination. *)
Lemma stored_bits pm st d src k w z word bits : scalar_store_size w = Some z ->
  Semantics.width_value_class w = Some k -> (src = k \/ (src = L /\ k = W)) ->
  read_temp pm st d src = Some word -> word_at_class src word = Some word ->
  encodes (st (pm_home pm d)) bits -> exists val half, word_at_class k word = Some (WInt val) /\
    class_half k = Some half /\ wrap z bits = wrap z val /\
    wrap z (wrap (SelectMoves.width half) bits) = wrap z val.
Proof.
  intros Width Kind [->|[-> ->]] Read Class Bits.
  - rewrite Class. destruct w; try discriminate; injection Width as <-; injection Kind as <-;
      unfold read_temp in Read; destruct (st _) as [[i| |]|i|]; try discriminate; cbn [encodes] in Bits;
      try contradiction; injection Read as <-; rewrite <- Bits; eexists _,_; repeat split; try reflexivity;
      cbn [SelectMoves.width]; now rewrite !wrap_narrower by (cbn; lia).
  - pose proof (integer_read _ _ _ _ _ _ (or_intror eq_refl) Read Bits) as ->.
    exists (wrap S32 bits),true. split; [reflexivity|]. destruct w; try discriminate;
      injection Width as <-; repeat split; now rewrite wrap_narrower by (cbn; lia).
Qed.

Lemma store_nonempty rc w z d : scalar_store_size w = Some z -> rraw_store rc w d <> [].
Proof.
  intro Size. destruct d as [n|num|g].
  - destruct (nm_find n (rc_reg rc)) as [r|] eqn:R.
    + destruct (store_decode _ _ _ _ _ Size R) as (line & -> & _). discriminate.
    + unfold rraw_store. rewrite R. destruct w; try discriminate; intro E; apply app_eq_nil in E as [_ E]; discriminate.
  - destruct w; try discriminate; cbn [rraw_store EmitInst.width_value_class width_suffix]; try discriminate;
      try destruct (integer_immediate false num); try discriminate; intro E; apply app_eq_nil in E as [_ E]; discriminate.
  - destruct w; try discriminate; intro E; apply app_eq_nil in E as [_ E]; discriminate.
Qed.

(** The store must write the same bytes whether its operand comes
    from a register, a frame slot or the instruction itself. *)
Lemma store_trace {rt code} (a : addresses rt code) c lo l u rc d w z k pm st s ge
    K ro arrays v lw cap p raw n al :
  let x := get_reg S64 RAX u in let lf := lc_frame l in
  scalar_store_size w = Some z -> Semantics.width_value_class w = Some k -> store_operand pm rc c s v k d ->
  body pm rc s st u -> (forall name src, d = Tmp name -> In (name,src) (pm_temps pm) -> exists v,
    lookup name (view pm st) = Some v /\ read_temp pm st name src = Some v /\ word_at_class src v = Some v) ->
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
  - destruct Operand as [(src & Member & Fits) Home]. destruct (Read d src eq_refl Member) as (word & Lookup & Readback & Class).
    destruct Body as [Homes [BP _]]. destruct (nm_find d (rc_reg rc)) as [r|] eqn:Reg.
    2: { destruct Home as (off & Slot & Place & Bounds & Good).
         destruct (Homes d src (HSlot off) Member (or_introl (eq_sym Place))) as (_ & _ & _ & Bits).
         rewrite <- Place in Bits.
         destruct (stored_bits _ _ _ _ _ _ _ _ _ Width Kind Fits Readback Class Bits) as (val & half & Eval & Half & _ & Eq).
         pose proof (Amd64IntegerPair.integer_access_ok _ _ _ _ Write _ _ Write Size eq_refl Pass) as Allowed.
         destruct (retained_load _ _ _ _ _ _ _ _ _ _ _ z Heap Root Size Pass) as [Access _].
         unfold accessible in Access. rewrite <- Map in Access.
         split; [exact Allowed|]. exists val. split; [cbn [value_x]; now rewrite Lookup|].
         assert (Valid : slot_ok rc s u off) by (destruct Good; constructor; try assumption; unfold accessible; now rewrite Map).
         pose proof (reload a c lo l s Bounds rc u off half "rdx" "edx" RDX Valid BP eq_refl eq_refl) as Move.
         assert (Lines : rraw_store rc w (Tmp d) = rload rc (Tmp d) k "d" ++ store_insn w "d").
         { unfold rraw_store. rewrite Reg. destruct w; try discriminate; injection Kind as <-; reflexivity. }
         rewrite Lines. unfold rload. rewrite Half,Reg. unfold with_slot. rewrite Slot.
         exact (via_rdx a c lo l p raw cap u z w _ _ val Width Move Eq Use Input Access Allowed). }
    destruct (store_line a c lo l u rc d w z r K ro arrays v lw cap p raw n al Width Reg Heap Root Map Use Input Size Pass)
      as (Allowed & line & Lines & Inst & Permit & Step).
    destruct (Homes d src (HReg r) Member (or_introl (eq_sym Home))) as [Bank Bits].
    rewrite <- Home in Bits.
    destruct (stored_bits _ _ _ _ _ _ _ _ _ Width Kind Fits Readback Class Bits) as (val & half & Eval & _ & Eq & _).
    split; [exact Allowed|]. exists val. split; [cbn [value_x]; now rewrite Lookup|].
    rewrite Lines. destruct line; try contradiction. split; [exact Permit|]. intros h pc. rewrite Step.
    eexists. split; [reflexivity|]. exists u,(get_reg z (home_register r) u). repeat split; auto.
    rewrite <- Eq. unfold get_reg. now rewrite !wrap_narrower by (destruct z; cbn; lia).
  - pose proof (Amd64IntegerPair.integer_access_ok _ _ _ _ Write _ _ Write Size eq_refl Pass) as Allowed.
    destruct (retained_load _ _ _ _ _ _ _ _ _ _ _ z Heap Root Size Pass) as [Access _].
    unfold accessible in Access. rewrite <- Map in Access.
    assert (Eval : exists val, value_x ge (view pm st) k (Const num) = Some (WInt val))
      by (destruct w; try discriminate; injection Kind as <-; eexists; reflexivity).
    destruct Eval as [val Eval]. split; [exact Allowed|]. exists val. split; [exact Eval|].
    exact (literal_trace a c lo l p raw cap rc u z w k num ge _ val Width Kind Eval Use Input Access Allowed).
Qed.

Lemma raw_store_path ge lo f st locals cs b locs rest j m fuel w z d q base off k u cap val :
  let pm := lo_place lo f in let x := get_reg S64 RAX u in
  let i := RawStore w off d (Tmp q) in
  let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  prepared_insts locs = [] -> scalar_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  value_x ge (view pm st) k d = Some (WInt val) ->
  lookup q (view pm st) = Some (WPtr (mkPtr base cap)) -> raw_address base off = x ->
  access_res m x cap (operand_size z) Write 1 = Some ok ->
  local_path ge lo [] l (cursor f st locals cs b rest j (store_bytes m x (operand_size z) val) fuel).
Proof.
  intros pm x i l Skip Width K Eval ProofWord Exact Access.
  - eapply rt_trans; [|exact (local_locations ge lo [] f st locals cs b locs rest j _ fuel Skip)].
    apply rt_step. split; [|split; [reflexivity|split; [reflexivity|intros name _ []]]]. eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
      (c':=mkConfig (Semantics.mkFrame f (view pm st) locals None (Exec b (locs ++ rest) j))
        (callers_of lo cs) (store_bytes m x (operand_size z) val) fuel); try apply loses_same; try reflexivity.
    + apply step_next. unfold l,i,cursor. cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem
        lc_frame lc_mem lf_at lf_doomed inst_step fr_env value_x lf_store lf_fn].
      fold pm. rewrite K,Eval,ProofWord. cbn [word_at_class ptr_addr ptr_cap].
      rewrite Exact. assert (Size : operand_size z = width_bytes w) by
        (destruct w; try discriminate; injection Width as <-; reflexivity).
      rewrite Size in Access |- *. destruct w; try discriminate; unfold Ops.store_res; now rewrite Access.
    + apply writes_same.
Qed.
