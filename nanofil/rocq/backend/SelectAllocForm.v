(** The compiler loads the size of an [[alloc|allocation]] into RSI
    before it calls the allocator. A temporary can supply the size
    from a register or a stack slot, even if the call destroys it. *)

From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Emit EmitInst Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64EmitStack Amd64File Amd64Poll Amd64Checks Amd64AuditRegisters
  Amd64AuditTransfer Amd64AuditCompiler Amd64StaticUsesLines Amd64Compiled Amd64Labels Amd64EmitListing
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectDriver SelectRuntime SelectRuntimePoll
  SelectRetained SelectStack SelectInv SelectRoutes SelectPoll SelectPollRoots SelectPollStep SelectFragment
  SelectWindows SelectLayout SelectMoves SelectGetterForm SelectReturn SelectSpill SelectFlightInputs Amd64AllocatedHome.
From Backend Require SelectPollFrame SelectExternal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition address_ok rc d dest := match nm_find d (rc_reg rc) with
  | Some _ => true
  | None => match slot (rc_cx rc) (KTmp d) with Some e => negb (e =? dest) | None => false end end.

Definition result_ok x d := let rc := context x in
  match slot (rc_cx rc) (KLower (KTmp d)) with
  | Some dest => negb (temp_is_w rc d) && SelectLoadForm.temp x d P && SelectLoadForm.kept x d &&
      SelectPollFrame.check (allocated_placement (fn x) (lowered x) rc) rc && address_ok rc d dest
  | None => false end.

Definition fam_alloc x := match action x with
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Let d P (Alloc al) [n])))) =>
      (al <? 16) && arg_ok x (FValue n) && result_ok x d &&
      match locate (context x) n with Some _ => true | None => false end
  | _ => false end.

Lemma alloc_shape x : fam_alloc x = true -> exists ord eb off idx d al n src,
  action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d P (Alloc al) [n])))) /\
  al < 16 /\ arg_ok x (FValue n) = true /\ result_ok x d = true /\ locate (context x) n = Some src.
Proof.
  unfold fam_alloc. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  rewrite !andb_true_iff,Z.ltb_lt. intros [[[A B] D] Loc].
  destruct (locate _ _) eqn:E; [do 8 eexists; eauto 6|discriminate].
Qed.

Lemma alloc_source g idx d al n : interval g -> chosen g = [EPlain idx (PInst (FPlain (Let d P (Alloc al) [n])))] ->
  exists lead trail, source g = lead ++ Let d P (Alloc al) [n] :: trail /\
    prepared_insts lead = [] /\ prepared_insts trail = [].
Proof.
  intros Pick One. unfold interval in Pick. rewrite One in Pick. inversion Pick as [|xs y rest ys C Tail Eq]; subst.
  inversion Tail; subst. rewrite app_nil_r,(plain_chunk _ _ _ C) in Eq.
  destruct (split_locations (source g)) as (lead & [|i trail] & E & Empty & Head);
    rewrite E in Eq; unfold prepared_insts in Eq,Empty; rewrite flat_map_app,Empty in Eq; [discriminate|].
  change ([Let d P (Alloc al) [n]] = prepared_insts (i::trail)) in Eq.
  assert (Step : prepared_insts (i::trail) = prepared_check i :: prepared_insts trail) by (destruct i; try contradiction; reflexivity).
  rewrite Step in Eq. injection Eq as First Last. exists lead,trail. split; [|now split]. rewrite E.
  unfold prepared_check in First. repeat match type of First with _ = (match ?v with _ => _ end) => destruct v end;
    try discriminate; now rewrite <- First.
Qed.

Definition alloc_lines rc n d := rload rc n L "si" ++ slot_load (rc_cx rc) KThread "rdi" ++
  [ins0 "call" [plt "filc_allocate"]; ins "lea" "q" [Layout.mem 16 "rax";reg "rax"]; ins "mov" "q" [reg "rax";reg "rcx"]] ++
  rflight_store rc d.

Lemma alloc_window os md x ord eb off idx d al n src dest :
  force_pieces (module_code_allocated md) = Some os ->
  action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d P (Alloc al) [n])))) ->
  al < 16 -> let rc := context x in locate rc n = Some src ->
  address_ok rc d dest = true -> temp_is_w rc d = false -> slot (rc_cx rc) (KLower (KTmp d)) = Some dest ->
  SelectPollFrame.check (allocated_placement (fn x) (lowered x) rc) rc = true ->
  emitted x = alloc_lines rc n d /\ List.length (emitted x) = 7%nat /\ resumes os md x = [].
Proof.
  intros Built Act Align rc Loc Reg Wide Slot Check.
  assert (Lines : emitted x = alloc_lines rc n d).
  { unfold emitted. rewrite Act. cbn [reinst_lines rpinst_lines rlet_lines EmitOps.x87_op EmitOps.float_compute].
    destruct (al >=? sixteen) eqn:E; [apply Z.geb_le in E; unfold sixteen in E; lia|reflexivity]. }
  split; [exact Lines|]. unfold SelectPollFrame.check in Check. rewrite !andb_true_iff in Check.
  destruct Check as [[[_ Thread] _] _]. destruct (slot (rc_cx rc) KThread) eqn:T; [|discriminate].
  assert (Call : plan_call os md (ins0 "call" [plt "filc_allocate"]) = false).
  { unfold plan_call. change (local_call _ _) with (label_pc (output_lines os) "filc_allocate").
    now rewrite (SelectExternal.runtime_external md os "filc_allocate" Built eq_refl). }
  assert (Save : exists args, rstore_key rc "rax" (KTmp d) = [ins "mov" "q" args]).
  { unfold address_ok in Reg. unfold rstore_key,slot_store,with_slot. destruct (nm_find d _); [rewrite Wide; eauto|].
    destruct (slot _ _); [eauto|discriminate]. }
  destruct Save as [args Save]. unfold resumes. rewrite Lines. unfold alloc_lines,rflight_store,slot_load,slot_store,with_slot.
  rewrite Save,Slot,T. destruct n as [y|num|]; [| |discriminate].
  { cbn [locate] in Loc. cbn [rload class_half]. destruct (nm_find y _) as [q|]; [cbn [app numbered]; rewrite Call; now split|].
    unfold with_slot. destruct (slot _ _); [cbn [app numbered]; rewrite Call; now split|discriminate]. }
  cbn [rload class_half]. unfold load_const_reg. cbn zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    cbn [app numbered]; rewrite Call; now split.
Qed.

Lemma size_move {rt code} (a : addresses rt code) c lo l u rc arg src :
  locate rc arg = Some src -> allowed rc c (lc_mem l) u S64 src ->
  moves a c lo l u (rload rc arg L "si") (set_reg S64 RSI (read_input S64 src u) u).
Proof.
  destruct arg as [n|z|]; cbn [locate rload class_half]; try discriminate.
  - destruct (nm_find n _) as [r|].
    + intros [= <-] _. eapply decoded_move with (i:=IMov S64 (SReg (home_register r)) RSI);
        [auto|destruct r; reflexivity|intros; discriminate|reflexivity].
    + unfold with_slot. destruct (slot _ _) as [off|]; [|discriminate]. intros [= <-] [s Access].
      exact (read_slot a c lo l rc s off false "rsi" "esi" RSI u Access eq_refl eq_refl).
  - intros [= <-] _. exact (constant a c lo l u z false "rsi" "esi" RSI eq_refl eq_refl).
Qed.

(** The first move does not change the stack address of the second
    move's source. Neither argument register holds a temporary. *)
Theorem alloc_setup {functions : FileCall.table} {rt os} (a : addresses rt (output_lines os)) ge hs rep c pc u
    w md K ro arrays s l pl rc n src d :
  let sy := Abi.module_symbols md in let f := lf_fn (lc_frame l) in let pm := function_placement sy f in
  let thread := tls (call_machine c) in let v := set_reg S64 RDI thread (set_reg S64 RSI (read_input S64 src u) u) in
  let cut := cuts os md in let run := segment FileCall.owned (FileCall.result functions) a hs ge (layout_of md) cut rep c in
  ready w md c -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a c s l u -> backed c u ->
  demands w md K (lc_mem l) ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  retained_on w md c l u K ro arrays -> amd64_reaches a c pc u -> placed_at (output_lines os) pc (alloc_lines rc n d) ->
  locate rc n = Some src -> allowed rc c (lc_mem l) u S64 src -> cut (S pc) = false -> cut (S (S pc)) = false ->
  (active_frame w md os a c s l v -> backed c v ->
    demands w md K (lc_mem l) ro v (lc_frame l) (get_reg S64 RBP v) [] -> suspended_demands w md c l v K ro ->
    retained_on w md c l v K ro arrays -> tls v = tls s -> reg64_at v RSI = read_input S64 src u ->
    amd64_reaches a c (S (S pc)) v ->
    placed_at (output_lines os) (S (S pc)) (ins0 "call" [plt "filc_allocate"] :: ins "lea" "q" [Layout.mem 16 "rax";reg "rax"] ::
      ins "mov" "q" [reg "rax";reg "rcx"] :: rflight_store rc d) -> run false l (S (S pc)) v) -> run false l pc u.
Proof.
  intros sy f pm thread v cut run Ready Plan Ctx Test State Map Live Wait Heap Reach Here Loc AccessSize Open More Done.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  fold sy f in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  set (mid := set_reg S64 RSI (read_input S64 src u) u).
  assert (Args : forall t, (t = mid \/ t = v) -> body pm rc s (lf_store (lc_frame l)) t).
  { intros t Which. destruct Body as [Homes (BP & SP & Slot' & Callee & Words)].
    constructor.
    - intros y k h Member At. specialize (Homes y k h Member At). destruct Which as [->| ->], h as [[]| |]; exact Homes.
    - destruct Which as [->| ->]; unfold frame; repeat split; try assumption; intros [] Saved Miss; exact (Callee _ Saved Miss). }
  assert (Area' : exit_area rc s mid) by (destruct Area; constructor; assumption).
  destruct (SelectPollFrame.flags w md c pm rc s _ mid (lc_mem l) Ready Map Test Area' (Args mid (or_introl eq_refl)) High Limit TLS)
    as (off & Slot & Fit & _ & Safe & Access & Word & _).
  destruct (size_move a c (layout_of md) l u rc n src Loc AccessSize) as (op & suf & args & Line & Permit & Step).
  unfold alloc_lines,slot_load,with_slot in Here. rewrite Line,Slot in Here. cbn [app] in Here.
  destruct (placed_cons _ _ _ _ Here) as [First Rest]. destruct (placed_cons _ _ _ _ Rest) as [Load Tail].
  eapply line_rule; [exact First|exact Permit|]. intro h. rewrite Step. exists l. split; [apply rt_refl|rewrite Open].
  eapply advance with (i:=Ordinary (ILoad S64 (mkAddress RBP (-off)) RDI));
    [eapply reaches_step; [exact Reach|exact First|exact (Step h pc)]|exact Load|exact (f_equal (option_map Basic) (decode_stack_load off "rdi" RDI Fit eq_refl))|reflexivity| |].
  - intros p len r E. injection E as <- <- <-. exact Safe.
  - intro h'. exists None,(S (S pc)),v. split.
    { change (width false) with S64. fold mid. cbn [audit_step Amd64Step.step]. unfold word_at in Word. now rewrite Access,Word. }
    split; [reflexivity|]. intro At. exists l. split; [apply rt_refl|rewrite More].
    assert (After : SelectRep.active md s l v).
    { exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
      exact (Args v (or_intror eq_refl)). }
    apply Done; [|exact Map| | | | | |exact At|exact Tail].
    + eapply keep_frame_local; [exact Ready|exact State|exact After|reflexivity|reflexivity|reflexivity|unfold local_bytes; intros; reflexivity].
    + exact (same_demands _ _ _ _ _ u v _ eq_refl eq_refl eq_refl Live).
    + eapply waiting_intro; [exact (chain_bytes _ _ _ _ _ _ v Chain eq_refl)|exact After|].
      eapply waiting_change; [exact Chain|exact (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Wait)|
        reflexivity|intros; split; reflexivity|intros; reflexivity].
    + eapply retained_change; [exact Ready|exact Heap|reflexivity|intros; split; reflexivity].
    + rewrite TLS. unfold tls at 1. unfold v. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
    + unfold reg64_at,v. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by easy. apply input_range.
Qed.
