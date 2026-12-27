(** The native pointer compare and swap passes three pointers to a
    runtime helper. The checked location and the expected value fit
    in registers. The caller passes the replacement address and its
    [[lower]] bound in two words below the frame.

    We follow the instructions that install the [[origin]], prepare
    the arguments and save the old pointer. A returning helper can
    overwrite the scratch registers. The result still reaches the
    address home and the [[root]] that the allocator chose. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Layout Amd64Checks Amd64Flight
  Amd64Reload Amd64Flow Amd64Origin Amd64Atomic Amd64AllocatedHome
  Amd64Callee Amd64AllocatedReload Amd64AllocatedPointerLoad Amd64AllocatedAtomicLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Passing a pointer on the stack

    The caller reserves sixteen bytes below the current stack pointer.
    The two stores put the address first. The last instruction clears
    the argument register for the flags. *)

Definition cas_symbol := "filc_strong_cas_ptr_with_manual_tracking".

Definition cas_stack_lines :=
  [ins "sub" "q" [imm sixteen; reg "rsp"];
   ins "mov" "q" [reg "rax"; mem 0 "rsp"];
   ins "mov" "q" [reg "rcx"; mem eight "rsp"];
   ins "xor" "l" [reg "ecx"; reg "ecx"]].

Definition cas_space cx s :=
  let sp := get_reg S64 RSP s in
  16 <= sp <= regs s RBP - cx_size cx /\ sp mod 16 = 0 /\
  accessible S64 (sp - 16) s = true /\ accessible S64 (sp - 8) s = true.

Definition stack_bytes b sp addr lower :=
  write_at S64 (write_at S64 b (sp - 16) addr) (sp - 8) lower.

Lemma cas_stack hs cx s addr lower :
  cas_space cx s -> get_reg S64 RAX s = addr -> get_reg S64 RCX s = lower ->
  let sp := get_reg S64 RSP s in
  exists t, run_check hs cas_stack_lines s = Some (None,t) /\
    bytes t = stack_bytes (bytes s) sp addr lower /\ mapped t = mapped s /\
    get_reg S64 RSP t = sp - 16 /\ get_reg S64 RCX t = 0 /\
    forall g, g <> RSP -> g <> RCX -> regs t g = regs s g.
Proof.
  intros [[Min _] [_ [A B]]] <- <- sp.
  pose proof (get_reg_range S64 RSP s) as Range. fold sp in Range, Min, A, B.
  set (u := set_flags (hs O) (binary_flags BSub S64 sp 16)
              (set_reg S64 RSP (wrap S64 (sp - 16)) s)).
  assert (SP : get_reg S64 RSP u = sp - 16).
  { unfold u. rewrite get_reg_set_flags, get_set_reg_same, wrap_wrap by reflexivity.
    apply wrap_small. lia. }
  set (v := set_bytes (write_at S64 (bytes s) (sp - 16) (get_reg S64 RAX s)) u).
  set (w := set_bytes (stack_bytes (bytes s) sp (get_reg S64 RAX s) (get_reg S64 RCX s)) v).
  set (x := get_reg S32 RCX w).
  exists (set_flags (hs 3%nat) (binary_flags BXor S32 x x)
            (set_reg S32 RCX (Z.lxor x x) w)).
  split.
  - assert (One : check_step (hs 1%nat)
        (ins "mov" "q" [reg "rax"; mem 0 "rsp"]) u = Some (None,v)).
    { cbn [check_step ins].
      change (decode_line (ins "mov" "q" [reg "rax"; mem 0 "rsp"]))
        with (Some (IStore S64 RAX (mkAddress RSP 0))).
      cbn [step]. unfold effective_address. cbn [address_base address_displacement].
      rewrite SP, Z.add_0_r, wrap_small by lia.
      change (accessible S64 (sp - 16) u = true) in A. now rewrite A. }
    assert (Two : check_step (hs 2%nat)
        (ins "mov" "q" [reg "rcx"; mem eight "rsp"]) v = Some (None,w)).
    { cbn [check_step ins].
      change (decode_line (ins "mov" "q" [reg "rcx"; mem eight "rsp"]))
        with (Some (IStore S64 RCX (mkAddress RSP 8))).
      cbn [step]. unfold effective_address. cbn [address_base address_displacement].
      unfold v. rewrite get_reg_set_bytes, SP.
      replace (sp - 16 + 8) with (sp - 8) by lia.
      rewrite wrap_small by lia. change (accessible S64 (sp - 8) u = true) in B.
      unfold accessible in *. rewrite mapped_set_bytes, B. reflexivity. }
    cbn [cas_stack_lines run_check].
    change (check_step (hs O) (ins "sub" "q" [imm sixteen; reg "rsp"]) s)
      with (@Some (option string * machine) (None,u)).
    cbn beta iota. rewrite One, Two. reflexivity.
  - do 2 (split; [reflexivity|]). split; [exact SP|].
    split; [rewrite Z.lxor_nilpotent; reflexivity|].
    intros g P C. unfold w, v, u.
    now rewrite !regs_set_flags, regs_set_reg_other, !regs_set_bytes, regs_set_flags,
      regs_set_reg_other by assumption.
Qed.

(** ## Preparing the register arguments

    The caller moves the location out of the way before the origin
    store uses the accumulator. The expected pointer and the replacement
    can share homes because the caller reads both before it writes
    any result. *)

Definition cas_operands rc e n :=
  slot_load (rc_cx rc) KThread "rdi" ++
  rload rc e L "r8" ++ rlower_load rc e "r9" ++
  rload rc n L "a" ++ rlower_load rc n "rcx".

Definition cas_moves rc e n :=
  [ins "mov" "q" [reg "rax"; reg "rsi"]; ins "mov" "q" [reg "rcx"; reg "rdx"]]
  ++ origin_store (rc_cx rc) "c" ++ cas_operands rc e n.

Local Lemma source_after_origin rc s origin v addr lower :
  origin_layout (rc_cx rc) -> allocated_source rc s v addr lower ->
  allocated_source rc (with_origin (rc_cx rc) s origin) v addr lower.
Proof.
  intro O. destruct v; try exact (fun H => H).
  apply pointer_transfer.
  - intros r _. destruct r; reflexivity.
  - intros k i _ K. exact (slot_after_origin _ _ _ _ _ O K).
Qed.

Lemma cas_moves_correct rt hs rc s a base origin thread e ea el n na nl :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  origin_layout cx -> call_origin rt cx origin ->
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base -> thread_slot cx s thread ->
  allocated_source rc s e ea el -> allocated_source rc s n na nl ->
  exists t, run_flow rt hs (cas_moves rc e n) s = Some (None,t,[]) /\
    origin_saved cx s origin t /\ callee_preserved s t /\
    get_reg S64 RSP t = get_reg S64 RSP s /\ get_reg S64 RDI t = thread /\
    get_reg S64 RSI t = a /\ get_reg S64 RDX t = base /\
    get_reg S64 R8 t = ea /\ get_reg S64 R9 t = el /\
    get_reg S64 RAX t = na /\ get_reg S64 RCX t = nl.
Proof.
  intros cx L E F O C <- <- T X Y.
  set (u := set_reg S64 RDX (get_reg S64 RCX s) (set_reg S64 RSI (get_reg S64 RAX s) s)).
  set (v := with_origin cx u origin).
  set (w := set_reg S64 RDI thread v).
  set (x := set_reg S64 R8 ea w).
  set (y := set_reg S64 R9 el x).
  set (z := set_reg S64 RAX na y).
  exists (set_reg S64 RCX nl z). split.
  - pose proof (frame_placed_preserved cx s u F eq_refl eq_refl) as U.
    pose proof (thread_after_origin cx u origin thread O T) as Tv.
    assert (Xv : allocated_source rc v e ea el).
    { apply source_after_origin; [exact O|].
      apply (allocated_source_kept rc s u); try reflexivity; [intros r; destruct r; reflexivity|exact X]. }
    assert (Yv : allocated_source rc v n na nl).
    { apply source_after_origin; [exact O|].
      apply (allocated_source_kept rc s u); try reflexivity; [intros r; destruct r; reflexivity|exact Y]. }
    assert (Xw : allocated_source rc w e ea el).
    { apply (allocated_source_kept rc v w); try reflexivity; [intros r; destruct r; reflexivity|exact Xv]. }
    assert (Xx : allocated_source rc x e ea el).
    { apply (allocated_source_kept rc v x); try reflexivity; [intros r; destruct r; reflexivity|exact Xv]. }
    assert (Yy : allocated_source rc y n na nl).
    { apply (allocated_source_kept rc v y); try reflexivity; [intros r; destruct r; reflexivity|exact Yv]. }
    assert (Yz : allocated_source rc z n na nl).
    { apply (allocated_source_kept rc v z); try reflexivity; [intros r; destruct r; reflexivity|exact Yv]. }
    pose proof (frame_placed_preserved cx s v F eq_refl eq_refl) as V.
    pose proof (frame_placed_preserved cx s w F eq_refl eq_refl) as W.
    pose proof (frame_placed_preserved cx s x F eq_refl eq_refl) as P.
    pose proof (frame_placed_preserved cx s y F eq_refl eq_refl) as Q.
    pose proof (frame_placed_preserved cx s z F eq_refl eq_refl) as R.
    unfold cas_moves. eapply flow_continue with (t := u) (events := []) (more := []);
      [reflexivity|].
    eapply flow_continue with (t := v) (events := []) (more := []);
      [apply origin_store_correct; assumption|].
    apply checked_flow. unfold cas_operands.
    rewrite run_check_app, (thread_load _ _ _ _ L E V Tv).
    rewrite run_check_app, (allocated_source_load _ _ _ _ _ _ "r8" R8 eq_refl eq_refl L E W Xw).
    rewrite run_check_app, (allocated_source_lower_load _ _ _ _ _ _ "r9" R9 eq_refl L E P Xx).
    rewrite run_check_app, (allocated_source_load _ _ _ _ _ _ "a" RAX eq_refl eq_refl L E Q Yy).
    exact (allocated_source_lower_load _ _ _ _ _ _ "rcx" RCX eq_refl L E R Yz).
  - split; [exact (with_origin_saved rt cx u origin C)|].
    split; [intros r _; destruct r; reflexivity|]. split; [reflexivity|].
    assert (Thread : 0 <= thread < size_modulus S64).
    { destruct T as [off [_ <-]]. apply read_at_range. }
    destruct (allocated_source_range _ _ _ _ _ X).
    destruct (allocated_source_range _ _ _ _ _ Y).
    unfold z, y, x, w, v, with_origin, u. repeat split;
      repeat ((rewrite get_set_reg_other by discriminate) || rewrite get_reg_set_bytes);
      rewrite get_set_reg_same by reflexivity; apply wrap_small; auto using get_reg_range.
Qed.

(** ## The helper boundary

    The model hands the callee the machine at the call instruction.
    Its stack pointer still points at the replacement address. The
    model omits the push and pop of the return address. *)

Definition cas_setup_lines rc e n := cas_moves rc e n ++ cas_stack_lines.

Definition cas_entry cx a base origin thread ea el na nl call :=
  let sp := get_reg S64 RSP call in
  get_reg S64 RDI call = thread /\ get_reg S64 RSI call = a /\
  get_reg S64 RDX call = base /\ get_reg S64 RCX call = 0 /\
  get_reg S64 R8 call = ea /\ get_reg S64 R9 call = el /\
  sp mod 16 = 0 /\ accessible S64 sp call = true /\ accessible S64 (sp + 8) call = true /\
  read_at S64 (bytes call) sp = na /\ read_at S64 (bytes call) (sp + 8) = nl /\
  read_at S64 (bytes call) (origin_address cx call) = origin.

Definition cas_saved cx s origin na nl call :=
  let sp := get_reg S64 RSP s in
  regs call RBP = regs s RBP /\ mapped call = mapped s /\
  get_reg S64 RSP call = sp - 16 /\ callee_preserved s call /\
  bytes call = stack_bytes (write_at S64 (bytes s) (origin_address cx s) origin) sp na nl.

Theorem cas_setup rt hs rc s a base origin thread e ea el n na nl :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  origin_layout cx -> call_origin rt cx origin -> cas_space cx s ->
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base -> thread_slot cx s thread ->
  allocated_source rc s e ea el -> allocated_source rc s n na nl ->
  exists call, run_flow rt hs (cas_setup_lines rc e n) s = Some (None,call,[]) /\
    cas_entry cx a base origin thread ea el na nl call /\
    cas_saved cx s origin na nl call.
Proof.
  intros cx L E F O C Space A B T X Y.
  destruct (cas_moves_correct rt hs rc s a base origin thread e ea el n na nl L E F O C A B T X Y)
    as [u [Run [[BP [M [D Read]]] [Keep [SP [I [S [R [U [V [N Q]]]]]]]]]]].
  assert (Space' : cas_space cx u).
  { unfold cas_space, accessible in *. now rewrite BP, M, SP. }
  destruct (cas_stack (advance hs (cas_moves rc e n)) cx u na nl Space' N Q)
    as [call [Push [Bytes [Map [Stack [Flags G]]]]]].
  rewrite SP in Stack, Bytes.
  assert (Frame : regs call RBP = regs u RBP) by (apply G; discriminate).
  exists call. split.
  - unfold cas_setup_lines. eapply flow_continue with (events := []) (more := []);
      [exact Run|now apply checked_flow].
  - split.
    + unfold cas_entry. rewrite Stack.
      do 3 (split; [unfold get_reg; rewrite G by discriminate; assumption|]).
      split; [exact Flags|].
      do 2 (split; [unfold get_reg; rewrite G by discriminate; assumption|]).
      destruct Space as [[_ Top] [Aligned [One Two]]].
      replace (get_reg S64 RSP s - 16 + 8) with (get_reg S64 RSP s - 8) by lia.
      split; [rewrite Zminus_mod, Z.mod_same, Aligned by lia; reflexivity|].
      unfold accessible in *. rewrite Map, M. split; [exact One|]. split; [exact Two|].
      destruct (allocated_source_range _ _ _ _ _ Y) as [Addr Lower].
      rewrite Bytes. unfold stack_bytes. split.
      * rewrite read_write_at_apart by (cbn; lia).
        now rewrite read_write_at_same, wrap_small.
      * split; [now rewrite read_write_at_same, wrap_small|].
        unfold origin_address in *. rewrite Frame.
        destruct O as [[_ Height] _].
        rewrite !read_write_at_apart by (change (Z.of_nat (size_bytes S64)) with 8; unfold eight; lia). exact Read.
    + unfold cas_saved. rewrite Frame, BP, Map, M, Stack, Bytes, D.
      repeat split; intros r H; rewrite G by (destruct r; discriminate); now apply Keep.
Qed.

(** ## Restoring the stack and saving the result

    The helper returns the old pointer in two registers. The caller
    frees the argument space before it moves the lower bound to the
    register that the ordinary pointer store expects. *)

Local Lemma flight_stack rc hs s t d l root :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_destination rc d l root ->
  run_check hs (rflight_store rc d) s = Some (None,t) ->
  get_reg S64 RSP t = get_reg S64 RSP s.
Proof.
  intros cx L E F [Home [Root [_ Class]]].
  pose proof (home_cases _ _ _ Home) as Loc.
  unfold rflight_store, rstore_key. rewrite run_check_app.
  destruct l as [r|off|]; [| |contradiction].
  - rewrite Loc, Class.
    set (u := set_reg S64 (home_register r) (get_reg S64 RAX s) s).
    assert (Move : run_check hs
        [ins "mov" (class_suffix false) [reg "rax"; reg (hreg_at r false)]] s = Some (None,u)).
    { destruct r; reflexivity. }
    assert (BP : regs u RBP = regs s RBP) by (destruct r; reflexivity).
    pose proof (frame_placed_preserved cx s u F BP eq_refl) as U.
    rewrite Move, (slot_store_word _ _ _ _ "rcx" RCX _ L E U Root eq_refl).
    intro Save. injection Save as <-. destruct r; reflexivity.
  - destruct Loc as [Reg Slot]. rewrite Reg.
    rewrite (slot_store_word _ _ _ _ "rax" RAX _ L E F Slot eq_refl).
    set (u := set_bytes _ _).
    pose proof (frame_placed_preserved cx s u F eq_refl eq_refl) as U.
    rewrite (slot_store_word _ _ _ _ "rcx" RCX _ L E U Root eq_refl).
    intro Save. injection Save as <-. reflexivity.
Qed.

Definition cas_return_lines rc d :=
  ins "add" "q" [imm sixteen; reg "rsp"] ::
  ins "mov" "q" [reg "rdx"; reg "rcx"] :: rflight_store rc d.

Lemma cas_return rt hs rc ret d l root sp :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx ret ->
  pointer_destination rc d l root ->
  get_reg S64 RSP ret = sp - 16 -> 0 <= sp < size_modulus S64 ->
  exists t, run_flow rt hs (cas_return_lines rc d) ret = Some (None,t,[]) /\
    allocated_load_result rc ret t d l root (get_reg S64 RAX ret) (get_reg S64 RDX ret) /\
    get_reg S64 RSP t = sp.
Proof.
  intros cx L E F Dest SP Range.
  set (p := get_reg S64 RSP ret).
  set (u := set_flags (hs O) (binary_flags BAdd S64 p 16)
              (set_reg S64 RSP (wrap S64 (p + 16)) ret)).
  set (v := set_reg S64 RCX (get_reg S64 RDX ret) u).
  pose proof (frame_placed_preserved cx ret v F eq_refl eq_refl) as V.
  destruct (allocated_flight_store rc v d l root (fun j => hs (S (S j))) L E V Dest)
    as [t [Save Result]].
  exists t. split; [apply checked_flow; exact Save|]. split.
  - assert (C : get_reg S64 RCX v = get_reg S64 RDX ret).
    { unfold v. rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range. }
    rewrite C in Result.
    refine (allocated_load_result_kept _ ret v _ _ _ _ _ _ eq_refl eq_refl eq_refl _ Result).
    intro r. destruct r; reflexivity.
  - rewrite (flight_stack _ _ _ _ _ _ _ L E V Dest Save).
    unfold v, u, p. rewrite get_set_reg_other by discriminate.
    rewrite get_reg_set_flags, get_set_reg_same, wrap_wrap, SP by reflexivity.
    replace (sp - 16 + 16) with sp by lia. now apply wrap_small.
Qed.

(** The trace records exactly one call. The continuation needs the
    frame and the stack pointer back. It imposes no conditions on
    the old contents of the argument registers. *)
Theorem allocated_pointer_cas rt hs rc s a base origin thread e ea el n na nl d l root :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  origin_layout cx -> call_origin rt cx origin -> cas_space cx s ->
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base -> thread_slot cx s thread ->
  allocated_source rc s e ea el -> allocated_source rc s n na nl ->
  pointer_destination rc d l root ->
  exists call, cas_entry cx a base origin thread ea el na nl call /\
    cas_saved cx s origin na nl call /\
    forall ret, call_helper rt cas_symbol call = Some ret ->
      frame_placed cx ret -> get_reg S64 RSP ret = get_reg S64 RSP call ->
      exists t, run_flow rt hs (rraw_cas rc CasP P d e n) s =
                  Some (None,t,[(cas_symbol,call)]) /\
        allocated_load_result rc ret t d l root (get_reg S64 RAX ret) (get_reg S64 RDX ret) /\
        get_reg S64 RSP t = get_reg S64 RSP s.
Proof.
  intros cx L E F O C Space A B T X Y D.
  destruct (cas_setup rt hs rc s a base origin thread e ea el n na nl L E F O C Space A B T X Y)
    as [call [Run [Args Keep]]].
  exists call. split; [exact Args|]. split; [exact Keep|].
  intros ret Return Frame Stack.
  set (start := cas_setup_lines rc e n).
  set (invoke := [ins0 "call" [plt cas_symbol]]).
  destruct Keep as [_ [_ [SP _]]]. rewrite SP in Stack.
  destruct (cas_return rt (advance (advance hs start) invoke) rc ret d l root _
    L E Frame D Stack (get_reg_range S64 RSP s)) as [t [Save Result]].
  exists t. split; [|exact Result].
  assert (Code : rraw_cas rc CasP P d e n = start ++ invoke ++ cas_return_lines rc d).
  { unfold start, cas_setup_lines, cas_moves, cas_operands, cas_stack_lines, invoke,
      cas_return_lines, cas_symbol. cbn [rraw_cas]. rewrite <- !app_assoc. reflexivity. }
  rewrite Code.
  eapply flow_continue with (events := []) (more := [(cas_symbol,call)]); [exact Run|].
  eapply flow_continue with (events := [(cas_symbol,call)]) (more := []);
    [apply helper_call; exact Return|exact Save].
Qed.
