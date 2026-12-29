(** The caller can take the address of an argument or ask a helper
    to advance the list. Both operations start by loading a pointer's
    address and its [[lower]] into two registers. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditEffect Amd64File Located LocatedAllocation SelectRep SelectFile SelectFragment
  Amd64AllocatedHome SelectMoves SelectSpill SelectCarry Gimso SelectDriver SelectAccessSetup
  SelectRootedReload SelectLoadForm SelectLoad SelectFlightInputs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Moves.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma pair x s st u n addr cap off src :
  let rc := context x in let pm := allocated_placement (fn x) (lowered x) rc in
  let v := set_reg S64 RAX addr u in let lw := contents s u off in
  within c s -> body pm rc s st u -> frame_slots pm rc s u ->
  kept x n = true -> temp x n P = true -> locate rc (Tmp n) = Some src ->
  slot (rc_cx rc) (KLower (KTmp n)) = Some off -> read_temp pm st n P = Some (WPtr (mkPtr addr cap)) ->
  pm_lower pm n = HSlot off /\ wrap S64 addr = addr /\
  moves a c lo l u (rload rc (Tmp n) L "a") v /\
  moves a c lo l v (rlower_load rc (Tmp n) "rcx") (set_reg S64 RCX lw v).
Proof.
  intros rc pm v lw Bounds Body Slots Kept Kind Loc Slot Read.
  assert (Lower : pm_lower pm n = HSlot off).
  { unfold pm. cbn [allocated_placement pm_lower]. unfold lower_home,kept in *. now rewrite Kept,Slot. }
  pose proof (temp_member _ _ _ Kind) as Member. pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
  destruct (flight_bits x c s u st Bounds Body Slots (lc_mem l) n P src Kept Kind Loc) as [Access Bits].
  unfold read_temp in Read. destruct (st (pm_home pm n)) as [[z| |]| |] eqn:Cell; try discriminate.
  destruct (st (pm_lower pm n)); try discriminate. injection Read as -> _.
  change (encodes (st (pm_home pm n)) (read_input S64 src u)) in Bits. rewrite Cell in Bits.
  change (read_input S64 src u = addr) in Bits. subst addr. split; [exact Lower|]. split; [apply input_range|]. split.
  - cbn [rload class_half]. unfold locate in Loc. destruct (nm_find n (rc_reg rc)) as [r|] eqn:Reg.
    + injection Loc as <-. pose proof (to_scratch a c lo l u false r) as Move.
      cbn [width] in Move. rewrite wrap_small in Move by apply get_reg_range. exact Move.
    + unfold with_slot. destruct (slot _ _) as [e|]; [|discriminate]. injection Loc as <-.
      destruct Access as [entry A]. exact (read_slot a c lo l rc entry e false "rax" "eax" RAX u A eq_refl eq_refl).
  - pose proof (Slots n P off Member (or_intror (conj eq_refl (eq_sym Lower)))) as Ok.
    unfold rlower_load,lower_load,slot_load,with_slot. rewrite Slot.
    pose proof (reload a c lo l s Bounds rc v off false "rcx" "ecx" RCX
      (slot_still _ _ u v _ eq_refl Ok) BP eq_refl eq_refl) as Move.
    cbn [width] in Move. rewrite wrap_small in Move by apply read_at_range. exact Move.
Qed.

Definition shifted u addr lw off h :=
  let v := set_reg S64 RDX (wrap S64 off) (set_reg S64 RCX lw (set_reg S64 RAX addr u)) in
  set_flags h (binary_flags BAdd S64 addr (wrap S64 off)) (set_reg S64 RAX (wrap S64 (addr+off)) v).

Lemma shift rc u addr lw off : wrap S64 addr = addr ->
  trace a c lo l (rload rc (Const off) L "d" ++ [ins "add" "q" [reg "rdx"; reg "rax"]])
    (set_reg S64 RCX lw (set_reg S64 RAX addr u)) (fun t => exists h, t = shifted u addr lw off h).
Proof.
  intro Range. eapply trace_prefix; [exact (constant a c lo l _ off false "rdx" "edx" RDX eq_refl eq_refl)|].
  split.
  - exists (Basic (Ordinary (IBinary BAdd S64 (SReg RDX) RAX))). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intros h pc. exists (shifted u addr lw off h). split; [|now exists h].
    set (v := set_reg S64 RDX (wrap S64 off) (set_reg S64 RCX lw (set_reg S64 RAX addr u))).
    change (Some (Go (S pc),set_flags h (binary_flags BAdd S64 (get_reg S64 RAX v) (get_reg S64 RDX v))
      (set_reg S64 RAX (wrap S64 (get_reg S64 RAX v + get_reg S64 RDX v)) v)) = Some (Go (S pc),shifted u addr lw off h)).
    unfold v. rewrite !get_set_reg_other by discriminate. rewrite !get_set_reg_same by reflexivity.
    now rewrite Range,wrap_wrap,wrap_add_r.
Qed.

(** The helper takes the list pointer first. The last two arguments
    give the size and alignment before the helper raises the alignment
    to at least one word. *)
Definition arguments u addr lw n :=
  set_reg S64 RCX n (set_reg S64 RDX n (set_reg S64 RSI lw (set_reg S64 RDI addr
    (set_reg S64 RCX lw (set_reg S64 RAX addr u))))).

Definition setup n := [ins "mov" "q" [reg "rax";reg "rdi"]; ins "mov" "q" [reg "rcx";reg "rsi"];
  ins "mov" "l" [imm n;reg "edx"]; ins "mov" "l" [imm n;reg "ecx"]].

Lemma pass u addr lw n : wrap S64 addr = addr -> wrap S64 lw = lw -> 0 <= n < two32 ->
  trace a c lo l (setup n) (set_reg S64 RCX lw (set_reg S64 RAX addr u)) (eq (arguments u addr lw n)).
Proof.
  intros Addr Low Size. set (v := set_reg S64 RCX lw (set_reg S64 RAX addr u)).
  set (t := set_reg S64 RDI addr v).
  assert (A : moves a c lo l v [ins "mov" "q" [reg "rax";reg "rdi"]] t).
  { eapply decoded_move with (i:=IMov S64 (SReg RAX) RDI); [auto|reflexivity|intros; discriminate|].
    intro h. change (Amd64Step.Next (set_reg S64 RDI (get_reg S64 RAX v) v) = Amd64Step.Next t).
    unfold t,v. rewrite get_set_reg_other by discriminate. now rewrite get_set_reg_same,Addr by reflexivity. }
  assert (B : moves a c lo l t [ins "mov" "q" [reg "rcx";reg "rsi"]] (set_reg S64 RSI lw t)).
  { eapply decoded_move with (i:=IMov S64 (SReg RCX) RSI); [auto|reflexivity|intros; discriminate|].
    intro h. change (Amd64Step.Next (set_reg S64 RSI (get_reg S64 RCX t) t) = Amd64Step.Next (set_reg S64 RSI lw t)).
    unfold t,v. rewrite get_set_reg_other by discriminate. now rewrite get_set_reg_same,Low by reflexivity. }
  unfold setup. eapply (trace_prefix _ _ _ _ _ _ _ _ _ A).
  eapply (trace_prefix _ _ _ _ _ _ _ _ _ B).
  eapply (trace_prefix _ _ _ _ _ _ _ _ _ (small_constant a c lo l _ n "edx" RDX Size eq_refl)).
  eapply trace_move; [exact (small_constant a c lo l _ n "ecx" RCX Size eq_refl)|reflexivity].
Qed.
End Moves.
