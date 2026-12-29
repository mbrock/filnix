(** To check a pointer, the processor needs both the address it will
    use and the start of the object. It puts the address in RAX and
    the [[lower]] bound in RCX. In a [[flight]] it can add an offset
    as it copies the address, without saving a second pointer. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines Amd64EmitStack Amd64FlightAdd
  Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt Amd64File Located LocatedAllocation Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectLet Amd64Checks Amd64EmitEffective SelectDriver.
From Backend Require RegsProof.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition address_lines rc p (delta : option (bool * value)) := match delta with
  | None => rload rc (Tmp p) L "a"
  | Some (sub,d) => rflight_addr_into rc (if sub then Sub else Add) [FAddress (Tmp p); FValue d] None "rax"
  end.

Definition offset_at rc u delta amount := match delta with
  | None => amount = 0
  | Some (Const n) => amount = n /\ exists iv, integer_immediate false n = Some iv
  | Some (Tmp d) => exists r, nm_find d (rc_reg rc) = Some r /\ amount = get_reg S64 (home_register r) u
  | Some (Global _) => False end.

Section Setup.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

(** When a later access reuses an earlier [[check]], the processor
    adds the displacement directly to the pointer in its register.
    The effective address instruction never reads the object. *)
Lemma displaced_move u src iv : fits_signed S32 iv = true ->
  moves a c lo l u [ins "lea" "q" [Layout.mem iv (hreg64 src);reg "rax"]]
    (set_reg S64 RAX (raw_address (get_reg S64 (home_register src) u) iv) u).
Proof.
  intro Fits. set (addr := mkAddress (home_register src) iv).
  assert (Decode : audit_decode (ins "lea" "q" [Layout.mem iv (hreg64 src);reg "rax"]) = Some (Lea addr RAX)).
  { unfold addr. destruct src; lazy -[fits_signed]; now rewrite Fits. }
  eexists _,_,_. split; [reflexivity|]. split.
  - exists (Basic (Lea addr RAX)). split.
    + unfold file_decode. cbn [local_call extra_decode helper_form]. exact (f_equal (option_map Basic) Decode).
    + intros q n r T. rewrite file_attempted_basic in T. discriminate.
  - intros h pc. unfold file_step. cbn [local_call extra_decode helper_form is_ret].
    rewrite (audit_decode_sound rt h _ _ _ Decode). reflexivity.
Qed.

(** With zero displacement the allocator emits a move. Otherwise
    the effective address instruction adds a signed immediate or the
    full contents of an index register. Neither form reads memory. *)
Lemma address_move rc u p src delta amount :
  nm_find p (rc_reg rc) = Some src -> offset_at rc u delta amount ->
  let x := get_reg S64 (home_register src) u in
  moves a c lo l u (address_lines rc p (option_map (fun z => (false,z)) delta)) (set_reg S64 RAX (raw_address x amount) u).
Proof.
  intros Reg Imm x.
  assert (Copy : moves a c lo l u [ins "mov" "q" [reg (hreg64 src);reg "rax"]]
    (set_reg S64 RAX (wrap S64 x) u)) by exact (to_scratch a c lo l u false src).
  destruct delta as [[d|num|]|]; cbn [option_map] in *; cbn [offset_at] in Imm; try contradiction.
  3: { subst amount. cbn [address_lines rload class_half]. rewrite Reg. unfold raw_address. now rewrite Z.add_0_r. }
  { destruct Imm as (r & Index & ->). cbn [address_lines rflight_addr_into flight_arg_val radd_into].
    assert (NotA : forall h, String.eqb (hreg64 h) "rax" = false) by (intros []; reflexivity).
    rewrite Reg,Index,!NotA. set (addr := mkAddress (home_register src) 0).
    assert (Decode : audit_decode (Ins "lea" (Some (class_suffix false))
      [mem_index 0 (hreg64 src) (hreg64 r);reg "rax"]) = Some (IndexedLea addr (home_register r) RAX)).
    { pose proof (home_spelling src) as X. pose proof (home_spelling r) as Y. unfold spells in X,Y.
      unfold addr. lazy -[register gpr_eqb hreg64 home_register]. now rewrite X,Y,index_ok. }
    do 3 eexists. split; [reflexivity|]. split.
    - exists (Basic (IndexedLea addr (home_register r) RAX)). split.
      + unfold file_decode. cbn [local_call extra_decode helper_form]. now rewrite Decode.
      + intros q n r' T. rewrite file_attempted_basic in T. discriminate.
    - intros h pc. unfold file_step. cbn [local_call extra_decode helper_form is_ret].
      rewrite (audit_decode_sound rt h _ _ _ Decode). cbn [audit_step].
      unfold indexed_target,effective_address,addr. rewrite Z.add_0_r. unfold get_reg. now rewrite wrap_wrap. }
  destruct Imm as [-> [iv Imm]].
  assert (Sum : wrap S64 (x + iv) = raw_address x num) by exact (RegsProof.imm32_add_mod_sound false x _ _ Imm).
  rewrite <- Sum. cbn [address_lines rflight_addr_into flight_arg_val radd_into].
  rewrite Reg,Imm. destruct (Z.eqb_spec iv 0) as [->|NZ].
  - cbn [rload_into]. rewrite Reg,Z.add_0_r. now destruct src.
  - assert (NotA : String.eqb (hreg64 src) "rax" = false) by (destruct src; reflexivity).
    rewrite NotA. assert (Fits : fits_signed S32 iv = true).
    { unfold integer_immediate in Imm. destruct ((_ <=? _) && (_ <=? _)) eqn:B; [|discriminate].
      apply fits_signed_iff. change (- two31 <= iv < two31). injection Imm as <-.
      rewrite andb_true_iff, !Z.leb_le in B. lia. }
    exact (displaced_move u src iv Fits).
Qed.

(** The function saves the start of the object on the stack. To read
    it back, we show that the slot lies inside the stack space the
    caller made available. *)
Lemma lower_move entry rc p off u : slot (rc_cx rc) (KLower (KTmp p)) = Some off ->
  slot_access rc c entry (lc_mem l) u off S64 Read ->
  moves a c lo l u (rlower_load rc (Tmp p) "rcx")
    (set_reg S64 RCX (read_at S64 (bytes u) (get_reg S64 RBP u - off)) u).
Proof.
  intros Slot [[_ Ok] [_ [Addr [Access Own]]]]. unfold rlower_load, lower_load, slot_load, with_slot. rewrite Slot.
  eapply decoded_move with (i:=ILoad S64 (mkAddress RBP (-off)) RCX); [auto| | |].
  - apply decode_stack_load; [exact (slot_disp _ _ _ _ Ok)|reflexivity].
  - intros q n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. now injection Touch as <- <- <-.
  - intro h. cbn [Amd64Step.step]. now rewrite Addr,Access.
Qed.

(** Both address calculations and pointer stores can load a word
    from a register, a slot or a constant without a call. *)
Lemma word_load_stays (mode : routing a) rc v dst : stays_on mode (rload rc v L dst).
Proof.
  intros x Member u. destruct v as [n|z|g]; cbn [rload class_half] in Member.
    - destruct (nm_find n _) as [r|]; unfold with_slot in Member;
        try match type of Member with context [slot ?cx ?k] => destruct (slot cx k) end;
        destruct Member as [<-|[]]; apply ordinary_here; discriminate.
    - unfold load_const_reg in Member. cbn zeta in Member.
      repeat match type of Member with context [if ?b then _ else _] => destruct b end;
        destruct Member as [<-|[]]; apply ordinary_here; discriminate.
    - destruct Member as [<-|[]]. apply ordinary_here. discriminate.
Qed.

(** A [[flight]] can pick a single address calculation or a sequence
    of loads and additions. None of those instructions makes a call. *)
Lemma address_stays (mode : routing a) rc p delta : stays_on mode (address_lines rc p delta).
Proof.
  pose proof (word_load_stays mode rc) as Load.
  assert (Into : stays_on mode (rload_into rc (Tmp p) false "rax" "eax")).
  { intros x Member u. unfold rload_into,with_slot in Member. destruct (nm_find p _) as [r|].
    - destruct (_ && _)%bool; [contradiction|]. destruct Member as [<-|[]]. apply ordinary_here. discriminate.
    - destruct (slot _ _); destruct Member as [<-|[]]; apply ordinary_here; discriminate. }
  destruct delta as [[[] [n|z|g]]|]; [..|apply Load].
  all: cbn [address_lines rflight_addr_into flight_arg_val rsub_into radd_into ralu_comm_into andb];
    intros x Member u; repeat match type of Member with
    | In _ (_ ++ _) => apply in_app_iff in Member as [Member|Member]
    | In _ (rload _ _ _ _) => exact (Load _ _ x Member u)
    | In _ (rload_into _ _ _ _ _) => exact (Into x Member u)
    | In _ [_] => destruct Member as [<-|[]]; apply ordinary_here; discriminate
    | context [match ?y with Some _ => _ | None => _ end] => destruct y
    | context [if ?b then _ else _] => destruct b
    end.
Qed.

(** The lower bound comes from a slot or an immediate operand, so
    loading it never calls another file. *)
Lemma lower_stays (mode : routing a) rc v dst : stays_on mode (rlower_load rc v dst).
Proof.
  intros x Member u. unfold rlower_load,lower_load,slot_load,with_slot in Member.
  destruct v; try match type of Member with context [slot ?cx ?k] => destruct (slot cx k) end;
    destruct Member as [<-|[]]; apply ordinary_here; discriminate.
Qed.

(** The first two instructions only fill scratch registers. The
    located program can therefore stay at its original pointer use
    until the check chooses between the payload and the reporter. *)
Lemma setup_segment_by {result : FileCall.exit_contract} entry rc p base delta amount off u (mode : routing a) ge cut rep pc tail next :
  moves a c lo l u (address_lines rc p delta) (set_reg S64 RAX (raw_address base amount) u) ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some off -> slot_access rc c entry (lc_mem l) u off S64 Read ->
  let lines := address_lines rc p delta ++ rlower_load rc (Tmp p) "rcx" ++ tail in
  let x := raw_address base amount in
  let lw := read_at S64 (bytes u) (get_reg S64 RBP u - off) in
  let v := set_reg S64 RCX lw (set_reg S64 RAX x u) in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  lreachable ge lo l next -> placed_at code pc lines -> tail <> [] ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cut j = false) ->
  (List.length lines = S (S (List.length tail)) -> placed_at code (S (S pc)) tail ->
    get_reg S64 RAX v = x -> get_reg S64 RCX v = lw ->
    (reaches mode c pc u -> reaches mode c (S (S pc)) v) -> run false next (S (S pc)) v) ->
  run false l pc u.
Proof.
  intros Move Slot Access lines x lw v run Path Here Nonempty Inside Next.
  set (mid := set_reg S64 RAX x u).
  assert (BP : get_reg S64 RBP mid = get_reg S64 RBP u) by reflexivity.
  pose proof (slot_access_after _ _ _ _ _ mid _ _ _ Access eq_refl eq_refl BP) as Later.
  destruct Move as (op & suf & args & A & Permit & First).
  destruct (lower_move _ _ _ _ _ Slot Later) as (op' & suf' & args' & B & Allow & Second).
  pose proof (address_stays mode rc p delta) as Addr. rewrite A in Addr.
  pose proof (lower_stays mode rc (Tmp p) "rcx") as Lower. rewrite B in Lower.
  specialize (Addr _ (or_introl eq_refl) u). specialize (Lower _ (or_introl eq_refl) mid).
  unfold lines in Here,Next,Inside. rewrite A,B in Here,Next,Inside. cbn [app] in Here,Inside.
  assert (Pos : (0 < List.length tail)%nat) by (destruct tail; [contradiction|cbn; lia]).
  cbn [List.length] in Inside.
  assert (One : cut (S pc) = false) by (apply Inside; lia).
  assert (Two : cut (S (S pc)) = false) by (apply Inside; lia).
  destruct (placed_tail _ _ _ _ Here) as [At Rest]. destruct (placed_tail _ _ _ _ Rest) as [At' Tail].
  eapply routed_line; [exact At|exact Addr|exact Permit|]. intro h. rewrite First. exists l. split; [apply rt_refl|].
  rewrite One. eapply routed_line; [exact At'|exact Lower|exact Allow|]. intro h'. rewrite Second.
  exists next. split; [exact Path|]. rewrite Two. apply Next; [reflexivity|exact Tail| | |].
  - unfold v. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by easy.
    unfold x, raw_address. apply wrap_wrap.
  - unfold v. rewrite get_set_reg_same by easy. apply wrap_small,read_at_range.
  - intro Reach. eapply reach_step; [|exact At'|exact Lower|exact (Second h' (S pc))].
    eapply reach_step; [exact Reach|exact At|exact Addr|exact (First h pc)].
Qed.
End Setup.

(** A guard can clobber RDX and the flags. No allocated home or
    saved register uses RDX, and all the frame bytes remain intact. *)
Lemma checked_body pm rc s st u v : check_keeps u v -> body pm rc s st u -> body pm rc s st v.
Proof.
  intros [Bytes [_ Reg]] [Homes (BP & SP & Thread & Saved & Words)].
  assert (Same : forall r, r <> RDX -> get_reg S64 r v = get_reg S64 r u).
  { intros r Ne. unfold get_reg. now rewrite Reg. }
  constructor.
  - intros n k h InT Occ. specialize (Homes _ _ _ InT Occ). destruct h as [r|d|]; [| |exact I].
    + rewrite Same; [exact Homes|destruct r; discriminate].
    + unfold contents. rewrite Bytes. exact Homes.
  - unfold frame, stack. rewrite !Same by discriminate. split; [exact BP|]. split; [exact SP|].
    split; [exact Thread|]. split.
    + intros r CS Miss. rewrite Same; [now apply Saved|destruct r; discriminate].
    + intros addr x Word. rewrite Bytes. now apply Words.
Qed.

(** For one file every step follows the file schedule. *)
Definition setup_segment {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) c lo l {result : FileCall.exit_contract} entry rc p base delta amount off u hs :=
  @setup_segment_by OutsideStep rt code a c lo l result entry rc p base delta amount off u (FileRun a hs).
