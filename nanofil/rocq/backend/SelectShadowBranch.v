(** When a program reads a pointer from memory, it needs to know
    where the pointed-to object begins. If the containing object has
    no [[aux]] array, the processor clears the [[lower]] bound. Otherwise
    it reads either a direct lower or a tagged pointer to a [[box]]. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64File Amd64NativeHeap Amd64Checks
  Amd64Guarded Amd64ProcedureFlow Amd64AuditGuardArrival Amd64Aux Amd64Shadow Amd64ShadowRead
  Amd64Labels Located SelectRep SelectFile SelectGuard SelectRoutes SelectShadowLine Gimso SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Branch.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (hs : nat -> nat -> havoc) (ge : genv) (cut : nat -> bool)
  (rep : function_call -> lconfig -> nat -> machine -> Prop).
Context {result : FileCall.exit_contract}.
Let run := segment FileCall.owned result a hs ge lo cut rep c.

Lemma aux_segment pc s base :
  get_reg S64 RCX s = base -> 16 <= base < 2^48 -> accessible S64 (base-8) s = true ->
  (forall u, bytes u = bytes s -> mapped u = mapped s -> FileCall.owned c (lc_mem l) u (base-8) 8 Read) ->
  placed_at code pc aux_of_lower -> cut (S pc) = false -> cut (S (S pc)) = false ->
  (forall t, shadow_keeps s t -> get_reg S64 RDX t = aux_address (bytes s) base ->
    flags t ZF = (aux_address (bytes s) base =? 0) -> run (cut (S (S (S pc)))) l (S (S (S pc))) t) ->
  run false l pc s.
Proof.
  intros C Range Map Own Here One Two Done.
  assert (Addr : forall u, get_reg S64 RCX u = base -> effective_address (mkAddress RCX (-8)) u = base-8).
  { intros u B. unfold effective_address. cbn [address_base address_displacement].
    rewrite B,wrap_small; [ring|change (0 <= base + -8 < 2^64); lia]. }
  eapply (check_tree a c lo l hs ge cut rep s aux_of_lower pc s Here).
  - repeat constructor.
  - repeat apply Forall_cons; [intros rt' h u; reflexivity..|constructor].
  - unfold aux_of_lower. repeat apply Forall_cons; try apply Forall_nil.
    + eapply (decoded_guard a c lo l s _ (Ordinary (ILoad S64 (mkAddress RCX (-8)) RDX))); try reflexivity.
      * intros u [B [M E]] p n r Touch. injection Touch as <- <- <-.
        rewrite Addr by congruence. left. now apply Own.
      * intros u State h dst t Step. cbn [audit_step Amd64Step.step] in Step.
        match type of Step with context [if ?b then _ else _] => destruct b end;
          [injection Step as _ <-; exact State|discriminate].
    + eapply (decoded_guard a c lo l s _ (Ordinary (IMov S64 (SImm aux_pointer_mask) RSI))); try reflexivity.
      * intros. discriminate.
      * intros u State h dst t Step. injection Step as _ <-. exact State.
    + eapply (decoded_guard a c lo l s _ (Ordinary (IBinary BAnd S64 (SReg RSI) RDX))); try reflexivity.
      * intros. discriminate.
      * intros u State h dst t Step. injection Step as _ <-. exact State.
  - repeat split.
  - cbn [aux_of_lower List.length]. intros j H. assert (j = S pc \/ j = S (S pc)) as [->| ->] by lia; assumption.
  - intro f. destruct (aux_of_lower_correct rt f s base C Range Map) as (t & Flow & D & Z & Keep).
    assert (Load : check_step (f O) (ins "mov" "q" [mem (-8) "rcx";reg "rdx"]) s =
      Some (None,set_reg S64 RDX (read_at S64 (bytes s) (base-8)) s)).
    { change (match step (f O) (ILoad S64 (mkAddress RCX (-8)) RDX) s with
      | Next t => Some (@None string,t) | _ => None end =
      Some (None,set_reg S64 RDX (read_at S64 (bytes s) (base-8)) s)).
      cbn [step]. now rewrite Addr,Map by assumption. }
    exists None,t,(S (S (S pc))). split.
    + assert (Exec : exists u, run_check f aux_of_lower s = Some (None,u)).
      { unfold aux_of_lower. cbn [run_check]. rewrite Load. eexists. reflexivity. }
      destruct Exec as [u E]. rewrite (checked_flow rt _ _ _ _ E) in Flow. now injection Flow as ->.
    + split; [cbn [resume_pc aux_of_lower List.length]; f_equal; lia|]. intros _. now apply Done.
Qed.

(** A taken branch resumes just after the matching label. Falling
    through the same label takes one more step in the file. *)
Lemma zero_branch_by (mode : routing a) pc s name dst :
  let run := run_by mode FileCall.owned result ge lo cut rep c in
  nth_error code pc = Some (ins0 "jz" [sym name]) -> label_pc code name = Some dst ->
  (let j := if flags s ZF then dst else S pc in run (cut j) l j s) -> run false l pc s.
Proof.
  intros routed At Label Next. eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
  - exists (Basic (Jump (Some CondE) name)). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. assert (Step : file_step a h pc (ins0 "jz" [sym name]) s =
      Some (Go (if flags s ZF then dst else S pc),s)).
    { change (option_map (fun j => (Go j,s)) (resume_pc code (S pc)
        (if flags s ZF then Some name else None)) = Some (Go (if flags s ZF then dst else S pc),s)).
      destruct (flags s ZF); [unfold resume_pc; now rewrite Label|reflexivity]. }
    unfold ins0 in Step. rewrite Step. exists l. split; [apply rt_refl|exact Next].
Qed.

Lemma zero_branch pc s name dst :
  nth_error code pc = Some (ins0 "jz" [sym name]) -> label_pc code name = Some dst ->
  (let j := if flags s ZF then dst else S pc in run (cut j) l j s) -> run false l pc s.
Proof. exact (zero_branch_by (FileRun a hs) pc s name dst). Qed.

(** Both the cursor and the ordinary load clear the tag and read the
    second word. The cursor uses the heap after the IR step because
    its helper has already advanced the argument list. *)
Lemma read_box_by (mode : routing a) pc s r name tag lw next :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  ((r = RSI /\ name = "rsi") \/ (r = RCX /\ name = "rcx")) ->
  nth_error code pc = Some (ins "and" "q" [imm (-2);reg name]) ->
  nth_error code (S pc) = Some (ins "mov" "q" [mem 8 name;reg name]) ->
  cut (S pc) = false -> (l = next \/ lstep ge lo l next) -> get_reg S64 r s = tag ->
  (tag mod 2 =? 0) = false -> entry_lower s tag lw ->
  (forall u, bytes u = bytes s -> mapped u = mapped s -> FileCall.owned c (lc_mem next) u (tag-1+8) 8 Read) ->
  (forall t, bytes t = bytes s -> mapped t = mapped s -> (forall g, g <> r -> regs t g = regs s g) ->
    get_reg S64 r t = lw -> run (cut (S (S pc))) l (S (S pc)) t) -> run false l pc s.
Proof.
  intros routed Reg Mask Load Open Step Value Odd Entry Own Done. unfold entry_lower in Entry. rewrite Odd in Entry.
  destruct Entry as (Range & Access & ->). eapply routed_line; [exact Mask|apply ordinary_here; discriminate| |].
  - exists (Basic (Ordinary (IBinary BAnd S64 (SImm (-2)) r))). split; [destruct Reg as [[-> ->]|[-> ->]]; reflexivity|].
    intros p n need Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. set (u := set_flags h (binary_flags BAnd S64 (get_reg S64 r s) (wrap S64 (-2)))
      (set_reg S64 r (Z.land (get_reg S64 r s) (wrap S64 (-2))) s)).
    assert (Exec : file_step a h pc (ins "and" "q" [imm (-2);reg name]) s = Some (Go (S pc),u)).
    { unfold u. destruct Reg as [[-> ->]|[-> ->]]; reflexivity. }
    unfold ins in Exec. rewrite Exec. exists l. split; [apply rt_refl|]. rewrite Open.
    assert (At : effective_address (mkAddress r 8) u = tag-1+8).
    { unfold effective_address. cbn [address_base address_displacement]. unfold u.
      rewrite get_reg_set_flags,get_set_reg_same,Value,clear_tag,wrap_add_l,wrap_small by
        (try reflexivity; try assumption; rewrite <- Value; apply get_reg_range). reflexivity. }
    set (t := set_reg S64 r (read_at S64 (bytes s) (tag-1+8)) u).
    assert (Move : forall h', file_step a h' (S pc) (ins "mov" "q" [mem 8 name;reg name]) u = Some (Go (S (S pc)),t)).
    { intro h'. unfold file_step,ins. cbn [local_call extra_decode helper_form is_ret].
      assert (Decode : audit_decode (Ins "mov" (Some "q") [mem 8 name;reg name]) =
        Some (Ordinary (ILoad S64 (mkAddress r 8) r))) by (destruct Reg as [[-> ->]|[-> ->]]; reflexivity).
      rewrite (audit_decode_sound rt h' _ _ u Decode). cbn [audit_step Amd64Step.step]. rewrite At.
      change (accessible S64 (tag-1+8) u = true) in Access. now rewrite Access. }
    unfold ins in Move. apply as_tree. eapply SelectRun.local_step; [exact Load| |apply (ordinary_here mode); discriminate| | |].
    + destruct Step as [<-|Step]; [left|right; exists next; split; [exact Step|]];
        exists (Basic (Ordinary (ILoad S64 (mkAddress r 8) r)));
        (split; [destruct Reg as [[-> ->]|[-> ->]]; reflexivity|]); intros p n need Touch;
        rewrite file_attempted_basic in Touch; injection Touch as <- <- <-; rewrite At; left; now apply Own.
    + intros tick j v _. rewrite Move. intros [= <- <-]. exists l. split; [apply rt_refl|].
      apply as_tree. apply Done; try reflexivity.
      * intros g Ne. unfold t,u. now rewrite regs_set_reg_other,regs_set_flags,regs_set_reg_other.
      * unfold t. now rewrite get_set_reg_same,wrap_small by (try reflexivity; apply read_at_range).
    + intros tick why v _. rewrite Move. discriminate.
    + intros tick _. rewrite Move. eauto.
Qed.

Definition read_box := read_box_by (FileRun a hs).

(** Both paths reach the address load with the lower in RSI.
    The direct path skips the box read because the entry is even. *)
Lemma shadow_segment cx b index pc s base x lw :
  let aux := aux_address (bytes s) base in
  let slot := aux + (x-base) in
  let lines := pointer_load_effect cx b index AuxRead ++ pointer_load_effect cx b index LowerResolve in
  unique_labels code = true -> placed_at code pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cut j = false) ->
  get_reg S64 RAX s = x -> get_reg S64 RCX s = base -> 16 <= base < 2^48 ->
  shadow_at s base x lw -> (aux <> 0 -> let tag := read_at S64 (bytes s) slot in
    (tag mod 2 =? 0) = false -> forall u, bytes u = bytes s -> mapped u = mapped s ->
    FileCall.owned c (lc_mem l) u (tag-1+8) 8 Read) ->
  (forall u, bytes u = bytes s -> mapped u = mapped s -> FileCall.owned c (lc_mem l) u (base-8) 8 Read) ->
  (forall u, aux <> 0 -> bytes u = bytes s -> mapped u = mapped s -> FileCall.owned c (lc_mem l) u slot 8 Read) ->
  (forall t, shadow_keeps s t -> get_reg S64 RSI t = lw ->
    run (cut (pc + List.length lines)%nat) l (pc + List.length lines)%nat t) -> run false l pc s.
Proof.
  intros aux slot lines Unique Here Open A C Range [Map Entry] Box Header Array Done.
  change (List.length lines) with 15%nat in Open,Done.
  unfold lines in Here. destruct (placed_split _ _ _ _ Here) as [Start Resolve].
  unfold pointer_load_effect in Start. destruct (placed_split _ _ _ _ Start) as [Prefix Tail].
  change (List.length aux_of_lower) with 3%nat in Tail.
  replace (pc+3)%nat with (S (S (S pc))) in Tail by lia.
  destruct (placed_cons _ _ _ _ Tail) as [Jump Offset].
  change (List.length (pointer_load_effect cx b index AuxRead)) with 7%nat in Resolve.
  replace (pc+7)%nat with (S (S (S (S (S (S (S pc))))))) in Resolve by lia.
  unfold pointer_load_effect in Resolve.
  destruct (placed_cons _ _ _ _ Resolve) as [Test Later].
  destruct (placed_cons _ _ _ _ Later) as [Have More].
  apply placed_cons in More as [Mask More]. apply placed_cons in More as [Load More].
  apply placed_cons in More as [JumpEnd More].
  destruct (placed_cons _ _ _ _ More) as [Empty Clear].
  destruct (placed_cons _ _ _ _ Clear) as [Zero Last].
  destruct (placed_cons _ _ _ _ Last) as [End _].
  eapply (aux_segment pc s base C Range Map Header Prefix); [apply Open; lia|apply Open; lia|].
  intros t Keep D Z. rewrite Open by lia. eapply zero_branch; [exact Jump|exact (local_target _ _ _ Unique Empty)|].
  cbn zeta. rewrite Z. fold aux in Entry |- *. destruct (aux =? 0) eqn:Null.
  - rewrite Open by lia. eapply line_rule; [exact Zero| |].
    + exists (Basic (Ordinary (IBinary BXor S32 (SReg RSI) RSI))). split; [reflexivity|].
      intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intro h. set (y := get_reg S32 RSI t).
      set (v := set_flags h (binary_flags BXor S32 y y) (set_reg S32 RSI (Z.lxor y y) t)).
      exists l. split; [apply rt_refl|].
      match goal with |- context [cut ?j] => change (run (cut j) l j v) end.
      rewrite Open by lia. eapply skip_label; [exact End|].
      match goal with |- context [cut ?j] => replace j with (pc+15)%nat by lia end.
      apply Done.
      * eapply shadow_trans; [exact Keep|]. split; [reflexivity|]. split; [reflexivity|].
        intros g _ N. unfold v. now rewrite regs_set_flags,regs_set_reg_other by assumption.
      * unfold v. rewrite Z.lxor_nilpotent,Entry. reflexivity.
  - apply Z.eqb_neq in Null. specialize (Box Null).
    destruct Entry as (Bound & Access & Lower). destruct Keep as (B & M & G).
    rewrite Open by lia. eapply (offset_segment a c lo l hs ge cut rep _ t x base aux);
      [unfold get_reg; rewrite G by discriminate; exact A|unfold get_reg; rewrite G by discriminate; exact C|
       exact D|exact Bound|unfold accessible; now rewrite M| |exact Offset|apply Open; lia|apply Open; lia|].
    + intros u Bytes Mapped. apply Array; congruence.
    + intros u Pres I. rewrite B in I. fold slot in I,Lower. set (tag := read_at S64 (bytes s) slot) in *.
      rewrite Open by lia. eapply line_rule; [exact Test| |].
      * exists (Basic (Ordinary (IBinary BTest S8 (SImm 1) RSI))). split; [reflexivity|].
        intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
      * intro h. set (v := set_flags h (binary_flags BTest S8 (get_reg S8 RSI u) 1) u).
        exists l. split; [apply rt_refl|].
        match goal with |- context [cut ?j] => change (run (cut j) l j v) end.
        rewrite Open by lia. eapply zero_branch; [exact Have|exact (local_target _ _ _ Unique End)|].
        assert (Flag : flags v ZF = (tag mod 2 =? 0)) by exact (test_tag u tag I).
        assert (Stable : shadow_keeps s v) by (eapply shadow_trans; [exact (conj B (conj M G))|exact Pres]).
        cbn zeta. rewrite Flag. destruct (tag mod 2 =? 0) eqn:Odd.
        2: { rewrite Open by lia. refine (read_box _ v RSI "rsi" tag lw l (or_introl (conj eq_refl eq_refl))
               Mask Load ltac:(apply Open; lia) (or_introl eq_refl) I Odd _ _ _).
             - unfold entry_lower,accessible. rewrite (proj1 Stable),(proj1 (proj2 Stable)). exact Lower.
             - intros z ZB ZM. apply (Box Odd); [now rewrite ZB,(proj1 Stable)|now rewrite ZM,(proj1 (proj2 Stable))].
             - intros z ZB ZM ZG Value. rewrite Open by lia. eapply line_rule; [exact JumpEnd| |].
               + match type of JumpEnd with context [sym ?name] => exists (Basic (Amd64AuditDecode.Jump None name)) end.
                 split; [reflexivity|]. intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
               + intro h'. pose proof (local_target _ _ _ Unique End) as Target.
                 match goal with |- context [file_step a h' ?j ?line z] =>
                   match type of Target with label_pc _ ?name = Some ?dst =>
                     assert (GoTo : file_step a h' j line z = Some (Go dst,z)) by
                       (change (option_map (fun k => (Go k,z)) (label_pc code name) = Some (Go dst,z)); now rewrite Target)
                   end end.
                 rewrite GoTo. exists l. split; [apply rt_refl|].
                 match goal with |- context [cut ?j] => replace j with (pc+15)%nat by lia end.
                 apply Done; [|exact Value]. eapply shadow_trans; [exact Stable|]. split; [exact ZB|]. split; [exact ZM|auto]. }
        unfold entry_lower in Lower. rewrite Odd in Lower.
        match goal with |- context [cut ?j] => replace j with (pc+15)%nat by lia end.
        apply Done; [exact Stable|now rewrite Lower].
Qed.
End Branch.
