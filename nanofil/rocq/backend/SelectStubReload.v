(** A [[getter]] may overwrite all the argument registers. The thunk
    reloads each argument from its own frame. It copies the extra
    words to a new packet before it fills the four registers. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout Regs EmitObject EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64EmitStack
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectPacket SelectSpill SelectOutgoing SelectReservation
  Amd64AuditDecodeProof SelectStack SelectWire SelectTransmit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition fetch j r := ins "mov" "q" [Layout.mem (-32 - 8*j) "rbp";reg r].

Fixpoint copies (zs : list Z) j i := match zs with
  | [] => []
  | _::tail => fetch j "rax" :: ins "mov" "q" [reg "rax";Layout.mem (8*i) "rsp"] :: copies tail (j+1) (i+1) end.

Fixpoint loads (rs : list lane) (zs : list Z) j := match rs,zs with
  | r::more,_::tail => fetch j (reg64 (fst r)) :: loads more tail (j+1)
  | _,_ => [] end.

Lemma adapters ws g : Forall (fun w => word_class w = W \/ word_class w = L) ws ->
  forall zs rs j i, List.length ws = List.length zs ->
  let ls := fst (fst (bank_locations (map word_class ws) (map fst rs) 0 i)) in
  adapter_stack (saved_words ws j) ls g = copies (skipn (List.length rs) zs) (j + Z.of_nat (List.length rs)) i /\
  adapter_registers (saved_words ws j) ls g = loads rs zs j.
Proof.
  intro Types. induction Types as [|[k src] ws Kind Types IH]; intros [|z zs] rs j i Len ls; try discriminate.
  - rewrite skipn_nil. destruct rs; reflexivity || now split.
  - injection Len as Len. cbn [word_class] in Kind.
    assert (Int : float_class k = false) by (destruct Kind as [->| ->]; reflexivity).
    assert (Full : is_single k = false) by (destruct Kind as [->| ->]; reflexivity).
    unfold ls. cbn [map word_class bank_locations]. rewrite Int. destruct rs as [|r rs]; cbn [map].
    + specialize (IH zs [] (j+1) (i+1) Len). destruct (bank_locations _ _ _ _) as [[more ns] nx].
      cbn [fst adapter_stack adapter_registers saved_words adapter_load snapshot_load List.length skipn copies loads app] in IH |- *.
      rewrite Full. rewrite !Z.add_0_r in IH |- *. destruct IH as [-> ->]. now split.
    + specialize (IH zs rs (j+1) i Len). destruct (bank_locations _ _ _ _) as [[more ns] nx].
      cbn [fst adapter_stack adapter_registers saved_words List.length skipn loads app] in IH |- *.
      rewrite Full. destruct IH as [-> ->]. rewrite Nat2Z.inj_succ.
      replace (j + Z.succ (Z.of_nat (List.length rs))) with (j+1+Z.of_nat (List.length rs)) by lia. now split.
Qed.

Section Reload.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.

Definition cell v top j z := let p := get_reg S64 RBP v - 32 - 8*j in
  -1 <= j <= stack_slack /\ 0 <= p /\ limit s - stack_slack <= p /\ top <= p /\ p+8 <= stack s /\
  accessible S64 p v = true /\ read_at S64 (bytes v) p = z.

Definition saved v top j zs := forall i z, nth_error zs i = Some z -> cell v top (j + Z.of_nat i) z.

Lemma fetch_word v top j z name r : cell v top j z -> spells name r ->
  moves a c lo l v [fetch j name] (set_reg S64 r z v).
Proof.
  unfold cell. set (p := get_reg S64 RBP v - 32 - 8*j). intros (J & Low & Floor & _ & High & Map & Value) Spell.
  assert (Addr : effective_address (mkAddress RBP (-32-8*j)) v = p).
  { change (wrap S64 (get_reg S64 RBP v + (-32-8*j)) = p).
    replace (get_reg S64 RBP v + (-32-8*j)) with p by (unfold p; lia).
    apply wrap_small. pose proof (get_reg_range S64 RSP s). unfold stack in *. lia. }
  unfold fetch. eapply decoded_move with (i:=ILoad S64 (mkAddress RBP (-32-8*j)) r); [auto| | |].
  - replace (-32-8*j) with (-(32+8*j)) by lia. apply decode_stack_load; [|exact Spell].
    apply fits_signed_iff. unfold stack_slack in J. change (-2147483648 <= -(32+8*j) < 2147483648). lia.
  - intros q n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. left. change (operand_size S64) with 8. fold s. intuition lia.
  - intro h. cbn [Amd64Step.step]. now rewrite Addr,Map,Value.
Qed.

Lemma load_bank rs zs j v top : incl rs bank -> saved v top j zs ->
  trace a c lo l (loads rs zs j) v (fun t => t = place rs zs v).
Proof.
  revert zs j v. induction rs as [|r rs IH]; intros [|z zs] j v Sub Words; try reflexivity.
  assert (Lane : In r bank) by (apply Sub; now left).
  assert (Spell : spells (reg64 (fst r)) (snd r) /\ snd r <> RBP).
  { destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; split; discriminate || reflexivity. }
  pose proof (Words 0%nat z eq_refl) as First. rewrite Z.add_0_r in First.
  cbn [loads place]. change (trace a c lo l ([fetch j (reg64 (fst r))] ++ loads rs zs (j+1)) v
    (fun t => t = place rs zs (set_reg S64 (snd r) z v))).
  eapply trace_app with (mid:=fun t => t = set_reg S64 (snd r) z v).
  { eapply trace_move; [exact (fetch_word _ _ _ _ _ _ First (proj1 Spell))|reflexivity]. }
  intros t ->. apply IH; [intros x X; apply Sub; now right|].
  intros i y N. specialize (Words (S i) y N). rewrite Nat2Z.inj_succ in Words.
  unfold cell. rewrite get_set_reg_other by (destruct Spell; congruence). replace (j+1+Z.of_nat i) with (j+Z.succ (Z.of_nat i)) by lia.
  exact Words.
Qed.

Lemma intact v t top : mapped t = mapped v -> get_reg S64 RBP t = get_reg S64 RBP v ->
  (forall x, top <= x -> bytes t x = bytes v x) -> forall j z, cell v top j z -> cell t top j z.
Proof.
  intros M BP B j z. unfold cell,accessible. rewrite BP,M. cbn zeta.
  intros (J & Low & Floor & P & High & Map & Value). repeat split; try assumption; try lia.
  rewrite <- Value. apply read_at_agree. intros i I. apply B. lia.
Qed.

(** The source slots lie above the packet. Each store also leaves
    all the earlier words of the packet in place. *)
Lemma copy_words zs top : forall v j i, saved v top j zs -> 0 <= i ->
  limit s - stack_slack <= stack v -> stack v + 8*i + 8*Z.of_nat (List.length zs) <= top ->
  top <= stack v + stack_slack -> top <= stack s ->
  (forall p, stack v <= p -> p+8 <= top -> accessible S64 p v = true) ->
  trace a c lo l (copies zs j i) v (fun t => mapped t = mapped v /\
    (forall r, r <> RAX -> get_reg S64 r t = get_reg S64 r v) /\
    (forall x, x < stack v + 8*i \/ top <= x -> bytes t x = bytes v x) /\
    stack_values t (stack v + 8*i) zs).
Proof.
  induction zs as [|z zs IH]; intros v j i Words Pos Floor Fits Bound High Map.
  - cbn [copies trace stack_values]. auto.
  - pose proof (Words 0%nat z eq_refl) as First. rewrite Z.add_0_r in First.
    set (p := stack v + 8*i). set (w := set_reg S64 RAX z v).
    assert (SP : stack w = stack v) by reflexivity.
    assert (Room : p+8 <= top) by (unfold p; cbn [List.length] in Fits; lia).
    pose proof (proj1 (get_reg_range S64 RSP v)) as Low. fold (stack v) in Low.
    assert (Value : get_reg S64 RAX w = z).
    { unfold w. rewrite get_set_reg_same by reflexivity. apply wrap_small.
      destruct First as (_ & _ & _ & _ & _ & _ & <-). apply read_at_range. }
    pose proof (write_argument a c lo l w (8*i) ltac:(lia) ltac:(lia) ltac:(fold s; lia) ltac:(fold s; lia)
      (Map p ltac:(unfold p; lia) Room)) as Write. rewrite Value,SP in Write.
    set (t := set_bytes (write_at S64 (bytes w) p z) w).
    assert (Away : forall x, x < p \/ p+8 <= x -> bytes t x = bytes v x).
    { intros x X. apply write_bytes_outside. exact X. }
    assert (Regs : forall r, r <> RAX -> get_reg S64 r t = get_reg S64 r v).
    { intros r Ne. change (get_reg S64 r w = get_reg S64 r v). now apply get_set_reg_other. }
    assert (More : saved t top (j+1) zs).
    { intros n y N. specialize (Words (S n) y N). rewrite Nat2Z.inj_succ in Words.
      replace (j+1+Z.of_nat n) with (j+Z.succ (Z.of_nat n)) by lia.
      eapply (intact v); [reflexivity|reflexivity|intros; apply Away; lia|exact Words]. }
    destruct (fetch_word _ _ _ _ "rax" RAX First eq_refl) as (op & suf & args & Line & Safe & Step).
    destruct Write as (op' & suf' & args' & Line' & Safe' & Step').
    injection Line as <- <- <-. injection Line' as <- <- <-.
    split; [exact Safe|]. intros h pc. exists w. split; [apply Step|].
    split; [exact Safe'|]. intros h' pc'. exists t. split; [apply Step'|].
    assert (Stack : stack t = stack v) by reflexivity. cbn [List.length] in Fits.
    rewrite <- (app_nil_r (copies zs (j+1) (i+1))).
    eapply trace_app; [apply (IH t _ _ More); try lia; exact Map|].
    intros out (M & G & B & Rest). replace (stack t + 8*(i+1)) with (p+8) in * by (unfold p; lia).
    split; [exact M|]. split; [intros; now rewrite G,Regs by assumption|]. split.
    + intros x X. rewrite B by (unfold p in *; lia). apply Away. unfold p in *. lia.
    + split; [|exact Rest]. fold p. rewrite (read_at_agree S64 (bytes out) (bytes t) p).
      * unfold t. cbn [set_bytes bytes]. rewrite read_write_at_same. unfold w in Value. now rewrite get_set_reg_same in Value by reflexivity.
      * intros n N. apply B. change (0 <= n < 8) in N. lia.
Qed.
End Reload.

Lemma reserve_packet {rt code} (a : addresses rt code) c lo l v pop :
  0 <= pop <= stack_slack -> pop <= stack v ->
  trace a c lo l (reserve_stack pop) v (fun t => stack t = stack v - pop /\ bytes t = bytes v /\
    mapped t = mapped v /\ kept_regs v t [RSP]).
Proof.
  intros Room Fits. unfold reserve_stack. destruct (pop >? 0) eqn:P; [apply Z.gtb_lt in P|].
  - assert (Disp : fits_signed S32 pop = true).
    { apply fits_signed_iff. change (-2147483648 <= pop < 2147483648). unfold stack_slack in Room. lia. }
    assert (Decode : audit_decode (ins "sub" "q" [imm pop;reg "rsp"]) =
      Some (Ordinary (IBinary BSub S64 (SImm pop) RSP))).
    { lazy -[fits_signed]. now rewrite Disp. }
    split.
    + exists (Basic (Ordinary (IBinary BSub S64 (SImm pop) RSP))). split.
      * change (file_decode code (ins "sub" "q" [imm pop;reg "rsp"])) with
          (option_map Basic (audit_decode (ins "sub" "q" [imm pop;reg "rsp"]))). now rewrite Decode.
      * intros p n r T. rewrite file_attempted_basic in T. discriminate.
    + intros h pc. unfold file_step. cbn [app ins local_call extra_decode helper_form is_ret].
      rewrite (audit_decode_sound rt h _ _ v Decode).
      cbn [imm reg audit_step Amd64Step.step binary_writes advance_file next_pc resume_pc option_map].
      eexists. split; [reflexivity|]. split.
      * unfold stack in *. rewrite get_reg_set_flags,get_set_reg_same by lia. cbn [binary_value].
        pose proof (get_reg_range S64 RSP v). cbn [source_value].
        rewrite wrap_wrap,(wrap_small S64 pop) by lia. now rewrite wrap_small by lia.
      * split; [reflexivity|]. split; [reflexivity|]. intros r Other. rewrite get_reg_set_flags.
        apply get_set_reg_other. intro E. apply Other. now left.
  - rewrite Z.gtb_ltb,Z.ltb_ge in P. assert (pop = 0) by lia. subst pop. rewrite Z.sub_0_r. repeat split.
Qed.

(** The getter may change an unused register. The callee can compare
    only the registers that carry words of this call. *)
Lemma used_lanes zs u v r : In r (firstn (List.length zs) bank) ->
  get_reg S64 (snd r) (place bank zs u) = get_reg S64 (snd r) (place bank zs v).
Proof.
  destruct zs as [|x [|y [|z [|w zs]]]]; cbn [List.length firstn bank In];
    intros H; repeat destruct H as [<-|H]; try rewrite firstn_nil in H; try contradiction; reflexivity.
Qed.

Definition reload_lines ws g := let ls := fst (fst (typed_locations ws Plan.Registers)) in
  let slots := saved_words ws 0 in reserve_stack (reservation ws) ++ adapter_stack slots ls g ++
  adapter_registers slots ls g ++ [ins "mov" "q" [reg "rbx";reg "rdi"];ins "mov" "q" [Layout.mem saved_object "rbp";reg "rsi"]].

Theorem reload {rt code} (a : addresses rt code) c lo l ws g zs v b entry before alloc :
  let s := call_machine c in let pop := reservation ws in
  Forall (fun w => word_class w = W \/ word_class w = L) ws -> List.length ws = List.length zs ->
  8 + 8*Z.of_nat (List.length zs) <= alloc -> pop + alloc + 24 <= stack_slack ->
  stack entry <= stack s -> get_reg S64 RBP v = stack entry - 8 -> stack v + alloc + 24 = stack entry ->
  limit s - stack_slack <= stack v - pop -> 8 <= stack v - pop ->
  (forall p, stack v - pop <= p -> p+8 <= stack entry -> accessible S64 p v = true) ->
  get_reg S64 RBX v = tls s -> read_at S64 (bytes v) (get_reg S64 RBP v - 24) = b ->
  (forall i z, nth_error zs i = Some z -> read_at S64 (bytes v) (get_reg S64 RBP v - 32 - 8*Z.of_nat i) = z) ->
  trace a c lo l (reload_lines ws g) v (fun u => mapped u = mapped v /\
    (forall x, x < stack u \/ stack v <= x -> bytes u x = bytes v x) /\ kept_regs v u (RSP::caller_saved) /\
    get_reg S64 RSI u = b /\ get_reg S64 RDI u = tls s /\ stack u = stack v - pop /\
    forall k, let child := push_address u k in stack child + 8 + pop + alloc + 24 = stack entry /\
    overflow_words false child (skipn 4 zs) /\ forall r, In r (firstn (List.length zs) bank) ->
      get_reg S64 (snd r) child = get_reg S64 (snd r) (place bank zs before)).
Proof.
  intros s pop Types Len Space Room High BP Size Floor Enough Map TLS Object Words.
  assert (Ints : Forall (fun w => float_class (word_class w) = false) ws).
  { eapply Forall_impl; [|exact Types]. intros w [->| ->]; reflexivity. }
  destruct (reservation_size _ Ints) as (Count & _ & Pos & _). fold pop in Count,Pos.
  assert (Fits : 8 * Z.of_nat (List.length (skipn 4 zs)) <= pop).
  { rewrite length_skipn. rewrite Len in Count. set (n := Z.of_nat (List.length zs - 4)) in *.
    pose proof (Z.div_mod (n+1) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (n+1) 2 ltac:(lia)). lia. }
  destruct (adapters ws g Types zs bank 0 0 Len) as [Stack Reg].
  change (map fst bank) with (form_short_regs Plan.Registers) in Stack,Reg.
  unfold reload_lines,typed_locations. rewrite Stack,Reg. fold pop.
  eapply trace_app; [apply reserve_packet; lia|]. intros t (SP & B & M & G).
  assert (Base : get_reg S64 RBP t = get_reg S64 RBP v) by (apply G; cbn; intuition discriminate).
  assert (All : saved c t (stack v) 0 zs).
  { intros i z N. pose proof (Words i z N) as Word.
    assert (Idx : (i < List.length zs)%nat) by (apply nth_error_Some; congruence).
    unfold cell,accessible. rewrite Base,B,M,Z.add_0_l. fold s. cbn zeta.
    repeat split; try lia. apply Map; lia. }
  assert (Extra : saved c t (stack v) 4 (skipn 4 zs)).
  { intros i z N. rewrite nth_error_skipn in N. specialize (All _ _ N). rewrite Nat2Z.inj_add,Z.add_0_l in All. exact All. }
  eapply trace_app.
  { apply (copy_words a c lo l _ _ _ _ _ Extra); fold s; try lia.
    intros p L H. unfold accessible. rewrite M. apply Map; lia. }
  intros y (M' & G' & B' & Values). replace (stack t + 8*0) with (stack t) in * by lia.
  assert (Same : forall x, stack v <= x -> bytes y x = bytes t x) by (intros; apply B'; auto).
  eapply trace_app; [apply (load_bank a c lo l _ _ _ _ (stack v)); [apply incl_refl|]|].
  { intros i z N. eapply (intact c t y); [exact M'|apply G'; discriminate|exact Same|now apply All]. }
  intros q ->. set (q := place bank zs y). destruct (placed y bank zs (incl_refl _)) as (By & My & Gy). fold q in By,My,Gy.
  assert (Thread : get_reg S64 RBX q = tls s).
  { rewrite Gy,G',G by (cbn; intuition discriminate). exact TLS. }
  set (z := set_reg S64 RDI (tls s) q).
  assert (Move : moves a c lo l q [ins "mov" "q" [reg "rbx";reg "rdi"]] z).
  { eapply decoded_move with (i:=IMov S64 (SReg RBX) RDI); [auto|reflexivity|intros; discriminate|].
    intro h. cbn [Amd64Step.step source_value]. now rewrite Thread. }
  assert (Obj : cell c z (stack v) (-1) b).
  { eapply (intact c v z).
    - exact (eq_trans My (eq_trans M' M)).
    - change (get_reg S64 RBP q = get_reg S64 RBP v). rewrite Gy,G' by (cbn; intuition discriminate). exact Base.
    - intros x X. change (bytes q x = bytes v x). now rewrite By,Same,B by assumption.
    - unfold cell. fold s. replace (get_reg S64 RBP v - 32 - 8 * -1) with (get_reg S64 RBP v - 24) by lia.
      cbn zeta. repeat split; try assumption; try lia. apply Map; lia. }
  destruct Move as (op & suf & args & Eq & Safe & Step). injection Eq as <- <- <-.
  split; [exact Safe|]. intros h pc. exists z. split; [apply Step|].
  eapply trace_move; [exact (fetch_word a c lo l z (stack v) (-1) b "rsi" RSI Obj eq_refl)|].
  set (u := set_reg S64 RSI b z).
  assert (StackU : stack u = stack t).
  { change (get_reg S64 RSP q = stack t). now rewrite Gy,G' by (cbn; intuition discriminate). }
  assert (Bytes : bytes u = bytes y) by exact By.
  split; [exact (eq_trans My (eq_trans M' M))|]. split.
  - intros x X. rewrite Bytes,B' by (rewrite StackU in X; exact X). now rewrite B.
  - split.
    + intros r Away. unfold u,z. rewrite !get_set_reg_other,Gy,G',G; clear -Away; cbn in Away |- *; intuition congruence.
    + split; [unfold u; rewrite get_set_reg_same by reflexivity; apply wrap_small; rewrite <- Object; apply read_at_range|].
      split; [unfold u,z; rewrite get_set_reg_other,get_set_reg_same by (discriminate || reflexivity); apply wrap_small,get_reg_range|].
      split; [lia|]. intro k. unfold overflow_words. rewrite pushed_stack by lia. split; [lia|].
      split.
      * replace (stack u - 8 + 8) with (stack t) by lia. eapply stack_equal; [|exact Values].
        intros x X. unfold push_address. cbn [bytes set_reg set_bytes]. unfold write_at. rewrite write_bytes_outside.
        -- now rewrite Bytes.
        -- change (Z.of_nat (size_bytes S64)) with 8. rewrite wrap_small; [lia|].
           pose proof (get_reg_range S64 RSP u). fold (stack u) in H. lia.
      * intros r Lane. pose proof (used_lanes zs y before r Lane) as E.
        assert (InBank : In r bank) by (rewrite <- (firstn_skipn (List.length zs) bank); apply in_or_app; auto).
        destruct InBank as [<-|[<-|[<-|[<-|[]]]]]; exact E.
Qed.
