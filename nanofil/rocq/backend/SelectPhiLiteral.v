(** A constant on a [[phi]] edge can go straight into a register or
    a stack slot. The processor can store a signed 32-bit immediate
    directly in a 64-bit slot. For wider constants it uses RAX. A
    pointer also needs a zero word in its [[lower]] slot. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located LocatedAllocation Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectLet SelectSpill SelectStack SelectCarry.
From Backend Require Amd64AllocatedConst RegsProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive literal := Word (half : bool) (n : Z) | NullLower.
Definition narrow x := match x with Word half _ => half | NullLower => false end.
Definition number x := match x with Word _ n => n | NullLower => 0 end.
Definition bits x := wrap (width (narrow x)) (number x).
Definition result x := match x with Word true _ => CNarrow (bits x) | Word false _ => CWord (WInt (bits x))
  | NullLower => CCap CNone end.
Definition literal_lines (op : home * literal) := let '(h,x) := op in
  match h with
  | HReg r => load_const_reg (number x) (narrow x) (hreg64 r) (hreg32 r)
  | HSlot off => emit_one_pmove (mkPMove (narrow x) false (PmSlot off) (PsConst (number x)))
  | _ => [] end.

Definition available rc s u h := match h with
  | HReg r => In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc)
  | HSlot off => slot_ok rc s u off | _ => False end.

Lemma fits_cell x : encodes (result x) (wrap S64 (bits x)).
Proof.
  destruct x as [[|] n|]; cbn [result bits narrow number width encodes]; [|apply wrap_wrap|exact I].
  change (wrap S32 (wrap S64 (wrap S32 n)) = wrap S32 n).
  now rewrite wrap_narrower,wrap_wrap by (cbn;lia).
Qed.

Section Execution.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (pm : placement) (rc : rctx) (s : machine) (Bounds : within c s).

Lemma direct_store u off n : slot_ok rc s u off -> get_reg S64 RBP u = stack s - 8 ->
  immediate_fits S64 n = true ->
  moves a c lo l u [ins "mov" "q" [imm n; Layout.mem (-off) "rbp"]]
    (set_bytes (write_at S64 (bytes u) (at_slot s off) n) u).
Proof.
  intros Slot BP Fit. pose proof (slot_disp _ _ _ _ Slot) as Disp.
  destruct (slot_accessible rc c s (lc_mem l) u off S64 Write Bounds Slot BP) as (_ & Eq & Addr & Access & Own).
  rewrite <- Eq in Addr,Access,Own.
  assert (Decode : audit_decode (ins "mov" "q" [imm n;Layout.mem (-off) "rbp"]) =
    Some (Immediate S64 n (mkAddress RBP (-off)))).
  { lazy -[fits_signed immediate_fits Z.opp]. now rewrite Disp,Fit. }
  unfold ins in *. set (i := Ins "mov" (Some "q") [imm n;Layout.mem (-off) "rbp"]) in *.
  do 3 eexists. split; [reflexivity|]. fold i. split.
  - exists (Basic (Immediate S64 n (mkAddress RBP (-off)))). split; [exact (f_equal (option_map Basic) Decode)|].
    intros addr len need A. rewrite file_attempted_basic in A.
    change (Some (effective_address (mkAddress RBP (-off)) u,operand_size S64,Write) = Some (addr,len,need)) in A.
    rewrite Addr in A. injection A as <- <- <-. now left.
  - intros h pc. unfold file_step. assert (Call : local_call code i = None) by reflexivity.
    assert (Extra : extra_decode i = None) by reflexivity. assert (Ret : is_ret i = false) by reflexivity.
    assert (Normal : helper_form i = i) by reflexivity. rewrite Call,Extra,Ret,Normal.
    rewrite (audit_decode_sound _ _ _ _ _ Decode). cbn [audit_step]. rewrite Addr,Fit,Access.
    now rewrite (proj2 (Amd64AllocatedConst.immediate_quad_bytes _ Fit)).
Qed.

Lemma slot_literal st u off x : body pm rc s st u -> slot_ok rc s u off ->
  trace a c lo l (literal_lines (HSlot off,x)) u (fun v => exists t data,
    body pm rc s st t /\ bytes t = bytes u /\ mapped t = mapped u /\ wrap S64 data = bits x /\
    v = set_bytes (write_at S64 (bytes t) (at_slot s off) data) t).
Proof.
  intros Rep Slot. pose proof (proj1 (body_frame _ _ _ _ _ Rep)) as BP.
  assert (Wide : wrap S64 (bits x) = bits x) by (unfold bits; apply wrap_wider; destruct (narrow x); cbn; lia).
  assert (Via : trace a c lo l (load_const_reg (number x) (narrow x) "rax" "eax" ++
    [ins "mov" "q" [reg "rax";Layout.mem (-off) "rbp"]]) u (fun v => exists t data,
    body pm rc s st t /\ bytes t = bytes u /\ mapped t = mapped u /\ wrap S64 data = bits x /\
    v = set_bytes (write_at S64 (bytes t) (at_slot s off) data) t)).
  { set (t := set_reg S64 RAX (bits x) u). eapply trace_app with (mid:=eq t).
    - eapply trace_move; [exact (constant a c lo l u (number x) (narrow x) "rax" "eax" RAX eq_refl eq_refl)|reflexivity].
    - intros v <-. eapply trace_move; [exact (save_slot a c lo l s Bounds rc t off "rax" RAX eq_refl
        (slot_still rc s u t off eq_refl Slot) BP)|].
      exists t,(get_reg S64 RAX t). split; [apply scratch_body; auto|].
      split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
      unfold t. rewrite get_set_reg_same by easy. now rewrite Wide. }
  cbn [literal_lines emit_one_pmove pmv_half pmv_src pmv_dst]. destruct (narrow x) eqn:N; [exact Via|].
  cbn [negb]. destruct (integer_immediate false (number x)) as [iv|] eqn:Imm; [|exact Via].
  assert (Fit : immediate_fits S64 iv = true).
  { unfold integer_immediate in Imm. destruct ((_ <=? _) && (_ <=? _)) eqn:F; [|discriminate].
    injection Imm as <-. rewrite andb_true_iff, !Z.leb_le in F. unfold immediate_fits,fits_signed.
    rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. unfold two31 in F. cbn in *. lia. }
  eapply trace_move; [exact (direct_store u off iv Slot BP Fit)|]. exists u,iv. split; [exact Rep|].
  split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity]. unfold bits. rewrite N.
  exact (RegsProof.imm32_congruent false _ _ Imm).
Qed.

Lemma one_literal st u h x : body pm rc s st u -> available rc s u h ->
  trace a c lo l (literal_lines (h,x)) u (fun v => exists mid, body pm rc s mid v /\
    mapped v = mapped u /\ local_bytes s u v /\ changes st mid h /\ mid h = result x /\
    forall off, off mod 8 = 0 ->
      (h = HSlot off -> contents s v off = bits x) /\ (h <> HSlot off -> contents s v off = contents s u off)).
Proof.
  intros Rep Place. destruct (replace_cell st h (result x)) as (mid & Other & New).
  destruct h as [r|d|]; [| |contradiction].
  - eapply trace_move; [exact (constant a c lo l u (number x) (narrow x) (hreg64 r) (hreg32 r)
      (home_register r) ltac:(destruct r;reflexivity) ltac:(destruct r;reflexivity))|].
    exists mid. split; [eapply register_write; [exact Rep|exact Other|rewrite New;apply fits_cell|exact Place]|].
    split; [reflexivity|]. split; [intros p _;reflexivity|]. split; [exact Other|]. split; [exact New|].
    intros; split; [discriminate|reflexivity].
  - rewrite <- (app_nil_r (literal_lines _)). eapply trace_app; [exact (slot_literal st u d x Rep Place)|].
    intros v (t & data & Frame & Bytes & Map & Eq & ->). exists mid. split.
    + eapply spill; [exact Frame|exact Other| |exact (slot_range _ _ _ _ Place)|exact (slot_align _ _ _ _ Place)|
        exact (slot_clear _ _ _ _ Place)]. rewrite New,Eq. pose proof (fits_cell x) as Enc.
      unfold bits in *. rewrite wrap_wider in Enc by (destruct (narrow x);cbn;lia). exact Enc.
    + split; [exact Map|]. split.
      * intros p Away. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Rep)) in Away.
        rewrite (private_slot rc s t d data (slot_still _ _ _ _ _ Map Place) (body_frame _ _ _ _ _ Frame) p);
          [now rewrite Bytes|now rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Frame))].
      * split; [exact Other|]. split; [exact New|]. intros off Al. split.
        -- injection 1 as <-. unfold contents. cbn [set_bytes bytes]. now rewrite read_write_at_same.
        -- intro Ne. rewrite spill_other by (try congruence; exact (slot_align _ _ _ _ Place)). unfold contents. now rewrite Bytes.
Qed.

(** Each assignment has its own destination, so the next move cannot
    overwrite a result. The final slot contents also tell us which
    names now share a zero lower word. *)
Definition written (st last : store) u v (ops : list (home * literal)) :=
  (forall h x, In (h,x) ops -> last h = result x /\
    forall off, off mod 8 = 0 -> h = HSlot off -> contents s v off = bits x) /\
  (forall h, ~ In h (map fst ops) -> last h = st h /\
    forall off, off mod 8 = 0 -> h = HSlot off -> contents s v off = contents s u off).

Lemma literals ops st u : body pm rc s st u -> NoDup (map fst ops) ->
  (forall h, In h (map fst ops) -> available rc s u h) ->
  trace a c lo l (flat_map literal_lines ops) u (fun v => exists last, body pm rc s last v /\
    mapped v = mapped u /\ local_bytes s u v /\ written st last u v ops).
Proof.
  revert st u. induction ops as [|[h x] tail IH]; intros st u Rep Distinct Places.
  - exists st. split; [exact Rep|]. split; [reflexivity|]. split; [intros p _; reflexivity|].
    split; [intros g y []|intros; split; reflexivity].
  - inversion Distinct as [|? ? Fresh Rest]; subst. cbn [flat_map].
    eapply trace_app; [exact (one_literal st u h x Rep (Places h (or_introl eq_refl)))|].
    intros t (mid & Frame & Map & Private & Other & New & Slots).
    rewrite <- (app_nil_r (flat_map _ _)). eapply trace_app; [apply (IH mid t Frame Rest)|].
    + intros g G. specialize (Places g (or_intror G)). destruct g; try exact Places. now apply slot_still with u.
    + intros v (last & Final & Map' & Private' & Hit & Miss). exists last. split; [exact Final|]. split; [congruence|]. split.
      * intros p Away. rewrite (Private' p), (Private p Away); [reflexivity|].
        rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Frame)). now rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Rep)) in Away.
      * split.
        -- intros g y [Eq|Inside]; [injection Eq as <- <-|now apply Hit].
           destruct (Miss h Fresh) as [Keep Bytes]. split; [congruence|]. intros off Al Place.
           rewrite (Bytes off Al Place). now apply (proj1 (Slots off Al)).
        -- intros g Free. destruct (Miss g ltac:(intro G;apply Free;now right)) as [Keep Bytes].
           assert (Ne : g <> h) by (intros ->;apply Free;now left).
           split; [now rewrite Keep,Other|]. intros off Al Place. rewrite (Bytes off Al Place).
           apply (proj2 (Slots off Al)). congruence.
Qed.
End Execution.
