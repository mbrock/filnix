(** Before calling a function in another file, the caller checks that
    the [[getter]] returned a function with the expected signature.
    The thunk saves its address just above the arguments. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst EmitThunk Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect Amd64AuditRegisters
  Amd64AuditTransfer Amd64AllocatedHome Amd64File Located Gimso SelectRep SelectFile SelectSpill
  SelectALU SelectMoves SelectFootprint SelectFastGuard SelectRuntime SelectStubGetter.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma preserved u v : SelectALU.unchanged u v RAX -> kept_regs u v caller_saved.
Proof.
  intros (_ & _ & Reg) r Other. apply Reg; [|intro E; subst r; apply Other; now left].
  destruct r; try (exfalso; apply Other; cbn; intuition congruence); unfold observed;
    try (left; reflexivity); try (right; left; reflexivity).
  all: right; right; first [now exists HRbx|now exists HR12|now exists HR13|now exists HR14|now exists HR15].
Qed.

Definition save_object fail := [ins "mov" "q" [reg "rdx";reg "rcx"]] ++ function_check fail ++
  [ins "mov" "q" [reg "rcx";Layout.mem saved_object "rbp"]].

Definition checks fail sig generic := save_object fail ++ compare_lines sig generic.

Lemma save_checked w md {rt code} (a : addresses rt code) c lo l n v m b fail :
  let p := get_reg S64 RBP v - 24 in
  honest w rt -> SelectRuntime.ready w md c -> function_lower w n = Some b ->
  represents_memory w v m -> get_reg S64 RAX v = b -> get_reg S64 RDX v = b ->
  0 <= p -> limit (call_machine c) - stack_slack <= p -> p+8 <= stack (call_machine c) ->
  accessible S64 p v = true -> trace a c lo l (save_object fail) v (fun t =>
    mapped t = mapped v /\ bytes t = write_at S64 (bytes v) p b /\ kept_regs v t caller_saved /\
    represents_memory w t m /\ get_reg S64 RCX t = b).
Proof.
  intros p H R Row Hist A D Low Limit High Access.
  destruct (linked_functions _ _ H n b Row) as [Link Header]. specialize (Header v m Hist).
  assert (Fits : wrap S64 b = b) by (apply wrap_small; change (0 <= b < 2^64); pose proof (proj1 Header); lia).
  set (u := set_reg S64 RCX b v).
  unfold save_object. eapply trace_app with (mid:=fun t => t = u).
  { eapply trace_move; [|reflexivity]. eapply decoded_move with (i:=IMov S64 (SReg RDX) RCX); [auto|reflexivity|intros; discriminate|].
    intro h. cbn [Amd64Step.step source_value]. now rewrite D. }
  intros t ->. eapply trace_app; [eapply check_function with (u:=u) (b:=b); [exact Header|exact Link|exact A|]|].
  { unfold u. rewrite get_set_reg_same by reflexivity. exact Fits. }
  intros y [Same C]. pose proof (preserved _ _ Same) as Keep. destruct Same as (Bytes & Map & G).
  change (mapped y = mapped v) in Map. change (bytes y = bytes v) in Bytes.
  assert (Addr : effective_address (mkAddress RBP (-24)) y = p).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite G by (now left || discriminate).
    change (wrap S64 (get_reg S64 RBP v + -24) = p). rewrite wrap_small; unfold p in *; pose proof (get_reg_range S64 RBP v); lia. }
  set (z := set_bytes (write_at S64 (bytes v) p b) y).
  rewrite <- (app_nil_r [ins "mov" "q" [reg "rcx";Layout.mem saved_object "rbp"]]).
  eapply trace_app with (mid:=fun t => t = z).
  { eapply trace_move; [|reflexivity]. eapply decoded_move with (i:=IStore S64 RCX (mkAddress RBP (-24))); [auto|reflexivity| |].
    - intros q len r Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite Addr in Touch.
      injection Touch as <- <- <-. left. change (operand_size S64) with 8. lia.
    - intro h. cbn [Amd64Step.step]. rewrite Addr,C,Bytes. unfold accessible. rewrite Map. unfold accessible in Access. now rewrite Access. }
  intros t ->.
  assert (New : represents_memory w z m).
  { refine (proj1 (private_stable _ _ _ R v z m Hist _)). intros q Out. split; [apply write_bytes_outside; cbn; lia|exact (f_equal (fun f => f q) Map)]. }
  split; [exact Map|]. split; [reflexivity|]. split; [|now split].
  intros r Other. change (get_reg S64 r y = get_reg S64 r v). rewrite Keep by assumption.
  unfold u. rewrite get_set_reg_other; [reflexivity|intro E; subst r; apply Other; right; left; reflexivity].
Qed.

Theorem guard w md {rt code} (a : addresses rt code) c lo l n v m b sig entry fail generic :
  let p := get_reg S64 RBP v - 24 in
  honest w rt -> SelectRuntime.ready w md c -> function_lower w n = Some b -> fast_object w n = Some (sig,entry) ->
  represents_memory w v m -> get_reg S64 RAX v = b -> get_reg S64 RDX v = b ->
  0 <= p -> limit (call_machine c) - stack_slack <= p -> p+8 <= stack (call_machine c) ->
  accessible S64 p v = true -> trace a c lo l (checks fail sig generic) v (fun t =>
    mapped t = mapped v /\ bytes t = write_at S64 (bytes v) p b /\ kept_regs v t caller_saved /\
    represents_memory w t m /\ accessible S64 b t = true /\ word_at t b = entry).
Proof.
  intros p H R Row Fast Hist A D Low Limit High Access.
  destruct (linked_functions _ _ H n b Row) as [Link Header]. specialize (Header v m Hist).
  destruct (linked_fast _ _ H n sig entry Fast) as (x & adapter & Eq & _ & _ & Object). rewrite Row in Eq. injection Eq as <-.
  unfold checks. eapply trace_app; [exact (save_checked w md a c lo l n v m b fail H R Row Hist A D Low Limit High Access)|].
  intros z (Map & Bytes & Keep & New & C). destruct (Object z m New) as (_ & _ & Mapped & Word & _).
  rewrite <- (app_nil_r (compare_lines sig generic)). eapply trace_app.
  { eapply signature_equal; [exact Link|exact (proj1 Header)|exact C|exact Mapped|exact Word]. }
  intros t Same. pose proof (preserved _ _ Same) as End. destruct Same as (B & M & _).
  assert (Final : represents_memory w t m).
  { refine (proj1 (private_stable _ _ _ R z t m New _)). intros q _. now rewrite B,M. }
  split; [exact (eq_trans M Map)|]. split; [exact (eq_trans B Bytes)|]. split.
  - intros r Other. rewrite End,Keep by assumption. reflexivity.
  - split; [exact Final|]. exact (conj (proj1 (Object t m Final)) (proj1 (proj2 (Object t m Final)))).
Qed.
