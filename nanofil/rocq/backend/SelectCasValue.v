(** A word-sized [[cas]] returns the low 32 bits of the old value even
    when the source type is signed. The caller can use those bits as a
    word without first extending them to a long. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64File Amd64LoopGuard Amd64CmpXchg Amd64RawLoad Located LocatedAllocation
  SelectTerms SelectRep SelectFile SelectLet SelectFootprint SelectScalar SelectFragment Gimso
  Fuse SelectCompare SelectWindows LocatedTyped SelectSpill SelectScratch SelectALU SelectMoves SelectCasLine SelectStoreLine.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma cas_code rc half d t z e n : integer_cas t (int_class half) = Some z ->
  rraw_cas rc t (int_class half) d e n = cas_lines rc half t z e n ++ rstore_key rc "rax" (KTmp d).
Proof.
  destruct t as [| |[]],half; try discriminate; intros H; injection H as <-;
    unfold cas_lines; cbn [rraw_cas cas_operand int_class ext_op app]; rewrite <- !app_assoc; reflexivity.
Qed.

Lemma cas_eval ge fr m q x cap d half t z e n ev nv :
  let k := int_class half in let old := load_bytes m x (operand_size z) in
  integer_cas t k = Some z ->
  raw_address x 0 = x -> lookup q (fr_env fr) = Some (WPtr (mkPtr x cap)) ->
  value_x ge (fr_env fr) k e = Some (WInt ev) -> value_x ge (fr_env fr) k n = Some (WInt nv) ->
  access_res m x cap (operand_size z) Write (operand_size z) = Some ok ->
  inst_step ge fr m (Let d k (RawCas t 0) [Tmp q;e;n]) = Some (IContinue (put d (WInt (cas_value t k old)) (fr_env fr))
    (fr_locals fr) (if old =? wrap z ev then store_bytes m x (operand_size z) nv else m)).
Proof.
  intros k old Size Exact Q E N Pass.
  pose proof (integer_cas_ok _ _ _ _ _ _ ev nv Size Pass) as Run.
  cbn [inst_step op_arg_classes map2_option]. rewrite E,N. cbn [value_x]. rewrite Q.
  cbn [word_at_class op_res op_res_int ptr_addr ptr_cap]. rewrite Exact,Run. destruct half; reflexivity.
Qed.

(** A spilled operand occupies eight bytes even when the comparison
    reads only one. The operand load reads the low word or the full
    slot before the processor compares the selected bytes. *)
Lemma cas_operand_value ge pm rc c entry m st u v half arg :
  let k := int_class half in let z := width half in
  store_operand pm rc c entry u k arg -> body pm rc entry st v -> mapped v = mapped u ->
  (forall n src, arg = Tmp n -> In (n,src) (pm_temps pm) -> exists word,
    lookup n (view pm st) = Some word /\ read_temp pm st n src = Some word /\ word_at_class src word = Some word) ->
  exists src, locate rc arg = Some src /\ allowed rc c m v z src /\
    value_x ge (view pm st) k arg = Some (WInt (read_input z src v)).
Proof.
  intros k z Operand [Homes [BP _]] Map Typed. destruct arg as [n|i|]; [|exists (Literal i); destruct half; easy|contradiction].
  destruct Operand as [(src & Member & Kind) Home]. destruct (Typed n src eq_refl Member) as (w & Lookup & Read & _).
  assert (Bits : forall b, encodes (st (pm_home pm n)) b -> value_x ge (view pm st) k (Tmp n) = Some (WInt (wrap z b))).
  { intros b Enc. destruct Kind as [->|[-> Word]].
    - apply (integer_operand _ _ _ half). rewrite Lookup. f_equal. exact (integer_read pm st n k w b ltac:(destruct half; auto) Read Enc).
    - rewrite (integer_read _ _ _ _ _ _ (or_intror eq_refl) Read Enc) in Lookup. destruct half; [|discriminate].
      cbn [value_x]. now rewrite Lookup. }
  unfold locate. destruct (nm_find n _) as [r|] eqn:Reg.
  - exists (FromReg r). split; [reflexivity|]. split; [exact I|].
    destruct (Homes n src (HReg r) Member (or_introl (eq_sym Home))) as [_ Value]. rewrite <- Home in Value.
    specialize (Bits _ Value). unfold get_reg in Bits. now rewrite wrap_narrower in Bits by (destruct half; cbn; lia).
  - destruct Home as (off & Slot & Place & Bounds & Good). rewrite Slot. exists (FromSlot off). split; [reflexivity|]. split.
    + exists entry. apply slot_accessible; [exact Bounds| |exact BP]. destruct Good. constructor; try assumption. unfold accessible. now rewrite Map.
    + destruct (Homes n src (HSlot off) Member (or_introl (eq_sym Place))) as (_ & _ & _ & Value). rewrite <- Place in Value.
      cbn [read_input]. rewrite BP,(read_at_narrower z S64) by (destruct half; cbn; lia). exact (Bits _ Value).
Qed.
