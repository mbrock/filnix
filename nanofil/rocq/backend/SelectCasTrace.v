(** The processor first saves the checked address in RDX. Neither
    input to [[cas]] lives there, so both still denote their IR values.
    We recover the original bytes before writing the result register. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64File Amd64LoopGuard Amd64CmpXchg Amd64RawLoad Located LocatedAllocation
  SelectTerms SelectRep SelectFile SelectLet SelectFootprint SelectScalar SelectFragment Gimso
  Fuse SelectCompare SelectWindows LocatedTyped SelectSpill SelectScratch SelectALU SelectMoves SelectCasLine
  SelectStoreLine SelectCasValue SelectCasFrame.
Import ListNotations.
Local Open Scope Z_scope.

Lemma cas_inputs {rt code} (a : addresses rt code) c lo l rc half kind z e n u pm s st ge entry d r old :
  let k := int_class half in let x := get_reg S64 RAX u in let val := cas_value kind k old in
  integer_cas kind k = Some z -> nm_find d (rc_reg rc) = Some r -> temp_is_w rc d = half ->
  store_operand pm rc c s entry k e -> store_operand pm rc c s entry k n ->
  body pm rc s st u -> mapped u = mapped entry ->
  (forall name src, e = Tmp name \/ n = Tmp name -> In (name,src) (pm_temps pm) -> exists word,
    lookup name (view pm st) = Some word /\ read_temp pm st name src = Some word /\ word_at_class src word = Some word) ->
  accessible z x u = true -> grant c lo l x (operand_size z) Write -> read_at z (bytes u) x = old ->
  wrap (width half) val = val /\ exists ev nv,
    value_x ge (view pm st) k e = Some (WInt ev) /\ value_x ge (view pm st) k n = Some (WInt nv) /\
    trace a c lo l (rraw_cas rc kind k d e n) u (fun t => exists mid,
      t = set_reg S64 (home_register r) val mid /\ mapped mid = mapped u /\
      bytes mid = cas_bytes_after z (bytes u) x (old =? wrap z ev) nv /\
      forall g, observed g -> get_reg S64 g mid = get_reg S64 g u).
Proof.
  intros k x val Size Reg Half E N Body Map Typed Access Grant <-.
  set (v := set_reg S64 RDX x u).
  assert (Keep : unchanged u v RAX).
  { split; [reflexivity|]. split; [reflexivity|]. intros g Obs _. unfold v.
    rewrite get_set_reg_other; [reflexivity|destruct Obs as [->|[->|[b ->]]]; try discriminate; destruct b; discriminate]. }
  pose proof (preserve_body _ _ _ _ _ _ Keep Body) as State.
  destruct (cas_operand_value ge pm rc c s (lc_mem l) st entry v half e E State Map
    (fun name src H => Typed name src (or_introl H))) as (p & P & Left & Eval).
  destruct (cas_operand_value ge pm rc c s (lc_mem l) st entry v half n N State Map
    (fun name src H => Typed name src (or_intror H))) as (q & Q & Right & New).
  assert (Range : wrap (width half) val = val).
  { apply wrap_small. exact (cas_value_range _ _ _ (width half) _ Size ltac:(unfold k; destruct half; reflexivity) (read_at_range _ _ _)). }
  split; [exact Range|]. do 2 eexists. split; [exact Eval|]. split; [exact New|].
  rewrite (cas_code _ _ _ _ _ _ _ Size). eapply trace_app;
    [exact (cas_trace a c lo l rc half kind z e n p q u Size P Q Left Right Access Grant)|].
  intros mid (Value & Mapping & Data & Same). eapply trace_move;
    [exact (cas_save a c lo l rc d r half mid val Reg Half Value Range)|]. now exists mid.
Qed.
