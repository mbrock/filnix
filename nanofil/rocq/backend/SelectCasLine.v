(** An integer [[cas]] returns the old value on both paths. The processor
    needs write permission even when the comparison fails. When it
    succeeds, the processor changes only the bytes it compared. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64File Amd64LoopGuard Amd64CmpXchg Located LocatedAllocation
  SelectTerms SelectRep SelectFile SelectLet SelectFootprint SelectScalar SelectFragment Gimso
  Fuse SelectCompare SelectWindows LocatedTyped SelectSpill SelectScratch SelectALU SelectMoves Amd64Total Amd64Checks Amd64RawLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition locked z := ins "lock cmpxchg" (match z with S8 => "b" | S16 => "w" | S32 => "l" | S64 => "q" end)
  [reg (match z with S8 => "cl" | S16 => "cx" | S32 => "ecx" | S64 => "rcx" end); mem 0 "rdx"].

Lemma locked_line {rt code} (a : addresses rt code) c lo l u z x :
  get_reg S64 RDX u = x -> accessible z x u = true -> grant c lo l x (operand_size z) Write ->
  permitted FileCall.owned a lo c l u (locked z) /\
  forall h pc, file_step a h pc (locked z) u = Some (Go (S pc), cmpxchg_state h z x RCX u).
Proof.
  intros Address Access Allowed.
  assert (Addr : effective_address (mkAddress RDX 0) u = x).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range. exact Address. }
  assert (Decode : audit_decode (locked z) = Some (Exchange z RCX (mkAddress RDX 0))) by (destruct z; reflexivity).
  split.
  - exists (Basic (Exchange z RCX (mkAddress RDX 0))). split; [destruct z; reflexivity|].
    intros addr len need A. rewrite file_attempted_basic in A.
    change (Some (effective_address (mkAddress RDX 0) u,operand_size z,Write) = Some (addr,len,need)) in A.
    rewrite Addr in A. injection A as <- <- <-. destruct Allowed as [Own|Through]; [left; apply Own|].
    right. right. split; [reflexivity|split; [reflexivity|now left]].
  - intros h pc. unfold file_step. rewrite (audit_decode_sound _ _ _ _ _ Decode).
    cbn [audit_step]. rewrite Addr,Access. reflexivity.
Qed.

Lemma extend_old {rt code} (a : addresses rt code) c lo l s t k z u post :
  integer_cas t k = Some z -> run_check (fun _ _ => false) (cas_extension t k) s = Some (None,u) ->
  post u -> trace a c lo l (cas_extension t k) s post.
Proof.
  intros Size Run Done. destruct t as [| |[]],k; try discriminate Size;
    try (change (Some (@None string,s) = Some (None,u)) in Run; injection Run as <-; exact Done).
  all: split; [eexists; split; [reflexivity|intros p n need A; rewrite file_attempted_basic in A; discriminate]|].
  all: intros h pc; eexists; split; [reflexivity|]; injection Run as <-; exact Done.
Qed.

Definition cas_lines rc half t z e n :=
  ins "mov" "q" [reg "rax"; reg "rdx"] ::
  rload rc e (int_class half) "a" ++ rload rc n (int_class half) "c" ++ locked z :: cas_extension t (int_class half).

Lemma cas_trace {rt code} (a : addresses rt code) c lo l rc half kind z e n p q u :
  let w := width half in let x := get_reg S64 RAX u in let r := set_reg S64 RDX x u in
  let ev := read_input w p r in let nv := read_input w q r in let old := read_at z (bytes u) x in
  integer_cas kind (int_class half) = Some z ->
  locate rc e = Some p -> locate rc n = Some q ->
  allowed rc c (lc_mem l) r w p -> allowed rc c (lc_mem l) r w q ->
  accessible z x u = true -> grant c lo l x (operand_size z) Write ->
  trace a c lo l (cas_lines rc half kind z e n) u (fun t =>
    get_reg S64 RAX t = cas_value kind (int_class half) old /\ mapped t = mapped u /\
    bytes t = cas_bytes_after z (bytes u) x (old =? wrap z ev) nv /\
    forall g, observed g -> get_reg S64 g t = get_reg S64 g u).
Proof.
  intros w x r ev nv old Size E N Left Right Access Grant.
  assert (Move : moves a c lo l u [ins "mov" "q" [reg "rax";reg "rdx"]] r).
  { eapply decoded_move with (i:=IMov S64 (SReg RAX) RDX); [auto|reflexivity|intros; discriminate|reflexivity]. }
  set (v := set_reg S64 RAX ev r). set (s := set_reg S64 RCX nv v).
  pose proof (stage_operand a c lo l rc e p half "a" RAX r E Left (or_introl (conj eq_refl eq_refl))) as First.
  destruct (after_stage rc c (lc_mem l) r w q RAX ev (or_introl eq_refl) Right) as [Allowed Same].
  pose proof (stage_operand a c lo l rc n q half "c" RCX v N Allowed (or_intror (conj eq_refl eq_refl))) as Second.
  fold v in Same. unfold w in Same. rewrite Same in Second.
  unfold cas_lines. eapply trace_app with (prefix:=[ins "mov" "q" [reg "rax";reg "rdx"]]) (mid:=eq r);
    [eapply trace_move; [exact Move|reflexivity]|]. intros mid <-.
  eapply trace_app with (mid:=eq v); [eapply trace_move; [exact First|reflexivity]|]. intros mid <-.
  eapply trace_app with (mid:=eq s); [eapply trace_move; [exact Second|reflexivity]|]. intros mid <-.
  assert (DX : get_reg S64 RDX s = x).
  { unfold s,v,r,x. rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by easy. apply wrap_wrap. }
  destruct (locked_line a c lo l s z x DX Access Grant) as [Permit Step].
  split; [exact Permit|]. intros h pc. eexists. split; [exact (Step h pc)|].
  destruct (cmpxchg_result h z x s) as (Low & Result & _ & Bytes & Map & Keep).
  assert (AX : get_reg z RAX s = wrap z ev).
  { unfold s,v. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by (destruct z; cbn; lia). reflexivity. }
  assert (CX : get_reg z RCX s = wrap z nv).
  { unfold s. rewrite get_set_reg_same by (destruct z; cbn; lia). reflexivity. }
  assert (Full : class_size (int_class half) = Some z -> get_reg S64 RAX (cmpxchg_state h z x RCX s) = old).
  { intro Eq. unfold old. replace z with w in * by (destruct half; injection Eq; auto).
    apply Result; [destruct half; auto|]. rewrite AX. unfold s,v. rewrite get_set_reg_other by discriminate.
    rewrite get_set_reg_same by easy. unfold ev. rewrite <- (input_range w p r) at 1. apply wrap_wider. destruct half; cbn; lia. }
  destruct (cas_extension_correct _ _ _ _ (fun _ _ => false) old Size (read_at_range _ _ _) Low Full)
    as (out & Run & Value & _ & Data & Mapping & Other).
  eapply extend_old; [exact Size|exact Run|]. split; [exact Value|]. split; [now rewrite Mapping|].
  split; [rewrite Data,Bytes,AX,CX; reflexivity|].
    intros g Obs. unfold get_reg. rewrite Other,Keep by (destruct Obs as [->|[->|[b ->]]]; try discriminate; destruct b; discriminate).
    change (get_reg S64 g s = get_reg S64 g u). unfold s,v,r. rewrite !get_set_reg_other;
      try reflexivity; destruct Obs as [->|[->|[b ->]]]; try discriminate; destruct b; discriminate.
Qed.
