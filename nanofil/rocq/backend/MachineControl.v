(** The emitted entry binds the low half of the first word and keeps
    the full argument packet for va_arg. We replay the instructions
    through the return to check both values. The promotion and cursor
    helpers are fixtures. The safety proof still assumes that real
    helpers obey their contracts. This replay checks machine states
    against the values in [BindingTest.converting]. It does not prove
    that the raw packet qualifies as an initial call for image safety. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine IRNotation.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEdge FunctionImage.
From Backend Require MachineReplay BindingTest.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition relay := BindingTest.read_tail.
Definition src := [IFunc relay].
Local Abbreviation listing := MachineReplay.listing.
Definition a := Eval vm_compute in listing src.
Definition entryname := impl_symbol 0 "read_tail".
Definition entrypc := Eval vm_compute in match label_pc a entryname with Some n => n | _ => O end.
Definition bodyword := Eval vm_compute in match label_pc a (entryname ++ ".body")%string with Some n => n | _ => O end.
Definition helper (n:string) v :=
  if String.eqb n "filc_promote_args_to_heap" then
    let b := write_at S64 (write_at S64 (bytes v) 81904 81952) 81912 (2 * 2^48 + 86016) in
    let b := write_at S64 (write_at S64 (write_at S64 b 81920 (word_at v 256)) 81928 (word_at v 264)) 81936 (word_at v 272) in
    Some (set_reg S64 RAX 81920 (set_reg S64 RDX 81920 (set_bytes (write_at S64 b 86024 (word_at v 520)) v)))
  else if String.eqb n "filc_get_next_ptr_bytes_for_va_arg" then
    let slot := get_reg S64 RDI v in let cursor := word_at v slot in
    Some (set_reg S64 RAX cursor (set_bytes (write_at S64 (bytes v) slot (cursor+8)) v))
  else None.
Definition runtime ls off := mkLinkage (fun n => match label_pc ls n with Some p => Some (off+Z.of_nat p) | None => if String.eqb n "filc_current_marking_state" then Some 65536 else None end)
  helper (fun _ _ => None).
Definition layout (ls : list line) off (ok : 0 <= off /\ off + Z.of_nat (List.length ls) < size_modulus S64) :
  addresses (runtime ls off) ls.
Proof.
  refine (exact_addresses _ ls (fun i => off + Z.of_nat i)
    (fun x => if (off <=? x) && (x <? off + Z.of_nat (List.length ls)) then Some (Z.to_nat (x-off)) else None)
    _ _ (fun _ => None) _ _).
  - intros i I. lia.
  - intros x i. destruct (_ && _) eqn:E.
    + rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E. split; [intros [= <-]; lia|intros [I J]; f_equal; lia].
    + rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in E. split; [discriminate|lia].
  - discriminate.
  - intros n i H. cbn [runtime symbol_address]. now rewrite H.
Defined.
Definition A := File src a _ (layout a 16384 ltac:(vm_compute; split; discriminate || reflexivity)) BindingTest.ge (fun _ => None).
Definition i : Fin.t 1 := Fin.F1.
Definition files (_ : Fin.t 1) := A.
Definition locate x := option_map (fun p => (i,p)) (line_at (addr A) x).
Definition no_reloc (_:Fin.t 1) (_:string) : option Z := None.
Definition data := let b := write_at S64 (write_at S64 (bytes ArenaEntry.s) 65536 0) (16384 + Z.of_nat bodyword) 16389 in
  let b := write_at S64 (write_at S64 b 4080 4112) 4088 90112 in
  let b := write_at S64 (write_at S64 b 256 4294967303) 264 4096 in
  write_at S64 (write_at S64 b 272 8589934631) 520 4096.
Definition input := set_reg S64 RDX 24 (set_bytes data ArenaEntry.s).
Definition first := mkFunctionCall entryname relay BindingTest.sent (allocated Run.empty_mem (heap_req 16 8) 4096) input.
Local Abbreviation replay := (MachineReplay.replay files locate no_reloc).
Local Abbreviation sound := (MachineReplay.sound files locate no_reloc i first).
Definition run n := replay n [] i entrypc input.
Local Abbreviation reached := (reaches files locate no_reloc i first).

Definition at_step n pc (P : machine -> Prop) := match run n with
  | Some ([],z,q,v) => z = i /\ q = pc /\ P v
  | _ => False end.
Lemma reached_at n pc P : at_step n pc P -> exists v, reached [] i pc v /\ P v.
Proof.
  unfold at_step. destruct (run n) as [[[[[|e l] z] q] v]|] eqn:R; try contradiction.
  intros [-> [-> Result]]. exists v. split; [|exact Result].
  eapply (sound n [] i entrypc input); [apply begin_at; reflexivity|exact R].
Qed.
Example actual : validated src /\ compiles_to_amd64 src a /\
  (exists v, reached [] i 5 v /\ (get_reg S32 RDX v = 7 /\ word_at v 81920 = 4294967303 /\ word_at v 81936 = 8589934631)) /\
  (exists v, reached [] i 81 v /\ (word_at v 4096 = 81936 /\ word_at v 90112 = 81920)) /\
  (exists v, reached [] i 91 v /\ (get_reg S64 RDX v = 8589934631 /\ word_at v 4096 = 81944)) /\
  (exists v, reached [] i 161 v /\ (word_at v 256 = 8589934631 /\ get_reg S64 RDX v = 8)).
Proof.
  split; [vm_compute;reflexivity|]. split; [apply MachineReplay.compiled; vm_compute; discriminate || reflexivity|].
  split; [apply (reached_at 32); vm_compute;repeat split|].
  split; [apply (reached_at 100); vm_compute;repeat split|].
  split; [apply (reached_at 110)|apply (reached_at 120)]; vm_compute; repeat split.
Qed.
