(** A caller passes a pointer to an imported identity function. The
    import gives back the same [[capability]] without reading any bytes.
    After two steps the caller can return the pointer from its new home. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalCalls ExternalMachine.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Amd64Compiled Located LocatedAllocation SelectOutside OpenIR OpenLocated.
From Backend Require Import Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64File Amd64AuditCompiler.
From Backend Require Abi Regs LocatedMemory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Source.
Import IRNotation.
Definition caller := ir_fn{ "export" "outer"(P %"p") -> (RClass P) {
  @"entry": call %"q" : P = $"inner"(P %"p") => ret %"q"
} }.
End Source.
Import Source.

Definition program := [IFunc caller].
Definition ge := mkGenv program [] (fun _ _ => None).
Definition lo := allocated_layout (Abi.module_symbols program).
Definition site := mkCallSite (TAtom "entry") (CResult (TAtom "q") P) (TAtom "inner")
  [Arg P (Tmp (TAtom "p"))] [] (JRet (Tmp (TAtom "q"))).

Example compiled : Validate.valid program = Some true /\
  exists os, force_pieces (Regs.module_code_allocated program) = Some os.
Proof. split; [reflexivity|eexists; vm_compute; reflexivity]. Qed.

Section Identity.
Context (addr : Z) (authority : cap) (m : mem).
Let p := mkPtr addr authority.
Context (Bound : LocatedMemory.pointer_bound p) (Bytes : LocatedMemory.canonical_memory m).

Lemma identity_effect : E_safe ge site [WPtr p] m (Ret (WPtr p)) m.
Proof.
  exists [],m,[mkSpan p 0],[],[],[WPtr p]. split; [constructor|].
  split; [intros s [<-|[]]; apply argument_cap; now left|].
  split; [intros b []|]. split; [apply local_effect_refl|]. split; [exact Bytes|].
  split; [repeat split; try apply Bound|].
  constructor; [|constructor]. right. left. exists (mkSpan p 0). split; [now left|reflexivity].
Qed.

(** The allocator reuses R10 for both addresses. The argument keeps
    its lower in slot 32 while the result takes the empty slot 24. *)
Definition homes result : store := fun h => match h with
  | HSlot off => CCap (if off =? 24 then result else authority) | _ => CWord (WInt addr) end.
Definition state result pt fuel := mkLConfig (mkLFrame caller (homes result) [] None pt) [] m fuel.
Definition first := state CNone (Enter (site_label site) None) (-1).
Definition middle := state CNone (Exec (site_label site)
  [Call (site_result site) (Global (site_name site)) (site_args site)] (site_jump site)) (-2).
Definition last := state authority (Exec (site_label site) [] (site_jump site)) (-2).

Example two_steps : open_lstep E_safe ge lo first middle /\ open_lstep E_safe ge lo middle last /\
  Semantics.step ge (config_of lo last) = Done (Ret (WPtr p)).
Proof.
  split.
  - apply located_core. eapply lstep_local with (s0:=homes CNone) (s1:=homes CNone) (s2:=homes CNone)
      (c':=config_of lo middle); try apply loses_same; try reflexivity.
    + apply step_next. reflexivity.
    + exact (writes_same (lo_place lo caller) (view (lo_place lo caller) (homes CNone)) (homes CNone)).
  - split; [|reflexivity].
    refine (located_import E_safe ge lo middle site [WPtr p] (Ret (WPtr p)) m
      (put (TAtom "q") (WPtr p) (fr_env (c_frame (config_of lo middle)))) (homes CNone) (homes CNone) (homes authority)
      (loses_same _ _) (or_introl _) eq_refl identity_effect eq_refl (loses_same _ _) _).
    + repeat split.
    + split.
      * intros n k InT _. vm_compute in InT.
        destruct InT as [Eq|[Eq|[]]]; injection Eq as <- <-; reflexivity.
      * intros [r|off|n low] Free; [reflexivity| |reflexivity]. unfold homes. destruct (off =? 24) eqn:E; [|reflexivity].
        apply Z.eqb_eq in E. subst off. exfalso. apply (Free (TAtom "q") P).
        -- vm_compute. right. left. reflexivity.
        -- left. left. reflexivity.
        -- vm_compute. right. split; reflexivity.
Qed.
End Identity.

(** The caller must recover both halves of the pointer after the call.
    We run the call and jump that the compiler emitted and check that
    RDX still holds the address and RCX still holds the [[lower]]. *)
Definition code := Eval vm_compute in match force_pieces (Regs.module_code_allocated program) with
  | Some os => output_lines os | None => [] end.
Definition symbol := "pizlonatedFIP1073_inner".
Definition rt := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (Z.of_nat pc) | None => if String.eqb name symbol then Some 1024 else None end)
  (fun name u => if String.eqb name symbol then Some (set_reg S64 RAX 0 u) else None) no_stops.
Definition link : addresses rt code.
Proof.
  refine (Build_addresses rt code Z.of_nat (fun x =>
    if (0 <=? x) && Nat.ltb (Z.to_nat x) (List.length code) then Some (Z.to_nat x) else None)
    _ _ (fun x => if x =? 1024 then Some symbol else None) _ _).
  - intros pc Bound. vm_compute in Bound. change (0 <= Z.of_nat pc < 18446744073709551616). lia.
  - intros x pc. destruct (_ && _) eqn:Test.
    + rewrite andb_true_iff, Z.leb_le, Nat.ltb_lt in Test. split; [intros [= <-]|intros [_ <-]]; f_equal; lia.
    + rewrite andb_false_iff, Z.leb_gt, Nat.ltb_ge in Test. split; [discriminate|intros [Bound <-]; lia].
  - intros x name. destruct (x =? 1024) eqn:Eq; [|discriminate]. apply Z.eqb_eq in Eq. subst x.
    intros [= <-]. split; reflexivity.
  - intros name pc At. cbn [rt symbol_address]. now rewrite At.
Defined.

Definition input := mkMachine (fun r => match r with
  | RSI => 512 | RDX => 72 | RCX => 64 | RSP => 4096 | RAX => 1 | _ => 0 end)
  (fun _ => false) (fun x => if x =? 513 then 4 else 0) (fun _ => true).
Definition run pc u := match nth_error code pc with
  | Some line => file_step link (fun _ => false) pc line u | None => None end.

Example machine_pair :
  match run 165%nat input with
  | Some (Go pc,v) => match run pc v with
    | Some (Go exit,t) => (exit,get_reg S64 RAX t,get_reg S64 RDX t,get_reg S64 RCX t)
    | _ => (0%nat,0,0,0) end
  | _ => (0%nat,0,0,0) end = (196%nat,0,72,64).
Proof. vm_compute. reflexivity. Qed.
