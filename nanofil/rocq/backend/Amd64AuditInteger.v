(** The optimizer uses shifts, immediate products and
    address calculations to keep integer computations
    in registers. The byte written by a condition test
    also depends on the flags that reach it.

    We check the actual procedure runner, including
    overflow, masked shift counts and undefined flags.
    A procedure that corrupts a saved register must still
    fail the return check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Maps.
From Nanofil Require Syntax.
From Backend Require EmitOps Regs.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AuditEffectProof Amd64AuditX87 Amd64AuditABIRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The register footprint

    An instruction whose only destination is a register
    must preserve both memory maps and the floating point
    stack. The frame proof also identifies each register
    the instruction may change. *)

Theorem register_instruction_effect rt h l v i act t :
  audit_decode l = Some (Ordinary i) -> ordinary_footprint i = Registers ->
  procedure_step rt h l v = Some (act,t) ->
  act = Continue None /\ bytes t = bytes v /\ mapped t = mapped v /\ x87 t = x87 v /\
  forall r, ~ In r (writes i) -> regs t r = regs v r.
Proof.
  intros Decode Foot Step. rewrite (audit_decode_sound rt h _ _ v Decode) in Step.
  pose proof (audit_effect _ _ _ _ _ _ Step) as Effect.
  unfold instruction_effect in Effect. change (touches (Ordinary i) = Registers) in Foot.
  rewrite Foot in Effect.
  cbn [audit_step] in Step. destruct (step h i v) as [u|] eqn:Run; [|discriminate].
  injection Step as <- <-. split; [reflexivity|].
  split; [exact (proj2 Effect)|]. split; [exact (proj1 Effect)|].
  split; [exact (Amd64AuditX87.ordinary_stack _ _ _ _ Run)|].
  intros r Other. exact (step_frame _ _ _ _ _ Run Other).
Qed.

(** ## Decoding the emitted lines

    The destination spelling fixes the operand size.
    The shift count must fit in a byte and a product
    cannot silently turn a memory operand into a register. *)

Example integer_lines :
  map audit_decode
    [ins "shr" "l" [imm 8;reg "ebx"];
     ins "shr" "q" [imm 32;reg "r10"];
     ins "shl" "q" [imm 3;reg "r11"];
     ins "imul" "l" [imm 3;reg "r10d";reg "r10d"];
     ins "imul" "q" [imm 8;reg "r11";reg "r11"];
     ins "lea" "l" [mem 1 "r12";reg "r10d"];
     ins0 "setl" [reg "al"]] =
  map (fun i => Some (Ordinary i))
    [IShift false S32 8 RBX; IShift false S64 32 R10;
     IShift true S64 3 R11; IMulImm S32 3 R10 R10; IMulImm S64 8 R11 R11;
     ILea32 (mkAddress R12 1) R10; ISet CondL RAX].
Proof. reflexivity. Qed.

(** Multiplication can read at the old destination
    before writing the new product. The audit must
    count that memory operand. *)
Example product_at_destination :
  option_map touches (audit_decode (ins "imul" "l" [imm 3;mem 0 "r10";reg "r10d"])) =
    Some (Operand (mkAddress R10 0) 4 Syntax.Read).
Proof. reflexivity. Qed.

Example refused_integer_lines :
  map audit_decode
    [ins "shr" "l" [imm 256;reg "ebx"];
     ins "shl" "q" [imm (-1);reg "rax"];
     ins "shr" "q" [imm 32;reg "r10d"];
     ins "shl" "q" [imm 3;mem 8 "r11"];
     ins "imul" "l" [imm 3;mem 0 "r10d";reg "r10d"];
     ins "imul" "q" [imm 2147483648;reg "r11";reg "r11"];
     ins "imul" "l" [imm 3;reg "eax";reg "rax"];
     ins "lea" "l" [mem 1 "r12d";reg "r10d"];
     ins "lea" "l" [mem 2147483648 "r12";reg "r10d"];
     ins0 "setl" [reg "eax"]; ins0 "setl" [mem 0 "rax"]] = repeat None 11.
Proof. reflexivity. Qed.

(** ## Values and flags

    We leave the choice of undefined flags to the caller.
    Our machine has no mapped memory, so a mistaken load
    in the address calculation would fail immediately. *)

Local Definition old_flags f :=
  match f with CF | AF | SF => true | _ => false end.

Local Definition computes h l x expected (P : machine -> Prop) :=
  let s := mkMachine (fun _ => x) old_flags (fun _ => 0) (fun _ => false) in
  match procedure_step (mkLinkage (fun _ => None) (fun _ _ => None)) h l s with
  | Some (Continue None,t) => get_reg S64 RAX t = expected /\ P t
  | _ => False
  end.

Example masked_count_zero h :
  computes h (ins "shr" "l" [imm 32;reg "eax"]) (-1) 4294967295
    (fun t => forall f, flags t f = old_flags f) /\
  computes h (ins "shl" "q" [imm 64;reg "rax"]) 37 37
    (fun t => forall f, flags t f = old_flags f).
Proof. vm_compute. repeat split. Qed.

Example single_shift h :
  computes h (ins "shr" "l" [imm 1;reg "eax"]) 2147483649 1073741824
    (fun t => flags t CF = true /\ flags t OF = true /\ flags t AF = h AF /\
      flags t ZF = false /\ flags t SF = false /\ flags t PF = true) /\
  computes h (ins "shl" "q" [imm 1;reg "rax"]) (2^62) (2^63)
    (fun t => flags t CF = false /\ flags t OF = true /\ flags t AF = h AF /\
      flags t ZF = false /\ flags t SF = true /\ flags t PF = true).
Proof. vm_compute. repeat split. Qed.

Example multiple_shift h :
  computes h (ins "shl" "q" [imm 67;reg "rax"]) (2^61 + 7) 56
    (fun t => flags t CF = true /\ flags t OF = h OF /\ flags t AF = h AF /\
      flags t ZF = false /\ flags t SF = false /\ flags t PF = false) /\
  computes h (ins "shr" "q" [imm 32;reg "rax"]) (2^31) 0
    (fun t => flags t CF = true /\ flags t OF = h OF /\ flags t AF = h AF /\
      flags t ZF = true /\ flags t SF = false /\ flags t PF = true).
Proof. vm_compute. repeat split. Qed.

Example signed_products h :
  computes h (ins "imul" "l" [imm (-3);reg "eax";reg "eax"]) (-7) 21
    (fun t => flags t CF = false /\ flags t OF = false /\ flags t SF = h SF /\
      flags t PF = h PF /\ flags t AF = h AF /\ flags t ZF = h ZF) /\
  computes h (ins "imul" "q" [imm (-1);reg "rcx";reg "rax"]) (2^63) (2^63)
    (fun t => flags t CF = true /\ flags t OF = true /\ flags t SF = h SF /\
      flags t PF = h PF /\ flags t AF = h AF /\ flags t ZF = h ZF).
Proof. vm_compute. repeat split. Qed.

Example no_flag_change h :
  computes h (ins "lea" "l" [mem 1 "rax";reg "eax"]) (-2) 4294967295
    (fun t => forall f, flags t f = old_flags f) /\
  computes h (ins0 "setl" [reg "al"]) 511 257
    (fun t => forall f, flags t f = old_flags f).
Proof. vm_compute. repeat split. Qed.

(** ## Selecting one of two words

    Both emitters test the low 32 bits of the condition.
    The second instruction copies the first alternative
    when those bits are nonzero and keeps the second
    alternative otherwise. *)

Definition select_test := ins "test" "l" [reg "edx";reg "edx"].
Definition select_move := ins "cmovne" "q" [reg "rcx";reg "rax"].

Lemma stack_select site cx k c x y :
  EmitOps.compute_at site cx Syntax.Select k [c;x;y] =
  load cx y k "a" ++ load cx x k "c" ++ load cx c Syntax.W "d" ++
  [select_test;select_move].
Proof. reflexivity. Qed.

Lemma allocated_select rc k c x y hr dst64 dst32 half :
  class_half k = Some half ->
  Regs.rint_op_into rc Syntax.Select k [c;x;y] hr dst64 dst32 =
  Regs.rload rc y k "a" ++ Regs.rload rc x k "c" ++ Regs.rload rc c Syntax.W "d" ++
  [select_test;select_move] ++
  (if String.eqb dst64 "rax" then [] else
    [ins "mov" (class_suffix half)
       [reg (reg_name "a" half); reg (if half then dst32 else dst64)]]).
Proof. intro H. unfold Regs.rint_op_into. rewrite H. reflexivity. Qed.

Example select_decode :
  map audit_decode [select_test;select_move] =
    [Some (Ordinary (IBinary BTest S32 (SReg RDX) RDX));
     Some (Ordinary (ICmov CondNE RCX RAX))] /\
  map audit_decode [ins "cmovne" "q" [mem 0 "rcx";reg "rax"];
                    ins "cmovne" "q" [reg "ecx";reg "rax"];
                    ins "cmovne" "l" [reg "ecx";reg "eax"]] = repeat None 3.
Proof. vm_compute. split; reflexivity. Qed.

Theorem select_run rt h k s :
  exists u v,
    procedure_step rt h select_test s = Some (Continue None,u) /\
    procedure_step rt k select_move u = Some (Continue None,v) /\
    get_reg S64 RAX v =
      (if get_reg S32 RDX s =? 0 then get_reg S64 RAX s else get_reg S64 RCX s) /\
    flags v = flags u /\ bytes v = bytes s /\ mapped v = mapped s /\ x87 v = x87 s /\
    forall r, r <> RAX -> regs v r = regs s r.
Proof.
  set (test := get_reg S32 RDX s).
  set (u := set_flags h (logic_flags S32 test) s).
  exists u, (if test =? 0 then u else set_reg S64 RAX (get_reg S64 RCX s) u).
  split.
  - change (procedure_step rt h select_test s) with
      (Some (Continue None,set_flags h (logic_flags S32 (Z.land test test)) s)).
    rewrite Z.land_diag. reflexivity.
  - split.
    + change (procedure_step rt k select_move u) with
        (Some (Continue None,if negb (test =? 0)
                   then set_reg S64 RAX (get_reg S64 RCX s) u else u)).
      destruct (test =? 0); reflexivity.
    + destruct (test =? 0); repeat split; try reflexivity.
      * rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
      * intros r Different. rewrite regs_set_reg_other by assumption. reflexivity.
Qed.

(** ## The return check

    The procedure can freely change the accumulator.
    Replacing it with a saved register or the stack pointer
    changes a value that the caller expects to keep. *)

Local Definition one_integer l :=
  audit_abi 2 (CallBounds 8 []) [Label (LSym "start");l;ins0 "ret" []] "start"
    (mkCtx "integer" nm_empty nm_empty 0 0 nm_empty).

Example writes_temporary_register :
  map one_integer
    [ins "shr" "l" [imm 1;reg "eax"];
     ins "shl" "q" [imm 1;reg "rax"];
     ins "imul" "l" [imm 3;reg "ebx";reg "eax"];
     ins "lea" "l" [mem 1 "rbx";reg "eax"];
     ins0 "setl" [reg "al"];select_move] = repeat true 6.
Proof. vm_compute. reflexivity. Qed.

Example clobbers_saved_register :
  map one_integer
    [ins "shr" "l" [imm 1;reg "ebx"];
     ins "shl" "q" [imm 1;reg "rsp"];
     ins "imul" "l" [imm 3;reg "eax";reg "r12d"];
     ins "lea" "l" [mem 1 "rbx";reg "esp"];
     ins0 "setl" [reg "bl"];ins "cmovne" "q" [reg "rax";reg "rbx"]] = repeat false 6.
Proof. vm_compute. reflexivity. Qed.
