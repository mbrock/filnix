(** We make the allocator spill a pointer across a
    jump. Seven integer values compete for registers.
    Each has enough uses that the allocator prefers
    keeping it in a register to keeping the pointer's
    address there.

    The function still returns the byte at offset
    three of the word it stores. Its only argument
    is the pointer. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The live values

    The first block computes a short Fibonacci sequence.
    The second uses its terms after the byte load. These
    sums keep the integers live without changing the result. *)

Import IRNotation.

Definition seven_values :=
  ir[ %"a" : L = Add #0, #1;
      %"b" : L = Add %"a", %"a";
      %"c" : L = Add %"b", %"a";
      %"d" : L = Add %"c", %"b";
      %"e" : L = Add %"d", %"c";
      %"f" : L = Add %"e", %"d";
      %"g" : L = Add %"f", %"e" ].

Definition seven_uses :=
  ir[ %"u0" : L = Add %"g", %"a";
      %"u1" : L = Add %"g", %"b";
      %"u2" : L = Add %"g", %"c";
      %"u3" : L = Add %"g", %"d";
      %"u4" : L = Add %"f", %"b";
      %"u5" : L = Add %"f", %"c";
      %"u6" : L = Add %"f", %"e";
      %"u7" : L = Add %"d", %"e" ].

Definition pressure_byte :=
  ir_fn{ "export" "read_byte"(P %"p") -> (RClass W) {
    @"entry":
      code (seven_values ++ ir[
        %"chk0" : A = (Check 0 8 Write 1) %"p";
        store Wl [%"chk0" + 0] <- #305419896 ]) => goto "next";
    @"next":
      code (ir[
        %"h" = %"p" +p #3;
        %"y" : W = (RawLoad (LdNarrow Ub) 3) %"chk0" ] ++ seven_uses) => ret %"y"
  } }.

Definition pressure_source :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "read_byte") (TAtom "export") (RClass W) [(P,TAtom "p")]
      [mkUBlock (TAtom "entry") []
        (map UCore seven_values ++ [UStore Wl (Const 305419896) (Tmp (TAtom "p"))])
        ir{ goto "next" };
       mkUBlock (TAtom "next") []
        ([UCore ir{ %"h" : P = Add %"p", #3 };
          ULoad (TAtom "y") W (LdNarrow Ub) (Tmp (TAtom "h"))] ++ map UCore seven_uses)
        ir{ ret %"y" }])].


Definition pressure_module := [IFunc pressure_byte].
Definition pressure_symbols := module_symbols pressure_module.

Definition pressure_code :=
  match lower_function pressure_symbols pressure_byte with
  | Some pl =>
      match function_code_allocated pressure_symbols pressure_byte pl with
      | Some code => code
      | None => []
      end
  | None => []
  end.

Example pressure_final :
  final_module CMCombined pressure_source = Some pressure_module /\
  Validate.valid pressure_module = Some true.
Proof. vm_compute. now split. Qed.

(** ## The emitted file

    We force the compiler's pieces and take the first
    function. Its prologue spills the incoming address
    and lower word to separate slots. The byte load
    reads the address slot again after the jump. *)

Definition pressure_output :=
  match compile_allocated_checks CMCombined pressure_source with
  | Pieces ps => force_pieces ps
  | _ => None
  end.

Example pressure_piece :
  option_map (fun pieces => nth_error pieces O) pressure_output = Some (Some [pressure_code]).
Proof. vm_compute. reflexivity. Qed.

Example pressure_spills :
  firstn 2 (skipn 16 pressure_code) =
    [ins "mov" "q" [reg "rdx";mem (-16) "rbp"];
     ins "mov" "q" [reg "rcx";mem (-96) "rbp"]] /\
  firstn 3 (skipn 45 pressure_code) =
    [ins "mov" "q" [mem (-16) "rbp";reg "rax"];
     ins "add" "q" [imm 3;reg "rax"];
     ins "movzb" "l" [mem 0 "rax";reg "eax"]].
Proof. vm_compute. now split. Qed.
