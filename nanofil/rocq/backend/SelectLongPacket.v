(** How much stack space does a call with many arguments need?
    We count the words the caller sends and check how far it moves
    the stack pointer before and after the call. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics IRNotation.
From Backend Require Import Asm Plan Layout Regs Amd64Compiled SelectDriver SelectInvoke Gimso.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition many := [
  IFunc ir_fn{ "export" "send"(P %"ptr") -> (RClass L) {
    @"entry": call %"answer" : L = $"receive"(W #1, L #2, W #3, L #4, W #5, L #6,
      W #7, L #8, W #9, L #10, W #11, L #12, W #13, L #14, W #15, L #16, W #17, P %"ptr")
      => ret %"answer"
  } };
  IFunc ir_fn{ "local" "receive"(W %"a", L %"b", W %"c", L %"d", W %"e", L %"f",
    W %"g", L %"h", W %"i", L %"j", W %"k", L %"l", W %"m", L %"n", W %"o", L %"p",
    W %"q", P %"ptr") -> (RClass L) {
    @"entry": => ret %"p"
  } }].

Definition measure x := match action x with
  | Instruction _ _ _ op => match decode_scalar op, emitted x with
    | Some (_,_,_,_,args), Ins "sub" (Some "q") [OImm (ELit (LInt n)); OReg "rsp"] :: tail =>
      let releases := flat_map (fun line => match line with
        | Ins "add" (Some "q") [OImm (ELit (LInt m)); OReg "rsp"] => [m]
        | _ => [] end) tail in
      [(List.length (Abi.fast_args args),n,releases)]
    | _,_ => [] end
  | _ => [] end.

(** The pointer contributes two words. The caller rounds the fifteen
    words beyond the first four up to eight pairs. *)
Example long_packet : validated many /\
  (exists os, force_pieces (module_code_allocated many) = Some os) /\
  flat_map measure (items many) = [(19%nat,128,[128])] /\
  forall words n releases, In (words,n,releases) (flat_map measure (items many)) ->
    n = 16 * ((Z.of_nat (words - 4) + 1) / 2) /\ releases = [n].
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; eexists; reflexivity|].
  assert (Measured : flat_map measure (items many) = [(19%nat,128,[128])]) by (vm_compute; reflexivity).
  rewrite Measured. split; [reflexivity|]. intros words n releases [Eq|[]]. injection Eq as <- <- <-. now split.
Qed.
