(** The compiler moves floating-point values between integer and XMM
    registers without changing their bits. Arithmetic then interprets
    those bits as single or double precision. A single-precision
    operation preserves bits 32 through 63 of its destination, whereas
    a transfer from a 32-bit integer register clears them. *)

From Stdlib Require Import String List ZArith Bool.
From Nanofil Require Ieee.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Asm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## Floating-point environment

    We assume the default MXCSR controls throughout execution. The
    processor rounds to nearest with ties to even, masks all exceptions,
    and neither treats denormal inputs as zero nor flushes tiny results
    to zero. No instruction here reads the sticky exception flags.
    [Ieee.round_ratio] uses the same rounding and gradual underflow. *)

Definition xmm_register r :=
  match r with
  | "xmm0" => Some XMM0 | "xmm1" => Some XMM1 | "xmm2" => Some XMM2 | "xmm3" => Some XMM3
  | "xmm4" => Some XMM4 | "xmm5" => Some XMM5 | "xmm6" => Some XMM6 | "xmm7" => Some XMM7
  | "xmm8" => Some XMM8 | "xmm9" => Some XMM9 | "xmm10" => Some XMM10 | "xmm11" => Some XMM11
  | "xmm12" => Some XMM12 | "xmm13" => Some XMM13 | "xmm14" => Some XMM14 | "xmm15" => Some XMM15
  | _ => None
  end.

Definition xmm_eq (a b : xmm_index) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition set_xmm dst v s :=
  mkMachineState (regs s) (flags s) (bytes s) (mapped s) (x87 s)
    (fun r => if xmm_eq r dst then wrap S64 v else xmm_bits s r).

(** ## Scalar operations

    The suffix selects a 32-bit or 64-bit lane. The integer operand
    of a conversion has its own width, independent of that lane. *)

Inductive precision := SingleLane | DoubleLane.
Definition lane p := match p with SingleLane => S32 | DoubleLane => S64 end.
Definition format_of p := match p with SingleLane => Ieee.FmtS | DoubleLane => Ieee.FmtD end.

Inductive xmm_op :=
| ToXmm (z : size) (src : gpr) (dst : xmm_index)
| FromXmm (z : size) (src : xmm_index) (dst : gpr)
| CompareLane (p : precision) (src dst : xmm_index)
| BinaryLane (o : Ieee.fop) (p : precision) (src dst : xmm_index)
| FromInteger (p : precision) (z : size) (src : gpr) (dst : xmm_index)
| ChangeLane (p : precision) (src dst : xmm_index)
| ToInteger (p : precision) (z : size) (src : xmm_index) (dst : gpr)
| RootLane (p : precision) (src dst : xmm_index).

Definition xmm_move z src dst :=
  match xmm_register src, xmm_register dst with
  | None, Some d => option_map (fun r => ToXmm z r d) (sized_register z (OReg src))
  | Some r, None => option_map (FromXmm z r) (sized_register z (OReg dst))
  | _, _ => None
  end.

Definition xmm_pair (op : xmm_index -> xmm_index -> xmm_op) src dst :=
  match xmm_register src, xmm_register dst with
  | Some r, Some d => Some (op r d)
  | _, _ => None
  end.

Definition xmm_integer (into : bool) p (suffix : string) src dst :=
  let z := match suffix with "l" => Some S32 | "q" => Some S64 | _ => None end in
  match z, xmm_register src, xmm_register dst with
  | Some w, None, Some d =>
      if into then option_map (fun r => FromInteger p w r d) (sized_register w (OReg src)) else None
  | Some w, Some r, None =>
      if into then None else option_map (ToInteger p w r) (sized_register w (OReg dst))
  | _, _, _ => None
  end.

Definition xmm_decode (op : string) (suffix : option string) (src dst : string) :=
  match suffix with
  | None =>
      match op with
      | "movq" => xmm_move S64 src dst
      | "movd" => xmm_move S32 src dst
      | "ucomisd" => xmm_pair (CompareLane DoubleLane) src dst
      | "ucomiss" => xmm_pair (CompareLane SingleLane) src dst
      | "cvtss2sd" => xmm_pair (ChangeLane DoubleLane) src dst
      | "cvtsd2ss" => xmm_pair (ChangeLane SingleLane) src dst
      | "sqrtsd" => xmm_pair (RootLane DoubleLane) src dst
      | "sqrtss" => xmm_pair (RootLane SingleLane) src dst
      | _ => None
      end
  | Some z =>
      let binary o := match z with
        | "sd" => xmm_pair (BinaryLane o DoubleLane) src dst
        | "ss" => xmm_pair (BinaryLane o SingleLane) src dst
        | _ => None end in
      match op with
      | "add" => binary Ieee.FAdd | "mul" => binary Ieee.FMul
      | "div" => binary Ieee.FDiv | "sub" => binary Ieee.FSub
      | "cvtsi2sd" => xmm_integer true DoubleLane z src dst
      | "cvtsi2ss" => xmm_integer true SingleLane z src dst
      | "cvttsd2si" => xmm_integer false DoubleLane z src dst
      | "cvttss2si" => xmm_integer false SingleLane z src dst
      | _ => None
      end
  end.

Definition read_lane p r s := wrap (lane p) (xmm_bits s r).

Definition write_lane p r v s :=
  let high := xmm_bits s r - read_lane p r s in
  set_xmm r (high + wrap (lane p) v) s.

(** Unordered operands set all three comparison flags. The processor
    clears the other arithmetic flags even when a NaN caused the result. *)
Definition compare_lane k a b s :=
  let test c := Ieee.ieee_compare k c a b =? 1 in
  let unordered := test Ieee.FUnord in
  let result f := match f with
    | CF => unordered || test Ieee.FLt | ZF => unordered || test Ieee.FEq
    | PF => unordered | _ => false end in
  mkMachineState (regs s) result (bytes s) (mapped s) (x87 s) (xmm_bits s).

(** A masked invalid conversion returns the sign bit with every other
    bit clear. We test the range after truncating toward zero. *)
Definition truncate_lane k z v :=
  let indefinite := size_modulus z / 2 in
  match Ieee.ieee_to_int k v with
  | Some n => if fits_signed z n then n else indefinite
  | None => indefinite
  end.

Definition xmm_step op s :=
  match op with
  | ToXmm z src dst => set_xmm dst (get_reg z src s) s
  | FromXmm z src dst => set_reg z dst (xmm_bits s src) s
  | CompareLane p src dst => compare_lane (format_of p) (read_lane p dst s) (read_lane p src s) s
  | BinaryLane o p src dst => write_lane p dst
      (Ieee.ieee_binary (format_of p) o (read_lane p dst s) (read_lane p src s)) s
  | FromInteger p z src dst => write_lane p dst
      (Ieee.ieee_from_int (format_of p) (signed_at z (regs s src))) s
  | ChangeLane p src dst =>
      let q := match p with SingleLane => DoubleLane | DoubleLane => SingleLane end in
      write_lane p dst (Ieee.ieee_convert (format_of q) (format_of p) (read_lane q src s)) s
  | ToInteger p z src dst => set_reg z dst (truncate_lane (format_of p) z (read_lane p src s)) s
  | RootLane p src dst => write_lane p dst (Ieee.ieee_sqrt (format_of p) (read_lane p src s)) s
  end.

Lemma xmm_frame op s : bytes (xmm_step op s) = bytes s /\ mapped (xmm_step op s) = mapped s.
Proof. destruct op; split; reflexivity. Qed.
