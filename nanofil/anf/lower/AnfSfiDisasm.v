(** Verifying an emitted shared object at the machine-code level removes
    both the assembler and the ELF linker from the trusted computing base.
    This module defines a pure, total x86-64 machine-code decoder for the
    exact SFI instruction subset of [AnfSfi.v], together with byte-level
    matchers for the canonical NOP padding patterns of [Backend.Encode] and
    the C entry stubs (`anf_main` and `anf_applyN`).

    Decoding is split into two stages. First, [decode_x86_raw] reads a
    short byte window (at most 15 bytes) starting at a virtual address [pc]
    and returns either a [raw_sfi_ins] paired with its exact byte length or
    [None]. Every unmodeled opcode, prefix, REX combination, addressing
    mode, or disallowed register fails immediately. Second,
    [resolve_raw_ins] binds concrete RIP-relative and branch target
    addresses to the typed symbols, local PCs, dispatch tables, and
    allowlisted PLT stubs expected by [AnfSfiValid.sfi_valid]. *)

From Stdlib Require Import String ZArith List Bool.
From Anf Require Import AnfSfi.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Byte and Sign-Extension Helpers *)

Definition byte_ok (b : Z) : bool := (0 <=? b) && (b <=? 255).

Definition sign_ext8 (b : Z) : Z :=
  if b <? 128 then b else b - 256.

Definition read_u32_list (bs : list Z) : option (Z * list Z) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: rest =>
      if byte_ok b0 && byte_ok b1 && byte_ok b2 && byte_ok b3 then
        Some (b0 + 256 * (b1 + 256 * (b2 + 256 * b3)), rest)
      else None
  | _ => None
  end.

Definition sign_ext32 (u : Z) : Z :=
  if u <? 2147483648 then u else u - 4294967296.

Definition wrap32_s8 (b : Z) : Z :=
  Z.land (sign_ext8 b) 4294967295.

(** ## Register, Condition, and ALU Number Tables *)

Definition gpr_of_num (n : Z) : option gpr :=
  match n with
  | 0 => Some RAx  | 1 => Some RCx  | 2 => Some RDx  | 3 => Some RBx
  | 4 => Some RSp  | 5 => Some RBp  | 6 => Some RSi  | 7 => Some RDi
  | 8 => Some R8   | 9 => Some R9   | 10 => Some R10 | 11 => Some R11
  | 12 => Some R12 | 13 => Some R13 | 14 => Some R14 | 15 => Some R15
  | _ => None
  end.

Definition num_of_gpr (r : gpr) : Z :=
  match r with
  | RAx => 0  | RCx => 1  | RDx => 2  | RBx => 3
  | RSp => 4  | RBp => 5  | RSi => 6  | RDi => 7
  | R8 => 8   | R9 => 9   | R10 => 10 | R11 => 11
  | R12 => 12 | R13 => 13 | R14 => 14 | R15 => 15
  end.

Definition cond_of_cc (cc : Z) : option cond :=
  match cc with
  | 2 => Some CB   | 3 => Some CAE  | 4 => Some CE   | 5 => Some CNE
  | 6 => Some CBE  | 7 => Some CA   | 12 => Some CL  | 13 => Some CGE
  | 14 => Some CLE | 15 => Some CG
  | _ => None
  end.

Definition cc_of_cond (c : cond) : Z :=
  match c with
  | CB => 2   | CAE => 3  | CE => 4   | CNE => 5
  | CBE => 6  | CA => 7   | CL => 12  | CGE => 13
  | CLE => 14 | CG => 15
  end.

Definition alu_of_op (op : Z) : option alu32 :=
  match op with
  | 0 => Some AluAdd
  | 1 => Some AluOr
  | 4 => Some AluAnd
  | 5 => Some AluSub
  | 6 => Some AluXor
  | _ => None
  end.

(** ## ModRM, SIB, and Displacement Decoding *)

Inductive dec_rm : Type :=
| DRmReg (n : Z)
| DRmBase (disp base : Z)
| DRmIndex (disp base idx scale : Z)
| DRmRip (disp : Z).

Definition read_disp (md : Z) (bs : list Z) : option (Z * nat * list Z) :=
  match md with
  | 0 => Some (0, 0%nat, bs)
  | 1 =>
      match bs with
      | d :: rest =>
          if byte_ok d then Some (sign_ext8 d, 1%nat, rest) else None
      | [] => None
      end
  | 2 =>
      match read_u32_list bs with
      | Some (u, rest) => Some (sign_ext32 u, 4%nat, rest)
      | None => None
      end
  | _ => None
  end.

Definition scale_of_ss (ss : Z) : Z :=
  match ss with
  | 0 => 1 | 1 => 2 | 2 => 4 | _ => 8
  end.

(** Decode a ModRM byte plus any SIB and displacement bytes. Returns
    [(reg_num, rm_operand, bytes_consumed, remaining_bytes)]. *)
Definition decode_modrm (rex_r rex_x rex_b : bool) (bs : list Z)
  : option (Z * dec_rm * nat * list Z) :=
  match bs with
  | [] => None
  | m :: r1 =>
      if negb (byte_ok m) then None
      else
        let md := m / 64 in
        let reg_lo := (m / 8) mod 8 in
        let rm_lo := m mod 8 in
        let reg := reg_lo + (if rex_r then 8 else 0) in
        if md =? 3 then
          if rex_x then None
          else
            let rn := rm_lo + (if rex_b then 8 else 0) in
            Some (reg, DRmReg rn, 1%nat, r1)
        else if (md =? 0) && (rm_lo =? 5) then
          if rex_x || rex_b then None
          else
            match read_u32_list r1 with
            | Some (u, r2) => Some (reg, DRmRip (sign_ext32 u), 5%nat, r2)
            | None => None
            end
        else if rm_lo =? 4 then
          match r1 with
          | [] => None
          | sib :: r2 =>
              if negb (byte_ok sib) then None
              else
                let ss := sib / 64 in
                let idx_lo := (sib / 8) mod 8 in
                let base_lo := sib mod 8 in
                if (md =? 0) && (base_lo =? 5) then None
                else
                  let base := base_lo + (if rex_b then 8 else 0) in
                  match read_disp md r2 with
                  | None => None
                  | Some (disp, dlen, r3) =>
                      if (idx_lo =? 4) && negb rex_x then
                        if ss =? 0 then
                          Some (reg, DRmBase disp base, (2 + dlen)%nat, r3)
                        else None
                      else
                        let idx := idx_lo + (if rex_x then 8 else 0) in
                        Some (reg, DRmIndex disp base idx (scale_of_ss ss), (2 + dlen)%nat, r3)
                  end
          end
        else
          if rex_x then None
          else
            let base := rm_lo + (if rex_b then 8 else 0) in
            match read_disp md r1 with
            | None => None
            | Some (disp, dlen, r2) =>
                Some (reg, DRmBase disp base, (1 + dlen)%nat, r2)
            end
  end.

Definition rm_to_mem_op32 (rm : dec_rm) : option op32 :=
  match rm with
  | DRmBase off 4 => Some (O32Stack off)
  | DRmBase off 15 => Some (O32Root off)
  | DRmIndex disp 14 idx 2 => option_map (O32Arena disp) (gpr_of_num idx)
  | _ => None
  end.

Definition rm_to_op32 (rm : dec_rm) : option op32 :=
  match rm with
  | DRmReg n => option_map O32Reg (gpr_of_num n)
  | _ => rm_to_mem_op32 rm
  end.

(** ## Raw Machine Instruction Representation *)

(** A decoded x86-64 instruction before resolving concrete RIP-relative
    and branch addresses against the ELF section and symbol layout. *)
Inductive raw_sfi_ins : Type :=
| RIns (ins : sfi_ins)
| RCmpRip (r : gpr) (addr : Z)
| RLeaRipRbp (addr : Z)
| RJmp (tgt : Z)
| RJcc (cc : cond) (tgt : Z)
| RCall (tgt : Z).

(** ## Single-Instruction x86-64 Machine-Code Decoder *)

Definition decode_alu_imm (alu_op : Z) (rex_w : bool) (rm : dec_rm) (imm : Z) (imm_s : Z)
  : option raw_sfi_ins :=
  if rex_w then
    match alu_op, rm with
    | 5, DRmReg 4 => Some (RIns (ISubRsp imm_s))
    | 0, DRmReg 4 => Some (RIns (IAddRsp imm_s))
    | 0, DRmReg 15 => Some (RIns (IAddR15 imm_s))
    | 5, DRmReg 15 => Some (RIns (ISubR15 imm_s))
    | _, _ => None
    end
  else if alu_op =? 7 then
    option_map (fun lhs => RIns (ICmp32 (O32Imm imm) lhs)) (rm_to_op32 rm)
  else
    match alu_of_op alu_op, rm with
    | Some alu, DRmReg dn =>
        option_map (fun dst => RIns (IAlu32 alu (O32Imm imm) dst)) (gpr_of_num dn)
    | _, _ => None
    end.

(** Decode one x86-64 instruction from [bs] at virtual address [pc].
    Returns [Some (raw, len)] with [len >= 1] if [bs] begins with a
    valid instruction in the SFI subset, or [None] otherwise. *)
Definition decode_x86_raw (pc : Z) (bs : list Z) : option (raw_sfi_ins * nat) :=
  match bs with
  | [] => None
  | b0 :: rest0 =>
      if negb (byte_ok b0) then None
      else
        let '(has_rex, rex_w, rex_r, rex_x, rex_b, pfx_len, after_rex) :=
          if (64 <=? b0) && (b0 <=? 79) then
            let lo := b0 - 64 in
            (true, negb (Z.land lo 8 =? 0), negb (Z.land lo 4 =? 0),
             negb (Z.land lo 2 =? 0), negb (Z.land lo 1 =? 0), 1%nat, rest0)
          else (false, false, false, false, false, 0%nat, bs) in
        match after_rex with
        | [] => None
        | op :: r1 =>
            if negb (byte_ok op) then None
            else
            (* 1. Fixed control-flow / traps without REX *)
            if op =? 195 then (* ret *)
              if has_rex then None else Some (RIns IRet, 1%nat)
            else if op =? 235 then (* jmp rel8 *)
              if has_rex then None
              else match r1 with
                   | rel :: _ =>
                       if byte_ok rel then Some (RJmp (pc + 2 + sign_ext8 rel), 2%nat)
                       else None
                   | [] => None
                   end
            else if op =? 233 then (* jmp rel32 *)
              if has_rex then None
              else match read_u32_list r1 with
                   | Some (u, _) => Some (RJmp (pc + 5 + sign_ext32 u), 5%nat)
                   | None => None
                   end
            else if op =? 232 then (* call rel32 *)
              if has_rex then None
              else match read_u32_list r1 with
                   | Some (u, _) => Some (RCall (pc + 5 + sign_ext32 u), 5%nat)
                   | None => None
                   end
            else if (112 <=? op) && (op <=? 127) then (* jcc rel8 *)
              if has_rex then None
              else match cond_of_cc (op - 112), r1 with
                   | Some cc, rel :: _ =>
                       if byte_ok rel then Some (RJcc cc (pc + 2 + sign_ext8 rel), 2%nat)
                       else None
                   | _, _ => None
                   end
            (* 2. Two-byte 0x0F opcodes *)
            else if op =? 15 then
              match r1 with
              | [] => None
              | op2 :: r2 =>
                  if negb (byte_ok op2) then None
                  else if op2 =? 11 then (* ud2 *)
                    if has_rex then None else Some (RIns IUd2, 2%nat)
                  else if (128 <=? op2) && (op2 <=? 143) then (* jcc rel32 *)
                    if has_rex then None
                    else match cond_of_cc (op2 - 128), read_u32_list r2 with
                         | Some cc, Some (u, _) =>
                             Some (RJcc cc (pc + 6 + sign_ext32 u), 6%nat)
                         | _, _ => None
                         end
                  else if (144 <=? op2) && (op2 <=? 159) then (* setcc %al *)
                    if has_rex then None
                    else match cond_of_cc (op2 - 144), r2 with
                         | Some cc, 192 :: _ => Some (RIns (ISetccAl cc), 3%nat)
                         | _, _ => None
                         end
                  else if op2 =? 182 then (* movzbl %al, %rd *)
                    if rex_w || rex_x || rex_b then None
                    else match decode_modrm rex_r false false r2 with
                         | Some (rdn, DRmReg 0, mlen, _) =>
                             option_map (fun d => (RIns (IMovzblAl d), (pfx_len + 2 + mlen)%nat))
                                        (gpr_of_num rdn)
                         | _ => None
                         end
                  else if op2 =? 175 then (* imull r/m32, %rd *)
                    if rex_w then None
                    else match decode_modrm rex_r rex_x rex_b r2 with
                         | Some (rdn, rm, mlen, _) =>
                             match gpr_of_num rdn, rm_to_op32 rm with
                             | Some d, Some s =>
                                 Some (RIns (IAlu32 AluMul s d), (pfx_len + 2 + mlen)%nat)
                             | _, _ => None
                             end
                         | None => None
                         end
                  else None
              end
            (* 3. movl $imm32, %rd (0xB8..0xBF) *)
            else if (184 <=? op) && (op <=? 191) then
              if rex_w || rex_r || rex_x then None
              else match read_u32_list r1 with
                   | Some (u, _) =>
                       let rdn := (op - 184) + (if rex_b then 8 else 0) in
                       option_map (fun d => (RIns (IMov32 (O32Imm u) d), (pfx_len + 5)%nat))
                                  (gpr_of_num rdn)
                   | None => None
                   end
            (* 4. movl $imm32, mem (0xC7 /0) *)
            else if op =? 199 then
              if rex_w || rex_r then None
              else match decode_modrm false rex_x rex_b r1 with
                   | Some (0, rm, mlen, r2) =>
                       match read_u32_list r2 with
                       | Some (u, _) =>
                           let len := (pfx_len + 1 + mlen + 4)%nat in
                           match rm with
                           | DRmBase off 4 => Some (RIns (IStoreStack32 (IRImm u) off), len)
                           | DRmBase off 15 => Some (RIns (IStoreRoot32 (IRImm u) off), len)
                           | DRmIndex disp 14 idx 2 =>
                               option_map (fun i => (RIns (IStoreArena32 (IRImm u) disp i), len))
                                          (gpr_of_num idx)
                           | _ => None
                           end
                       | None => None
                       end
                   | _ => None
                   end
            (* 5. mov %rs, r/m (0x89 /r) *)
            else if op =? 137 then
              match decode_modrm rex_r rex_x rex_b r1 with
              | Some (rsn, rm, mlen, _) =>
                  let len := (pfx_len + 1 + mlen)%nat in
                  if rex_w then
                    match rsn, rm with
                    | 14, DRmReg 7 => Some (RIns IMovR14Rdi, len)
                    | 15, DRmReg 6 => Some (RIns IMovR15Rsi, len)
                    | _, _ => None
                    end
                  else
                    match gpr_of_num rsn with
                    | None => None
                    | Some rs =>
                        match rm with
                        | DRmReg rdn =>
                            option_map (fun rd => (RIns (IMov32 (O32Reg rs) rd), len)) (gpr_of_num rdn)
                        | DRmBase off 4 => Some (RIns (IStoreStack32 (IRReg rs) off), len)
                        | DRmBase off 15 => Some (RIns (IStoreRoot32 (IRReg rs) off), len)
                        | DRmIndex disp 14 idx 2 =>
                            option_map (fun i => (RIns (IStoreArena32 (IRReg rs) disp i), len))
                                       (gpr_of_num idx)
                        | _ => None
                        end
                    end
              | None => None
              end
            (* 6. mov mem, %rd (0x8B /r) *)
            else if op =? 139 then
              match decode_modrm rex_r rex_x rex_b r1 with
              | Some (rdn, rm, mlen, _) =>
                  let len := (pfx_len + 1 + mlen)%nat in
                  if rex_w then
                    match rdn, rm with
                    | 5, DRmIndex 0 5 0 4 => Some (RIns ILoadTableInd, len)
                    | _, _ => None
                    end
                  else
                    match gpr_of_num rdn, rm_to_mem_op32 rm with
                    | Some rd, Some s => Some (RIns (IMov32 s rd), len)
                    | _, _ => None
                    end
              | None => None
              end
            (* 7. lea (0x8D /r) *)
            else if op =? 141 then
              match decode_modrm rex_r rex_x rex_b r1 with
              | Some (rdn, rm, mlen, _) =>
                  let len := (pfx_len + 1 + mlen)%nat in
                  if rex_w then
                    match rdn, rm with
                    | 0, DRmBase off 15 => Some (RIns (ILeaRoot off RAx), len)
                    | 6, DRmBase off 15 => Some (RIns (ILeaRoot off RSi), len)
                    | 5, DRmRip disp => Some (RLeaRipRbp (pc + Z.of_nat len + disp), len)
                    | _, _ => None
                    end
                  else
                    match gpr_of_num rdn, rm with
                    | Some rd, DRmIndex 0 12 12 1 => Some (RIns (ILea32DoubleR12 rd), len)
                    | _, _ => None
                    end
              | None => None
              end
            (* 8. ALU imm8 (0x83 /ext) and ALU imm32 (0x81 /ext) *)
            else if op =? 131 then
              if rex_r then None
              else match decode_modrm false rex_x rex_b r1 with
                   | Some (ext, rm, mlen, immb :: _) =>
                       if byte_ok immb then
                         option_map (fun i => (i, (pfx_len + 1 + mlen + 1)%nat))
                                    (decode_alu_imm ext rex_w rm (wrap32_s8 immb) (sign_ext8 immb))
                       else None
                   | _ => None
                   end
            else if op =? 129 then
              if rex_r then None
              else match decode_modrm false rex_x rex_b r1 with
                   | Some (ext, rm, mlen, r2) =>
                       match read_u32_list r2 with
                       | Some (u, _) =>
                           option_map (fun i => (i, (pfx_len + 1 + mlen + 4)%nat))
                                      (decode_alu_imm ext rex_w rm u (sign_ext32 u))
                       | None => None
                       end
                   | None => None
                   end
            (* 9. ALU %eax, imm32 short accumulator forms (0x05,0x0D,0x25,0x2D,0x35,0x3D) *)
            else if (op mod 8 =? 5) && (op <? 64) then
              if has_rex then None
              else
                let alu_op := op / 8 in
                match read_u32_list r1 with
                | Some (u, _) =>
                    if alu_op =? 7 then Some (RIns (ICmp32 (O32Imm u) (O32Reg RAx)), 5%nat)
                    else option_map (fun a => (RIns (IAlu32 a (O32Imm u) RAx), 5%nat))
                                    (alu_of_op alu_op)
                | None => None
                end
            (* 10. ALU %rs, r/m32 (op = 8*k + 1, k in {0,1,4,5,6,7}) *)
            else if (op mod 8 =? 1) && (op <? 64) then
              if rex_w then None
              else
                let alu_op := op / 8 in
                match decode_modrm rex_r rex_x rex_b r1 with
                | Some (rsn, rm, mlen, _) =>
                    let len := (pfx_len + 1 + mlen)%nat in
                    match gpr_of_num rsn with
                    | None => None
                    | Some rs =>
                        if alu_op =? 7 then
                          option_map (fun l => (RIns (ICmp32 (O32Reg rs) l), len)) (rm_to_op32 rm)
                        else
                          match alu_of_op alu_op, rm with
                          | Some a, DRmReg rdn =>
                              option_map (fun rd => (RIns (IAlu32 a (O32Reg rs) rd), len))
                                         (gpr_of_num rdn)
                          | _, _ => None
                          end
                    end
                | None => None
                end
            (* 11. ALU mem, %rd (op = 8*k + 3, k in {0,1,4,5,6,7}) *)
            else if (op mod 8 =? 3) && (op <? 64) then
              let alu_op := op / 8 in
              match decode_modrm rex_r rex_x rex_b r1 with
              | Some (rdn, rm, mlen, _) =>
                  let len := (pfx_len + 1 + mlen)%nat in
                  if rex_w then
                    if alu_op =? 7 then
                      match rdn, rm with
                      | 4, DRmRip disp => Some (RCmpRip RSp (pc + Z.of_nat len + disp), len)
                      | 0, DRmRip disp => Some (RCmpRip RAx (pc + Z.of_nat len + disp), len)
                      | _, _ => None
                      end
                    else None
                  else
                    match gpr_of_num rdn, rm_to_mem_op32 rm with
                    | Some rd, Some m =>
                        if alu_op =? 7 then Some (RIns (ICmp32 m (O32Reg rd)), len)
                        else option_map (fun a => (RIns (IAlu32 a m rd), len)) (alu_of_op alu_op)
                    | _, _ => None
                    end
              | None => None
              end
            (* 12. 32-bit shifts by 1 (0xD1 /4, /5) and by imm8 (0xC1 /4, /5) *)
            else if op =? 209 then
              if rex_w || rex_r then None
              else match decode_modrm false rex_x rex_b r1 with
                   | Some (4, DRmReg rdn, mlen, _) =>
                       option_map (fun d => (RIns (IAlu32 AluShl (O32Imm 1) d), (pfx_len + 1 + mlen)%nat))
                                  (gpr_of_num rdn)
                   | Some (5, DRmReg rdn, mlen, _) =>
                       option_map (fun d => (RIns (IAlu32 AluShr (O32Imm 1) d), (pfx_len + 1 + mlen)%nat))
                                  (gpr_of_num rdn)
                   | _ => None
                   end
            else if op =? 193 then
              if rex_w || rex_r then None
              else match decode_modrm false rex_x rex_b r1 with
                   | Some (4, DRmReg rdn, mlen, cnt :: _) =>
                       if byte_ok cnt then
                         option_map (fun d => (RIns (IAlu32 AluShl (O32Imm cnt) d), (pfx_len + 1 + mlen + 1)%nat))
                                    (gpr_of_num rdn)
                       else None
                   | Some (5, DRmReg rdn, mlen, cnt :: _) =>
                       if byte_ok cnt then
                         option_map (fun d => (RIns (IAlu32 AluShr (O32Imm cnt) d), (pfx_len + 1 + mlen + 1)%nat))
                                    (gpr_of_num rdn)
                       else None
                   | _ => None
                   end
            (* 13. 32-bit imull $imm, %rs, %rd (0x6B imm8, 0x69 imm32) *)
            else if op =? 107 then
              if rex_w then None
              else match decode_modrm rex_r rex_x rex_b r1 with
                   | Some (rdn, DRmReg rsn, mlen, immb :: _) =>
                       if byte_ok immb then
                         match gpr_of_num rsn, gpr_of_num rdn with
                         | Some s, Some d =>
                             Some (RIns (IImul32Imm (wrap32_s8 immb) s d), (pfx_len + 1 + mlen + 1)%nat)
                         | _, _ => None
                         end
                       else None
                   | _ => None
                   end
            else if op =? 105 then
              if rex_w then None
              else match decode_modrm rex_r rex_x rex_b r1 with
                   | Some (rdn, DRmReg rsn, mlen, r2) =>
                       match read_u32_list r2, gpr_of_num rsn, gpr_of_num rdn with
                       | Some (u, _), Some s, Some d =>
                           Some (RIns (IImul32Imm u s d), (pfx_len + 1 + mlen + 4)%nat)
                       | _, _, _ => None
                       end
                   | _ => None
                   end
            (* 14. testl (0xA9, 0x85, 0xF7 /0) and negl (0xF7 /3) *)
            else if op =? 169 then
              if has_rex then None
              else match read_u32_list r1 with
                   | Some (u, _) => Some (RIns (ITest32 (IRImm u) (IRReg RAx)), 5%nat)
                   | None => None
                   end
            else if op =? 133 then
              if rex_w then None
              else match decode_modrm rex_r rex_x rex_b r1 with
                   | Some (rsn, DRmReg rdn, mlen, _) =>
                       match gpr_of_num rsn, gpr_of_num rdn with
                       | Some s, Some d =>
                           Some (RIns (ITest32 (IRReg s) (IRReg d)), (pfx_len + 1 + mlen)%nat)
                       | _, _ => None
                       end
                   | _ => None
                   end
            else if op =? 247 then
              if rex_w || rex_r then None
              else match decode_modrm false rex_x rex_b r1 with
                   | Some (0, DRmReg rdn, mlen, r2) =>
                       match read_u32_list r2, gpr_of_num rdn with
                       | Some (u, _), Some d =>
                           Some (RIns (ITest32 (IRImm u) (IRReg d)), (pfx_len + 1 + mlen + 4)%nat)
                       | _, _ => None
                       end
                   | Some (3, DRmReg rdn, mlen, _) =>
                       option_map (fun d => (RIns (INeg32 d), (pfx_len + 1 + mlen)%nat))
                                  (gpr_of_num rdn)
                   | _ => None
                   end
            (* 15. Indirect call/jmp through %rbp (0xFF /2 = 0xD5, 0xFF /4 = 0xE5) *)
            else if op =? 255 then
              if has_rex then None
              else match r1 with
                   | 213 :: _ => Some (RIns ICallInd, 2%nat)
                   | 229 :: _ => Some (RIns ITailInd, 2%nat)
                   | _ => None
                   end
            else None
        end
  end.

(** ## Canonical Alignment NOP Recognition *)

Fixpoint list_prefix_eqb (pfx bs : list Z) : bool :=
  match pfx, bs with
  | [], _ => true
  | x :: xr, y :: yr => (x =? y) && list_prefix_eqb xr yr
  | _, [] => false
  end.

(** Exact multi-byte NOP encodings from GNU as / [Backend.Encode.nop_patterns]. *)
Definition canonical_nop_patterns : list (list Z) :=
  [[102; 102; 46; 15; 31; 132; 0; 0; 0; 0; 0];
   [102; 46; 15; 31; 132; 0; 0; 0; 0; 0];
   [102; 15; 31; 132; 0; 0; 0; 0; 0];
   [15; 31; 132; 0; 0; 0; 0; 0];
   [15; 31; 128; 0; 0; 0; 0];
   [102; 15; 31; 68; 0; 0];
   [15; 31; 68; 0; 0];
   [15; 31; 64; 0];
   [15; 31; 0];
   [102; 144];
   [144]].

Definition match_nop_len (bs : list Z) : option nat :=
  match bs with
  | 144 :: _ => Some 1%nat
  | 102 :: _ | 15 :: 31 :: _ =>
      let fix go (ps : list (list Z)) : option nat :=
        match ps with
        | [] => None
        | p :: r => if list_prefix_eqb p bs then Some (length p) else go r
        end in
      go canonical_nop_patterns
  | _ => None
  end.

(** ## Symbolic Context Resolution *)

Record dis_ctx := mkdctx {
  dc_trap : Z;
  dc_stack_limit : Z;
  dc_roots_limit : Z;
  dc_table_at : Z -> option string;
  dc_plt_at : Z -> option string;
  dc_func_at : Z -> option string;
  dc_local_pc : Z -> option nat
}.

Definition resolve_raw_ins (ctx : dis_ctx) (r : raw_sfi_ins) : option sfi_ins :=
  match r with
  | RIns i => Some i
  | RCmpRip RSp a => if a =? dc_stack_limit ctx then Some ICmpStackLimit else None
  | RCmpRip RAx a => if a =? dc_roots_limit ctx then Some ICmpRootsLimit else None
  | RCmpRip _ _ => None
  | RLeaRipRbp a => option_map ILeaTable (dc_table_at ctx a)
  | RJmp tgt =>
      if tgt =? dc_trap ctx then Some (IJmp TTrap)
      else match dc_local_pc ctx tgt with
           | Some lpc => Some (IJmp (TLocal lpc))
           | None => option_map ITailDirect (dc_func_at ctx tgt)
           end
  | RJcc cc tgt =>
      if tgt =? dc_trap ctx then Some (IJcc cc TTrap)
      else option_map (fun lpc => IJcc cc (TLocal lpc)) (dc_local_pc ctx tgt)
  | RCall tgt =>
      match dc_plt_at ctx tgt with
      | Some sym => Some (ICallRt sym)
      | None => option_map ICallDirect (dc_func_at ctx tgt)
      end
  end.

Definition decode_x86_one (ctx : dis_ctx) (pc : Z) (bs : list Z) : option (sfi_ins * nat) :=
  match decode_x86_raw pc bs with
  | None => None
  | Some (raw, len) => option_map (fun ins => (ins, len)) (resolve_raw_ins ctx raw)
  end.
