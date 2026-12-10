(** Verifying a raw ELF64 shared object directly from its bytes closes the
    gap between structured assembly lines and the executable image passed
    to `dlopen`. This module parses an ELF64 x86-64 shared object through
    an abstract byte accessor, validates every structural and relocation
    invariant, decodes the entire `.text` section with
    [AnfSfiDisasm.decode_x86_raw], verifies `anf_trap`, `anf_main`, and
    every `anf_applyN` entry stub byte-for-byte, and runs the Rocq-proved
    verifier [AnfSfiValid.sfi_valid] on the decoded machine code.

    On success, [verify_sfi_elf] returns an [sfi_elf_info] record carrying
    the verified virtual-address offsets of `anf_stack_limit`,
    `anf_roots_limit`, and `anf_pool` together with the verified pool word
    count. The Fil-C SFI entry door combines those offsets with the
    runtime load bias from `dladdr` so that the loaded image cannot redirect
    slot bindings or forge pool bounds. *)

From Stdlib Require Import String ZArith List Ascii Bool.
From Nanofil Require Import Maps.
From Backend Require Import Text Encode.
From Anf Require Import AnfSfi AnfSfiValid AnfSfiDecode AnfSfiDisasm.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Result Types and Little-Endian Byte Readers *)

Record sfi_elf_info := mksfielf {
  sei_bss_stack_limit : Z;
  sei_bss_roots_limit : Z;
  sei_rodata_pool : Z;
  sei_pool_words : Z;
  sei_funcs : nat;
  sei_insns : nat;
  sei_tables : nat
}.

Inductive elf_verify_result :=
| ElfOk (info : sfi_elf_info)
| ElfErr (msg : string).

Section WithImage.

Variable img_len : Z.
Variable img_b : Z -> Z.

Definition in_range (off sz : Z) : bool :=
  (0 <=? off) && (0 <=? sz) && (off + sz <=? img_len).

Definition rd8 (off : Z) : Z :=
  if (0 <=? off) && (off <? img_len) then Z.land (img_b off) 255 else 0.

Definition rd16 (off : Z) : Z :=
  rd8 off + 256 * rd8 (off + 1).

Definition rd32 (off : Z) : Z :=
  rd8 off + 256 * (rd8 (off + 1) + 256 * (rd8 (off + 2) + 256 * rd8 (off + 3))).

Definition rd64 (off : Z) : Z :=
  rd32 off + 4294967296 * rd32 (off + 4).

Definition rd_s32 (off : Z) : Z := sign_ext32 (rd32 off).

Definition byte_mask : Z := 255.

Definition read_slice_fast (pos hi : Z) : list Z :=
  let n := Z.to_nat (Z.min 12 (hi - pos)) in
  let fix go (k : nat) (p : Z) (acc : list Z) : list Z :=
    match k with
    | O => acc
    | S k' => go k' (p - 1) (Z.land (img_b p) byte_mask :: acc)
    end in
  go n (pos + Z.of_nat n - 1) [].

Definition match_bytes_at (off : Z) (pat : list Z) : bool :=
  let fix go (p : Z) (bs : list Z) : bool :=
    match bs with
    | [] => true
    | x :: r =>
        if (0 <=? p) && (p <? img_len) && (rd8 p =? x) then go (p + 1) r
        else false
    end in
  go off pat.

Definition read_cstr (base lim off : Z) : option string :=
  if negb ((0 <=? off) && (off <? lim)) then None
  else
    let fix go (fuel : nat) (p : Z) (acc : list ascii) : option string :=
      match fuel with
      | O => None
      | S fuel' =>
          if lim <=? p then None
          else
            let c := rd8 (base + p) in
            if c =? 0 then
              Some (fold_left (fun s ch => String ch s) acc EmptyString)
            else if (32 <=? c) && (c <=? 126) then
              go fuel' (p + 1) (ascii_of_nat (Z.to_nat c) :: acc)
            else None
      end in
    go 256%nat off [].

Definition all_zero_range (off sz : Z) : bool :=
  let fix go (fuel : nat) (p : Z) : bool :=
    match fuel with
    | O => true
    | S fuel' => if rd8 p =? 0 then go fuel' (p + 1) else false
    end in
  if negb (in_range off sz) then false
  else go (Z.to_nat sz) off.

(** ## ELF64 Program Header and Section Header Parsing *)

Record phdr_info := mkphdr {
  ph_type : Z;
  ph_flags : Z;
  ph_off : Z;
  ph_vaddr : Z;
  ph_filesz : Z;
  ph_memsz : Z;
  ph_align : Z
}.

Record shdr_info := mkshdr {
  sh_idx : Z;
  sh_name : string;
  sh_type : Z;
  sh_flags : Z;
  sh_addr : Z;
  sh_off : Z;
  sh_size : Z;
  sh_link : Z;
  sh_info : Z;
  sh_align : Z;
  sh_entsize : Z
}.

Definition parse_phdrs (phoff phnum : Z) : option (list phdr_info) :=
  let fix go (fuel : nat) (i : Z) (acc : list phdr_info) : option (list phdr_info) :=
    match fuel with
    | O => Some (rev acc)
    | S fuel' =>
        let p := phoff + 56 * i in
        let ph := mkphdr (rd32 p) (rd32 (p + 4)) (rd64 (p + 8)) (rd64 (p + 16))
                         (rd64 (p + 32)) (rd64 (p + 40)) (rd64 (p + 48)) in
        go fuel' (i + 1) (ph :: acc)
    end in
  if negb ((1 <=? phnum) && (phnum <=? 16) && in_range phoff (56 * phnum)) then None
  else go (Z.to_nat phnum) 0 [].

Definition parse_shdrs (shoff shnum shstrndx : Z) : option (list shdr_info) :=
  if negb ((2 <=? shnum) && (shnum <=? 32) && (1 <=? shstrndx) && (shstrndx <? shnum)
           && in_range shoff (64 * shnum)) then None
  else
    let sp := shoff + 64 * shstrndx in
    let stype := rd32 (sp + 4) in
    let soff := rd64 (sp + 24) in
    let ssz := rd64 (sp + 32) in
    if negb ((stype =? 3) && (0 <? ssz) && in_range soff ssz) then None
    else
      let fix go (fuel : nat) (i : Z) (acc : list shdr_info) : option (list shdr_info) :=
        match fuel with
        | O => Some (rev acc)
        | S fuel' =>
            let p := shoff + 64 * i in
            let noff := rd32 p in
            let st := rd32 (p + 4) in
            let fl := rd64 (p + 8) in
            let ad := rd64 (p + 16) in
            let of_ := rd64 (p + 24) in
            let sz := rd64 (p + 32) in
            let lk := rd32 (p + 40) in
            let inf := rd32 (p + 44) in
            let al := rd64 (p + 48) in
            let es := rd64 (p + 56) in
            if i =? 0 then
              if (st =? 0) && (sz =? 0) then go fuel' (i + 1) acc else None
            else
              match read_cstr soff ssz noff with
              | None => None
              | Some nm =>
                  go fuel' (i + 1) (mkshdr i nm st fl ad of_ sz lk inf al es :: acc)
              end
        end in
      go (Z.to_nat shnum) 0 [].

Definition expected_sec_flags (nm : string) : option Z :=
  if existsb (String.eqb nm) [".hash"; ".dynsym"; ".dynstr"; ".rela.dyn"; ".rodata"]%string then Some 2
  else if existsb (String.eqb nm) [".text"; ".plt"]%string then Some 6
  else if existsb (String.eqb nm) [".data.rel.ro"; ".got"; ".dynamic"; ".data"; ".bss"]%string then Some 3
  else if String.eqb nm ".shstrtab"%string then Some 0
  else None.

Definition allowed_sec_header (s : shdr_info) : bool :=
  match expected_sec_flags (sh_name s) with
  | Some fl => sh_flags s =? fl
  | None => false
  end.

Definition no_dup_sec_names (secs : list shdr_info) : bool :=
  let fix go (l : list shdr_info) (seen : smap bool) : bool :=
    match l with
    | [] => true
    | s :: r =>
        match sm_find (sh_name s) seen with
        | Some true => false
        | _ => go r (sm_add (sh_name s) true seen)
        end
    end in
  go secs sm_empty.

Definition ranges_disjoint (rs : list (Z * Z)) : bool :=
  let fix check_one (a b : Z) (l : list (Z * Z)) : bool :=
    match l with
    | [] => true
    | (c, d) :: r => ((b <=? c) || (d <=? a)) && check_one a b r
    end in
  let fix go (l : list (Z * Z)) : bool :=
    match l with
    | [] => true
    | (a, b) :: r => (a <? b) && check_one a b r && go r
    end in
  go rs.

Definition insert_range (r : Z * Z) (l : list (Z * Z)) : list (Z * Z) :=
  let fix go (xs : list (Z * Z)) : list (Z * Z) :=
    match xs with
    | [] => [r]
    | x :: xr => if fst r <=? fst x then r :: xs else x :: go xr
    end in
  go l.

Definition sorted_ranges_disjoint (lo hi : Z) (l : list (Z * Z)) : bool :=
  let fix go (cur : Z) (xs : list (Z * Z)) : bool :=
    match xs with
    | [] => cur <=? hi
    | (a, b) :: xr => (cur <=? a) && (a <? b) && go b xr
    end in
  go lo l.

Definition find_sec (secs : list shdr_info) (nm : string) : option shdr_info :=
  find (fun s => String.eqb (sh_name s) nm) secs.

Definition sec_covered_by (s : shdr_info) (lo hi : Z) : bool :=
  (lo <=? sh_addr s) && (sh_addr s + sh_size s <=? hi).

(** ## Exact Byte-Level C Entry Stub Verification *)

Definition match_rsp_imm_op (op_ext : Z) (frame : Z) (pos : Z) : option Z :=
  if (0 <=? frame) && (frame <=? 127) then
    if match_bytes_at pos [72; 131; 192 + op_ext * 8 + 4; frame] then Some (pos + 4)
    else None
  else if (128 <=? frame) && (frame <=? 2147483647) then
    if match_bytes_at pos [72; 129; 192 + op_ext * 8 + 4] && (rd32 (pos + 3) =? frame) then
      Some (pos + 7)
    else None
  else None.

(** Match `mov{l|q} reg, off(%rsp)` (dir_store=true) or `mov{l|q} off(%rsp), reg`
    (dir_store=false) emitted by [Backend.Encode]. *)
Definition match_mov_rsp (w64 dir_store : bool) (rnum off pos : Z) : option Z :=
  let rr := 8 <=? rnum in
  let reg_lo := Z.land rnum 7 in
  let rex_opt :=
    if w64 || rr then [64 + (if w64 then 8 else 0) + (if rr then 4 else 0)] else [] in
  let op := if dir_store then 137 else 139 in
  if off =? 0 then
    let pat := rex_opt ++ [op; reg_lo * 8 + 4; 36] in
    if match_bytes_at pos pat then Some (pos + Z.of_nat (length pat)) else None
  else if (-128 <=? off) && (off <=? 127) then
    let pat := rex_opt ++ [op; 64 + reg_lo * 8 + 4; 36; Z.land off 255] in
    if match_bytes_at pos pat then Some (pos + Z.of_nat (length pat)) else None
  else
    let pat := rex_opt ++ [op; 128 + reg_lo * 8 + 4; 36] in
    let hlen := Z.of_nat (length pat) in
    if match_bytes_at pos pat && (rd_s32 (pos + hlen) =? off) then
      Some (pos + hlen + 4)
    else None.

Definition match_lea_rip (rnum : Z) (pos : Z) : option (Z * Z) :=
  let rr := 8 <=? rnum in
  let rex := 72 + (if rr then 4 else 0) in
  let modrm := Z.land rnum 7 * 8 + 5 in
  if match_bytes_at pos [rex; 141; modrm] then
    Some (pos + 7 + rd_s32 (pos + 3), pos + 7)
  else None.

Definition match_call_rel32 (pos : Z) : option (Z * Z) :=
  if match_bytes_at pos [232] then
    Some (pos + 5 + rd_s32 (pos + 1), pos + 5)
  else None.

Definition match_jcc_tgt (cc : Z) (pos : Z) : option (Z * Z) :=
  if match_bytes_at pos [112 + cc] then
    Some (pos + 2 + sign_ext8 (rd8 (pos + 1)), pos + 2)
  else if match_bytes_at pos [15; 128 + cc] then
    Some (pos + 6 + rd_s32 (pos + 2), pos + 6)
  else None.

Definition push_callee_bytes : list Z :=
  [83; 85; 65; 84; 65; 85; 65; 86; 65; 87].

Definition pop_callee_ret_bytes : list Z :=
  [65; 95; 65; 94; 65; 93; 65; 92; 93; 91; 195].

Definition load_state_bytes : list Z :=
  [68; 139; 32;            (* movl 0(%rax), %r12d *)
   68; 139; 104; 12;       (* movl 12(%rax), %r13d *)
   139; 72; 20;            (* movl 20(%rax), %ecx *)
   76; 141; 124; 136; 64]. (* leaq 64(%rax,%rcx,4), %r15 *)

(** Verify `anf_main` starting at [main_vaddr], returning
    [(anf_run_vaddr, main_end_vaddr)]. *)
Definition verify_c_main_bytes
  (stack_lim roots_lim rodata_pool poolw : Z)
  (plt_map : ZMap.t string) (main_vaddr : Z) : option (Z * Z) :=
  let check_plt addr expected :=
    match ZMap.find addr plt_map with
    | Some s => String.eqb s expected
    | None => false
    end in
  (* pushq rbx..r15; subq $8, %rsp; movq %rdi, %r14; movq %rsi, 0(%rsp) *)
  let p0 := main_vaddr in
  let hdr := push_callee_bytes ++ [72; 131; 236; 8; 73; 137; 254; 72; 137; 52; 36] in
  if negb (match_bytes_at p0 hdr) then None
  else
    let p1 := p0 + Z.of_nat (length hdr) in
    match match_lea_rip 2 p1 with (* leaq anf_stack_limit(%rip), %rdx *)
    | Some (sl_t, p2) =>
        if negb (sl_t =? stack_lim) then None
        else match match_lea_rip 1 p2 with (* leaq anf_roots_limit(%rip), %rcx *)
        | Some (rl_t, p3) =>
            if negb (rl_t =? roots_lim) then None
            else match match_call_rel32 p3 with (* call anf_native_enter@PLT *)
            | Some (ent_t, p4) =>
                if negb (check_plt ent_t "anf_native_enter"%string) then None
                else
                  let after_pool :=
                    if 0 <? poolw then
                      (* movq %r14, %rdi; movq 0(%rsp), %rsi *)
                      if negb (match_bytes_at p4 [76; 137; 247; 72; 139; 52; 36]) then None
                      else match match_lea_rip 2 (p4 + 7) with (* leaq anf_pool(%rip), %rdx *)
                      | Some (pl_t, p5) =>
                          if negb (pl_t =? rodata_pool) then None
                          else match match_call_rel32 p5 with (* call anf_lower_pool@PLT *)
                          | Some (lp_t, p6) =>
                              if check_plt lp_t "anf_lower_pool"%string then Some p6 else None
                          | None => None
                          end
                      | None => None
                      end
                    else Some p4 in
                  match after_pool with
                  | None => None
                  | Some p7 =>
                      (* movq 0(%rsp), %rax; load_state_bytes *)
                      let ld := [72; 139; 4; 36] ++ load_state_bytes in
                      if negb (match_bytes_at p7 ld) then None
                      else
                        let p8 := p7 + Z.of_nat (length ld) in
                        match match_call_rel32 p8 with (* call anf_run *)
                        | Some (run_t, p9) =>
                            (* movq 0(%rsp), %rcx; movl %r12d, 0(%rcx); addq $8, %rsp; pop..ret *)
                            let epi := [72; 139; 12; 36; 68; 137; 33; 72; 131; 196; 8] ++ pop_callee_ret_bytes in
                            if match_bytes_at p9 epi then
                              Some (run_t, p9 + Z.of_nat (length epi))
                            else None
                        | None => None
                        end
                  end
            | None => None
            end
        | None => None
        end
    | None => None
    end.

(** Verify `anf_applyN` starting at [apply_vaddr], returning
    [(tbl_vaddr, count, apply_end_vaddr)]. *)
Definition verify_c_apply_bytes
  (n : nat) (trap_vaddr stack_lim roots_lim : Z)
  (plt_map : ZMap.t string) (apply_vaddr : Z) : option (Z * Z * Z) :=
  let check_plt addr expected :=
    match ZMap.find addr plt_map with
    | Some s => String.eqb s expected
    | None => false
    end in
  let out_bytes := 8 * Z.of_nat (n - 6) in
  let st_off := out_bytes in
  let fid_off := out_bytes + 8 in
  let arg_off (i : nat) := out_bytes + 16 + 4 * Z.of_nat i in
  let needed := out_bytes + 16 + 4 * Z.of_nat n in
  let frame := 8 + 16 * ((needed + 7) / 16) in
  let match_save_in :=
    let fix go (i : nat) (p : Z) : option Z :=
      match i with
      | O => Some p
      | S i' =>
          match go i' p with
          | None => None
          | Some p' =>
              match i' with
              | 0%nat => match_mov_rsp false true 1 (arg_off 0%nat) p'
              | 1%nat => match_mov_rsp false true 8 (arg_off 1%nat) p'
              | 2%nat => match_mov_rsp false true 9 (arg_off 2%nat) p'
              | _ =>
                  let c_off := frame + 56 + 8 * Z.of_nat (i' - 3) in
                  match match_mov_rsp false false 0 c_off p' with
                  | Some p'' => match_mov_rsp false true 0 (arg_off i') p''
                  | None => None
                  end
              end
          end
      end in
    go n in
  let arg_rnum (i : nat) : option Z :=
    match i with
    | 0%nat => Some 7 | 1%nat => Some 6 | 2%nat => Some 2
    | 3%nat => Some 1 | 4%nat => Some 8 | 5%nat => Some 9
    | _ => None
    end in
  let match_load_out :=
    let fix go (i : nat) (p : Z) : option Z :=
      match i with
      | O => Some p
      | S i' =>
          match go i' p with
          | None => None
          | Some p' =>
              match arg_rnum i' with
              | Some rn => match_mov_rsp false false rn (arg_off i') p'
              | None =>
                  let o_off := 8 * Z.of_nat (i' - 6) in
                  match match_mov_rsp false false 0 (arg_off i') p' with
                  | Some p'' => match_mov_rsp false true 0 o_off p''
                  | None => None
                  end
              end
          end
      end in
    go n in
  if negb (match_bytes_at apply_vaddr push_callee_bytes) then None
  else match match_rsp_imm_op 5 frame (apply_vaddr + Z.of_nat (length push_callee_bytes)) with
  | None => None
  | Some p1 =>
      if negb (match_bytes_at p1 [73; 137; 254]) then None (* movq %rdi, %r14 *)
      else match match_mov_rsp true true 6 st_off (p1 + 3) with
      | None => None
      | Some p2 =>
          match match_mov_rsp false true 2 fid_off p2 with
          | None => None
          | Some p3 =>
              match match_save_in p3 with
              | None => None
              | Some p4 =>
                  match match_lea_rip 2 p4 with
                  | Some (sl_t, p5) =>
                      if negb (sl_t =? stack_lim) then None
                      else match match_lea_rip 1 p5 with
                      | Some (rl_t, p6) =>
                          if negb (rl_t =? roots_lim) then None
                          else match match_call_rel32 p6 with
                          | Some (ent_t, p7) =>
                              if negb (check_plt ent_t "anf_native_enter"%string) then None
                              else match match_mov_rsp true false 0 st_off p7 with
                              | None => None
                              | Some p8 =>
                                  if negb (match_bytes_at p8 load_state_bytes) then None
                                  else
                                    let p9 := p8 + Z.of_nat (length load_state_bytes) in
                                    match match_mov_rsp false false 0 fid_off p9 with
                                    | None => None
                                    | Some p10 =>
                                        (* subl $k, %eax : 83 e8 ib | 2d id *)
                                        let p11_opt :=
                                          if match_bytes_at p10 [131; 232] then Some (p10 + 3)
                                          else if match_bytes_at p10 [45] then Some (p10 + 5)
                                          else None in
                                        match p11_opt with
                                        | None => None
                                        | Some p11 =>
                                            (* testl $1, %eax : a9 01 00 00 00 *)
                                            if negb (match_bytes_at p11 [169; 1; 0; 0; 0]) then None
                                            else match match_jcc_tgt 5 (p11 + 5) with (* jnz anf_trap *)
                                            | Some (t1, p12) =>
                                                if negb (t1 =? trap_vaddr) then None
                                                else
                                                  (* cmpl $(2*count), %eax : 83 f8 ib | 3d id *)
                                                  let cmp_opt :=
                                                    if match_bytes_at p12 [131; 248] then
                                                      Some (wrap32_s8 (rd8 (p12 + 2)), p12 + 3)
                                                    else if match_bytes_at p12 [61] then
                                                      Some (rd32 (p12 + 1), p12 + 5)
                                                    else None in
                                                  match cmp_opt with
                                                  | Some (two_cnt, p13) =>
                                                      if negb ((0 <? two_cnt) && (two_cnt mod 2 =? 0)) then None
                                                      else match match_jcc_tgt 3 p13 with (* jae anf_trap *)
                                                      | Some (t2, p14) =>
                                                          if negb (t2 =? trap_vaddr) then None
                                                          else match match_lea_rip 5 p14 with (* leaq tbl(%rip), %rbp *)
                                                          | Some (tbl_vaddr, p15) =>
                                                              (* movq 0(%rbp,%rax,4), %rbp : 48 8b 6c 85 00 *)
                                                              if negb (match_bytes_at p15 [72; 139; 108; 133; 0]) then None
                                                              else match match_load_out (p15 + 5) with
                                                              | None => None
                                                              | Some p16 =>
                                                                  (* call *%rbp : ff d5 *)
                                                                  if negb (match_bytes_at p16 [255; 213]) then None
                                                                  else match match_mov_rsp true false 1 st_off (p16 + 2) with
                                                                  | None => None
                                                                  | Some p17 =>
                                                                      (* movl %r12d, 0(%rcx) : 44 89 21 *)
                                                                      if negb (match_bytes_at p17 [68; 137; 33]) then None
                                                                      else match match_rsp_imm_op 0 frame (p17 + 3) with
                                                                      | None => None
                                                                      | Some p18 =>
                                                                          if match_bytes_at p18 pop_callee_ret_bytes then
                                                                            Some (tbl_vaddr, two_cnt / 2,
                                                                                  p18 + Z.of_nat (length pop_callee_ret_bytes))
                                                                          else None
                                                                      end
                                                                  end
                                                              end
                                                          | None => None
                                                          end
                                                      | None => None
                                                      end
                                                  | None => None
                                                  end
                                            | None => None
                                            end
                                        end
                                    end
                              end
                          | None => None
                          end
                      | None => None
                      end
                  | None => None
                  end
              end
          end
      end
  end.

(** ## Dynamic Table, Symbol, Relocation, and PLT Verification *)

Definition parse_dynamic (dyn_off dyn_sz : Z) : option (list (Z * Z)) :=
  if negb ((dyn_sz mod 16 =? 0) && (0 <? dyn_sz) && in_range dyn_off dyn_sz) then None
  else
    let fix go (fuel : nat) (p : Z) (acc : list (Z * Z)) : option (list (Z * Z)) :=
      match fuel with
      | O => None
      | S fuel' =>
          let tag := rd64 p in
          let val := rd64 (p + 8) in
          if tag =? 0 then
            if val =? 0 then Some (rev acc) else None
          else if existsb (Z.eqb tag) [4; 5; 6; 7; 8; 9; 10; 11] then
            go fuel' (p + 16) ((tag, val) :: acc)
          else None
      end in
    go (Z.to_nat (dyn_sz / 16)) dyn_off [].

Definition dyn_find (ds : list (Z * Z)) (tag : Z) : option Z :=
  match find (fun p => fst p =? tag) ds with
  | Some (_, v) => Some v
  | None => None
  end.

Definition no_dup_dyn_tags (ds : list (Z * Z)) : bool :=
  let fix go (l : list (Z * Z)) (seen : ZMap.t bool) : bool :=
    match l with
    | [] => true
    | (t, _) :: r =>
        match ZMap.find t seen with
        | Some true => false
        | _ => go r (ZMap.add t true seen)
        end
    end in
  go ds (ZMap.empty bool).

Definition import_allowed (poolw : Z) (nm : string) : bool :=
  String.eqb nm "anf_native_enter"%string
  || ((0 <? poolw) && String.eqb nm "anf_lower_pool"%string)
  || existsb (fun e => String.eqb (rt_sym e) nm) sfi_runtime_allowlist.

Definition parse_dynsym (poolw text_shndx text_lo text_hi : Z)
  (dsym_off dsym_sz dstr_off dstr_sz : Z)
  : option (ZMap.t string * list (string * Z * Z)) :=
  if negb ((dsym_sz mod 24 =? 0) && (24 <=? dsym_sz) && in_range dsym_off dsym_sz
           && in_range dstr_off dstr_sz && all_zero_range dsym_off 24) then None
  else
    let nsym := dsym_sz / 24 in
    let fix go (fuel : nat) (i : Z) (imps : ZMap.t string) (exps : list (string * Z * Z))
      : option (ZMap.t string * list (string * Z * Z)) :=
      match fuel with
      | O => Some (imps, rev exps)
      | S fuel' =>
          let p := dsym_off + 24 * i in
          let noff := rd32 p in
          let info := rd8 (p + 4) in
          let other := rd8 (p + 5) in
          let shndx := rd16 (p + 6) in
          let val := rd64 (p + 8) in
          let sz := rd64 (p + 16) in
          match read_cstr dstr_off dstr_sz noff with
          | None => None
          | Some nm =>
              if shndx =? 0 then
                if import_allowed poolw nm && ((info =? 16) || (info =? 18))
                   && (other =? 0) && (val =? 0) && (sz =? 0) then
                  go fuel' (i + 1) (ZMap.add i nm imps) exps
                else None
              else if (shndx =? text_shndx) && (info =? 18) && (other =? 0)
                      && (text_lo <=? val) && (val <? text_hi)
                      && (0 <? sz) && (val + sz <=? text_hi)
                      && is_c_entry_stub nm then
                go fuel' (i + 1) imps ((nm, val, sz) :: exps)
              else None
          end
      end in
    go (Z.to_nat (nsym - 1)) 1 (ZMap.empty string) [].

Definition parse_rela
  (got_lo got_hi relro_lo relro_hi text_lo text_hi : Z)
  (imps : ZMap.t string) (rela_off rela_sz : Z)
  : option (ZMap.t string * ZMap.t Z * Z * Z) :=
  if negb ((rela_sz mod 24 =? 0) && in_range rela_off rela_sz) then None
  else
    let nrel := rela_sz / 24 in
    let fix go (fuel : nat) (i : Z) (gm : ZMap.t string) (rm : ZMap.t Z) (gc rc : Z)
      : option (ZMap.t string * ZMap.t Z * Z * Z) :=
      match fuel with
      | O => Some (gm, rm, gc, rc)
      | S fuel' =>
          let p := rela_off + 24 * i in
          let roff := rd64 p in
          let rinfo := rd64 (p + 8) in
          let radd := rd64 (p + 16) in
          let rtype := rinfo mod 4294967296 in
          let rsym := rinfo / 4294967296 in
          if rtype =? 6 then (* R_X86_64_GLOB_DAT *)
            if (got_lo <=? roff) && (roff + 8 <=? got_hi) && ((roff - got_lo) mod 8 =? 0)
               && (radd =? 0) then
              match ZMap.find roff gm, ZMap.find rsym imps with
              | None, Some nm => go fuel' (i + 1) (ZMap.add roff nm gm) rm (gc + 1) rc
              | _, _ => None
              end
            else None
          else if rtype =? 8 then (* R_X86_64_RELATIVE *)
            if (relro_lo <=? roff) && (roff + 8 <=? relro_hi) && ((roff - relro_lo) mod 8 =? 0)
               && (rsym =? 0) && (text_lo <=? radd) && (radd <? text_hi) then
              match ZMap.find roff rm with
              | None => go fuel' (i + 1) gm (ZMap.add roff radd rm) gc (rc + 1)
              | Some _ => None
              end
            else None
          else None
      end in
    go (Z.to_nat nrel) 0 (ZMap.empty string) (ZMap.empty Z) 0 0.

Definition parse_plt (plt_lo plt_sz : Z) (got_map : ZMap.t string) : option (ZMap.t string) :=
  if negb ((plt_sz mod 8 =? 0) && in_range plt_lo plt_sz) then None
  else
    let nstub := plt_sz / 8 in
    let fix go (fuel : nat) (i : Z) (pm : ZMap.t string) : option (ZMap.t string) :=
      match fuel with
      | O => Some pm
      | S fuel' =>
          let p := plt_lo + 8 * i in
          if match_bytes_at p [255; 37] && match_bytes_at (p + 6) [102; 144] then
            let got_addr := p + 6 + rd_s32 (p + 2) in
            match ZMap.find got_addr got_map with
            | Some nm => go fuel' (i + 1) (ZMap.add p nm pm)
            | None => None
            end
          else None
      end in
    go (Z.to_nat nstub) 0 (ZMap.empty string).

(** ## Full `.text` Linear Disassembly and Function Partitioning *)

(** Scan every byte of `[text_lo, text_hi)`. Sorted, disjoint stub ranges
    in [stubs] are skipped cleanly without crossing into any stub interior;
    canonical alignment NOPs between functions are checked via
    [match_nop_len]; every other byte must decode cleanly via
    [decode_x86_raw]. *)
Definition scan_text_bytes (text_lo text_hi : Z) (stubs : list (Z * Z))
  : option (list (Z * raw_sfi_ins * bool)) :=
  let fix go (fuel : nat) (pos : Z) (after_gap : bool) (sts : list (Z * Z))
             (acc : list (Z * raw_sfi_ins * bool))
    : option (list (Z * raw_sfi_ins * bool)) :=
    if text_hi <=? pos then
      if (pos =? text_hi) && match sts with [] => true | _ => false end then
        Some (rev acc)
      else None
    else
      match fuel with
      | O => None
      | S fuel' =>
          match sts with
          | (s, e) :: rsts =>
              if pos =? s then
                if (pos <? e) && (e <=? text_hi) then go fuel' e true rsts acc
                else None
              else if s <? pos then None
              else
                let lim := s in
                let slice := read_slice_fast pos lim in
                match match_nop_len slice with
                | Some nlen =>
                    let pos' := pos + Z.of_nat nlen in
                    if pos' <=? lim then go fuel' pos' true sts acc else None
                | None =>
                    match decode_x86_raw pos slice with
                    | Some (raw, ilen) =>
                        let pos' := pos + Z.of_nat ilen in
                        if (0 <? Z.of_nat ilen) && (pos' <=? lim) then
                          go fuel' pos' false sts ((pos, raw, after_gap) :: acc)
                        else None
                    | None => None
                    end
                end
          | [] =>
              let slice := read_slice_fast pos text_hi in
              match match_nop_len slice with
              | Some nlen =>
                  let pos' := pos + Z.of_nat nlen in
                  if pos' <=? text_hi then go fuel' pos' true [] acc else None
              | None =>
                  match decode_x86_raw pos slice with
                  | Some (raw, ilen) =>
                      let pos' := pos + Z.of_nat ilen in
                      if (0 <? Z.of_nat ilen) && (pos' <=? text_hi) then
                        go fuel' pos' false [] ((pos, raw, after_gap) :: acc)
                      else None
                  | None => None
                  end
              end
          end
      end in
  go (Z.to_nat (text_hi - text_lo + 1)) text_lo true stubs [].

Definition collect_fn_seeds
  (run_addr roots_lim : Z) (relro_map : ZMap.t Z) (plt_map : ZMap.t string)
  (insns : list (Z * raw_sfi_ins * bool)) : ZMap.t bool :=
  let s0 := ZMap.add run_addr true (ZMap.empty bool) in
  let s1 := fold_left (fun m p => ZMap.add (snd p) true m) (ZMap.elements relro_map) s0 in
  let is_term (p : option raw_sfi_ins) : bool :=
    match p with
    | None => true
    | Some (RIns IRet) | Some (RIns IUd2) | Some (RIns ITailInd) | Some (RJmp _) => true
    | _ => false
    end in
  let fix go (prev : option raw_sfi_ins) (l : list (Z * raw_sfi_ins * bool)) (m : ZMap.t bool)
    : ZMap.t bool :=
    match l with
    | [] => m
    | (addr, raw, gap) :: r =>
        let m1 := if gap then ZMap.add addr true m else m in
        let m2 :=
          match raw with
          | RIns (ISubRsp _) => if is_term prev then ZMap.add addr true m1 else m1
          | RIns (ILeaRoot _ RAx) =>
              if is_term prev then
                match r with
                | (_, RCmpRip RAx rl, false) :: _ =>
                    if rl =? roots_lim then ZMap.add addr true m1 else m1
                | _ => m1
                end
              else m1
          | RCall tgt =>
              match ZMap.find tgt plt_map with
              | Some _ => m1
              | None => ZMap.add tgt true m1
              end
          | RJmp tgt =>
              match prev with
              | Some (RIns (IAddRsp _)) => ZMap.add tgt true m1
              | _ => m1
              end
          | _ => m1
          end in
        go (Some raw) r m2
    end in
  go None insns s1.

Definition split_into_chunks
  (seeds : ZMap.t bool) (insns : list (Z * raw_sfi_ins * bool))
  : option (list (Z * Z * list (Z * raw_sfi_ins))) :=
  let seed_addrs := map fst (ZMap.elements seeds) in
  let fix drop_lt (a : Z) (ss : list Z) : bool * list Z :=
    match ss with
    | [] => (false, [])
    | s :: r =>
        if s <? a then drop_lt a r
        else if s =? a then (true, r)
        else (false, ss)
    end in
  let fix go (cur : option (Z * Z * list (Z * raw_sfi_ins)))
             (ss : list Z)
             (l : list (Z * raw_sfi_ins * bool))
             (acc : list (Z * Z * list (Z * raw_sfi_ins)))
    : option (list (Z * Z * list (Z * raw_sfi_ins))) :=
    match l with
    | [] =>
        match cur with
        | None => Some (rev acc)
        | Some (a, hi, rs) => Some (rev ((a, hi, rev rs) :: acc))
        end
    | (addr, raw, _) :: r =>
        let '(is_start, ss') := drop_lt addr ss in
        if is_start then
          let acc' :=
            match cur with
            | None => acc
            | Some (a, hi, rs) => (a, hi, rev rs) :: acc
            end in
          go (Some (addr, addr, [(addr, raw)])) ss' r acc'
        else
          match cur with
          | None => None
          | Some (a, _, rs) => go (Some (a, addr, (addr, raw) :: rs)) ss' r acc
          end
    end in
  go None seed_addrs insns [].

Definition refine_seeds_cross_jmp
  (trap_addr : Z) (seeds : ZMap.t bool) (chunks : list (Z * Z * list (Z * raw_sfi_ins)))
  : ZMap.t bool * bool :=
  fold_left
    (fun acc ch =>
       let '(m, changed) := acc in
       let '(fstart, fend, body) := ch in
       fold_left
         (fun a2 p =>
            let '(m2, ch2) := a2 in
            match snd p with
            | RJmp tgt =>
                if (tgt =? trap_addr) || ((fstart <=? tgt) && (tgt <=? fend)) then a2
                else
                  match ZMap.find tgt m2 with
                  | Some true => a2
                  | _ => (ZMap.add tgt true m2, true)
                  end
            | _ => a2
            end) body (m, changed))
    chunks (seeds, false).

Definition build_local_pc_map
  (trap_addr fstart fend : Z) (body : list (Z * raw_sfi_ins)) : ZMap.t nat :=
  let tgts :=
    fold_left
      (fun tm p =>
         match snd p with
         | RJmp tgt | RJcc _ tgt =>
             if (tgt =? trap_addr) || negb ((fstart <=? tgt) && (tgt <=? fend)) then tm
             else ZMap.add tgt true tm
         | _ => tm
         end) body (ZMap.empty bool) in
  if ZMap.is_empty tgts then ZMap.empty nat
  else
    let sorted_tgts := map fst (ZMap.elements tgts) in
    let fix drop_lt (a : Z) (ts : list Z) : bool * list Z :=
      match ts with
      | [] => (false, [])
      | t :: r =>
          if t <? a then drop_lt a r
          else if t =? a then (true, r)
          else (false, ts)
      end in
    let fix go (idx : nat) (ts : list Z) (l : list (Z * raw_sfi_ins)) (m : ZMap.t nat)
      : ZMap.t nat :=
      match ts, l with
      | [], _ | _, [] => m
      | _, (addr, _) :: r =>
          let '(hit, ts') := drop_lt addr ts in
          let m' := if hit then ZMap.add addr idx m else m in
          go (S idx) ts' r m'
      end in
    go 0%nat sorted_tgts body (ZMap.empty nat).

Definition fn_name_of_addr (run_addr a : Z) : string :=
  if a =? run_addr then "anf_run"%string
  else ("anf_at_" ++ decimal a)%string.

(** ## Top-Level ELF64 SFI Verifier *)

Definition verify_sfi_elf : elf_verify_result :=
  (* 1. ELF64 header *)
  if negb (in_range 0 64) then ElfErr "truncated ELF header"%string
  else if negb (match_bytes_at 0 [127; 69; 76; 70; 2; 1; 1; 0; 0; 0; 0; 0; 0; 0; 0; 0]) then
    ElfErr "bad ELF64 identification"%string
  else if negb ((rd16 16 =? 3) && (rd16 18 =? 62) && (rd32 20 =? 1) && (rd64 24 =? 0)
                && (rd64 32 =? 64) && (rd16 52 =? 64) && (rd16 54 =? 56) && (rd16 58 =? 64)) then
    ElfErr "unexpected ELF64 header fields"%string
  else
    let phoff := rd64 32 in
    let shoff := rd64 40 in
    let phnum := rd16 56 in
    let shnum := rd16 60 in
    let shstrndx := rd16 62 in
    match parse_phdrs phoff phnum, parse_shdrs shoff shnum shstrndx with
    | None, _ => ElfErr "invalid program headers"%string
    | _, None => ElfErr "invalid section headers"%string
    | Some phdrs, Some secs =>
        (* 2. Section allowlist, flags, uniqueness, and key sections *)
        if negb (forallb allowed_sec_header secs && no_dup_sec_names secs) then
          ElfErr "disallowed, duplicate, or bad-flags ELF section"%string
        else
          match find_sec secs ".hash"%string, find_sec secs ".text"%string,
                find_sec secs ".bss"%string, find_sec secs ".dynsym"%string,
                find_sec secs ".dynstr"%string, find_sec secs ".rela.dyn"%string,
                find_sec secs ".got"%string, find_sec secs ".dynamic"%string with
          | Some s_hash, Some s_text, Some s_bss, Some s_dsym, Some s_dstr,
            Some s_rela, Some s_got, Some s_dyn =>
              let s_plt_opt := find_sec secs ".plt"%string in
              let s_relro_opt := find_sec secs ".data.rel.ro"%string in
              let s_rodata_opt := find_sec secs ".rodata"%string in
              let s_data_opt := find_sec secs ".data"%string in
              (* Check .hash, .data empty, .bss exactly 16 bytes *)
              let hash_ok := (sh_type s_hash =? 5) && (sh_addr s_hash =? sh_off s_hash)
                             && (8 <=? sh_size s_hash) && (sh_size s_hash mod 4 =? 0)
                             && in_range (sh_off s_hash) (sh_size s_hash) in
              let data_ok := match s_data_opt with None => true | Some d => sh_size d =? 0 end in
              let bss_ok := (sh_type s_bss =? 8) && (sh_size s_bss =? 16) && (sh_addr s_bss mod 8 =? 0) in
              if negb (hash_ok && data_ok && bss_ok) then ElfErr "bad .hash, .data, or .bss layout"%string
              else
                (* Check .rodata pool word count *)
                let ro_res : option (Z * Z) :=
                  match s_rodata_opt with
                  | None => Some (0, 0)
                  | Some sr =>
                      if sh_size sr =? 0 then Some (0, 0)
                      else if (sh_addr sr =? sh_off sr) && (sh_addr sr mod 4 =? 0)
                              && (8 <=? sh_size sr) && (sh_size sr mod 4 =? 0)
                              && in_range (sh_off sr) (sh_size sr) then
                        let pw := rd32 (sh_off sr) in
                        if (0 <? pw) && (4 * (1 + pw) =? sh_size sr) then Some (sh_addr sr, pw)
                        else None
                      else None
                  end in
                match ro_res with
                | None => ElfErr "invalid .rodata anf_pool header"%string
                | Some (rodata_pool, poolw) =>
                    (* 3. Program header checks: no W+X, non-overlapping PT_LOADs,
                          non-exec GNU_STACK, RELRO covers relro/got/dynamic,
                          single PF_X segment covering strictly .text + .plt *)
                    let ph_check :=
                      fold_left
                        (fun acc ph =>
                           let '(ok, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, loads) := acc in
                           if negb ok then acc
                           else if ph_type ph =? 1 then (* PT_LOAD *)
                             let fl := ph_flags ph in
                             let wx := negb (Z.land fl 2 =? 0) && negb (Z.land fl 1 =? 0) in
                             let basic := negb wx && (ph_off ph =? ph_vaddr ph)
                                          && (0 <? ph_memsz ph)
                                          && (ph_filesz ph <=? ph_memsz ph)
                                          && in_range (ph_off ph) (ph_filesz ph) in
                             let loads' := (ph_vaddr ph, ph_vaddr ph + ph_memsz ph) :: loads in
                             if negb basic then (false, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, loads)
                             else if negb (Z.land fl 1 =? 0) then (* PF_X *)
                               match exec_seg with
                               | None =>
                                   if (fl =? 5) && (ph_filesz ph =? ph_memsz ph) then
                                     (true, Some (ph_vaddr ph, ph_vaddr ph + ph_filesz ph),
                                      rw_seg, relro_seg, has_dyn, has_stk, loads')
                                   else (false, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, loads)
                               | Some _ => (false, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, loads)
                               end
                             else if negb (Z.land fl 2 =? 0) then (* PF_W *)
                               match rw_seg with
                               | None =>
                                   if fl =? 6 then
                                     (true, exec_seg, Some (ph_vaddr ph, ph_vaddr ph + ph_memsz ph),
                                      relro_seg, has_dyn, has_stk, loads')
                                   else (false, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, loads)
                               | Some _ => (false, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, loads)
                               end
                             else (fl =? 4, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, loads')
                           else if ph_type ph =? 2 then (* PT_DYNAMIC *)
                             if negb has_dyn && (ph_off ph =? sh_off s_dyn)
                                && (ph_vaddr ph =? sh_addr s_dyn) && (ph_filesz ph =? sh_size s_dyn)
                             then (true, exec_seg, rw_seg, relro_seg, true, has_stk, loads)
                             else (false, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, loads)
                           else if ph_type ph =? 1685382481 then (* PT_GNU_STACK *)
                             if negb has_stk && (ph_flags ph =? 6)
                             then (true, exec_seg, rw_seg, relro_seg, has_dyn, true, loads)
                             else (false, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, loads)
                           else if ph_type ph =? 1685382482 then (* PT_GNU_RELRO *)
                             match relro_seg with
                             | None =>
                                 (true, exec_seg, rw_seg,
                                  Some (ph_vaddr ph, ph_vaddr ph + ph_memsz ph), has_dyn, has_stk, loads)
                             | Some _ => (false, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, loads)
                             end
                           else (false, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, loads))
                        phdrs (true, None, None, None, false, false, []) in
                    let '(ph_ok, exec_seg, rw_seg, relro_seg, has_dyn, has_stk, load_segs) := ph_check in
                    match ph_ok && ranges_disjoint load_segs, exec_seg, rw_seg, relro_seg, has_dyn, has_stk with
                    | true, Some (ex_lo, ex_hi), Some (rw_lo, rw_hi), Some (rr_lo, rr_hi), true, true =>
                        let text_lo := sh_addr s_text in
                        let text_hi := text_lo + sh_size s_text in
                        let plt_lo := match s_plt_opt with Some sp => sh_addr sp | None => text_hi end in
                        let plt_sz := match s_plt_opt with Some sp => sh_size sp | None => 0 end in
                        let plt_ok_align :=
                          match s_plt_opt with
                          | None => true
                          | Some sp => (sh_addr sp =? sh_off sp) && (text_hi <=? sh_addr sp)
                                       && all_zero_range text_hi (sh_addr sp - text_hi)
                          end in
                        let exec_exact :=
                          (sh_addr s_text =? sh_off s_text) && (0 <? sh_size s_text)
                          && (ex_lo =? text_lo) && (ex_hi =? plt_lo + plt_sz) && plt_ok_align in
                        let relro_cov :=
                          sec_covered_by s_got rr_lo rr_hi
                          && sec_covered_by s_dyn rr_lo rr_hi
                          && match s_relro_opt with
                             | None => true
                             | Some sr => sec_covered_by sr rr_lo rr_hi && (sh_addr sr =? sh_off sr)
                             end
                          && (sh_addr s_got =? sh_off s_got)
                          && (sh_addr s_dyn =? sh_off s_dyn)
                          && sec_covered_by s_bss rw_lo rw_hi
                          && match s_rodata_opt with
                             | None => true
                             | Some sr => negb (sec_covered_by sr rw_lo rw_hi)
                             end in
                        if negb (exec_exact && relro_cov) then
                          ElfErr "segment coverage check failed"%string
                        else
                          (* 4. .dynamic *)
                          match parse_dynamic (sh_off s_dyn) (sh_size s_dyn) with
                          | None => ElfErr "disallowed or malformed .dynamic entries"%string
                          | Some dyn =>
                              let dyn_ok :=
                                no_dup_dyn_tags dyn &&
                                match dyn_find dyn 4, dyn_find dyn 5, dyn_find dyn 6, dyn_find dyn 10,
                                      dyn_find dyn 11, dyn_find dyn 7, dyn_find dyn 8, dyn_find dyn 9 with
                                | Some p_hash, Some p_str, Some p_sym, Some sz_str, Some es_sym,
                                  Some p_rel, Some sz_rel, Some es_rel =>
                                    (p_hash =? sh_addr s_hash)
                                    && (p_str =? sh_addr s_dstr) && (p_sym =? sh_addr s_dsym)
                                    && (sz_str =? sh_size s_dstr) && (es_sym =? 24)
                                    && (p_rel =? sh_addr s_rela) && (sz_rel =? sh_size s_rela)
                                    && (es_rel =? 24)
                                | _, _, _, _, _, _, _, _ => false
                                end in
                              if negb dyn_ok then ElfErr ".dynamic table mismatch"%string
                              else
                                (* 5. .dynsym *)
                                match parse_dynsym poolw (sh_idx s_text) text_lo text_hi
                                                   (sh_off s_dsym) (sh_size s_dsym)
                                                   (sh_off s_dstr) (sh_size s_dstr) with
                                | None => ElfErr "disallowed import or export in .dynsym"%string
                                | Some (imps, exps) =>
                                    let got_lo := sh_addr s_got in
                                    let got_hi := got_lo + sh_size s_got in
                                    let relro_lo := match s_relro_opt with Some s => sh_addr s | None => 0 end in
                                    let relro_sz := match s_relro_opt with Some s => sh_size s | None => 0 end in
                                    let relro_hi := relro_lo + relro_sz in
                                    (* 6. .rela.dyn *)
                                    match parse_rela got_lo got_hi relro_lo relro_hi text_lo text_hi
                                                     imps (sh_off s_rela) (sh_size s_rela) with
                                    | None => ElfErr "disallowed relocation in .rela.dyn"%string
                                    | Some (got_map, relro_map, gc, rc) =>
                                        if negb ((8 * gc =? sh_size s_got) && (8 * rc =? relro_sz)) then
                                          ElfErr ".got or .data.rel.ro not fully relocated"%string
                                        else
                                          (* 7. .plt *)
                                          match parse_plt plt_lo plt_sz got_map with
                                          | None => ElfErr "invalid .plt stub"%string
                                          | Some plt_map =>
                                              (* 8. anf_trap at text_lo, anf_main, and anf_applyN *)
                                              let trap_vaddr := text_lo in
                                              let stack_lim := sh_addr s_bss in
                                              let roots_lim := sh_addr s_bss + 8 in
                                              if negb (match_bytes_at trap_vaddr [15; 11]) then
                                                ElfErr "missing ud2 at anf_trap"%string
                                              else
                                                let stub_init := [(trap_vaddr, trap_vaddr + 2)] in
                                                let stub_res :=
                                                  fold_left
                                                    (fun acc p =>
                                                       let '(ok, run_opt, sts, tbls, seen) := acc in
                                                       if negb ok then acc
                                                       else
                                                         let '(nm, vaddr, st_sz) := p in
                                                         match sm_find nm seen with
                                                         | Some true => (false, run_opt, sts, tbls, seen)
                                                         | _ =>
                                                             let seen' := sm_add nm true seen in
                                                             if String.eqb nm "anf_main"%string then
                                                               match verify_c_main_bytes stack_lim roots_lim rodata_pool poolw plt_map vaddr with
                                                               | Some (run_a, end_a) =>
                                                                   if (text_lo <=? run_a) && (run_a <? text_hi)
                                                                      && (end_a - vaddr =? st_sz) then
                                                                     (true, Some run_a, insert_range (vaddr, end_a) sts, tbls, seen')
                                                                   else (false, run_opt, sts, tbls, seen')
                                                               | None => (false, run_opt, sts, tbls, seen')
                                                               end
                                                             else if str_prefix "anf_apply"%string nm then
                                                               match parse_nat_dec (str_drop 9 nm) with
                                                               | Some ar =>
                                                                   if (1 <=? ar)%nat && (ar <=? 16)%nat then
                                                                     match verify_c_apply_bytes ar trap_vaddr stack_lim roots_lim plt_map vaddr with
                                                                     | Some (t_addr, t_cnt, end_a) =>
                                                                         if (relro_lo <=? t_addr) && (t_addr + 8 * t_cnt <=? relro_hi)
                                                                            && ((t_addr - relro_lo) mod 8 =? 0)
                                                                            && (end_a - vaddr =? st_sz) then
                                                                           (true, run_opt, insert_range (vaddr, end_a) sts,
                                                                            (ar, t_addr, t_cnt) :: tbls, seen')
                                                                         else (false, run_opt, sts, tbls, seen')
                                                                     | None => (false, run_opt, sts, tbls, seen')
                                                                     end
                                                                   else (false, run_opt, sts, tbls, seen')
                                                               | None => (false, run_opt, sts, tbls, seen')
                                                               end
                                                             else (false, run_opt, sts, tbls, seen')
                                                         end)
                                                    exps (true, None, stub_init, [], sm_empty) in
                                                let '(st_ok, run_opt, stubs_sorted, raw_tbls_r, _) := stub_res in
                                                match st_ok && sorted_ranges_disjoint text_lo text_hi stubs_sorted, run_opt with
                                                | true, Some run_addr =>
                                                    (* Check that dispatch tables cover disjoint slices totaling all of .data.rel.ro *)
                                                    let raw_tbls := rev raw_tbls_r in
                                                    let '(cov_ok, cov_map, cov_cnt) :=
                                                      fold_left
                                                        (fun acc tb =>
                                                           let '(ok, cm, cnt) := acc in
                                                           if negb ok then acc
                                                           else
                                                             let '(_, ta, tc) := tb in
                                                             let fix mark (fuel : nat) (k : Z) (m : ZMap.t bool) : option (ZMap.t bool) :=
                                                               match fuel with
                                                               | O => Some m
                                                               | S fuel' =>
                                                                   let slot := ta + 8 * k in
                                                                   match ZMap.find slot m with
                                                                   | Some true => None
                                                                   | _ => mark fuel' (k + 1) (ZMap.add slot true m)
                                                                   end
                                                               end in
                                                             match mark (Z.to_nat tc) 0 cm with
                                                             | Some cm' => (true, cm', cnt + tc)
                                                             | None => (false, cm, cnt)
                                                             end)
                                                        raw_tbls (true, ZMap.empty bool, 0) in
                                                    if negb (cov_ok && (8 * cov_cnt =? relro_sz)) then
                                                      ElfErr "dispatch tables do not partition .data.rel.ro"%string
                                                    else
                                                      (* 9. Linearly disassemble every byte of .text *)
                                                      match scan_text_bytes text_lo text_hi stubs_sorted with
                                                      | None => ElfErr "illegal or unmodeled x86-64 machine instruction in .text"%string
                                                      | Some insns =>
                                                          (* 10. Partition into functions (with cross-chunk tail-jmp refinement) *)
                                                          let seeds0 := collect_fn_seeds run_addr roots_lim relro_map plt_map insns in
                                                          let fix split_fix (fuel : nat) (sd : ZMap.t bool)
                                                            : option (list (Z * Z * list (Z * raw_sfi_ins))) :=
                                                            match fuel with
                                                            | O => split_into_chunks sd insns
                                                            | S fuel' =>
                                                                match split_into_chunks sd insns with
                                                                | None => None
                                                                | Some chs =>
                                                                    let '(sd', ch) := refine_seeds_cross_jmp trap_vaddr sd chs in
                                                                    if ch then split_fix fuel' sd' else Some chs
                                                                end
                                                            end in
                                                          match split_fix 8%nat seeds0 with
                                                          | None => ElfErr "function partitioning failed"%string
                                                          | Some chunks =>
                                                              let fn_map :=
                                                                fold_left (fun m ch => let '(faddr, _, _) := ch in ZMap.add faddr (fn_name_of_addr run_addr faddr) m)
                                                                          chunks (ZMap.empty string) in
                                                              (* Build sfi_table list and table_addr_map *)
                                                              let '(tbls_ok, tables_r, tbl_addr_map) :=
                                                                fold_left
                                                                  (fun acc tb =>
                                                                     let '(ok, ts, tm) := acc in
                                                                     if negb ok then acc
                                                                     else
                                                                       let '(ar, ta, tc) := tb in
                                                                       let tname := ("anf_fns" ++ decimal (Z.of_nat ar))%string in
                                                                       let fix get_es (fuel : nat) (k : Z) (es : list string) : option (list string) :=
                                                                         match fuel with
                                                                         | O => Some (rev es)
                                                                         | S fuel' =>
                                                                             match ZMap.find (ta + 8 * k) relro_map with
                                                                             | Some faddr =>
                                                                                 match ZMap.find faddr fn_map with
                                                                                 | Some fnm => get_es fuel' (k + 1) (fnm :: es)
                                                                                 | None => None
                                                                                 end
                                                                             | None => None
                                                                             end
                                                                         end in
                                                                       match get_es (Z.to_nat tc) 0 [] with
                                                                       | Some es => (true, mkstbl tname ar es :: ts, ZMap.add ta tname tm)
                                                                       | None => (false, ts, tm)
                                                                       end)
                                                                  raw_tbls (true, [], ZMap.empty string) in
                                                              if negb tbls_ok then
                                                                ElfErr "dispatch table target not a function entry"%string
                                                              else
                                                                let tables := rev tables_r in
                                                                (* 11. Resolve every raw instruction to AnfSfi.sfi_ins *)
                                                                let res_chunks :=
                                                                  fold_left
                                                                    (fun acc ch =>
                                                                       match acc with
                                                                       | None => None
                                                                       | Some out =>
                                                                           let '(faddr, fend, body) := ch in
                                                                           let fnm := fn_name_of_addr run_addr faddr in
                                                                           let lpc_map := build_local_pc_map trap_vaddr faddr fend body in
                                                                           let ctx := mkdctx trap_vaddr stack_lim roots_lim
                                                                                             (fun a => ZMap.find a tbl_addr_map)
                                                                                             (fun a => ZMap.find a plt_map)
                                                                                             (fun a => ZMap.find a fn_map)
                                                                                             (fun a => ZMap.find a lpc_map) in
                                                                           let code_opt :=
                                                                             fold_left
                                                                               (fun ca p =>
                                                                                  match ca with
                                                                                  | None => None
                                                                                  | Some cs =>
                                                                                      match resolve_raw_ins ctx (snd p) with
                                                                                      | Some ins => Some (ins :: cs)
                                                                                      | None => None
                                                                                      end
                                                                                  end) body (Some []) in
                                                                           match code_opt with
                                                                           | None => None
                                                                           | Some cs_r => Some ((fnm, rev cs_r) :: out)
                                                                           end
                                                                       end)
                                                                    chunks (Some []) in
                                                                match res_chunks with
                                                                | None => ElfErr "unresolved branch, call, or RIP-relative target"%string
                                                                | Some assembled_r =>
                                                                    let assembled := rev assembled_r in
                                                                    (* 12. Untrusted frame/roots/arity inference (checked by sfi_valid) *)
                                                                    let tbl_m := fold_left (fun m t => sm_add (st_name t) (st_arity t) m) tables sm_empty in
                                                                    let pinned_0 := sm_add "anf_run"%string true sm_empty in
                                                                    let ar_0 := sm_add "anf_run"%string 0%nat sm_empty in
                                                                    let '(pinned, ar_1) :=
                                                                      fold_left (fun acc t =>
                                                                                   fold_left (fun a fn =>
                                                                                                (sm_add fn true (fst a), sm_add fn (st_arity t) (snd a)))
                                                                                             (st_entries t) acc)
                                                                                tables (pinned_0, ar_0) in
                                                                    let '(frames_m, roots_m, ar_2) :=
                                                                      fold_left (fun acc p =>
                                                                                   let '(fm, rm, am) := acc in
                                                                                   let '(nm, code) := p in
                                                                                   let fr := infer_frame_code code in
                                                                                   let rt := infer_roots_code code in
                                                                                   let am' :=
                                                                                     match sm_find nm pinned with
                                                                                     | Some true => am
                                                                                     | _ => sm_add nm (infer_stack_arity_code fr code) am
                                                                                     end in
                                                                                   (sm_add nm fr fm, sm_add nm rt rm, am'))
                                                                                assembled (sm_empty, sm_empty, ar_1) in
                                                                    let fix ar_fix (fuel : nat) (am : smap nat) : smap nat :=
                                                                      match fuel with
                                                                      | O => am
                                                                      | S fuel' =>
                                                                          let '(am', ch) :=
                                                                            fold_left (fun acc p =>
                                                                                         let '(m, c) := acc in
                                                                                         let '(nm, code) := p in
                                                                                         match sm_find nm pinned with
                                                                                         | Some true => (m, c)
                                                                                         | _ =>
                                                                                             let cur := match sm_find nm m with Some a => a | None => 0%nat end in
                                                                                             let nw := Nat.max cur (mask_to_arity (live_in_arg_mask m tbl_m code)) in
                                                                                             if (cur <? nw)%nat then (sm_add nm nw m, true) else (m, c)
                                                                                         end) assembled (am, false) in
                                                                          if ch then ar_fix fuel' am' else am'
                                                                      end in
                                                                    let ar_final := ar_fix 16%nat ar_2 in
                                                                    let funcs :=
                                                                      rev (fold_left (fun acc p =>
                                                                                        let '(nm, code) := p in
                                                                                        let ar := match sm_find nm ar_final with Some a => a | None => 0%nat end in
                                                                                        let fr := match sm_find nm frames_m with Some x => x | None => 0 end in
                                                                                        let rt := match sm_find nm roots_m with Some x => x | None => 0 end in
                                                                                        mksf nm ar fr rt code :: acc) assembled []) in
                                                                    let prog := mksp funcs tables sfi_runtime_allowlist in
                                                                    (* 13. Run the Rocq-proved SFI verifier *)
                                                                    if sfi_valid prog then
                                                                      ElfOk (mksfielf stack_lim roots_lim rodata_pool poolw
                                                                                      (length funcs) (length insns) (length tables))
                                                                    else
                                                                      match find (fun f => negb (check_func prog f)) funcs with
                                                                      | Some badf =>
                                                                          ElfErr ("sfi_valid rejected func " ++ sf_name badf
                                                                                  ++ " ar=" ++ decimal (Z.of_nat (sf_arity badf))
                                                                                  ++ " fr=" ++ decimal (sf_frame badf)
                                                                                  ++ " rt=" ++ decimal (sf_roots badf)
                                                                                  ++ " len=" ++ decimal (Z.of_nat (length (sf_code badf))))%string
                                                                      | None => ElfErr "sfi_valid rejected dispatch table"%string
                                                                      end
                                                                end
                                                            end
                                                      end
                                                | _, _ => ElfErr "invalid or missing anf_main / anf_applyN C entry stub"%string
                                                end
                                          end
                                    end
                                end
                          end
                    | _, _, _, _, _, _ => ElfErr "missing or invalid ELF64 program headers"%string
                    end
                end
          | _, _, _, _, _, _, _, _ => ElfErr "missing required ELF64 section"%string
          end
    end.

End WithImage.
