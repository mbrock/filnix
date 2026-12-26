(** Compile standalone SfiIr to x86-64 ELF shared objects in memory.
    The types below expose the extracted IR without the compiler internals.
    [NV] names a virtual register and [NC] holds an immediate word. *)

type nop = NV of Z.t | NC of Z.t
type nalu = AAdd | ASub | AMul | AAnd | AOr | AXor | AShl | AShr
type ncc = CEq | CNe | CSlt | CSle | CSgt | CSge | CUlt | CUle | CUgt | CUge

type ninst =
  | NEntryArgs of Z.t list
  | NMov of Z.t * nop
  | NLoadArena of Z.t * nop * Z.t
  | NAllocBox of Z.t * Z.t * nop list
  | NLoadRoot of Z.t * Z.t
  | NStoreRoot of Z.t * nop
  | NAlu of Z.t * nalu * nop * nop
  | NNeg of Z.t * nop
  | NCmp of Z.t * ncc * nop * nop
  | NCallDirect of Z.t * string * nop list * Z.t
  | NCallInd of Z.t * int * Z.t * Z.t * nop * nop list * Z.t
  | NCallRt of Z.t option * string * nop list * Z.t * bool

type njump =
  | NGoto of Z.t * nop list
  | NBranch of nop * Z.t * Z.t
  | NBranchCmp of ncc * nop * nop * Z.t * Z.t
  | NBranchBit0 of nop * Z.t * Z.t
  | NBranchReserve of Z.t * Z.t * Z.t * nop list
  | NRet of nop
  | NTailDirect of string * nop list
  | NTailInd of int * Z.t * Z.t * nop * nop list
  | NUnreachable

type nblock = {
  nb_id : Z.t;
  nb_phis : Z.t list;
  nb_insts : ninst list;
  nb_jump : njump;
  nb_cold : bool;
}

type nfunc = { nf_name : string; nf_nparams : int; nf_blocks : nblock list }
type sfi_ir_table = { sit_arity : int; sit_lo : Z.t; sit_entries : string list }

type sfi_ir_module = {
  sim_entry : nfunc;  (** The entry function is [anf_run] with no parameters. *)
  sim_funcs : nfunc list;
  sim_tables : sfi_ir_table list;
  sim_pool_words : Z.t list;
}

(** The raw ELF verifier reports image-relative addresses and counts. *)
type sfi_elf_info = {
  sei_bss_stack_limit : Z.t;
  sei_bss_roots_limit : Z.t;
  sei_rodata_pool : Z.t;
  sei_pool_words : Z.t;
  sei_funcs : int;
  sei_insns : int;
  sei_tables : int;
}

val verify_elf : string -> (sfi_elf_info, string) result
(** [verify_elf image] checks the ELF layout and decoded machine code. *)

val compile : sfi_ir_module -> (string * sfi_elf_info, string) result
(** [compile m] checks emitted instructions before encoding, then calls
    [verify_elf] on the exact bytes it returns. The proof concerns isolation
    under the SFI loader and runtime assumptions. It does not establish that
    the code computes the intended result. This library never loads code. *)
