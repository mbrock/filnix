(** Emitting a WebAssembly 32-bit binary module directly from Rocq avoids
    external toolchains such as LLVM, Emscripten, or Binaryen. This module
    defines a compact WebAssembly instruction and section AST covering the
    core MVP instructions used by 32-bit arena code plus the tail-call
    opcodes (`return_call` and `return_call_indirect`), and encodes complete
    `.wasm` binaries as byte lists using tail-recursive reverse accumulation
    so multi-megabyte modules encode in linear time and constant stack. *)

From Stdlib Require Import String ZArith List Ascii Bool.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Tail-Recursive Reverse Byte Accumulator

    Accumulating bytes onto a reversed list via [fold_left] and reversing
    once at the end avoids both quadratic list concatenation and OCaml stack
    overflows when encoding large code or data sections. *)

Definition rbuf : Type := list Z -> list Z.

Definition r_empty : rbuf := fun acc => acc.
Definition r_byte (b : Z) : rbuf := fun acc => Z.land b 255 :: acc.
Definition r_app (a b : rbuf) : rbuf := fun acc => b (a acc).

Definition r_concat (bs : list rbuf) : rbuf :=
  fun acc => fold_left (fun a f => f a) bs acc.

Definition r_bytes (xs : list Z) : rbuf :=
  fun acc => fold_left (fun a x => Z.land x 255 :: a) xs acc.

Definition r_append_rev (raw_rev : list Z) : rbuf :=
  fun acc => rev_append (rev raw_rev) acc.

Definition r_run (r : rbuf) : list Z := rev (r []).

(** ## LEB128 and Primitive Encodings

    WebAssembly encodes integers, indices, and byte counts with unsigned and
    signed LEB128, and encodes little-endian 32-bit words in data segments.
    Strings are UTF-8 byte vectors prefixed by their unsigned LEB128 length. *)

Fixpoint uleb128_go (fuel : nat) (n : Z) (acc : list Z) : list Z :=
  match fuel with
  | O => Z.land n 127 :: acc
  | S fuel' =>
      let lo := Z.land n 127 in
      let hi := Z.shiftr n 7 in
      if hi =? 0 then lo :: acc
      else uleb128_go fuel' hi (Z.lor lo 128 :: acc)
  end.

(** Unsigned LEB128 for non-negative integers up to 64 bits. *)
Definition r_u32 (n : Z) : rbuf :=
  uleb128_go 10%nat (if n <? 0 then 0 else n).

Definition r_nat (n : nat) : rbuf := r_u32 (Z.of_nat n).

Fixpoint sleb128_go (fuel : nat) (n : Z) (acc : list Z) : list Z :=
  match fuel with
  | O => Z.land n 127 :: acc
  | S fuel' =>
      let lo := Z.land n 127 in
      let hi := Z.shiftr n 7 in
      let sign := Z.land lo 64 in
      if ((hi =? 0) && (sign =? 0)) || ((hi =? -1) && negb (sign =? 0)) then
        lo :: acc
      else
        sleb128_go fuel' hi (Z.lor lo 128 :: acc)
  end.

(** Normalize a 32-bit integer into signed 32-bit range [-2^31, 2^31 - 1]. *)
Definition norm_i32 (k : Z) : Z :=
  let u := Z.land k 4294967295 in
  if 2147483648 <=? u then u - 4294967296 else u.

(** Signed LEB128 for 32-bit constants (normalized into [-2^31, 2^31 - 1]). *)
Definition r_i32 (n : Z) : rbuf :=
  sleb128_go 6%nat (norm_i32 n).

(** Little-endian 32-bit word (four raw bytes, for data segments). *)
Definition r_le32 (w : Z) : rbuf :=
  let b0 := Z.land w 255 in
  let b1 := Z.land (Z.shiftr w 8) 255 in
  let b2 := Z.land (Z.shiftr w 16) 255 in
  let b3 := Z.land (Z.shiftr w 24) 255 in
  fun acc => b3 :: b2 :: b1 :: b0 :: acc.

Fixpoint string_to_bytes (s : string) : list Z :=
  match s with
  | EmptyString => []
  | String c rest => Z.of_N (N_of_ascii c) :: string_to_bytes rest
  end.

Definition r_name (s : string) : rbuf :=
  let bs := string_to_bytes s in
  r_app (r_nat (length bs)) (r_bytes bs).

Definition r_vec {A : Type} (enc : A -> rbuf) (xs : list A) : rbuf :=
  fun acc => fold_left (fun a x => enc x a) xs (r_nat (length xs) acc).

(** Wrap a section payload with its section ID and byte-length prefix. *)
Definition r_section (sec_id : Z) (payload : rbuf) : rbuf :=
  fun acc =>
    let raw_rev := payload [] in
    r_append_rev raw_rev (r_nat (length raw_rev) (r_byte sec_id acc)).

(** ## WebAssembly Types and Instructions

    All arena values and pointers in [SfiIr] are 32-bit integers, so the
    value-type subset only needs [VT_i32]. Function types are represented by
    parameter and result lists, and instructions include structured control
    flow, tail calls, locals, globals, linear memory access, and integer ALU
    and comparison operations. *)

Inductive valtype : Type :=
| VT_i32.

Definition r_valtype (vt : valtype) : rbuf :=
  match vt with
  | VT_i32 => r_byte 127 (* 0x7f *)
  end.

Record functype := mkft {
  ft_params : list valtype;
  ft_results : list valtype
}.

Definition r_functype (ft : functype) : rbuf :=
  r_concat [r_byte 96; r_vec r_valtype (ft_params ft); r_vec r_valtype (ft_results ft)].

Inductive blocktype : Type :=
| BT_empty
| BT_val (vt : valtype).

Definition r_blocktype (bt : blocktype) : rbuf :=
  match bt with
  | BT_empty => r_byte 64 (* 0x40 *)
  | BT_val vt => r_valtype vt
  end.

Inductive winstr : Type :=
| WUnreachable
| WNop
| WBlock (bt : blocktype)
| WLoop (bt : blocktype)
| WIf (bt : blocktype)
| WElse
| WEnd
| WBr (depth : nat)
| WBrIf (depth : nat)
| WBrTable (targets : list nat) (dflt : nat)
| WReturn
| WCall (func_idx : nat)
| WCallIndirect (type_idx : nat) (table_idx : nat)
| WReturnCall (func_idx : nat)
| WReturnCallIndirect (type_idx : nat) (table_idx : nat)
| WDrop
| WSelect
| WLocalGet (idx : nat)
| WLocalSet (idx : nat)
| WLocalTee (idx : nat)
| WGlobalGet (idx : nat)
| WGlobalSet (idx : nat)
| WI32Load (align : nat) (offset : Z)
| WI32Store (align : nat) (offset : Z)
| WI32Const (k : Z)
| WI32Eqz
| WI32Eq
| WI32Ne
| WI32LtS
| WI32LtU
| WI32GtS
| WI32GtU
| WI32LeS
| WI32LeU
| WI32GeS
| WI32GeU
| WI32Add
| WI32Sub
| WI32Mul
| WI32And
| WI32Or
| WI32Xor
| WI32Shl
| WI32ShrS
| WI32ShrU.

Definition r_winstr (i : winstr) : rbuf :=
  match i with
  | WUnreachable => r_byte 0
  | WNop => r_byte 1
  | WBlock bt => r_app (r_byte 2) (r_blocktype bt)
  | WLoop bt => r_app (r_byte 3) (r_blocktype bt)
  | WIf bt => r_app (r_byte 4) (r_blocktype bt)
  | WElse => r_byte 5
  | WEnd => r_byte 11
  | WBr d => r_app (r_byte 12) (r_nat d)
  | WBrIf d => r_app (r_byte 13) (r_nat d)
  | WBrTable ts d => r_concat [r_byte 14; r_vec r_nat ts; r_nat d]
  | WReturn => r_byte 15
  | WCall f => r_app (r_byte 16) (r_nat f)
  | WCallIndirect ty tbl => r_concat [r_byte 17; r_nat ty; r_nat tbl]
  | WReturnCall f => r_app (r_byte 18) (r_nat f)
  | WReturnCallIndirect ty tbl => r_concat [r_byte 19; r_nat ty; r_nat tbl]
  | WDrop => r_byte 26
  | WSelect => r_byte 27
  | WLocalGet idx => r_app (r_byte 32) (r_nat idx)
  | WLocalSet idx => r_app (r_byte 33) (r_nat idx)
  | WLocalTee idx => r_app (r_byte 34) (r_nat idx)
  | WGlobalGet idx => r_app (r_byte 35) (r_nat idx)
  | WGlobalSet idx => r_app (r_byte 36) (r_nat idx)
  | WI32Load al off => r_concat [r_byte 40; r_nat al; r_u32 off]
  | WI32Store al off => r_concat [r_byte 54; r_nat al; r_u32 off]
  | WI32Const k => r_app (r_byte 65) (r_i32 k)
  | WI32Eqz => r_byte 69
  | WI32Eq => r_byte 70
  | WI32Ne => r_byte 71
  | WI32LtS => r_byte 72
  | WI32LtU => r_byte 73
  | WI32GtS => r_byte 74
  | WI32GtU => r_byte 75
  | WI32LeS => r_byte 76
  | WI32LeU => r_byte 77
  | WI32GeS => r_byte 78
  | WI32GeU => r_byte 79
  | WI32Add => r_byte 106
  | WI32Sub => r_byte 107
  | WI32Mul => r_byte 108
  | WI32And => r_byte 113
  | WI32Or => r_byte 114
  | WI32Xor => r_byte 115
  | WI32Shl => r_byte 116
  | WI32ShrS => r_byte 117
  | WI32ShrU => r_byte 118
  end.

Definition r_expr (instrs : list winstr) : rbuf :=
  fun acc => r_byte 11 (fold_left (fun a i => r_winstr i a) instrs acc).

(** ## Module Sections and Binary Encoding

    A [wmodule] carries the standard WebAssembly sections in binary order:
    types, imports, defined functions, optional indirect call table, defined
    globals, exports, optional element segment, code bodies, and optional
    active data segment for constant pool words. *)

Inductive wimport_desc : Type :=
| WImpFunc (type_idx : nat)
| WImpMem (min_pages : Z)
| WImpGlobal (vt : valtype) (mut : bool).

Record wimport := mkwimp {
  wi_mod : string;
  wi_name : string;
  wi_desc : wimport_desc
}.

Definition r_import (imp : wimport) : rbuf :=
  let desc :=
    match wi_desc imp with
    | WImpFunc ty => r_app (r_byte 0) (r_nat ty)
    | WImpMem min_p => r_concat [r_byte 2; r_byte 0; r_u32 min_p]
    | WImpGlobal vt mut => r_concat [r_byte 3; r_valtype vt; r_byte (if mut then 1 else 0)]
    end in
  r_concat [r_name (wi_mod imp); r_name (wi_name imp); desc].

Record wglobal := mkwglob {
  wg_type : valtype;
  wg_mut : bool;
  wg_init : Z
}.

Definition r_global (g : wglobal) : rbuf :=
  r_concat [r_valtype (wg_type g); r_byte (if wg_mut g then 1 else 0);
            r_expr [WI32Const (wg_init g)]].

Inductive wexport_kind : Type :=
| WExpFunc
| WExpGlobal.

Record wexport := mkwexp {
  we_name : string;
  we_kind : wexport_kind;
  we_idx : nat
}.

Definition r_export (e : wexport) : rbuf :=
  let kind := match we_kind e with WExpFunc => 0 | WExpGlobal => 3 end in
  r_concat [r_name (we_name e); r_byte kind; r_nat (we_idx e)].

Record wfunc_body := mkwbody {
  wb_type : nat;
  wb_nlocals : nat;
  wb_code : list winstr
}.

Definition r_func_body (fb : wfunc_body) : rbuf :=
  fun acc =>
    let locals :=
      match wb_nlocals fb with
      | O => r_byte 0
      | n => r_concat [r_byte 1; r_nat n; r_valtype VT_i32]
      end in
    let raw_rev := r_expr (wb_code fb) (locals []) in
    r_append_rev raw_rev (r_nat (length raw_rev) acc).

Record wdata_seg := mkwdata {
  wd_offset : Z;
  wd_words : list Z
}.

Definition r_data_seg (d : wdata_seg) : rbuf :=
  fun acc =>
    let nbytes := 4 * Z.of_nat (length (wd_words d)) in
    let hdr := r_concat [r_byte 0; r_expr [WI32Const (wd_offset d)]; r_u32 nbytes] acc in
    fold_left (fun a w => r_le32 w a) (wd_words d) hdr.

Record wmodule := mkwmod {
  wm_types : list functype;
  wm_imports : list wimport;
  wm_funcs : list wfunc_body;
  wm_table_elems : list nat;
  wm_globals : list wglobal;
  wm_exports : list wexport;
  wm_data : list wdata_seg
}.

(** Encode a complete WebAssembly 32-bit binary module starting with the
    `\0asm` magic bytes and version `1`. *)
Definition encode_wmodule (m : wmodule) : list Z :=
  let header := r_bytes [0; 97; 115; 109; 1; 0; 0; 0] in
  let sec_type :=
    match wm_types m with
    | [] => r_empty
    | ts => r_section 1 (r_vec r_functype ts)
    end in
  let sec_import :=
    match wm_imports m with
    | [] => r_empty
    | imps => r_section 2 (r_vec r_import imps)
    end in
  let sec_func :=
    match wm_funcs m with
    | [] => r_empty
    | fs => r_section 3 (r_vec (fun fb => r_nat (wb_type fb)) fs)
    end in
  let sec_table :=
    match wm_table_elems m with
    | [] => r_empty
    | es =>
        let n := length es in
        (* 1 table of funcref (0x70) with min = max = n (limits flag 0x01). *)
        r_section 4 (r_concat [r_byte 1; r_byte 112; r_byte 1; r_nat n; r_nat n])
    end in
  let sec_global :=
    match wm_globals m with
    | [] => r_empty
    | gs => r_section 6 (r_vec r_global gs)
    end in
  let sec_export :=
    match wm_exports m with
    | [] => r_empty
    | exps => r_section 7 (r_vec r_export exps)
    end in
  let sec_elem :=
    match wm_table_elems m with
    | [] => r_empty
    | es =>
        (* 1 active element segment for table 0 at offset 0. *)
        r_section 9 (r_concat [r_byte 1; r_byte 0; r_expr [WI32Const 0]; r_vec r_nat es])
    end in
  let sec_code :=
    match wm_funcs m with
    | [] => r_empty
    | fs => r_section 10 (r_vec r_func_body fs)
    end in
  let sec_data :=
    match wm_data m with
    | [] => r_empty
    | ds => r_section 11 (r_vec r_data_seg ds)
    end in
  r_run (r_concat [header; sec_type; sec_import; sec_func; sec_table;
                   sec_global; sec_export; sec_elem; sec_code; sec_data]).
