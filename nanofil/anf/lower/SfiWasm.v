(** Lowering an [SfiIr.sfi_ir_module] to WebAssembly 32-bit bytecode reuses
    the entire λANF representation, clustering, and arena-reservation
    pipeline in [AnfNative] while targeting a portable sandboxed runtime.
    This module translates each [SfiIr.nfunc] into structured WebAssembly
    control flow, lays out closure dispatch tables in a single `funcref`
    table, places constant pool words directly into an active data segment
    at the start of the arena, and delegates binary encoding to [WasmEncode].

    Linear memory is imported from `env.memory`. Shadow roots start at
    `anf_roots_base` at 64 KiB, and the 32-bit arena starts at
    `anf_arena_base` at 4 MiB. Three mutable `i32` globals are imported for
    the nursery cursor `env.young`, the nursery limit `env.nursery_end`, and
    the shadow-root byte pointer `env.rp`, allowing the host collector and
    allocating primitives to update them directly. *)

From Stdlib Require Import String ZArith List Ascii Bool.
From Nanofil Require Import Maps.
From Backend Require Import Text Order.
From Anf Require Import SfiIr WasmEncode.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Linear Memory Constants and Hash Maps

    The fixed arena and shadow-root base offsets fold directly into
    WebAssembly load and store `memarg.offset` immediates, eliminating extra
    base-register additions on every heap access. *)

Definition wasm_roots_base : Z := 65536.        (* 0x010000: 64 KiB *)
Definition wasm_arena_base : Z := 4194304.      (* 0x400000: 4 MiB  *)

Definition g_young : nat := 0%nat.
Definition g_nursery_end : nat := 1%nat.
Definition g_rp : nat := 2%nat.
Definition g_arena_base : nat := 3%nat.
Definition g_roots_base : nat := 4%nat.
Definition g_pool_words : nat := 5%nat.

Definition smap (A : Type) : Type := ZMap.t (list (string * A)).

Definition sm_empty {A : Type} : smap A := ZMap.empty _.

Definition sm_find {A : Type} (k : string) (m : smap A) : option A :=
  match ZMap.find (Maps.string_hash k 0) m with
  | None => None
  | Some bs =>
      match find (fun p => String.eqb (fst p) k) bs with
      | Some (_, v) => Some v
      | None => None
      end
  end.

Definition sm_add {A : Type} (k : string) (v : A) (m : smap A) : smap A :=
  let h := Maps.string_hash k 0 in
  let bs := match ZMap.find h m with Some l => l | None => [] end in
  ZMap.add h ((k, v) :: filter (fun p => negb (String.eqb (fst p) k)) bs) m.

(** ## Module-Level Tables: Types, Runtime Imports, and Function Indices

    Every function type in an [SfiIr] module has `i32` parameters and either
    zero or one `i32` result, so types are keyed by [(nparams, has_ret)].
    Runtime imports come first in the WebAssembly function index space,
    followed by `sim_entry`, `sim_funcs`, and the `anf_applyN` wrappers. *)

Definition type_key (nparams : nat) (has_ret : bool) : Z :=
  2 * Z.of_nat nparams + (if has_ret then 1 else 0).

Definition make_functype (nparams : nat) (has_ret : bool) : functype :=
  mkft (repeat VT_i32 nparams) (if has_ret then [VT_i32] else []).

Record type_tab := mkttab {
  tt_map : ZMap.t nat;
  tt_list_rev : list functype;
  tt_next : nat
}.

Definition tt_empty : type_tab := mkttab (ZMap.empty nat) [] 0%nat.

Definition tt_intern (nparams : nat) (has_ret : bool) (t : type_tab) : nat * type_tab :=
  let k := type_key nparams has_ret in
  match ZMap.find k (tt_map t) with
  | Some idx => (idx, t)
  | None =>
      let idx := tt_next t in
      (idx, mkttab (ZMap.add k idx (tt_map t))
                   (make_functype nparams has_ret :: tt_list_rev t)
                   (S idx))
  end.

Definition tt_find (nparams : nat) (has_ret : bool) (t : type_tab) : nat :=
  match ZMap.find (type_key nparams has_ret) (tt_map t) with
  | Some idx => idx
  | None => 0%nat
  end.

Record rt_sig := mkrtsig {
  rt_name : string;
  rt_nargs : nat;
  rt_has_ret : bool
}.

Record rt_tab := mkrttab {
  rt_map : smap nat;
  rt_list_rev : list rt_sig;
  rt_next : nat
}.

Definition rt_empty : rt_tab := mkrttab sm_empty [] 0%nat.

Definition rt_intern (sym : string) (nargs : nat) (has_ret : bool) (r : rt_tab) : rt_tab :=
  match sm_find sym (rt_map r) with
  | Some _ => r
  | None =>
      let idx := rt_next r in
      mkrttab (sm_add sym idx (rt_map r))
              (mkrtsig sym nargs has_ret :: rt_list_rev r)
              (S idx)
  end.

Definition collect_rt_inst (r : rt_tab) (i : ninst) : rt_tab :=
  match i with
  | NCallRt od sym args _ _ =>
      let has_ret := match od with Some _ => true | None => false end in
      rt_intern sym (length args) has_ret r
  | _ => r
  end.

Definition collect_rt_func (r : rt_tab) (nf : nfunc) : rt_tab :=
  fold_left (fun r b => fold_left collect_rt_inst (nb_insts b) r) (nf_blocks nf) r.

Record wasm_ctx := mkwctx {
  wc_types : type_tab;
  wc_rt : smap nat;
  wc_fns : smap nat;
  wc_tbl_base : ZMap.t Z
}.

Definition ctx_fn_idx (ctx : wasm_ctx) (sym : string) : nat :=
  match sm_find sym (wc_fns ctx) with
  | Some idx => idx
  | None => 0%nat
  end.

Definition ctx_rt_idx (ctx : wasm_ctx) (sym : string) : nat :=
  match sm_find sym (wc_rt ctx) with
  | Some idx => idx
  | None => 0%nat
  end.

Definition ctx_tbl_base (ctx : wasm_ctx) (arity : nat) : Z :=
  match ZMap.find (Z.of_nat arity) (wc_tbl_base ctx) with
  | Some base => base
  | None => 0
  end.

(** ## Per-Function Liveness and Linear-Scan Local Allocation

    Parameters occupy locals `0 .. nf_nparams - 1`, and distinct [NEntryArgs]
    destinations from the entry block bind directly to those parameter locals.
    Every remaining virtual register receives a live interval over the emitted
    block order via iterative backward liveness, and a linear scan recycles
    expired `i32` local slots so large absorbed functions use only a few dozen
    WebAssembly locals rather than tens of thousands. Dedicated scratch locals
    (`tmp`, `addr`, and optionally `pc` for cyclic or large CFGs) follow the
    allocated user slots. *)

Record local_env := mklocenv {
  le_map : ZMap.t nat;
  le_nparams : nat;
  le_next : nat;
  le_tmp : nat;
  le_addr : nat;
  le_pc : nat
}.

Definition wop_uses (o : nop) : list Z :=
  match o with NV v => [v] | NC _ => [] end.

Definition wops_uses (os : list nop) : list Z :=
  fold_left (fun acc o => match o with NV v => sfi_zinsert v acc | NC _ => acc end) os [].

Definition winst_uses (i : ninst) : list Z :=
  match i with
  | NEntryArgs _ | NLoadRoot _ _ => []
  | NMov _ s | NLoadArena _ s _ | NStoreRoot _ s | NNeg _ s => wop_uses s
  | NAllocBox _ _ vs => wops_uses vs
  | NAlu _ _ a b | NCmp _ _ a b => wops_uses [a; b]
  | NCallDirect _ _ args _ => wops_uses args
  | NCallInd _ _ _ _ fid args _ => wops_uses (fid :: args)
  | NCallRt _ _ args _ _ => wops_uses args
  end.

Definition winst_defs (i : ninst) : list Z :=
  match i with
  | NEntryArgs ds => sfi_zset ds
  | NMov d _ | NLoadArena d _ _ | NAllocBox d _ _ | NLoadRoot d _
  | NAlu d _ _ _ | NNeg d _ | NCmp d _ _ _
  | NCallDirect d _ _ _ | NCallInd d _ _ _ _ _ _ => [d]
  | NCallRt (Some d) _ _ _ _ => [d]
  | NCallRt None _ _ _ _ | NStoreRoot _ _ => []
  end.

Definition wjump_uses (j : njump) : list Z :=
  match j with
  | NGoto _ args | NBranchReserve _ _ _ args | NTailDirect _ args => wops_uses args
  | NBranch v _ _ | NBranchBit0 v _ _ | NRet v => wop_uses v
  | NBranchCmp _ a b _ _ => wops_uses [a; b]
  | NTailInd _ _ _ fid args => wops_uses (fid :: args)
  | NUnreachable => []
  end.

Definition wjump_succs (j : njump) : list Z :=
  match j with
  | NGoto l _ => [l]
  | NBranch _ l1 l2 | NBranchCmp _ _ _ l1 l2 | NBranchBit0 _ l1 l2
  | NBranchReserve _ l1 l2 _ => [l1; l2]
  | NRet _ | NTailDirect _ _ | NTailInd _ _ _ _ _ | NUnreachable => []
  end.

Definition wzdiff_map (xs : list Z) (m : ZMap.t unit) : list Z :=
  filter (fun x => negb (ZMap.mem x m)) xs.

Definition wzmap_add_list (xs : list Z) (m : ZMap.t unit) : ZMap.t unit :=
  fold_left (fun m x => ZMap.add x tt m) xs m.

Fixpoint wzlist_eqb (xs ys : list Z) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => (x =? y) && wzlist_eqb xs' ys'
  | _, _ => false
  end.

Definition wblock_use_def (b : nblock) : list Z * ZMap.t unit :=
  let '(u, d) :=
    fold_left (fun acc i =>
                 let '(u, d) := acc in
                 let u' := sfi_zunion u (wzdiff_map (winst_uses i) d) in
                 let d' := wzmap_add_list (winst_defs i) d in
                 (u', d')) (nb_insts b) ([], wzmap_add_list (nb_phis b) (ZMap.empty unit)) in
  (sfi_zunion u (wzdiff_map (wjump_uses (nb_jump b)) d), d).

Definition wcompute_liveness (bs : list nblock) : ZMap.t (list Z) * ZMap.t (list Z) :=
  let uds := fold_left (fun m b => ZMap.add (nb_id b) (wblock_use_def b) m)
                       bs (ZMap.empty (list Z * ZMap.t unit)) in
  let phis_m := fold_left (fun m b => ZMap.add (nb_id b) (wzmap_add_list (nb_phis b) (ZMap.empty unit)) m)
                          bs (ZMap.empty (ZMap.t unit)) in
  let rbs := rev bs in
  let step (lin : ZMap.t (list Z)) : ZMap.t (list Z) * ZMap.t (list Z) * bool :=
    fold_left
      (fun acc b =>
         let '(lin, lout, chg) := acc in
         let id := nb_id b in
         let out :=
           fold_left (fun s succ =>
                        let sin := match ZMap.find succ lin with Some l => l | None => [] end in
                        let sp := match ZMap.find succ phis_m with Some l => l | None => ZMap.empty unit end in
                        sfi_zunion s (wzdiff_map sin sp)) (wjump_succs (nb_jump b)) [] in
         let '(bu, bd) := match ZMap.find id uds with Some p => p | None => ([], ZMap.empty unit) end in
         let in_new := sfi_zunion bu (wzdiff_map out bd) in
         let in_old := match ZMap.find id lin with Some l => l | None => [] end in
         (ZMap.add id in_new lin, ZMap.add id out lout, chg || negb (wzlist_eqb in_new in_old)))
      rbs (lin, ZMap.empty (list Z), false) in
  let fix go (fuel : nat) (lin : ZMap.t (list Z)) : ZMap.t (list Z) * ZMap.t (list Z) :=
    match fuel with
    | O => let '(lin, lout, _) := step lin in (lin, lout)
    | S fuel' =>
        let '(lin', lout', chg) := step lin in
        if chg then go fuel' lin' else (lin', lout')
    end in
  go (S (length bs + 16)) (ZMap.empty (list Z)).

Record wiv := mkwiv {
  wiv_start : Z;
  wiv_end : Z
}.

Definition wiv_add (v pos : Z) (m : ZMap.t wiv) : ZMap.t wiv :=
  match ZMap.find v m with
  | Some (mkwiv a b) => ZMap.add v (mkwiv (Z.min a pos) (Z.max b pos)) m
  | None => ZMap.add v (mkwiv pos pos) m
  end.

Definition wiv_add_list (vs : list Z) (pos : Z) (m : ZMap.t wiv) : ZMap.t wiv :=
  fold_left (fun m v => wiv_add v pos m) vs m.

Definition compute_intervals (bs : list nblock) : ZMap.t wiv :=
  let '(lin_m, lout_m) := wcompute_liveness bs in
  snd (fold_left
         (fun acc b =>
            let '(pos, ivs) := acc in
            let id := nb_id b in
            let b_start := pos in
            let lin := match ZMap.find id lin_m with Some l => l | None => [] end in
            let lout := match ZMap.find id lout_m with Some l => l | None => [] end in
            let ivs := wiv_add_list (sfi_zunion lin (sfi_zset (nb_phis b))) b_start ivs in
            let '(ipos, ivs) :=
              fold_left (fun st i =>
                           let '(p, iv) := st in
                           let iv := wiv_add_list (winst_uses i) p iv in
                           let iv := wiv_add_list (winst_defs i) p iv in
                           (p + 1, iv)) (nb_insts b) (b_start + 1, ivs) in
            let b_end := ipos in
            let ivs := wiv_add_list (sfi_zunion lout (wjump_uses (nb_jump b))) b_end ivs in
            (b_end + 1, ivs))
         bs (0, ZMap.empty wiv)).

Definition find_first_entry_args (bs : list nblock) : list Z :=
  match bs with
  | b0 :: _ =>
      match find (fun i => match i with NEntryArgs _ => true | _ => false end) (nb_insts b0) with
      | Some (NEntryArgs ds) => ds
      | _ => []
      end
  | [] => []
  end.

(** Allocate coalesced WebAssembly local indices for the emitted block list
    [bs], keeping parameters pinned to `0 .. nparams - 1`. *)
Definition build_local_env (nparams : nat) (bs : list nblock) (need_pc : bool) : local_env * nat :=
  (* Pre-bind distinct entry-arg vregs directly to parameter locals 0..nparams-1. *)
  let entry_ds := find_first_entry_args bs in
  let '(m0, _) :=
    fold_left (fun acc v =>
                 let '(m, idx) := acc in
                 if (idx <? nparams)%nat && negb (ZMap.mem v m) then
                   (ZMap.add v idx m, S idx)
                 else (m, S idx))
              entry_ds (ZMap.empty nat, 0%nat) in
  let ivs := compute_intervals bs in
  let non_params := filter (fun p => negb (ZMap.mem (fst p) m0)) (ZMap.elements ivs) in
  let sorted :=
    Order.msort (fun a b =>
                   match Z.compare (wiv_start (snd a)) (wiv_start (snd b)) with
                   | Eq => Z.compare (fst a) (fst b)
                   | o => o
                   end) non_params in
  let '(m1, _, _, next1) :=
    fold_left
      (fun acc it =>
         let '(home, active, free, next_s) := acc in
         let '(v, mkwiv st en) := it in
         let '(expired, live) := partition (fun p => fst p <? st) active in
         let free' := fold_left (fun f p => snd p :: f) expired free in
         match free' with
         | sl :: rest_free =>
             (ZMap.add v sl home, (en, sl) :: live, rest_free, next_s)
         | [] =>
             (ZMap.add v next_s home, (en, next_s) :: live, [], S next_s)
         end)
      sorted (m0, [], [], nparams) in
  let tmp := next1 in
  let addr := S tmp in
  let '(pc, total) := if need_pc then (S addr, S (S addr)) else (0%nat, S addr) in
  (mklocenv m1 nparams total tmp addr pc, (total - nparams)%nat).

Definition vreg_local (le : local_env) (v : Z) : nat :=
  match ZMap.find v (le_map le) with
  | Some idx => idx
  | None => le_tmp le
  end.

(** ## Instruction Lowering

    Each [SfiIr.ninst] emits a short sequence of WebAssembly instructions onto
    a reversed instruction accumulator so function bodies assemble in linear
    time. *)

Definition iw_acc : Type := list winstr -> list winstr.

Definition iw_empty : iw_acc := fun acc => acc.
Definition iw_one (i : winstr) : iw_acc := fun acc => i :: acc.
Definition iw_list (instrs : list winstr) : iw_acc := fun acc => rev_append instrs acc.
Definition iw_app (a b : iw_acc) : iw_acc := fun acc => b (a acc).
Definition iw_concat (xs : list iw_acc) : iw_acc :=
  fun acc => fold_left (fun a f => f a) xs acc.

Definition emit_op (le : local_env) (o : nop) : iw_acc :=
  match o with
  | NV v => iw_one (WLocalGet (vreg_local le v))
  | NC k => iw_one (WI32Const k)
  end.

Definition emit_ops (le : local_env) (os : list nop) : iw_acc :=
  fun acc => fold_left (fun a o => emit_op le o a) os acc.

Definition emit_alu_op (op : nalu) : winstr :=
  match op with
  | AAdd => WI32Add
  | ASub => WI32Sub
  | AMul => WI32Mul
  | AAnd => WI32And
  | AOr => WI32Or
  | AXor => WI32Xor
  | AShl => WI32Shl
  | AShr => WI32ShrU
  end.

Definition emit_cmp_op (cc : ncc) : winstr :=
  match cc with
  | CEq => WI32Eq
  | CNe => WI32Ne
  | CSlt => WI32LtS
  | CSle => WI32LeS
  | CSgt => WI32GtS
  | CSge => WI32GeS
  | CUlt => WI32LtU
  | CUle => WI32LeU
  | CUgt => WI32GtU
  | CUge => WI32GeU
  end.

Definition emit_rp_adj (delta : Z) : iw_acc :=
  if delta =? 0 then iw_empty
  else if 0 <? delta then
    iw_list [WGlobalGet g_rp; WI32Const delta; WI32Add; WGlobalSet g_rp]
  else
    iw_list [WGlobalGet g_rp; WI32Const (- delta); WI32Sub; WGlobalSet g_rp].

(** Validate an indirect closure function ID against [(lo, count)] and leave
    its checked, shifted displacement in [le_tmp]. *)
Definition emit_ind_check (le : local_env) (lo count : Z) (fid : nop) : iw_acc :=
  iw_concat [
    emit_op le fid;
    iw_list [
      WI32Const (2 * lo + 1);
      WI32Sub;
      WLocalTee (le_tmp le);
      WI32Const 1;
      WI32And;
      WIf BT_empty;
        WUnreachable;
      WEnd;
      WLocalGet (le_tmp le);
      WI32Const (2 * count);
      WI32GeU;
      WIf BT_empty;
        WUnreachable;
      WEnd
    ]
  ].

Definition emit_ind_slot (le : local_env) (tbase : Z) : iw_acc :=
  if tbase =? 0 then
    iw_list [WLocalGet (le_tmp le); WI32Const 1; WI32ShrU]
  else
    iw_list [WLocalGet (le_tmp le); WI32Const 1; WI32ShrU; WI32Const tbase; WI32Add].

Definition emit_winst (ctx : wasm_ctx) (le : local_env) (i : ninst) : iw_acc :=
  match i with
  | NEntryArgs ds =>
      let fix go (idx : nat) (xs : list Z) : iw_acc :=
        match xs with
        | [] => iw_empty
        | v :: rest =>
            let dst := vreg_local le v in
            let mv := if Nat.eqb idx dst then iw_empty
                      else iw_list [WLocalGet idx; WLocalSet dst] in
            iw_app mv (go (S idx) rest)
        end in
      go 0%nat ds
  | NMov d s =>
      let dst := vreg_local le d in
      match s with
      | NV v => if Nat.eqb (vreg_local le v) dst then iw_empty
                else iw_list [WLocalGet (vreg_local le v); WLocalSet dst]
      | NC k => iw_list [WI32Const k; WLocalSet dst]
      end
  | NLoadArena d base disp =>
      iw_concat [
        emit_op le base;
        iw_list [WI32Const 1; WI32Shl;
                 WI32Load 2%nat (wasm_arena_base + disp);
                 WLocalSet (vreg_local le d)]
      ]
  | NAllocBox d hdr vs =>
      let words := Z.of_nat (length vs) + 1 in
      let store_fields : iw_acc :=
        fun acc =>
          snd (fold_left (fun st v =>
                            let '(off, a) := st in
                            let a' := iw_concat [
                                        iw_one (WLocalGet (le_addr le));
                                        emit_op le v;
                                        iw_one (WI32Store 2%nat (wasm_arena_base + off))
                                      ] a in
                            (off + 4, a')) vs (4, acc)) in
      iw_concat [
        iw_list [
          WGlobalGet g_young;
          WLocalTee (le_tmp le);
          WI32Const 2;
          WI32Shl;
          WLocalTee (le_addr le);
          WI32Const hdr;
          WI32Store 2%nat wasm_arena_base
        ];
        store_fields;
        iw_list [
          WLocalGet (le_tmp le);
          WI32Const words;
          WI32Add;
          WGlobalSet g_young;
          WLocalGet (le_tmp le);
          WI32Const 1;
          WI32Shl;
          WLocalSet (vreg_local le d)
        ]
      ]
  | NLoadRoot d slot =>
      iw_list [WGlobalGet g_rp; WI32Load 2%nat (4 * slot); WLocalSet (vreg_local le d)]
  | NStoreRoot slot v =>
      iw_concat [
        iw_one (WGlobalGet g_rp);
        emit_op le v;
        iw_one (WI32Store 2%nat (4 * slot))
      ]
  | NAlu d op a b =>
      iw_concat [
        emit_op le a;
        emit_op le b;
        iw_list [emit_alu_op op; WLocalSet (vreg_local le d)]
      ]
  | NNeg d a =>
      iw_concat [
        iw_one (WI32Const 0);
        emit_op le a;
        iw_list [WI32Sub; WLocalSet (vreg_local le d)]
      ]
  | NCmp d cc a b =>
      iw_concat [
        emit_op le a;
        emit_op le b;
        iw_list [emit_cmp_op cc; WLocalSet (vreg_local le d)]
      ]
  | NCallDirect d sym args nroots =>
      iw_concat [
        emit_rp_adj (4 * nroots);
        emit_ops le args;
        iw_one (WCall (ctx_fn_idx ctx sym));
        emit_rp_adj (- (4 * nroots));
        iw_one (WLocalSet (vreg_local le d))
      ]
  | NCallInd d arity lo count fid args nroots =>
      if count <=? 0 then iw_one WUnreachable
      else
        let ty := tt_find arity true (wc_types ctx) in
        let tbase := ctx_tbl_base ctx arity in
        iw_concat [
          emit_ind_check le lo count fid;
          emit_rp_adj (4 * nroots);
          emit_ops le args;
          emit_ind_slot le tbase;
          iw_one (WCallIndirect ty 0%nat);
          emit_rp_adj (- (4 * nroots));
          iw_one (WLocalSet (vreg_local le d))
        ]
  | NCallRt od sym args nroots collects =>
      let adj := if collects then 4 * nroots else 0 in
      let store_res :=
        match od with
        | Some d => iw_one (WLocalSet (vreg_local le d))
        | None => iw_empty
        end in
      iw_concat [
        emit_rp_adj adj;
        emit_ops le args;
        iw_one (WCall (ctx_rt_idx ctx sym));
        emit_rp_adj (- adj);
        store_res
      ]
  end.

(** Parallel phi assignment via the WebAssembly operand stack: evaluate all
    source operands first, then pop into the target phi locals in reverse
    order so cycles and swaps execute without temporary variables. *)
Definition emit_phi_moves (le : local_env) (phis_m : ZMap.t (list Z))
  (target : Z) (args : list nop) : iw_acc :=
  let ps := match ZMap.find target phis_m with Some xs => xs | None => [] end in
  let pairs := combine ps args in
  match pairs with
  | [] => iw_empty
  | _ =>
      let pushes : iw_acc :=
        fun acc => fold_left (fun a p => emit_op le (snd p) a) pairs acc in
      let pops : iw_acc :=
        fun acc => fold_left (fun a p => WLocalSet (vreg_local le (fst p)) :: a) (rev pairs) acc in
      iw_app pushes pops
  end.

(** ## Control-Flow Structuring

    Acyclic functions up to 512 reachable blocks lower to nested forward
    `block`s with direct `br`/`br_if` edges and no `$pc` local. Cyclic or
    larger functions lower to a `loop` enclosing a radix-32 `br_table`
    dispatch tree whose control-nesting depth stays bounded by
    `32 * ceil(log_32(m)) + 1` even for multi-thousand-block functions. *)

Definition jump_targets (j : njump) : list Z :=
  match j with
  | NGoto l _ => [l]
  | NBranch _ l1 l2 | NBranchCmp _ _ _ l1 l2 | NBranchBit0 _ l1 l2
  | NBranchReserve _ l1 l2 _ => [l1; l2]
  | NRet _ | NTailDirect _ _ | NTailInd _ _ _ _ _ | NUnreachable => []
  end.

(** Collect blocks reachable from the entry block in BFS/DFS order, keeping
    the entry block at position 0. *)
Definition reachable_blocks (bs : list nblock) : list nblock :=
  match bs with
  | [] => []
  | b0 :: _ =>
      let bmap := fold_left (fun m b => ZMap.add (nb_id b) b m) bs (ZMap.empty nblock) in
      let fix go (fuel : nat) (work : list Z) (seen : ZMap.t unit) (acc : list nblock) : list nblock :=
        match fuel, work with
        | O, _ | _, [] => rev acc
        | S fuel', id :: rest =>
            if ZMap.mem id seen then go fuel' rest seen acc
            else
              match ZMap.find id bmap with
              | None => go fuel' rest (ZMap.add id tt seen) acc
              | Some b =>
                  let succs := jump_targets (nb_jump b) in
                  go fuel' (succs ++ rest) (ZMap.add id tt seen) (b :: acc)
              end
        end in
      go (4 * length bs + 4)%nat [nb_id b0] (ZMap.empty unit) []
  end.

(** Attempt a topological ordering of [rbs] keeping the head block at index 0.
    Returns [Some ordered] only when every edge strictly increases index. *)
Definition try_topo_order (rbs : list nblock) : option (list nblock) :=
  match rbs with
  | [] => Some []
  | b0 :: _ =>
      let bmap := fold_left (fun m b => ZMap.add (nb_id b) b m) rbs (ZMap.empty nblock) in
      let indeg0 := fold_left (fun m b => ZMap.add (nb_id b) 0 m) rbs (ZMap.empty Z) in
      let indeg :=
        fold_left (fun m b =>
                     fold_left (fun m s =>
                                  match ZMap.find s m with
                                  | Some d => ZMap.add s (d + 1) m
                                  | None => m
                                  end) (jump_targets (nb_jump b)) m)
                  rbs indeg0 in
      match ZMap.find (nb_id b0) indeg with
      | Some 0 =>
          let fix kahn (fuel : nat) (ready : list Z) (ind : ZMap.t Z) (out : list nblock)
            : list nblock :=
            match fuel, ready with
            | O, _ | _, [] => rev out
            | S fuel', id :: rest =>
                match ZMap.find id bmap with
                | None => kahn fuel' rest ind out
                | Some b =>
                    let '(ind', newly) :=
                      fold_left (fun acc s =>
                                   let '(im, nr) := acc in
                                   match ZMap.find s im with
                                   | Some d =>
                                       let d' := d - 1 in
                                       (ZMap.add s d' im, if d' =? 0 then s :: nr else nr)
                                   | None => (im, nr)
                                   end) (jump_targets (nb_jump b)) (ind, []) in
                    kahn fuel' (rest ++ rev newly) ind' (b :: out)
                end
            end in
          let ordered := kahn (S (length rbs)) [nb_id b0] indeg [] in
          if Nat.eqb (length ordered) (length rbs) then
            let idx_m :=
              snd (fold_left (fun acc b => (S (fst acc), ZMap.add (nb_id b) (fst acc) (snd acc)))
                             ordered (0%nat, ZMap.empty nat)) in
            let ok :=
              forallb (fun b =>
                         let bi := match ZMap.find (nb_id b) idx_m with Some i => i | None => 0%nat end in
                         forallb (fun s =>
                                    match ZMap.find s idx_m with
                                    | Some si => (bi <? si)%nat
                                    | None => false
                                    end) (jump_targets (nb_jump b))) ordered in
            if ok then Some ordered else None
          else None
      | _ => None
      end
  end.

Definition emit_tail_or_ret (ctx : wasm_ctx) (le : local_env) (j : njump) : option iw_acc :=
  match j with
  | NRet v => Some (iw_app (emit_op le v) (iw_one WReturn))
  | NTailDirect sym args =>
      Some (iw_app (emit_ops le args) (iw_one (WReturnCall (ctx_fn_idx ctx sym))))
  | NTailInd arity lo count fid args =>
      if count <=? 0 then Some (iw_one WUnreachable)
      else
        let ty := tt_find arity true (wc_types ctx) in
        let tbase := ctx_tbl_base ctx arity in
        Some (iw_concat [
                emit_ind_check le lo count fid;
                emit_ops le args;
                emit_ind_slot le tbase;
                iw_one (WReturnCallIndirect ty 0%nat)
              ])
  | NUnreachable => Some (iw_one WUnreachable)
  | _ => None
  end.

(** Emit a terminator in acyclic DAG mode where block [cur_idx] branches
    strictly forward to blocks with index [> cur_idx]. *)
Definition emit_jump_dag (ctx : wasm_ctx) (le : local_env) (phis_m : ZMap.t (list Z))
  (idx_m : ZMap.t nat) (cur_idx : nat) (j : njump) : iw_acc :=
  match emit_tail_or_ret ctx le j with
  | Some w => w
  | None =>
      let br_of (l : Z) : nat :=
        match ZMap.find l idx_m with
        | Some si => (si - cur_idx - 1)%nat
        | None => 0%nat
        end in
      match j with
      | NGoto l args =>
          iw_app (emit_phi_moves le phis_m l args) (iw_one (WBr (br_of l)))
      | NBranch v l1 l2 =>
          iw_concat [emit_op le v; iw_list [WBrIf (br_of l1); WBr (br_of l2)]]
      | NBranchCmp cc a b l1 l2 =>
          iw_concat [emit_op le a; emit_op le b;
                     iw_list [emit_cmp_op cc; WBrIf (br_of l1); WBr (br_of l2)]]
      | NBranchBit0 v l1 l2 =>
          iw_concat [emit_op le v;
                     iw_list [WI32Const 1; WI32And; WBrIf (br_of l1); WBr (br_of l2)]]
      | NBranchReserve words lslow lcont args =>
          iw_concat [
            iw_list [WGlobalGet g_nursery_end; WGlobalGet g_young; WI32Sub;
                     WI32Const words; WI32LtU; WBrIf (br_of lslow)];
            emit_phi_moves le phis_m lcont args;
            iw_one (WBr (br_of lcont))
          ]
      | _ => iw_one WUnreachable
      end
  end.

(** Emit a terminator in loop+br_table mode where [loop_depth] is the branch
    depth to the enclosing dispatch loop. *)
Definition emit_jump_loop (ctx : wasm_ctx) (le : local_env) (phis_m : ZMap.t (list Z))
  (idx_m : ZMap.t nat) (loop_depth : nat) (j : njump) : iw_acc :=
  match emit_tail_or_ret ctx le j with
  | Some w => w
  | None =>
      let target_idx (l : Z) : Z :=
        match ZMap.find l idx_m with
        | Some si => Z.of_nat si
        | None => 0
        end in
      let goto_l (l : Z) (depth : nat) : iw_acc :=
        iw_list [WI32Const (target_idx l); WLocalSet (le_pc le); WBr depth] in
      let cond_select (cond : iw_acc) (l1 l2 : Z) : iw_acc :=
        iw_concat [
          iw_list [WI32Const (target_idx l1); WI32Const (target_idx l2)];
          cond;
          iw_list [WSelect; WLocalSet (le_pc le); WBr loop_depth]
        ] in
      match j with
      | NGoto l args =>
          iw_app (emit_phi_moves le phis_m l args) (goto_l l loop_depth)
      | NBranch v l1 l2 =>
          cond_select (emit_op le v) l1 l2
      | NBranchCmp cc a b l1 l2 =>
          cond_select (iw_concat [emit_op le a; emit_op le b; iw_one (emit_cmp_op cc)]) l1 l2
      | NBranchBit0 v l1 l2 =>
          cond_select (iw_concat [emit_op le v; iw_list [WI32Const 1; WI32And]]) l1 l2
      | NBranchReserve words lslow lcont args =>
          iw_concat [
            iw_list [WGlobalGet g_nursery_end; WGlobalGet g_young; WI32Sub;
                     WI32Const words; WI32LtU; WIf BT_empty];
            goto_l lslow (S loop_depth);
            iw_one WEnd;
            emit_phi_moves le phis_m lcont args;
            goto_l lcont loop_depth
          ]
      | _ => iw_one WUnreachable
      end
  end.

Definition emit_block_insts (ctx : wasm_ctx) (le : local_env) (instrs : list ninst) : iw_acc :=
  fun acc => fold_left (fun a i => emit_winst ctx le i a) instrs acc.

(** Emit an acyclic block list as nested forward `block`s. *)
Definition emit_dag_blocks (ctx : wasm_ctx) (le : local_env) (phis_m : ZMap.t (list Z))
  (ordered : list nblock) : list winstr :=
  match ordered with
  | [] => [WUnreachable]
  | [b0] =>
      let idx_m := ZMap.add (nb_id b0) 0%nat (ZMap.empty nat) in
      rev (iw_app (emit_block_insts ctx le (nb_insts b0))
                  (emit_jump_dag ctx le phis_m idx_m 0%nat (nb_jump b0)) [])
  | _ =>
      let idx_m :=
        snd (fold_left (fun acc b => (S (fst acc), ZMap.add (nb_id b) (fst acc) (snd acc)))
                       ordered (0%nat, ZMap.empty nat)) in
      let n := length ordered in
      let opens : iw_acc := iw_list (repeat (WBlock BT_empty) (n - 1)%nat) in
      let fix go (i : nat) (bs : list nblock) (acc : list winstr) : list winstr :=
        match bs with
        | [] => acc
        | [b] =>
            let acc := emit_block_insts ctx le (nb_insts b) acc in
            emit_jump_dag ctx le phis_m idx_m i (nb_jump b) acc
        | b :: rest =>
            let acc := emit_block_insts ctx le (nb_insts b) acc in
            let acc := emit_jump_dag ctx le phis_m idx_m i (nb_jump b) acc in
            go (S i) rest (WEnd :: acc)
        end in
      rev (go 0%nat ordered (opens []))
  end.

Fixpoint chunk_list_go {A : Type} (fuel sz : nat) (xs : list A) (acc : list (list A)) : list (list A) :=
  match fuel, xs with
  | O, _ | _, [] => rev acc
  | S fuel', _ => chunk_list_go fuel' sz (skipn sz xs) (firstn sz xs :: acc)
  end.

Definition chunk_list {A : Type} (sz : nat) (xs : list A) : list (list A) :=
  chunk_list_go (S (length xs)) sz xs [].

(** Emit a single radix-32 `br_table` level over [groups], threading the
    enclosing loop depth into each group emitter. *)
Definition emit_br_level (pc_local : nat) (shift mask : Z)
  (groups : list (nat -> iw_acc)) (outer_depth : nat) : iw_acc :=
  match groups with
  | [] => iw_one WUnreachable
  | [g] => g outer_depth
  | _ =>
      let k := length groups in
      let opens := iw_list (repeat (WBlock BT_empty) k) in
      let sel_sh := if shift =? 0 then iw_empty else iw_list [WI32Const shift; WI32ShrU] in
      let sel_mk := if mask =? 0 then iw_empty else iw_list [WI32Const mask; WI32And] in
      let dispatch :=
        iw_concat [
          opens;
          iw_one (WLocalGet pc_local);
          sel_sh;
          sel_mk;
          iw_one (WBrTable (seq 0%nat k) 0%nat)
        ] in
      let fix emit_arms (rem : nat) (gs : list (nat -> iw_acc)) (acc : list winstr) : list winstr :=
        match gs with
        | [] => acc
        | g :: rest =>
            let acc := WEnd :: acc in
            let acc := g (outer_depth + rem)%nat acc in
            emit_arms (rem - 1)%nat rest acc
        end in
      fun acc => emit_arms (k - 1)%nat groups (dispatch acc)
  end.

(** Build a hierarchical radix-32 dispatch tree whose nesting depth is at most
    `32 * level + 1` (supporting up to 32^4 = 1,048,576 blocks at depth <= 129). *)
Fixpoint build_dispatch_tree (pc_local : nat) (level : nat) (shift : Z) (top : bool)
  (leaves : list (nat -> iw_acc)) : nat -> iw_acc :=
  let mask := if top then 0 else 31 in
  match level with
  | O => emit_br_level pc_local shift mask leaves
  | S level' =>
      if (length leaves <=? 32)%nat then
        emit_br_level pc_local shift mask leaves
      else
        let next_shift := shift + 5 in
        let grouped := chunk_list 32%nat leaves in
        let child_nodes := map (emit_br_level pc_local shift 31) grouped in
        build_dispatch_tree pc_local level' next_shift top child_nodes
  end.

Definition emit_loop_blocks (ctx : wasm_ctx) (le : local_env) (phis_m : ZMap.t (list Z))
  (rbs : list nblock) : list winstr :=
  let idx_m :=
    snd (fold_left (fun acc b => (S (fst acc), ZMap.add (nb_id b) (fst acc) (snd acc)))
                   rbs (0%nat, ZMap.empty nat)) in
  let leaves :=
    map (fun b =>
           fun (loop_depth : nat) =>
             iw_app (emit_block_insts ctx le (nb_insts b))
                    (emit_jump_loop ctx le phis_m idx_m loop_depth (nb_jump b)))
        rbs in
  let body := build_dispatch_tree (le_pc le) 4%nat 0 true leaves 0%nat in
  rev (iw_concat [iw_one (WLoop BT_empty); body; iw_list [WEnd; WUnreachable]] []).

(** Lower one [SfiIr.nfunc] into a [WasmEncode.wfunc_body]. *)
Definition lower_nfunc (ctx : wasm_ctx) (nf : nfunc) : wfunc_body :=
  let rbs := reachable_blocks (nf_blocks nf) in
  let phis_m := fold_left (fun m b => ZMap.add (nb_id b) (nb_phis b) m) rbs (ZMap.empty (list Z)) in
  let ty := tt_find (nf_nparams nf) true (wc_types ctx) in
  match rbs with
  | [] => mkwbody ty 0%nat [WUnreachable]
  | _ =>
      let use_dag :=
        if (length rbs <=? 512)%nat then try_topo_order rbs else None in
      match use_dag with
      | Some ordered =>
          let '(le, nlocs) := build_local_env (nf_nparams nf) ordered false in
          mkwbody ty nlocs (emit_dag_blocks ctx le phis_m ordered)
      | None =>
          let '(le, nlocs) := build_local_env (nf_nparams nf) rbs true in
          mkwbody ty nlocs (emit_loop_blocks ctx le phis_m rbs)
      end
  end.

(** ## Closure Application Wrappers and Module Assembly

    For each arity table in [sim_tables], emit an exported `anf_applyN`
    wrapper taking `(fid, a_0, ..., a_{N-1})` so host code can invoke
    closures returned by `anf_main`. *)

Definition lower_apply_wrapper (ctx : wasm_ctx) (t : sfi_ir_table) : wfunc_body :=
  let n := sit_arity t in
  let lo := sit_lo t in
  let cnt := Z.of_nat (length (sit_entries t)) in
  let wrapper_ty := tt_find (S n) true (wc_types ctx) in
  let target_ty := tt_find n true (wc_types ctx) in
  let tbase := ctx_tbl_base ctx n in
  if cnt <=? 0 then
    mkwbody wrapper_ty 0%nat [WUnreachable]
  else
    let tmp := S n in
    let le := mklocenv (ZMap.empty nat) (S n) (S tmp) tmp tmp 0%nat in
    let push_args : iw_acc :=
      fun acc => fold_left (fun a i => WLocalGet (S i) :: a) (seq 0%nat n) acc in
    let check_fid : iw_acc :=
      iw_list [
        WLocalGet 0%nat;
        WI32Const (2 * lo + 1);
        WI32Sub;
        WLocalTee tmp;
        WI32Const 1;
        WI32And;
        WIf BT_empty;
          WUnreachable;
        WEnd;
        WLocalGet tmp;
        WI32Const (2 * cnt);
        WI32GeU;
        WIf BT_empty;
          WUnreachable;
        WEnd
      ] in
    let code :=
      rev (iw_concat [
             check_fid;
             push_args;
             emit_ind_slot le tbase;
             iw_one (WReturnCallIndirect target_ty 0%nat)
           ] []) in
    mkwbody wrapper_ty 1%nat code.

(** Compile an [SfiIr.sfi_ir_module] into a structured [WasmEncode.wmodule]. *)
Definition compile_sfi_to_wmodule (m : sfi_ir_module) : wmodule :=
  let all_nfs := sim_entry m :: sim_funcs m in
  (* 1. Collect all referenced runtime imports. *)
  let rtab := fold_left collect_rt_func all_nfs rt_empty in
  let rt_list := rev (rt_list_rev rtab) in
  let n_rt := length rt_list in

  (* 2. Intern all function types needed by imports, internal funcs, tables, and wrappers. *)
  let ttab :=
    fold_left (fun tt rs => snd (tt_intern (rt_nargs rs) (rt_has_ret rs) tt))
              rt_list tt_empty in
  let ttab :=
    fold_left (fun tt nf => snd (tt_intern (nf_nparams nf) true tt))
              all_nfs ttab in
  let ttab :=
    fold_left (fun tt tbl =>
                 let n := sit_arity tbl in
                 let tt := snd (tt_intern n true tt) in
                 snd (tt_intern (S n) true tt))
              (sim_tables m) ttab in

  (* 3. Assign WebAssembly function indices to internal functions. *)
  let '(fn_map, next_fn) :=
    fold_left (fun acc nf =>
                 let '(fm, idx) := acc in
                 (sm_add (nf_name nf) idx fm, S idx))
              all_nfs (sm_empty, n_rt) in

  (* 4. Lay out all arity dispatch tables sequentially in table 0. *)
  let '(tbl_base_map, tbl_elems_rev, _) :=
    fold_left (fun acc tbl =>
                 let '(bm, es_rev, off) := acc in
                 let bm' := ZMap.add (Z.of_nat (sit_arity tbl)) off bm in
                 let es_rev' :=
                   fold_left (fun r name =>
                                let fi := match sm_find name fn_map with Some i => i | None => 0%nat end in
                                fi :: r) (sit_entries tbl) es_rev in
                 (bm', es_rev', off + Z.of_nat (length (sit_entries tbl))))
              (sim_tables m) (ZMap.empty Z, [], 0) in

  let ctx := mkwctx ttab (rt_map rtab) fn_map tbl_base_map in

  (* 5. Lower all internal functions and apply wrappers. *)
  let fn_bodies := map (lower_nfunc ctx) all_nfs in
  let apply_bodies := map (lower_apply_wrapper ctx) (sim_tables m) in

  (* 6. Build imports: env.memory, env.young, env.nursery_end, env.rp, and env.<rt>. *)
  let pool_w := Z.of_nat (length (sim_pool_words m)) in
  let min_pages := (wasm_arena_base + 4 + 4 * pool_w + 65535) / 65536 in
  let imp_funcs :=
    map (fun rs =>
           mkwimp "env"%string (rt_name rs)
                  (WImpFunc (tt_find (rt_nargs rs) (rt_has_ret rs) ttab)))
        rt_list in
  let imports :=
    imp_funcs
    ++ [ mkwimp "env"%string "memory"%string (WImpMem min_pages);
         mkwimp "env"%string "young"%string (WImpGlobal VT_i32 true);
         mkwimp "env"%string "nursery_end"%string (WImpGlobal VT_i32 true);
         mkwimp "env"%string "rp"%string (WImpGlobal VT_i32 true) ] in

  (* 7. Defined immutable metadata globals. *)
  let globals :=
    [ mkwglob VT_i32 false wasm_arena_base;
      mkwglob VT_i32 false wasm_roots_base;
      mkwglob VT_i32 false pool_w ] in

  (* 8. Exports: anf_main, anf_applyN, and layout metadata globals. *)
  let apply_exports :=
    snd (fold_left (fun acc tbl =>
                      let '(idx, exps) := acc in
                      let nm := ("anf_apply" ++ decimal (Z.of_nat (sit_arity tbl)))%string in
                      (S idx, mkwexp nm WExpFunc idx :: exps))
                   (sim_tables m) (next_fn, [])) in
  let exports :=
    [ mkwexp "anf_main"%string WExpFunc n_rt;
      mkwexp "anf_arena_base"%string WExpGlobal g_arena_base;
      mkwexp "anf_roots_base"%string WExpGlobal g_roots_base;
      mkwexp "anf_pool_words"%string WExpGlobal g_pool_words ]
    ++ rev apply_exports in

  (* 9. Constant pool active data segment placed directly at arena[1..pool_w]. *)
  let data_segs :=
    match sim_pool_words m with
    | [] => []
    | ws => [mkwdata (wasm_arena_base + 4) ws]
    end in

  mkwmod (rev (tt_list_rev ttab))
         imports
         (fn_bodies ++ apply_bodies)
         (rev tbl_elems_rev)
         globals
         exports
         data_segs.

(** Emit a complete WebAssembly 32-bit binary module for an [SfiIr.sfi_ir_module]. *)
Definition emit_sfi_wasm (m : sfi_ir_module) : list Z :=
  encode_wmodule (compile_sfi_to_wmodule m).
