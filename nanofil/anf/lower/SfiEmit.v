(** Compiling a 32-bit [SfiIr.sfi_ir_module] to native x86-64 requires
    register allocation, stack-frame layout, and prologue guards that
    respect the sandbox invariants checked by [AnfSfiValid.sfi_valid].
    This module implements liveness analysis, linear-scan register
    allocation, and structured [Backend.Asm.line] emission independently
    of CertiRocq and λANF, so any arena-confined frontend can reuse this
    code generator and the downstream verification and ELF linking pipeline.

    Code generation pins `%r14` to the arena base, `%r15` to the
    shadow-root pointer, `%r12d` to the young allocation index, and
    `%r13d` to the nursery limit. It allocates nine general registers over
    block-level live intervals and emits stack and root limit checks
    against module-local `.bss` slots. *)

From Stdlib Require Import String ZArith List Ascii Bool.
From Nanofil Require Import Maps.
From Backend Require Import Text Order Asm.
From Anf Require Import SfiIr.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Liveness and linear-scan register allocation *)

Inductive reg : Type :=
| RDi | RSi | RDX | RCX | R8 | R9 | R10 | R11 | RBx.

Definition reg_eqb (a b : reg) : bool :=
  match a, b with
  | RDi, RDi | RSi, RSi | RDX, RDX | RCX, RCX
  | R8, R8 | R9, R9 | R10, R10 | R11, R11 | RBx, RBx => true
  | _, _ => false
  end.

Definition all_regs : list reg := [RDi; RSi; RDX; RCX; R8; R9; R10; R11; RBx].

Definition arg_reg (i : nat) : option reg :=
  match i with
  | 0%nat => Some RDi
  | 1%nat => Some RSi
  | 2%nat => Some RDX
  | 3%nat => Some RCX
  | 4%nat => Some R8
  | 5%nat => Some R9
  | _ => None
  end.

Definition reg32 (r : reg) : string :=
  match r with
  | RDi => "edi"%string | RSi => "esi"%string | RDX => "edx"%string | RCX => "ecx"%string
  | R8 => "r8d"%string | R9 => "r9d"%string | R10 => "r10d"%string | R11 => "r11d"%string
  | RBx => "ebx"%string
  end.

Definition reg64 (r : reg) : string :=
  match r with
  | RDi => "rdi"%string | RSi => "rsi"%string | RDX => "rdx"%string | RCX => "rcx"%string
  | R8 => "r8"%string | R9 => "r9"%string | R10 => "r10"%string | R11 => "r11"%string
  | RBx => "rbx"%string
  end.

Inductive loc : Type :=
| LReg (r : reg)
| LStack (off : Z)
| LImm (k : Z).

Definition loc_eqb (a b : loc) : bool :=
  match a, b with
  | LReg r1, LReg r2 => reg_eqb r1 r2
  | LStack o1, LStack o2 => o1 =? o2
  | LImm k1, LImm k2 => k1 =? k2
  | _, _ => false
  end.

Definition op_uses (o : nop) : list Z :=
  match o with NV v => [v] | NC _ => [] end.

Definition ops_uses (os : list nop) : list Z :=
  fold_left (fun acc o => match o with NV v => sfi_zinsert v acc | NC _ => acc end) os [].

Definition inst_uses (i : ninst) : list Z :=
  match i with
  | NEntryArgs _ | NLoadRoot _ _ => []
  | NMov _ s | NLoadArena _ s _ | NStoreRoot _ s | NNeg _ s => op_uses s
  | NAllocBox _ _ vs => ops_uses vs
  | NAlu _ _ a b | NCmp _ _ a b => ops_uses [a; b]
  | NCallDirect _ _ args _ => ops_uses args
  | NCallInd _ _ _ _ fid args _ => ops_uses (fid :: args)
  | NCallRt _ _ args _ _ => ops_uses args
  end.

Definition inst_defs (i : ninst) : list Z :=
  match i with
  | NEntryArgs ds => sfi_zset ds
  | NMov d _ | NLoadArena d _ _ | NAllocBox d _ _ | NLoadRoot d _
  | NAlu d _ _ _ | NNeg d _ | NCmp d _ _ _
  | NCallDirect d _ _ _ | NCallInd d _ _ _ _ _ _ => [d]
  | NCallRt (Some d) _ _ _ _ => [d]
  | NCallRt None _ _ _ _ | NStoreRoot _ _ => []
  end.

Definition jump_uses (j : njump) : list Z :=
  match j with
  | NGoto _ args | NBranchReserve _ _ _ args
  | NTailDirect _ args => ops_uses args
  | NBranch v _ _ | NBranchBit0 v _ _ | NRet v => op_uses v
  | NBranchCmp _ a b _ _ => ops_uses [a; b]
  | NTailInd _ _ _ fid args => ops_uses (fid :: args)
  | NUnreachable => []
  end.

Definition jump_succs (j : njump) : list Z :=
  match j with
  | NGoto l _ => [l]
  | NBranch _ l1 l2 | NBranchCmp _ _ _ l1 l2 | NBranchBit0 _ l1 l2
  | NBranchReserve _ l1 l2 _ => [l1; l2]
  | NRet _ | NTailDirect _ _ | NTailInd _ _ _ _ _ | NUnreachable => []
  end.

Fixpoint zdiff (xs : list Z) : list Z -> list Z :=
  match xs with
  | [] => fun _ => []
  | x :: xs' =>
      fix go (ys : list Z) : list Z :=
        match ys with
        | [] => xs
        | y :: ys' =>
            if x <? y then x :: zdiff xs' ys
            else if y <? x then go ys'
            else zdiff xs' ys'
        end
  end.

Definition zdiff_map (xs : list Z) (m : ZMap.t unit) : list Z :=
  filter (fun x => negb (ZMap.mem x m)) xs.

Definition zmap_add_list (xs : list Z) (m : ZMap.t unit) : ZMap.t unit :=
  fold_left (fun m x => ZMap.add x tt m) xs m.

Fixpoint zlist_eqb (xs ys : list Z) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => (x =? y) && zlist_eqb xs' ys'
  | _, _ => false
  end.

Definition block_use_def (b : nblock) : list Z * ZMap.t unit :=
  let '(u, d) :=
    fold_left (fun acc i =>
                 let '(u, d) := acc in
                 let u' := sfi_zunion u (zdiff_map (inst_uses i) d) in
                 let d' := zmap_add_list (inst_defs i) d in
                 (u', d')) (nb_insts b) ([], zmap_add_list (nb_phis b) (ZMap.empty unit)) in
  (sfi_zunion u (zdiff_map (jump_uses (nb_jump b)) d), d).

Definition compute_liveness (bs : list nblock) : ZMap.t (list Z) * ZMap.t (list Z) :=
  let uds := fold_left (fun m b => ZMap.add (nb_id b) (block_use_def b) m) bs (ZMap.empty (list Z * ZMap.t unit)) in
  let phis_m := fold_left (fun m b => ZMap.add (nb_id b) (zmap_add_list (nb_phis b) (ZMap.empty unit)) m) bs (ZMap.empty (ZMap.t unit)) in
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
                        sfi_zunion s (zdiff_map sin sp)) (jump_succs (nb_jump b)) [] in
         let '(bu, bd) := match ZMap.find id uds with Some p => p | None => ([], ZMap.empty unit) end in
         let in_new := sfi_zunion bu (zdiff_map out bd) in
         let in_old := match ZMap.find id lin with Some l => l | None => [] end in
         (ZMap.add id in_new lin, ZMap.add id out lout, chg || negb (zlist_eqb in_new in_old)))
      rbs (lin, ZMap.empty (list Z), false) in
  let fix go (fuel : nat) (lin : ZMap.t (list Z)) : ZMap.t (list Z) * ZMap.t (list Z) :=
    match fuel with
    | O => let '(lin, lout, _) := step lin in (lin, lout)
    | S fuel' =>
        let '(lin', lout', chg) := step lin in
        if chg then go fuel' lin' else (lin', lout')
    end in
  go (S (length bs + 16)) (ZMap.empty (list Z)).

(** Walk each block backward from its [live_out] to record:
    - exact [start, end] intervals (extended across block spans for loops),
    - variables live across an ANF or collecting call ([call_crossed]),
    - live variable set immediately after each non-collecting [NCallRt] (keyed by inst pos),
    - register hints (for params and phi coalescing). *)
Record ivinfo := mkiv {
  iv_start : Z;
  iv_end : Z
}.

Definition iv_add (v pos : Z) (m : ZMap.t ivinfo) : ZMap.t ivinfo :=
  match ZMap.find v m with
  | Some (mkiv a b) => ZMap.add v (mkiv (Z.min a pos) (Z.max b pos)) m
  | None => ZMap.add v (mkiv pos pos) m
  end.

Definition iv_add_list (vs : list Z) (pos : Z) (m : ZMap.t ivinfo) : ZMap.t ivinfo :=
  fold_left (fun m v => iv_add v pos m) vs m.

Record alloc_result := mkalloc {
  al_home : ZMap.t loc;
  al_spills : Z;
  al_rt_live : ZMap.t (list reg);
  al_max_rt_save : Z
}.

Definition add_hint (v : Z) (r : reg) (m : ZMap.t reg) : ZMap.t reg :=
  if ZMap.mem v m then m else ZMap.add v r m.

Fixpoint zip_hints (ps : list Z) (i : nat) (m : ZMap.t reg) : ZMap.t reg :=
  match ps with
  | [] => m
  | v :: ps' =>
      let m := match arg_reg i with Some r => add_hint v r m | None => m end in
      zip_hints ps' (S i) m
  end.

Definition analyze_func (bs : list nblock)
  : ZMap.t ivinfo * ZMap.t unit * ZMap.t (list Z) * ZMap.t reg * ZMap.t (list Z) :=
  let '(lin_m, lout_m) := compute_liveness bs in
  let phis_m := fold_left (fun m b => ZMap.add (nb_id b) (nb_phis b) m) bs (ZMap.empty (list Z)) in
  (* Assign positions: block start = p, each inst gets p+1 .. p+k, jump gets p+k+1. *)
  let '(_, ivs, cc, rt_live, hints, phi_hint) :=
    fold_left
      (fun acc b =>
         let '(pos, ivs, cc, rt_live, hints, phi_hint) := acc in
         let id := nb_id b in
         let b_start := pos in
         let ninsts := Z.of_nat (length (nb_insts b)) in
         let b_end := pos + ninsts + 1 in
         let lin := match ZMap.find id lin_m with Some l => l | None => [] end in
         let lout := match ZMap.find id lout_m with Some l => l | None => [] end in
         let ivs := iv_add_list (sfi_zunion lin (sfi_zset (nb_phis b))) b_start ivs in
         let ivs := iv_add_list lout b_end ivs in
         let ivs := iv_add_list (jump_uses (nb_jump b)) b_end ivs in
         let phi_hint :=
           match nb_jump b with
           | NGoto l args | NBranchReserve _ _ l args =>
               let ps := match ZMap.find l phis_m with Some xs => xs | None => [] end in
               fold_left (fun m p =>
                            match snd p with
                            | NV src => ZMap.add (fst p) (src :: match ZMap.find (fst p) m with Some xs => xs | None => [] end) m
                            | NC _ => m
                            end) (combine ps args) phi_hint
           | _ => phi_hint
           end in
         (* Backward walk over instructions to compute exact live_after at every inst. *)
         let live_at_end := sfi_zunion (jump_uses (nb_jump b)) lout in
         let numbered :=
           snd (fold_left (fun a i => (fst a + 1, (fst a, i) :: snd a)) (nb_insts b) (b_start + 1, [])) in
         let '(_, ivs, cc, rt_live, hints) :=
           fold_left
             (fun acc2 pi =>
                let '(live_after, ivs, cc, rt_live, hints) := acc2 in
                let '(ipos, inst) := pi in
                let defs := inst_defs inst in
                let uses := inst_uses inst in
                let ivs := iv_add_list defs ipos (iv_add_list uses ipos ivs) in
                let live_across := zdiff live_after defs in
                let '(cc, rt_live) :=
                  match inst with
                  | NCallDirect _ _ _ _ | NCallInd _ _ _ _ _ _ _ =>
                      (fold_left (fun m v => ZMap.add v tt m) live_across cc, rt_live)
                  | NCallRt _ _ _ _ true =>
                      (fold_left (fun m v => ZMap.add v tt m) live_across cc, rt_live)
                  | NCallRt _ _ _ _ false =>
                      (cc, ZMap.add ipos live_across rt_live)
                  | _ => (cc, rt_live)
                  end in
                let hints :=
                  match inst with
                  | NEntryArgs ds => zip_hints ds 0 hints
                  | _ => hints
                  end in
                let live_before := sfi_zunion uses live_across in
                (live_before, ivs, cc, rt_live, hints))
             numbered (live_at_end, ivs, cc, rt_live, hints) in
         (b_end + 1, ivs, cc, rt_live, hints, phi_hint))
      bs (0, ZMap.empty ivinfo, ZMap.empty unit, ZMap.empty (list Z), ZMap.empty reg, ZMap.empty (list Z)) in
  (ivs, cc, rt_live, hints, phi_hint).

Definition alloc_regs (bs : list nblock) : alloc_result :=
  let '(ivs, cc, rt_live_v, hints, phi_hint) := analyze_func bs in
  let items := ZMap.elements ivs in
  (* Separate call-crossed vregs (must spill) from register candidates. *)
  let sorted :=
    Order.msort (fun a b =>
                   match Z.compare (iv_start (snd a)) (iv_start (snd b)) with
                   | Eq => Z.compare (fst a) (fst b)
                   | o => o
                   end) items in
  (* Active registers: (v, end, r). Active stack slots: (end, slot_idx). *)
  let pick_free_reg (pref : option reg) (used : list reg) : option reg :=
    match pref with
    | Some r => if existsb (reg_eqb r) used then find (fun r' => negb (existsb (reg_eqb r') used)) all_regs
                else Some r
    | None => find (fun r' => negb (existsb (reg_eqb r') used)) all_regs
    end in
  let alloc_slot (start : Z) (aslots : list (Z * Z)) (next_s : Z) : Z * list (Z * Z) * Z :=
    let '(expired, live) := partition (fun p => fst p <? start) aslots in
    match expired with
    | (_, sl) :: rest_exp => (sl, rest_exp ++ live, next_s)
    | [] => (next_s, live, next_s + 1)
    end in
  let '(home, _, _, nspills) :=
    fold_left
      (fun acc it =>
         let '(home, active, aslots, next_s) := acc in
         let '(v, mkiv st en) := it in
         let active := filter (fun p => negb (snd (fst p) <? st)) active in
         if ZMap.mem v cc then
           let '(sl, aslots', next_s') := alloc_slot st aslots next_s in
           (ZMap.add v (LStack sl) home, active, (en, sl) :: aslots', next_s')
         else
           let used := map snd active in
           let pref :=
             match ZMap.find v hints with
             | Some r => Some r
             | None =>
                 match ZMap.find v phi_hint with
                 | Some srcs =>
                     match find (fun u => match ZMap.find u home with Some (LReg _) => true | _ => false end) srcs with
                     | Some u => match ZMap.find u home with Some (LReg r) => Some r | _ => None end
                     | None => None
                     end
                 | None => None
                 end
             end in
           match pick_free_reg pref used with
           | Some r =>
               (ZMap.add v (LReg r) home, ((v, en), r) :: active, aslots, next_s)
           | None =>
               (* Spill the interval with the furthest end. *)
               let best :=
                 fold_left (fun cur p => if snd (fst cur) <? snd (fst p) then p else cur)
                           active ((v, en), RDi) in
               if snd (fst best) <=? en then
                 let '(sl, aslots', next_s') := alloc_slot st aslots next_s in
                 (ZMap.add v (LStack sl) home, active, (en, sl) :: aslots', next_s')
               else
                 let '(bv, ben) := fst best in
                 let br := snd best in
                 (* Evicted bv started earlier than st, so give it a fresh stack slot
                    to avoid colliding with any slot that expired between bv's start and st. *)
                 let sl := next_s in
                 let active' := filter (fun p => negb (fst (fst p) =? bv)) active in
                 (ZMap.add v (LReg br) (ZMap.add bv (LStack sl) home),
                  ((v, en), br) :: active', (ben, sl) :: aslots, next_s + 1)
           end)
      sorted (ZMap.empty loc, [], [], 0) in
  (* Convert rt_live_v (vreg lists) into deduplicated live reg lists. *)
  let '(rt_regs, max_rt) :=
    ZMap.fold (fun ipos vs acc =>
                 let '(m, mx) := acc in
                 let rs :=
                   fold_left (fun acc_r v =>
                                match ZMap.find v home with
                                | Some (LReg r) =>
                                    if existsb (reg_eqb r) acc_r then acc_r else r :: acc_r
                                | _ => acc_r
                                end) vs [] in
                 let rs := rev rs in
                 (ZMap.add ipos rs m, Z.max mx (Z.of_nat (length rs))))
              rt_live_v (ZMap.empty (list reg), 0) in
  mkalloc home nspills rt_regs max_rt.

(** ## Structured x86-64 SFI Emission ([Backend.Asm.line]) *)

Definition imm32 (k : Z) : Z :=
  let u := Z.land k 4294967295 in
  if 2147483648 <=? u then u - 4294967296 else u.

Definition oimm (k : Z) : operand := OImm (ELit (LInt (imm32 k))).
Definition oreg (r : string) : operand := OReg r.
Definition ostack (off : Z) : operand := OMem (LInt off) "rsp"%string.
Definition oroot (off : Z) : operand := OMem (LInt off) "r15"%string.
Definition oarena (disp : Z) (idx64 : string) : operand := OMemScale (LInt disp) "r14"%string idx64 2.
Definition orip (s : string) : operand := ORip (ELit (LSym s)).
Definition osym (s : string) : operand := OSym (ELit (LSym s)).
Definition oplt (s : string) : operand := OPlt (LSym s).

Definition loc_op (spill_base : Z) (l : loc) : operand :=
  match l with
  | LReg r => oreg (reg32 r)
  | LStack sl => ostack (spill_base + 4 * sl)
  | LImm k => oimm k
  end.

Definition op_loc (home : ZMap.t loc) (o : nop) : loc :=
  match o with
  | NC k => LImm k
  | NV v => match ZMap.find v home with Some l => l | None => LImm 0 end
  end.

Definition ains0 (op : string) : list line := [Ins op None []].
Definition ains (op suf : string) (os : list operand) : list line := [Ins op (Some suf) os].
Definition ainsn (op : string) (os : list operand) : list line := [Ins op None os].

Definition lcat (ls : list (list line)) : list line :=
  rev_append (fold_left (fun acc p => rev_append p acc) ls []) [].

Definition emit_mov (sb : Z) (src dst : loc) : list line :=
  if loc_eqb src dst then []
  else match src, dst with
       | LStack _, LStack _ =>
           ains "mov"%string "l"%string [loc_op sb src; oreg "eax"%string]
           ++ ains "mov"%string "l"%string [oreg "eax"%string; loc_op sb dst]
       | _, _ =>
           ains "mov"%string "l"%string [loc_op sb src; loc_op sb dst]
       end.

(** Parallel move of [(dst, src)] pairs; [brk] is a free 32-bit scratch reg
    ("ebp" for phi moves, "eax" for call-arg moves where destinations are regs). *)
Definition emit_pmove (sb : Z) (brk : string) (moves : list (loc * loc)) : list line :=
  let moves := filter (fun p => negb (loc_eqb (fst p) (snd p))) moves in
  let '(loc_moves, imm_moves) :=
    partition (fun p => match snd p with LImm _ => false | _ => true end) moves in
  let fix break_cycle (fuel : nat) (d0 cur : loc) (ms : list (loc * loc)) : list line * list (loc * loc) :=
    match fuel with
    | O => ([], ms)
    | S fuel' =>
        match find (fun p => loc_eqb (fst p) cur) ms with
        | None => ([], ms)
        | Some (d, s) =>
            let rest := filter (fun p => negb (loc_eqb (fst p) d && loc_eqb (snd p) s)) ms in
            if loc_eqb s d0 then
              (ains "mov"%string "l"%string [oreg brk; loc_op sb d], rest)
            else
              let '(ps, rest') := break_cycle fuel' d0 s rest in
              (emit_mov sb s d ++ ps, rest')
        end
    end in
  let fix go (fuel : nat) (ms : list (loc * loc)) : list line :=
    match fuel, ms with
    | O, _ | _, [] => []
    | S fuel', _ =>
        let srcs := map snd ms in
        match find (fun p => negb (existsb (loc_eqb (fst p)) srcs)) ms with
        | Some (d, s) =>
            let rest := filter (fun p => negb (loc_eqb (fst p) d && loc_eqb (snd p) s)) ms in
            emit_mov sb s d ++ go fuel' rest
        | None =>
            match ms with
            | [] => []
            | (d0, _) :: _ =>
                let '(cps, rest') := break_cycle (S (length ms)) d0 d0 ms in
                ains "mov"%string "l"%string [loc_op sb d0; oreg brk] ++ cps ++ go fuel' rest'
            end
        end
    end in
  go (2 * length loc_moves + 4)%nat loc_moves
  ++ lcat (map (fun p => emit_mov sb (snd p) (fst p)) imm_moves).

Definition cc_suffix (cc : ncc) : string :=
  match cc with
  | CEq => "e"%string | CNe => "ne"%string
  | CSlt => "l"%string | CSle => "le"%string | CSgt => "g"%string | CSge => "ge"%string
  | CUlt => "b"%string | CUle => "be"%string | CUgt => "a"%string | CUge => "ae"%string
  end.

Definition alu_base (op : nalu) : string :=
  match op with
  | AAdd => "add"%string | ASub => "sub"%string | AMul => "imul"%string
  | AAnd => "and"%string | AOr => "or"%string | AXor => "xor"%string
  | AShl => "shl"%string | AShr => "shr"%string
  end.

Definition load_op_to (sb : Z) (o : loc) (r32 : string) : list line :=
  match o with
  | LReg r => if String.eqb (reg32 r) r32 then [] else ains "mov"%string "l"%string [oreg (reg32 r); oreg r32]
  | _ => ains "mov"%string "l"%string [loc_op sb o; oreg r32]
  end.

Definition store_reg_to (sb : Z) (r32 : string) (d : loc) : list line :=
  match d with
  | LReg r => if String.eqb (reg32 r) r32 then [] else ains "mov"%string "l"%string [oreg r32; oreg (reg32 r)]
  | _ => ains "mov"%string "l"%string [oreg r32; loc_op sb d]
  end.

Definition emit_arena_load (sb : Z) (d base : loc) (disp : Z) : list line :=
  let '(pre, idx64, disp') :=
    if disp <=? 4092 then
      match base with
      | LReg r => ([], reg64 r, disp)
      | _ => (load_op_to sb base "eax"%string, "rax"%string, disp)
      end
    else
      let words := disp / 4 in
      (load_op_to sb base "eax"%string ++ ains "add"%string "l"%string [oimm (2 * words); oreg "eax"%string],
       "rax"%string, 0) in
  match d with
  | LReg r => pre ++ ains "mov"%string "l"%string [oarena disp' idx64; oreg (reg32 r)]
  | _ => pre ++ ains "mov"%string "l"%string [oarena disp' idx64; oreg "eax"%string]
         ++ store_reg_to sb "eax"%string d
  end.

Definition emit_alloc_box (sb : Z) (d : loc) (hdr : Z) (vs : list loc) : list line :=
  let '(b_pre, b64, b_post) :=
    match d with
    | LReg r => (ains "lea"%string "l"%string [OMemIndex (LInt 0) "r12"%string "r12"%string; oreg (reg32 r)], reg64 r, [])
    | _ => (ains "lea"%string "l"%string [OMemIndex (LInt 0) "r12"%string "r12"%string; oreg "ebp"%string], "rbp"%string,
            store_reg_to sb "ebp"%string d)
    end in
  let store_field (off : Z) (v : loc) : list line :=
    match v with
    | LReg r => ains "mov"%string "l"%string [oreg (reg32 r); oarena off b64]
    | LImm k => ains "mov"%string "l"%string [oimm k; oarena off b64]
    | LStack _ =>
        ains "mov"%string "l"%string [loc_op sb v; oreg "eax"%string]
        ++ ains "mov"%string "l"%string [oreg "eax"%string; oarena off b64]
    end in
  let fields :=
    lcat (rev (snd (fold_left (fun acc v => (fst acc + 4, store_field (fst acc) v :: snd acc)) vs (4, [])))) in
  let words := Z.of_nat (length vs) + 1 in
  b_pre
  ++ ains "mov"%string "l"%string [oimm hdr; oarena 0 b64]
  ++ fields
  ++ ains "add"%string "l"%string [oimm words; oreg "r12d"%string]
  ++ b_post.

Definition emit_alu (sb : Z) (op : nalu) (d a b : loc) : list line :=
  match op with
  | AShl | AShr =>
      let mn := alu_base op in
      match b with
      | LImm k =>
          match d with
          | LReg r =>
              load_op_to sb a (reg32 r) ++ ains mn "l"%string [oimm k; oreg (reg32 r)]
          | _ =>
              load_op_to sb a "eax"%string ++ ains mn "l"%string [oimm k; oreg "eax"%string]
              ++ store_reg_to sb "eax"%string d
          end
      | _ =>
          ains "mov"%string "l"%string [oreg "ecx"%string; oreg "ebp"%string]
          ++ load_op_to sb a "eax"%string
          ++ load_op_to sb b "ecx"%string
          ++ ains mn "l"%string [oreg "cl"%string; oreg "eax"%string]
          ++ ains "mov"%string "l"%string [oreg "ebp"%string; oreg "ecx"%string]
          ++ store_reg_to sb "eax"%string d
      end
  | AMul =>
      match d, a, b with
      | LReg r, LReg ra, LImm k => ains "imul"%string "l"%string [oimm k; oreg (reg32 ra); oreg (reg32 r)]
      | LReg r, _, LImm k => load_op_to sb a "eax"%string ++ ains "imul"%string "l"%string [oimm k; oreg "eax"%string; oreg (reg32 r)]
      | LReg r, _, _ => load_op_to sb a (reg32 r) ++ ains "imul"%string "l"%string [loc_op sb b; oreg (reg32 r)]
      | _, _, LImm k =>
          load_op_to sb a "eax"%string ++ ains "imul"%string "l"%string [oimm k; oreg "eax"%string; oreg "eax"%string]
          ++ store_reg_to sb "eax"%string d
      | _, _, _ =>
          load_op_to sb a "eax"%string ++ ains "imul"%string "l"%string [loc_op sb b; oreg "eax"%string]
          ++ store_reg_to sb "eax"%string d
      end
  | _ =>
      let mn := alu_base op in
      match d with
      | LReg r =>
          load_op_to sb a (reg32 r) ++ ains mn "l"%string [loc_op sb b; oreg (reg32 r)]
      | _ =>
          load_op_to sb a "eax"%string ++ ains mn "l"%string [loc_op sb b; oreg "eax"%string]
          ++ store_reg_to sb "eax"%string d
      end
  end.

Definition emit_cmp_flag (sb : Z) (a b : loc) : list line :=
  match a, b with
  | LReg r, _ => ains "cmp"%string "l"%string [loc_op sb b; oreg (reg32 r)]
  | LStack _, LImm k => ains "cmp"%string "l"%string [oimm k; loc_op sb a]
  | LStack _, LReg r => ains "cmp"%string "l"%string [oreg (reg32 r); loc_op sb a]
  | _, _ => load_op_to sb a "eax"%string ++ ains "cmp"%string "l"%string [loc_op sb b; oreg "eax"%string]
  end.

Definition emit_anf_args (sb : Z) (args : list loc) : list line :=
  let stack_args := skipn 6 args in
  let store_st :=
    snd (fold_left (fun acc a =>
                      let '(off, ps) := acc in
                      let p := match a with
                               | LReg r => ains "mov"%string "l"%string [oreg (reg32 r); ostack off]
                               | LImm k => ains "mov"%string "l"%string [oimm k; ostack off]
                               | LStack _ => ains "mov"%string "l"%string [loc_op sb a; oreg "eax"%string]
                                             ++ ains "mov"%string "l"%string [oreg "eax"%string; ostack off]
                               end in
                      (off + 8, ps ++ p)) stack_args (0, [])) in
  let reg_moves :=
    snd (fold_left (fun acc a =>
                      let '(i, ms) := acc in
                      match arg_reg i with
                      | Some r => (S i, (LReg r, a) :: ms)
                      | None => (S i, ms)
                      end) (firstn 6 args) (0%nat, [])) in
  store_st ++ emit_pmove sb "eax"%string (rev reg_moves).

Definition emit_sfi_ind_lookup (sb : Z) (arity : nat) (lo count : Z) (fid : loc) : list line :=
  if count <=? 0 then
    ainsn "jmp"%string [osym "anf_trap"%string]
  else
    load_op_to sb fid "eax"%string
    ++ ains "sub"%string "l"%string [oimm (2 * lo + 1); oreg "eax"%string]
    ++ ains "test"%string "l"%string [oimm 1; oreg "eax"%string]
    ++ ainsn "jnz"%string [osym "anf_trap"%string]
    ++ ains "cmp"%string "l"%string [oimm (2 * count); oreg "eax"%string]
    ++ ainsn "jae"%string [osym "anf_trap"%string]
    ++ ains "lea"%string "q"%string [orip (sfi_table_name arity); oreg "rbp"%string]
    ++ ains "mov"%string "q"%string [OMemScale (LInt 0) "rbp"%string "rax"%string 4; oreg "rbp"%string].

Definition emit_rt_call (sb rt_base : Z) (live_rs : list reg) (d : option loc) (sym : string)
  (args : list loc) (nroots : Z) (collects : bool) : list line :=
  let save_regs :=
    if collects then []
    else snd (fold_left (fun acc r =>
                           (fst acc + 4, snd acc ++ ains "mov"%string "l"%string [oreg (reg32 r); ostack (fst acc)]))
                        live_rs (rt_base, [])) in
  let restore_regs :=
    if collects then []
    else snd (fold_left (fun acc r =>
                           (fst acc + 4, snd acc ++ ains "mov"%string "l"%string [ostack (fst acc); oreg (reg32 r)]))
                        live_rs (rt_base, [])) in
  let c_arg_regs := [RDX; RCX; R8; R9] in
  let c_moves := combine (map LReg c_arg_regs) args in
  let pre_young :=
    if collects then ains "mov"%string "l"%string [oreg "r12d"%string; oroot (4 * nroots)] else [] in
  let post_young :=
    if collects then ains "mov"%string "l"%string [oroot (4 * nroots); oreg "r12d"%string] else [] in
  let set_rp :=
    if nroots =? 0 then ains "mov"%string "q"%string [oreg "r15"%string; oreg "rsi"%string]
    else ains "lea"%string "q"%string [oroot (4 * nroots); oreg "rsi"%string] in
  let store_res :=
    match d with
    | None => []
    | Some dl => store_reg_to sb "eax"%string dl
    end in
  save_regs
  ++ pre_young
  ++ emit_pmove sb "eax"%string c_moves
  ++ ains "mov"%string "q"%string [oreg "r14"%string; oreg "rdi"%string]
  ++ set_rp
  ++ ainsn "call"%string [oplt sym]
  ++ post_young
  ++ restore_regs
  ++ store_res.

Definition emit_entry_args (sb frame : Z) (ds : list loc) : list line :=
  let reg_moves :=
    snd (fold_left (fun acc d =>
                      let '(i, ms) := acc in
                      match arg_reg i with
                      | Some r => (S i, (d, LReg r) :: ms)
                      | None => (S i, ms)
                      end) (firstn 6 ds) (0%nat, [])) in
  let stack_loads :=
    snd (fold_left (fun acc d =>
                      let '(off, ps) := acc in
                      let p := match d with
                               | LReg r => ains "mov"%string "l"%string [ostack off; oreg (reg32 r)]
                               | _ => ains "mov"%string "l"%string [ostack off; oreg "eax"%string]
                                      ++ store_reg_to sb "eax"%string d
                               end in
                      (off + 8, ps ++ p)) (skipn 6 ds) (frame + 8, [])) in
  emit_pmove sb "ebp"%string (rev reg_moves) ++ stack_loads.

Definition blabel (fn_id bid : Z) : string :=
  (".L" ++ decimal fn_id ++ "_" ++ decimal bid)%string.

Definition emit_inst (home : ZMap.t loc) (rt_live : ZMap.t (list reg)) (sb rt_base frame ipos : Z)
  (i : ninst) : list line :=
  let lo o := op_loc home o in
  let ld v := match ZMap.find v home with Some l => l | None => LImm 0 end in
  match i with
  | NEntryArgs ds => emit_entry_args sb frame (map ld ds)
  | NMov d s => emit_mov sb (lo s) (ld d)
  | NLoadArena d base disp => emit_arena_load sb (ld d) (lo base) disp
  | NAllocBox d hdr vs => emit_alloc_box sb (ld d) hdr (map lo vs)
  | NLoadRoot d slot =>
      let dl := ld d in
      match dl with
      | LReg r => ains "mov"%string "l"%string [oroot (4 * slot); oreg (reg32 r)]
      | _ => ains "mov"%string "l"%string [oroot (4 * slot); oreg "eax"%string]
             ++ store_reg_to sb "eax"%string dl
      end
  | NStoreRoot slot v =>
      let vl := lo v in
      match vl with
      | LReg r => ains "mov"%string "l"%string [oreg (reg32 r); oroot (4 * slot)]
      | LImm k => ains "mov"%string "l"%string [oimm k; oroot (4 * slot)]
      | LStack _ => ains "mov"%string "l"%string [loc_op sb vl; oreg "eax"%string]
                    ++ ains "mov"%string "l"%string [oreg "eax"%string; oroot (4 * slot)]
      end
  | NAlu d op a b => emit_alu sb op (ld d) (lo a) (lo b)
  | NNeg d a =>
      let dl := ld d in
      match dl with
      | LReg r => load_op_to sb (lo a) (reg32 r) ++ ains "neg"%string "l"%string [oreg (reg32 r)]
      | _ => load_op_to sb (lo a) "eax"%string ++ ains "neg"%string "l"%string [oreg "eax"%string]
             ++ store_reg_to sb "eax"%string dl
      end
  | NCmp d cc a b =>
      let dl := ld d in
      emit_cmp_flag sb (lo a) (lo b)
      ++ ainsn ("set" ++ cc_suffix cc)%string [oreg "al"%string]
      ++ match dl with
         | LReg r => ainsn "movzbl"%string [oreg "al"%string; oreg (reg32 r)]
         | _ => ainsn "movzbl"%string [oreg "al"%string; oreg "eax"%string]
                ++ store_reg_to sb "eax"%string dl
         end
  | NCallDirect d sym args nroots =>
      let adj := if nroots =? 0 then [] else ains "add"%string "q"%string [oimm (4 * nroots); oreg "r15"%string] in
      let unadj := if nroots =? 0 then [] else ains "sub"%string "q"%string [oimm (4 * nroots); oreg "r15"%string] in
      emit_anf_args sb (map lo args)
      ++ adj ++ ainsn "call"%string [osym sym] ++ unadj
      ++ store_reg_to sb "eax"%string (ld d)
  | NCallInd d arity lo_f cnt fid args nroots =>
      let adj := if nroots =? 0 then [] else ains "add"%string "q"%string [oimm (4 * nroots); oreg "r15"%string] in
      let unadj := if nroots =? 0 then [] else ains "sub"%string "q"%string [oimm (4 * nroots); oreg "r15"%string] in
      emit_sfi_ind_lookup sb arity lo_f cnt (lo fid)
      ++ emit_anf_args sb (map lo args)
      ++ adj ++ ainsn "call"%string [OInd (oreg "rbp"%string)] ++ unadj
      ++ store_reg_to sb "eax"%string (ld d)
  | NCallRt od sym args nroots collects =>
      let rs := match ZMap.find ipos rt_live with Some l => l | None => [] end in
      emit_rt_call sb rt_base rs (option_map ld od) sym (map lo args) nroots collects
  end.

Definition emit_jmp_if_not_next (fn_id l : Z) (next_b : option Z) : list line :=
  match next_b with
  | Some nb => if l =? nb then [] else ainsn "jmp"%string [osym (blabel fn_id l)]
  | None => ainsn "jmp"%string [osym (blabel fn_id l)]
  end.

Definition emit_jump (home : ZMap.t loc) (phis_m : ZMap.t (list Z)) (sb frame fn_id : Z)
  (next_b : option Z) (j : njump) : list line :=
  let lo o := op_loc home o in
  let ld v := match ZMap.find v home with Some l => l | None => LImm 0 end in
  let epilogue := if frame =? 0 then [] else ains "add"%string "q"%string [oimm frame; oreg "rsp"%string] in
  let phi_moves l args :=
    let ps := match ZMap.find l phis_m with Some xs => xs | None => [] end in
    emit_pmove sb "ebp"%string (combine (map ld ps) (map lo args)) in
  match j with
  | NGoto l args =>
      phi_moves l args ++ emit_jmp_if_not_next fn_id l next_b
  | NBranch v l1 l2 =>
      let vl := lo v in
      let tst := match vl with
                 | LReg r => ains "test"%string "l"%string [oreg (reg32 r); oreg (reg32 r)]
                 | _ => load_op_to sb vl "eax"%string ++ ains "test"%string "l"%string [oreg "eax"%string; oreg "eax"%string]
                 end in
      match next_b with
      | Some nb =>
          if l1 =? nb then tst ++ ainsn "jz"%string [osym (blabel fn_id l2)]
          else if l2 =? nb then tst ++ ainsn "jnz"%string [osym (blabel fn_id l1)]
          else tst ++ ainsn "jnz"%string [osym (blabel fn_id l1)] ++ ainsn "jmp"%string [osym (blabel fn_id l2)]
      | None => tst ++ ainsn "jnz"%string [osym (blabel fn_id l1)] ++ ainsn "jmp"%string [osym (blabel fn_id l2)]
      end
  | NBranchCmp cc a b l1 l2 =>
      emit_cmp_flag sb (lo a) (lo b)
      ++ ainsn ("j" ++ cc_suffix cc)%string [osym (blabel fn_id l1)]
      ++ emit_jmp_if_not_next fn_id l2 next_b
  | NBranchBit0 v l1 l2 =>
      let vl := lo v in
      let tst := match vl with
                 | LReg r => ains "test"%string "l"%string [oimm 1; oreg (reg32 r)]
                 | _ => load_op_to sb vl "eax"%string ++ ains "test"%string "l"%string [oimm 1; oreg "eax"%string]
                 end in
      match next_b with
      | Some nb =>
          if l1 =? nb then tst ++ ainsn "jz"%string [osym (blabel fn_id l2)]
          else if l2 =? nb then tst ++ ainsn "jnz"%string [osym (blabel fn_id l1)]
          else tst ++ ainsn "jnz"%string [osym (blabel fn_id l1)] ++ ainsn "jmp"%string [osym (blabel fn_id l2)]
      | None => tst ++ ainsn "jnz"%string [osym (blabel fn_id l1)] ++ ainsn "jmp"%string [osym (blabel fn_id l2)]
      end
  | NBranchReserve words lslow lcont args =>
      ains "mov"%string "l"%string [oreg "r13d"%string; oreg "eax"%string]
      ++ ains "sub"%string "l"%string [oreg "r12d"%string; oreg "eax"%string]
      ++ ains "cmp"%string "l"%string [oimm words; oreg "eax"%string]
      ++ ainsn "jb"%string [osym (blabel fn_id lslow)]
      ++ phi_moves lcont args
      ++ emit_jmp_if_not_next fn_id lcont next_b
  | NRet v =>
      load_op_to sb (lo v) "eax"%string ++ epilogue ++ ains0 "ret"%string
  | NTailDirect sym args =>
      if (length args <=? 6)%nat then
        emit_anf_args sb (map lo args) ++ epilogue ++ ainsn "jmp"%string [osym sym]
      else
        emit_anf_args sb (map lo args) ++ ainsn "call"%string [osym sym] ++ epilogue ++ ains0 "ret"%string
  | NTailInd arity lo_f cnt fid args =>
      if (length args <=? 6)%nat then
        emit_sfi_ind_lookup sb arity lo_f cnt (lo fid)
        ++ emit_anf_args sb (map lo args)
        ++ epilogue ++ ainsn "jmp"%string [OInd (oreg "rbp"%string)]
      else
        emit_sfi_ind_lookup sb arity lo_f cnt (lo fid)
        ++ emit_anf_args sb (map lo args)
        ++ ainsn "call"%string [OInd (oreg "rbp"%string)] ++ epilogue ++ ains0 "ret"%string
  | NUnreachable => ains0 "ud2"%string
  end.

Definition func_metrics (bs : list nblock) : Z * Z * bool :=
  fold_left
    (fun acc b =>
       let '(max_r, max_out, has_call) := acc in
       let '(max_r, max_out, has_call) :=
         fold_left
           (fun a i =>
              let '(mr, mo, hc) := a in
              match i with
              | NStoreRoot sl _ => (Z.max mr (sl + 1), mo, hc)
              | NLoadRoot _ sl => (Z.max mr (sl + 1), mo, hc)
              | NCallDirect _ _ args nr | NCallInd _ _ _ _ _ args nr =>
                  let out := Z.of_nat (length args - 6) in
                  (Z.max mr nr, Z.max mo out, true)
              | NCallRt _ _ _ nr col =>
                  (Z.max mr (nr + (if col then 1 else 0)), mo, true)
              | _ => (mr, mo, hc)
              end) (nb_insts b) (max_r, max_out, has_call) in
       match nb_jump b with
       | NTailDirect _ args | NTailInd _ _ _ _ args =>
           if (6 <? length args)%nat then
             (max_r, Z.max max_out (Z.of_nat (length args - 6)), true)
           else (max_r, max_out, has_call)
       | _ => (max_r, max_out, has_call)
       end) bs (0, 0, false).

Definition emit_nfunc (fn_id : Z) (nf : nfunc) : list line :=
  let bs := nf_blocks nf in
  let al := alloc_regs bs in
  let '(max_roots, max_out, has_call) := func_metrics bs in
  let out_bytes := 8 * max_out in
  let spill_base := out_bytes in
  let rt_base := spill_base + 4 * al_spills al in
  let needed := rt_base + 4 * al_max_rt_save al in
  let frame :=
    if (needed =? 0) && negb has_call then 0
    else 8 + 16 * ((needed + 7) / 16) in
  let phis_m := fold_left (fun m b => ZMap.add (nb_id b) (nb_phis b) m) bs (ZMap.empty (list Z)) in
  let prologue :=
    (if frame =? 0 then []
     else ains "sub"%string "q"%string [oimm frame; oreg "rsp"%string]
          ++ ains "cmp"%string "q"%string [orip "anf_stack_limit"%string; oreg "rsp"%string]
          ++ ainsn "jbe"%string [osym "anf_trap"%string])
    ++ (if max_roots =? 0 then []
        else ains "lea"%string "q"%string [oroot (4 * max_roots); oreg "rax"%string]
             ++ ains "cmp"%string "q"%string [orip "anf_roots_limit"%string; oreg "rax"%string]
             ++ ainsn "ja"%string [osym "anf_trap"%string]) in
  let rec_blocks :=
    let fix go (pos : Z) (l : list nblock) (acc : list (list line)) : list (list line) :=
      match l with
      | [] => rev acc
      | b :: rest =>
          let next_b := match rest with [] => None | b' :: _ => Some (nb_id b') end in
          let b_start := pos in
          let '(pos', iparts_r) :=
            fold_left (fun a i =>
                         (fst a + 1,
                          emit_inst (al_home al) (al_rt_live al)
                                    spill_base rt_base frame (fst a) i :: snd a))
                      (nb_insts b) (b_start + 1, []) in
          let jparts := emit_jump (al_home al) phis_m spill_base frame fn_id next_b (nb_jump b) in
          let bparts := lcat ([Label (LSym (blabel fn_id (nb_id b)))] :: rev iparts_r ++ [jparts]) in
          go (pos' + 1) rest (bparts :: acc)
      end in
    lcat (go 0 bs []) in
  [Dir (DP2align (LInt 4));
   Dir (DType (LSym (nf_name nf)) (LSym "function"%string));
   Label (LSym (nf_name nf))]
  ++ prologue
  ++ rec_blocks
  ++ [Dir (DSize (LSym (nf_name nf)))].

(** ## C Entry Points, Tables, Pool, Local Limits, and Trap *)

Definition emit_c_main (poolw : Z) : list line :=
  let pool_call :=
    if 0 <? poolw then
      ains "mov"%string "q"%string [oreg "r14"%string; oreg "rdi"%string]
      ++ ains "mov"%string "q"%string [ostack 0; oreg "rsi"%string]
      ++ ains "lea"%string "q"%string [orip "anf_pool"%string; oreg "rdx"%string]
      ++ ainsn "call"%string [oplt "anf_lower_pool"%string]
    else [] in
  [Dir (DP2align (LInt 4));
   Dir (DGlobl (LSym "anf_main"%string));
   Dir (DType (LSym "anf_main"%string) (LSym "function"%string));
   Label (LSym "anf_main"%string)]
  ++ ains "push"%string "q"%string [oreg "rbx"%string]
  ++ ains "push"%string "q"%string [oreg "rbp"%string]
  ++ ains "push"%string "q"%string [oreg "r12"%string]
  ++ ains "push"%string "q"%string [oreg "r13"%string]
  ++ ains "push"%string "q"%string [oreg "r14"%string]
  ++ ains "push"%string "q"%string [oreg "r15"%string]
  ++ ains "sub"%string "q"%string [oimm 8; oreg "rsp"%string]
  ++ ains "mov"%string "q"%string [oreg "rdi"%string; oreg "r14"%string]
  ++ ains "mov"%string "q"%string [oreg "rsi"%string; ostack 0]
  ++ ains "lea"%string "q"%string [orip "anf_stack_limit"%string; oreg "rdx"%string]
  ++ ains "lea"%string "q"%string [orip "anf_roots_limit"%string; oreg "rcx"%string]
  ++ ainsn "call"%string [oplt "anf_native_enter"%string]
  ++ pool_call
  ++ ains "mov"%string "q"%string [ostack 0; oreg "rax"%string]
  ++ ains "mov"%string "l"%string [OMem (LInt 0) "rax"%string; oreg "r12d"%string]
  ++ ains "mov"%string "l"%string [OMem (LInt 12) "rax"%string; oreg "r13d"%string]
  ++ ains "mov"%string "l"%string [OMem (LInt 20) "rax"%string; oreg "ecx"%string]
  ++ ains "lea"%string "q"%string [OMemScale (LInt 64) "rax"%string "rcx"%string 4; oreg "r15"%string]
  ++ ainsn "call"%string [osym "anf_run"%string]
  ++ ains "mov"%string "q"%string [ostack 0; oreg "rcx"%string]
  ++ ains "mov"%string "l"%string [oreg "r12d"%string; OMem (LInt 0) "rcx"%string]
  ++ ains "add"%string "q"%string [oimm 8; oreg "rsp"%string]
  ++ ains "pop"%string "q"%string [oreg "r15"%string]
  ++ ains "pop"%string "q"%string [oreg "r14"%string]
  ++ ains "pop"%string "q"%string [oreg "r13"%string]
  ++ ains "pop"%string "q"%string [oreg "r12"%string]
  ++ ains "pop"%string "q"%string [oreg "rbp"%string]
  ++ ains "pop"%string "q"%string [oreg "rbx"%string]
  ++ ains0 "ret"%string
  ++ [Dir (DSize (LSym "anf_main"%string))].

Definition emit_c_apply (n : nat) (lo count : Z) : list line :=
  let name := ("anf_apply" ++ decimal (Z.of_nat n))%string in
  let out_bytes := 8 * Z.of_nat (n - 6) in
  let st_off := out_bytes in
  let fid_off := out_bytes + 8 in
  let arg_off (i : nat) := out_bytes + 16 + 4 * Z.of_nat i in
  let needed := out_bytes + 16 + 4 * Z.of_nat n in
  let frame := 8 + 16 * ((needed + 7) / 16) in
  let save_in :=
    let fix go (i : nat) : list line :=
      match i with
      | O => []
      | S i' =>
          let p :=
            match i' with
            | 0%nat => ains "mov"%string "l"%string [oreg "ecx"%string; ostack (arg_off 0%nat)]
            | 1%nat => ains "mov"%string "l"%string [oreg "r8d"%string; ostack (arg_off 1%nat)]
            | 2%nat => ains "mov"%string "l"%string [oreg "r9d"%string; ostack (arg_off 2%nat)]
            | _ =>
                let c_off := frame + 56 + 8 * Z.of_nat (i' - 3) in
                ains "mov"%string "l"%string [ostack c_off; oreg "eax"%string]
                ++ ains "mov"%string "l"%string [oreg "eax"%string; ostack (arg_off i')]
            end in
          go i' ++ p
      end in
    go n in
  let load_out :=
    let fix go (i : nat) : list line :=
      match i with
      | O => []
      | S i' =>
          let p :=
            match arg_reg i' with
            | Some r => ains "mov"%string "l"%string [ostack (arg_off i'); oreg (reg32 r)]
            | None =>
                let o_off := 8 * Z.of_nat (i' - 6) in
                ains "mov"%string "l"%string [ostack (arg_off i'); oreg "eax"%string]
                ++ ains "mov"%string "l"%string [oreg "eax"%string; ostack o_off]
            end in
          go i' ++ p
      end in
    go n in
  let lookup :=
    if count <=? 0 then ainsn "jmp"%string [osym "anf_trap"%string]
    else
      ains "mov"%string "l"%string [ostack fid_off; oreg "eax"%string]
      ++ ains "sub"%string "l"%string [oimm (2 * lo + 1); oreg "eax"%string]
      ++ ains "test"%string "l"%string [oimm 1; oreg "eax"%string]
      ++ ainsn "jnz"%string [osym "anf_trap"%string]
      ++ ains "cmp"%string "l"%string [oimm (2 * count); oreg "eax"%string]
      ++ ainsn "jae"%string [osym "anf_trap"%string]
      ++ ains "lea"%string "q"%string [orip (sfi_table_name n); oreg "rbp"%string]
      ++ ains "mov"%string "q"%string [OMemScale (LInt 0) "rbp"%string "rax"%string 4; oreg "rbp"%string] in
  [Dir (DP2align (LInt 4));
   Dir (DGlobl (LSym name));
   Dir (DType (LSym name) (LSym "function"%string));
   Label (LSym name)]
  ++ ains "push"%string "q"%string [oreg "rbx"%string]
  ++ ains "push"%string "q"%string [oreg "rbp"%string]
  ++ ains "push"%string "q"%string [oreg "r12"%string]
  ++ ains "push"%string "q"%string [oreg "r13"%string]
  ++ ains "push"%string "q"%string [oreg "r14"%string]
  ++ ains "push"%string "q"%string [oreg "r15"%string]
  ++ ains "sub"%string "q"%string [oimm frame; oreg "rsp"%string]
  ++ ains "mov"%string "q"%string [oreg "rdi"%string; oreg "r14"%string]
  ++ ains "mov"%string "q"%string [oreg "rsi"%string; ostack st_off]
  ++ ains "mov"%string "l"%string [oreg "edx"%string; ostack fid_off]
  ++ save_in
  ++ ains "lea"%string "q"%string [orip "anf_stack_limit"%string; oreg "rdx"%string]
  ++ ains "lea"%string "q"%string [orip "anf_roots_limit"%string; oreg "rcx"%string]
  ++ ainsn "call"%string [oplt "anf_native_enter"%string]
  ++ ains "mov"%string "q"%string [ostack st_off; oreg "rax"%string]
  ++ ains "mov"%string "l"%string [OMem (LInt 0) "rax"%string; oreg "r12d"%string]
  ++ ains "mov"%string "l"%string [OMem (LInt 12) "rax"%string; oreg "r13d"%string]
  ++ ains "mov"%string "l"%string [OMem (LInt 20) "rax"%string; oreg "ecx"%string]
  ++ ains "lea"%string "q"%string [OMemScale (LInt 64) "rax"%string "rcx"%string 4; oreg "r15"%string]
  ++ lookup
  ++ load_out
  ++ ainsn "call"%string [OInd (oreg "rbp"%string)]
  ++ ains "mov"%string "q"%string [ostack st_off; oreg "rcx"%string]
  ++ ains "mov"%string "l"%string [oreg "r12d"%string; OMem (LInt 0) "rcx"%string]
  ++ ains "add"%string "q"%string [oimm frame; oreg "rsp"%string]
  ++ ains "pop"%string "q"%string [oreg "r15"%string]
  ++ ains "pop"%string "q"%string [oreg "r14"%string]
  ++ ains "pop"%string "q"%string [oreg "r13"%string]
  ++ ains "pop"%string "q"%string [oreg "r12"%string]
  ++ ains "pop"%string "q"%string [oreg "rbp"%string]
  ++ ains "pop"%string "q"%string [oreg "rbx"%string]
  ++ ains0 "ret"%string
  ++ [Dir (DSize (LSym name))].

Definition emit_table (n : nat) (names : list string) : list line :=
  let tname := sfi_table_name n in
  [Dir (DP2align (LInt 3)); Label (LSym tname)]
  ++ match names with
     | [] => [Dir (DQuad (ELit (LInt 0)))]
     | _ => map (fun f => Dir (DQuad (ELit (LSym f)))) names
     end.

Definition emit_pool_words (ws : list Z) : list line :=
  let n := Z.of_nat (length ws) in
  let wlines := rev (fold_left (fun acc w => Dir (DLong (LInt (imm32 w))) :: acc) ws []) in
  Dir (DP2align (LInt 2))
  :: Label (LSym "anf_pool"%string)
  :: Dir (DLong (LInt n))
  :: wlines.

Definition emit_limits : list line :=
  [Dir (DSection SBss);
   Dir (DP2align (LInt 3));
   Label (LSym "anf_stack_limit"%string);
   Dir (DZero (LInt 8));
   Label (LSym "anf_roots_limit"%string);
   Dir (DZero (LInt 8))].

Definition emit_trap : list line :=
  [Dir (DP2align (LInt 4));
   Dir (DType (LSym "anf_trap"%string) (LSym "function"%string));
   Label (LSym "anf_trap"%string);
   Ins "ud2"%string None [];
   Dir (DSize (LSym "anf_trap"%string))].


(** ## Module-Level SFI Assembly Emission

    A complete [sfi_ir_module] emits a `.text` section containing the
    trap stub, the `anf_main` entry stub, the entry function, all internal
    functions, and per-arity `anf_applyN` dispatch stubs, followed by
    `.data.rel.ro` dispatch tables, optional `.rodata` pool words, local
    `.bss` limit slots, and `.note.GNU-stack`. *)

(** Emit an [sfi_ir_module] as a list of per-section and per-function
    [list Asm.line] chunks, suitable for incremental printing. *)
Definition emit_sfi_module_chunks (m : sfi_ir_module) : list (list line) :=
  let fn_chunks :=
    snd (fold_left (fun acc nf =>
                      let '(fid, ps) := acc in
                      (fid + 1, emit_nfunc fid nf :: ps))
                   (sim_funcs m) (1, [])) in
  let disps :=
    map (fun t => emit_c_apply (sit_arity t) (sit_lo t) (Z.of_nat (length (sit_entries t))))
        (sim_tables m) in
  let tables :=
    map (fun t => emit_table (sit_arity t) (sit_entries t)) (sim_tables m) in
  let poolw := Z.of_nat (length (sim_pool_words m)) in
  let hdr := [[Dir (DSection SText)]; emit_trap; emit_c_main poolw; emit_nfunc 0 (sim_entry m)] in
  let relro :=
    match tables with
    | [] => []
    | _ => [Dir (DSection SDataRelRo)] :: tables
    end in
  let ro :=
    if 0 <? poolw then [[Dir (DSection SRodata)]; emit_pool_words (sim_pool_words m)] else [] in
  let bss := [emit_limits] in
  let note := [[Dir (DSection SNoteGnuStack)]] in
  hdr ++ rev fn_chunks ++ disps ++ relro ++ ro ++ bss ++ note.

(** Emit an [sfi_ir_module] as a single flat [list Asm.line] ready for
    [AnfSfiDecode.verify_and_encode_so] or [Backend.Asm.lines_parts]. *)
Definition emit_sfi_module_lines (m : sfi_ir_module) : list line :=
  lcat (emit_sfi_module_chunks m).
