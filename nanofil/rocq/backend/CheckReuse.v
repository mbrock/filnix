(** Pizlonation places a fresh heap capability check directly before every
    memory access so that each raw load or store carries its own proof.
    When an earlier check on the same pointer or on a pointer at a known
    constant offset already established a wider span, stronger access
    rights, and compatible alignment, and nothing between the two accesses
    can free the object or redefine the temporaries involved, the later
    check is redundant and its access can read the earlier proof directly.

    This module ports the check-reuse pass from `check_reuse.pl` onto the
    typed checked-IR syntax of [Syntax](Syntax.v). It supports plain
    scalar reuse, forward reuse with heap pointer loads and object hulls,
    and getter-aware forward reuse that preserves live facts across
    repeated module-local global copies, falling back to pointer-only
    reuse inside functions that call `c: setjmp`. Because the pass only
    deletes redundant checks and rewires their immediate accesses to live
    proofs, control flow, data items, and functions outside the core
    subset remain unchanged. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast Transport.
From Nanofil Require IRNotation.
From Backend Require Import IrTerm Nfb.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Modes and name tables

    Check reuse tracks how many times each temporary is defined or read
    and which single-definition pointer [[flight|flights]] add a constant
    offset to another single-definition pointer. This section defines the
    pass modes, the equality helpers on widths and load types, and the
    per-function name tables shared with later check passes. *)

(** A [reuse_mode] selects which accesses may read earlier proofs and
    whether convex hulls or repeated getters contribute to reuse:
    [RPlain] serves only scalar accesses from single covering facts,
    [RForward] adds heap pointer loads and hull coverage, [RGetter]
    further keeps facts across repeated module-local getters, and
    [RPointers] is the internal mode used inside `c: setjmp` functions
    where heap pointer loads may reuse single facts without hulls. *)
Inductive reuse_mode : Type :=
| RPlain
| RForward
| RGetter
| RPointers.

(** Comparing two narrow integer tags with [narrow_eqb] tests structural
    equality without encoding to raw terms. *)
Definition narrow_eqb (a b : narrow) : bool :=
  match a, b with
  | Sw, Sw | Uw, Uw | Sh, Sh | Uh, Uh | Sb, Sb | Ub, Ub => true
  | _, _ => false
  end.

(** Comparing two scalar load types with [load_type_eqb] checks that both
    name the same representation. *)
Definition load_type_eqb (a b : load_type) : bool :=
  match a, b with
  | LdL, LdL | LdS, LdS | LdD, LdD | LdX, LdX => true
  | LdNarrow x, LdNarrow y => narrow_eqb x y
  | _, _ => false
  end.

(** Comparing two storage widths with [width_eqb] tests structural
    equality on store widths. *)
Definition width_eqb (a b : width) : bool :=
  match a, b with
  | Wb, Wb | Wh, Wh | Ww, Ww | Wl, Wl | Wp, Wp | Ws, Ws | Wd, Wd | Wx, Wx => true
  | _, _ => false
  end.

(** A [names_info] record summarizes a function's temporary definitions,
    per-instruction use counts, and single-definition constant-offset
    pointer flights, together with the number of flight entries so that
    root walks terminate cleanly. *)
Record names_info : Type := mkNamesInfo {
  ni_defs : nmap nat;
  ni_uses : nmap nat;
  ni_bases : nmap (name * Z);
  ni_base_count : nat
}.

(** Incrementing a temporary's count in a [nmap] map records one more
    occurrence in logarithmic time. *)
Definition inc_count (m : nmap nat) (n : name) : nmap nat :=
  nm_add n (match nm_find n m with Some c => S c | None => 1%nat end) m.

(** Looking up a temporary's count returns zero when the temporary never
    appeared in the table. *)
Definition count_of (m : nmap nat) (n : name) : nat :=
  match nm_find n m with Some c => c | None => 0%nat end.

(** Removing duplicate names from one instruction's operand list matches
    `cfg.pl`'s set-based `inst_uses/2`, so an instruction reading the same
    temporary twice counts as one reader. *)
Fixpoint dedup_names (seen : list name) (ns : list name) : list name :=
  match ns with
  | [] => []
  | n :: rest =>
      if mem n seen then dedup_names seen rest
      else n :: dedup_names (n :: seen) rest
  end.

(** Recognizing a constant-offset pointer [[flight]] with [flight_offset]
    succeeds when the flight adds or subtracts an integer constant, or
    copies the address, from the same temporary that supplies its
    capability [[lower]]. *)
Definition flight_offset (i : inst) : option (name * name * Z) :=
  match i with
  | Flight x Add [FAddress (Tmp b); FValue (Const k)] (LowerOf (Tmp b1)) =>
      if name_eqb b b1 then Some (x, b, k) else None
  | Flight x Sub [FAddress (Tmp b); FValue (Const k0)] (LowerOf (Tmp b1)) =>
      if name_eqb b b1 then Some (x, b, - k0) else None
  | Flight x Copy [FAddress (Tmp b)] (LowerOf (Tmp b1)) =>
      if name_eqb b b1 then Some (x, b, 0) else None
  | _ => None
  end.

(** Building [build_names_info] scans a function once to count all
    temporary definitions, count how many instructions read each
    temporary, and index every constant-offset flight connecting two
    single-definition temporaries. *)
Definition build_names_info (f : func) : names_info :=
  let defs := fold_left (fun m dk => inc_count m (fst dk)) (temp_defs f) nm_empty in
  let uses :=
    fold_left
      (fun m b =>
         fold_left
           (fun m1 i => fold_left inc_count (dedup_names [] (inst_uses i)) m1)
           (b_insts b) m)
      (fn_blocks f) nm_empty in
  let '(bases, bcount) :=
    fold_left
      (fun acc b =>
         fold_left
           (fun acc1 i =>
              let '(bm, cnt) := acc1 in
              match flight_offset i with
              | Some (x, bn, k) =>
                  if (count_of defs x =? 1)%nat && (count_of defs bn =? 1)%nat then
                    (nm_add x (bn, k) bm, S cnt)
                  else (bm, cnt)
              | None => (bm, cnt)
              end)
           (b_insts b) acc)
      (fn_blocks f) (nm_empty, 0%nat) in
  mkNamesInfo defs uses bases bcount.

(** Walking single-definition constant flights backward with [base_walk]
    accumulates the total byte offset to the chain's root and returns
    `None` if it encounters a cycle in unreachable code. *)
Fixpoint base_walk (bases : nmap (name * Z)) (fuel : nat) (p : value) (seen : list name)
  : option (value * Z) :=
  match fuel, p with
  | S f, Tmp n =>
      match nm_find n bases with
      | Some (bn, k0) =>
          if mem n seen then None
          else
            match base_walk bases f (Tmp bn) (n :: seen) with
            | Some (r, k1) => Some (r, k0 + k1)
            | None => None
            end
      | None => Some (p, 0)
      end
  | _, _ => Some (p, 0)
  end.

(** Resolving a pointer's root and constant displacement via [base_of]
    follows single-definition flights up to the table size and falls back
    to `(p, 0)` when no acyclic chain exists. *)
Definition base_of (info : names_info) (p : value) : value * Z :=
  match base_walk (ni_bases info) (S (ni_base_count info)) p [] with
  | Some rk => rk
  | None => (p, 0)
  end.

(** Two pointers are [related] when they are identical or share the same
    single-definition root under [base_of], returning their constant byte
    distance `k - k1`. *)
Definition related (info : names_info) (p p1 : value) : option Z :=
  if value_eqb p p1 then Some 0
  else
    let '(r, k) := base_of info p in
    let '(r1, k1) := base_of info p1 in
    if value_eqb r r1 then Some (k - k1) else None.

(** A live fact crosses a control-flow edge under [single_names] only when
    its proof temporary has exactly one definition and its pointer
    temporary has at most one definition. *)
Definition single_names (info : names_info) (fa : fact) : bool :=
  (count_of (ni_defs info) (f_q fa) =? 1)%nat &&
  match f_p fa with
  | Tmp n => (count_of (ni_defs info) n <=? 1)%nat
  | _ => true
  end.

(** A proof temporary satisfies [single_proof] when the function defines
    it once and reads it in only one instruction, namely the access right
    after its check. *)
Definition single_proof (info : names_info) (q : name) : bool :=
  (count_of (ni_defs info) q =? 1)%nat && (count_of (ni_uses info) q =? 1)%nat.

(** ## Access classification and subsumption

    Deleting a heap check and redirecting its access to an earlier proof
    requires classifying which raw accesses may reuse evidence, computing
    the rewritten access at a shifted offset, and testing when one check
    subsumes another. This section defines those predicates along with
    `transparent`, which marks instructions that preserve live facts. *)

(** A scalar raw load or non-pointer raw store targeting proof temporary
    `q` satisfies [scalar_access]. *)
Definition scalar_access (i : inst) (q : name) : bool :=
  match i with
  | Let _ _ (RawLoad _ _) [Tmp q'] => name_eqb q' q
  | RawStore w _ _ (Tmp q') => match w with Wp => false | _ => name_eqb q' q end
  | _ => false
  end.

(** Under mode `mode`, [reuse_access] recognizes the accesses at proof `q`
    permitted to read an earlier proof: every scalar access, plus heap
    pointer loads carrying `load_effects` outside [RPlain]. *)
Definition reuse_access (mode : reuse_mode) (i : inst) (q : name) : bool :=
  scalar_access i q ||
  match mode, i with
  | RPlain, _ => false
  | _, Let _ P (RawLoadPointer _ es) [Tmp q'] =>
      name_eqb q' q && effects_eqb es load_effects
  | _, _ => false
  end.

(** Rewriting a reusable access with [renamed_access] replaces its proof
    temporary with `q1` and shifts its byte offset by `d`. *)
Definition renamed_access (i : inst) (q1 : name) (d : Z) : inst :=
  match i with
  | Let r k (RawLoad t off0) [_] => Let r k (RawLoad t (off0 + d)) [Tmp q1]
  | Let r k (RawLoadPointer off0 es) [_] => Let r k (RawLoadPointer (off0 + d) es) [Tmp q1]
  | RawStore w off0 v _ => RawStore w (off0 + d) v (Tmp q1)
  | _ => i
  end.

(** Comparing an original access `i0` against a candidate rewritten access
    `i1`, [renamed_access_diff] extracts the replacement proof temporary
    and offset shift when `i1` differs only in its proof and offset. *)
Definition renamed_access_diff (i0 i1 : inst) : option (name * Z) :=
  match i0, i1 with
  | Let r0 k0 (RawLoad t0 off0) [Tmp _], Let r1 k1 (RawLoad t1 off1) [Tmp q1] =>
      if name_eqb r0 r1 && class_eqb k0 k1 && load_type_eqb t0 t1
      then Some (q1, off1 - off0) else None
  | Let r0 k0 (RawLoadPointer off0 es0) [Tmp _], Let r1 k1 (RawLoadPointer off1 es1) [Tmp q1] =>
      if name_eqb r0 r1 && class_eqb k0 k1 && effects_eqb es0 es1
      then Some (q1, off1 - off0) else None
  | RawStore w0 off0 v0 (Tmp _), RawStore w1 off1 v1 (Tmp q1) =>
      if width_eqb w0 w1 && value_eqb v0 v1
      then Some (q1, off1 - off0) else None
  | _, _ => None
  end.

(** Predicate [own_requirement] holds when a check's span, rights, and
    alignment match the exact requirement of its immediately following
    access, as pizlonation generates it, ensuring that hull reuse
    preserves trap timing. *)
Definition own_requirement (i : inst) (lo hi : Z) (r : rights) (al : Z) : bool :=
  match i with
  | Let _ _ (RawLoad t off) _ =>
      let '(sz, aa) := access_size_align (XLoad t) in
      (lo =? off) && (hi =? off + sz) && rights_eqb r Read && (al =? aa)
  | RawStore w off _ _ =>
      let '(sz, aa) := access_size_align (XWidth w) in
      (lo =? off) && (hi =? off + sz) && rights_eqb r Write && (al =? aa)
  | Let _ P (RawLoadPointer off _) _ =>
      (lo =? off) && (hi =? off + 8) && rights_eqb r Read && (al =? 8)
  | _ => false
  end.

(** A check over `[lo1, hi1)` with rights `r1` and alignment `al1`
    [subsumes] a check over `[lo, hi)` with rights `r` and alignment `al`
    when its span encloses the target span, its rights allow `r`, and its
    alignment implies alignment `al` at offset `lo`. *)
Definition subsumes (lo1 hi1 : Z) (r1 : rights) (al1 lo hi : Z) (r : rights) (al : Z) : bool :=
  (0 <? al) && (lo1 <=? lo) && (hi <=? hi1) && rights_allow r1 r
  && (Z.modulo al1 al =? 0) && (Z.modulo (lo - lo1) al =? 0).

(** Predicate [transparent] mirrors `check_reuse.pl`'s `transparent/1` and
    holds for instructions that cannot free memory or reach a garbage-
    collection safepoint: pure arithmetic, comparisons, conversions,
    flights, checks, stack-local checks, scalar accesses, non-global
    copies, and non-atomic pointer loads. *)
Definition transparent (i : inst) : bool :=
  match i with
  | Loc _ _ | Touch _ | Flight _ _ _ _ => true
  | RawStore w _ _ _ => match w with Wp => false | _ => true end
  | Let _ P (RawLoadPointer _ es) _ =>
      effects_eqb es load_effects || effects_eqb es local_load_effects
  | Let _ _ o args =>
      match o with
      | Add | Sub | Mul | Div | Udiv | Rem | Urem | And | Or | Xor
      | Sar | Shr | Shl | Neg | Cmp _ _ | Ext _
      | ExtF _ | Truncd | Truncx | Sqrt
      | FloatToInt _ _ | IntToFloat _ _ | Cast | Ptoi
      | Check _ _ _ _ | RawLoad _ _ | CheckLocal _ _ _ _ _ => true
      | Copy => negb (existsb is_global args)
      | _ => false
      end
  | _ => false
  end.

(** ## Indexed live-fact state and coverage search

    Inside a basic block, check reuse keeps the list of live facts newest
    first alongside a name index for fast kills and a per-root bucket map
    so each check inspects only facts sharing its pointer's root. This
    section defines that indexed state and the single-fact and hull
    coverage searches. *)

(** A [facts_state] packages the current block's live facts (newest first),
    a set of temporary names mentioned by those facts, and a map from each
    encoded root pointer to its `(offset, fact)` candidates in the same
    newest-first order. *)
Record facts_state : Type := mkFactsState {
  fs_facts : list fact;
  fs_names : nmap unit;
  fs_by_root : nmap (list (Z * fact))
}.

(** Encoding a root [value] into a [term] produces an injective key for
    the per-root [nmap] index. *)
Definition root_key (v : value) : name := enc_value v.

(** The empty state [state_empty] holds no live facts. *)
Definition state_empty : facts_state := mkFactsState [] nm_empty nm_empty.

(** Recording the proof and optional pointer temporary of a fact in a name
    set supports skipping unnecessary kills on unrelated definitions. *)
Definition avail_names (m : nmap unit) (fa : fact) : nmap unit :=
  let m1 := nm_add (f_q fa) tt m in
  match f_p fa with
  | Tmp x => nm_add x tt m1
  | _ => m1
  end.

(** Prepending one live fact to a [facts_state] updates the list, the
    mentioned-name set, and the root's candidate bucket in one step. *)
Definition state_add (info : names_info) (fa : fact) (st : facts_state) : facts_state :=
  let '(r, k) := base_of info (f_p fa) in
  let rk := root_key r in
  let bucket := match nm_find rk (fs_by_root st) with Some l => l | None => [] end in
  mkFactsState (fa :: fs_facts st)
               (avail_names (fs_names st) fa)
               (nm_add rk ((k, fa) :: bucket) (fs_by_root st)).

(** Building an indexed [facts_state] from an ordered list of facts adds
    them from oldest to newest so that every per-root bucket keeps the
    exact newest-first order of the input list. *)
Definition build_facts_state (info : names_info) (fs : list fact) : facts_state :=
  fold_right (state_add info) state_empty fs.

(** Killing all facts mentioning temporary `d` returns the state unchanged
    when `d` is absent from the name index, and rebuilds the state from
    the filtered fact list otherwise. *)
Definition state_kill (info : names_info) (d : name) (st : facts_state) : facts_state :=
  if nm_mem d (fs_names st) then
    build_facts_state info (kill d (fs_facts st))
  else st.

(** Updating the state across an instruction kills any fact naming the
    first temporary that instruction defines. *)
Definition after_def (info : names_info) (i : inst) (st : facts_state) : facts_state :=
  match inst_def_first i with
  | Some d => state_kill info d st
  | None => st
  end.

(** Scanning a root's candidates for a single covering fact picks the
    newest candidate whose proof subsumes the requested check shifted by
    `k - k1`. *)
Fixpoint find_subsuming (cands : list (Z * fact)) (k lo hi : Z) (r : rights) (al : Z)
  : option (name * Z) :=
  match cands with
  | [] => None
  | (k1, fa) :: rest =>
      let d := k - k1 in
      if subsumes (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) (lo + d) (hi + d) r al
      then Some (f_q fa, d)
      else find_subsuming rest k lo hi r al
  end.

(** Choosing the nearest alignment-compatible reader in a root's candidate
    list minimizes `abs(k - k1)` within the 32-bit displacement bound,
    breaking ties by keeping the first (newest) candidate, matching
    `check_reuse.pl`'s stable `keysort/2`. *)
Definition pick_hull_reader (cands : list (Z * fact)) (k lo al : Z)
  : option (Z * fact * Z) :=
  if negb (0 <? al) then None else
  fold_left
    (fun best c =>
       let '(k1, fa) := c in
       if negb (near_offset k1) then best else
       let d := k - k1 in
       let ad := Z.abs d in
       if (ad <=? 2147483647 - Z.abs lo)
          && (Z.modulo (f_al fa) al =? 0)
          && (Z.modulo (lo + d - f_lo fa) al =? 0)
       then
         match best with
         | None => Some (ad, fa, d)
         | Some (ad0, _, _) => if ad <? ad0 then Some (ad, fa, d) else best
         end
       else best)
    cands None.

(** Searching for a covering proof tries single-fact subsumption first.
    In [RForward] mode, when no single fact subsumes the check, it checks
    whether the root's near-offset facts span `[lo, hi)` with sufficient
    rights, selects the nearest compatible reader, and confirms
    [own_requirement] together with the validator's [hull_covered] rule
    on the root's live facts. *)
Definition covering (mode : reuse_mode) (once : list (name * def))
    (cands : list (Z * fact)) (k lo hi : Z) (r : rights) (al : Z) (access0 : inst)
  : option (name * Z) :=
  match find_subsuming cands k lo hi r al with
  | Some qd => Some qd
  | None =>
      match mode with
      | RForward =>
          if negb (near_offset k) then None else
          let spans :=
            flat_map (fun c =>
                        let '(k2, fa) := c in
                        if near_offset k2 then
                          let l2 := f_lo fa + k2 - k in
                          let h2 := f_hi fa + k2 - k in
                          if near_offset l2 && near_offset h2 then [(l2, h2, f_r fa)] else []
                        else []) cands in
          if existsb (fun s => let '(l2, _, _) := s in l2 <=? lo) spans
             && existsb (fun s => let '(_, h2, _) := s in hi <=? h2) spans
             && match r with
                | Read => true
                | Write => existsb (fun s => let '(_, _, r2) := s in rights_eqb r2 Write) spans
                end
          then
            match pick_hull_reader cands k lo al with
            | Some (_, fa1, d) =>
                let acc1 := renamed_access access0 (f_q fa1) d in
                if own_requirement access0 lo hi r al
                   && hull_covered acc1 (f_q fa1) (f_p fa1) (f_lo fa1) (f_al fa1)
                                   (map snd cands) once
                then Some (f_q fa1, d)
                else None
            | None => None
            end
          else None
      | _ => None
      end
  end.

(** ## Rewriting instructions, blocks and modules

    Blocks are walked once in function order. Each block intersects the
    exit facts carried along non-poll edges from already-walked
    predecessors, filters out facts whose proof or pointer is multiply
    defined, kills facts overwritten by entry [[phi]] nodes, and rewrites
    each covered check-and-access pair in its body. *)

(** Testing whether an instruction is a repeated module-local global
    getter looks up its destination in the precomputed `rep` table. *)
Definition is_rep_getter (rep : nmap name) (i : inst) : bool :=
  match i with
  | Let d P Copy [Global g] =>
      match nm_find d rep with
      | Some g1 => name_eqb g1 g
      | None => false
      end
  | _ => false
  end.

(** Rewriting one block's instructions with [reused_insts] handles check
    plus reusable access pairs, check plus [[touch]] pairs, and all other
    instructions in exact correspondence with `check_reuse.pl`, threading
    the live [facts_state] through to the block's exit. *)
Fixpoint reused_insts (mode : reuse_mode) (once : list (name * def))
    (rep : nmap name) (info : names_info) (st : facts_state) (ins : list inst)
  : list inst * list fact :=
  match ins with
  | [] => ([], fs_facts st)
  | i :: tail =>
      let fallback :=
        fun (_ : unit) =>
          let st1 :=
            if transparent i || is_rep_getter rep i
            then after_def info i st
            else state_empty in
          let '(rest', exit_) := reused_insts mode once rep info st1 tail in
          (i :: rest', exit_) in
      match i, tail with
      | Let q A (Check lo hi r al) [p], access0 :: rest =>
          if reuse_access mode access0 q then
            let '(root, k) := base_of info p in
            let cands := match nm_find (root_key root) (fs_by_root st) with
                         | Some cs => cs
                         | None => []
                         end in
            match covering mode once cands k lo hi r al access0 with
            | Some (q1, d) =>
                if single_proof info q then
                  let acc1 := renamed_access access0 q1 d in
                  let st2 := after_def info access0 st in
                  let '(rest', exit_) := reused_insts mode once rep info st2 rest in
                  (acc1 :: rest', exit_)
                else
                  let st1 := state_add info (mkFact q p lo hi r al) (state_kill info q st) in
                  let st2 := after_def info access0 st1 in
                  let '(rest', exit_) := reused_insts mode once rep info st2 rest in
                  (Let q A (Check lo hi r al) [p] :: access0 :: rest', exit_)
            | None =>
                let st1 := state_add info (mkFact q p lo hi r al) (state_kill info q st) in
                let st2 := after_def info access0 st1 in
                let '(rest', exit_) := reused_insts mode once rep info st2 rest in
                (Let q A (Check lo hi r al) [p] :: access0 :: rest', exit_)
            end
          else
            match access0 with
            | Touch q' =>
                if name_eqb q' q then
                  let st1 := state_add info (mkFact q p lo hi r al) (state_kill info q st) in
                  let '(rest', exit_) := reused_insts mode once rep info st1 rest in
                  (Let q A (Check lo hi r al) [p] :: Touch q' :: rest', exit_)
                else fallback tt
            | _ => fallback tt
            end
      | _, _ => fallback tt
      end
  end.

(** Precomputing the incoming-edge map [build_incoming] records, for each
    target label, every `(from, is_poll)` edge in reverse block order,
    matching both `check_reuse.pl` and [Validate.incoming]. *)
Definition build_incoming (bs : list block) : nmap (list (name * bool)) :=
  fold_left
    (fun m b =>
       fold_left
         (fun m1 t =>
            let l := edge_label t in
            let es := match nm_find l m1 with Some xs => xs | None => [] end in
            nm_add l ((b_label b, is_poll t) :: es) m1)
         (jump_targets (b_jump b)) m)
    bs nm_empty.

(** Reading the live facts carried along one incoming edge yields the
    empty list on a [[poll]] edge or from an unvisited predecessor block,
    and the predecessor's recorded exit facts otherwise. *)
Definition edge_facts (exits : nmap (list fact)) (e : name * bool) : list fact :=
  if snd e then []
  else match nm_find (fst e) exits with Some fs => fs | None => [] end.

(** Walking a function's blocks in order with [reused_blocks] computes
    each block's entry facts by intersecting incoming exit facts,
    filtering by [single_names], and applying [[phi]] kills, then rewrites
    the block and stores its exit facts for later blocks. *)
Fixpoint reused_blocks (mode : reuse_mode) (once : list (name * def))
    (rep : nmap name) (info : names_info) (inc : nmap (list (name * bool)))
    (exits : nmap (list fact)) (bs : list block) : list block :=
  match bs with
  | [] => []
  | b :: rest =>
      let edges := match nm_find (b_label b) inc with Some es => es | None => [] end in
      let sets := map (edge_facts exits) edges in
      let facts0 := evidence_meet sets in
      let facts1 := filter (single_names info) facts0 in
      let facts :=
        fold_left (fun fs ph => match ph with Phi d _ _ => kill d fs end)
                  (b_phis b) facts1 in
      let st := build_facts_state info facts in
      let '(ins', exit_) := reused_insts mode once rep info st (b_insts b) in
      let exits' := nm_add (b_label b) exit_ exits in
      mkBlock (b_label b) (b_phis b) ins' (b_jump b)
      :: reused_blocks mode once rep info inc exits' rest
  end.

(** Rewriting one core-subset function selects the effective mode for
    `c: setjmp` and repeated-getter handling, builds the name and incoming
    edge tables, and runs [reused_blocks]. *)
Definition reuse_checks_func (md : module) (mode0 : reuse_mode) (f : func) : func :=
  let info := build_names_info f in
  let inc := build_incoming (fn_blocks f) in
  let '(mode, once, rep) :=
    match mode0 with
    | RForward =>
        if setjmp_func f then (RPointers, [], nm_empty)
        else (RForward, single_definitions_fast f, nm_empty)
    | RGetter =>
        if setjmp_func f then (RPointers, [], nm_empty)
        else
          let once := single_definitions_fast f in
          let rep :=
            match block_intervals (fn_blocks f) with
            | Some doms => nm_of_list (repeated_getters md f doms once)
            | None => nm_empty
            end in
          (RForward, once, rep)
    | RPlain => (RPlain, [], nm_empty)
    | RPointers => (RPointers, [], nm_empty)
    end in
  mkFunc (fn_name f) (fn_linkage f) (fn_ret f) (fn_params f)
         (reused_blocks mode once rep info inc nm_empty (fn_blocks f)).

(** Rewriting one module item transforms core-subset functions and leaves
    data, aliases, and outside-subset functions unchanged. *)
Definition reuse_checks_item (md : module) (mode : reuse_mode) (it : item) : item :=
  match it with
  | IFunc f => IFunc (reuse_checks_func md mode f)
  | _ => it
  end.

(** Rewriting a typed checked module applies [reuse_checks_item] to every
    item in order, passing the whole module so repeated-getter analysis
    can inspect module-local linkages. *)
Definition reuse_checks_module (mode : reuse_mode) (md : module) : module :=
  map (reuse_checks_item md mode) md.

(** Decoding a ground module term, applying [reuse_checks_module], and
    re-encoding it provides the term-level entry point compared against
    `check_reuse.pl`. *)
Definition reuse_checks_term (mode : reuse_mode) (m : term) : option term :=
  match decode_module m with
  | Some md => Some (enc_module (reuse_checks_module mode md))
  | None => None
  end.

(** ## Structural refinement check

    The companion check `reuse_refines` confirms that a module changed
    only by deleting single-use heap checks whose immediate accesses now
    read an earlier proof of the same or a related operand at the exact
    constant displacement between the two pointers. *)

(** Indexing every function-wide check satisfying [single_names] builds
    the lookup map used when an access reuses a proof from an earlier
    block. *)
Definition global_checks (info : names_info) (bs : list block) : nmap fact :=
  fold_left
    (fun m b =>
       fold_left
         (fun m1 i =>
            match i with
            | Let q A (Check lo hi r al) [p] =>
                let fa := mkFact q p lo hi r al in
                if single_names info fa then nm_add q fa m1 else m1
            | _ => m1
            end)
         (b_insts b) m)
    bs nm_empty.

(** Checking whether mode `m` permits hull-based refinement matches
    `check_reuse.pl`, where both [RForward] and [RGetter] normalize to
    forward refinement. *)
Definition is_forward_mode (m : reuse_mode) : bool :=
  match m with RForward | RGetter => true | _ => false end.

(** Executable pairwise list refinement checks two lists element by
    element. *)
Fixpoint forall2b {X : Type} (p : X -> X -> bool) (xs ys : list X) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => p x y && forall2b p xs' ys'
  | _, _ => false
  end.

(** Executable instruction-list refinement mirrors `check_reuse.pl`'s
    `insts_refine/3`: identical instructions advance together while
    recording heap checks in `proofs`, and a deleted check plus access
    must match a rewritten access reading a proof from `proofs` or
    `global` at the exact related offset. *)
Fixpoint reuse_refines_insts_b (mode : reuse_mode) (info : names_info)
    (global proofs : nmap fact) (ins0 ins1 : list inst) : bool :=
  match ins0, ins1 with
  | [], [] => true
  | i0 :: rest0, i1 :: rest1 =>
      if term_eqb (enc_inst i0) (enc_inst i1) then
        let proofs1 :=
          match i0 with
          | Let q A (Check lo hi r al) [p] => nm_add q (mkFact q p lo hi r al) proofs
          | _ => proofs
          end in
        reuse_refines_insts_b mode info global proofs1 rest0 rest1
      else
        match i0, rest0 with
        | Let q A (Check lo hi r al) [p], access0 :: rest0' =>
            if reuse_access mode access0 q then
              match renamed_access_diff access0 i1 with
              | Some (q1, d) =>
                  match match nm_find q1 proofs with
                        | Some fa1 => Some fa1
                        | None => nm_find q1 global
                        end with
                  | Some fa1 =>
                      match related info p (f_p fa1) with
                      | Some d' =>
                          (d =? d')
                          && (subsumes (f_lo fa1) (f_hi fa1) (f_r fa1) (f_al fa1)
                                       (lo + d) (hi + d) r al
                              || (is_forward_mode mode && own_requirement access0 lo hi r al))
                          && single_proof info q
                          && reuse_refines_insts_b mode info global proofs rest0' rest1
                      | None => false
                      end
                  | None => false
                  end
              | None => false
              end
            else false
        | _, _ => false
        end
  | _, _ => false
  end.

(** Executable block refinement verifies matching headers and checks the
    instruction lists with [reuse_refines_insts_b]. *)
Definition reuse_refines_block_b (mode : reuse_mode) (info : names_info)
    (global : nmap fact) (b0 b1 : block) : bool :=
  name_eqb (b_label b0) (b_label b1) &&
  forall2b (fun x y => term_eqb (enc_phi x) (enc_phi y)) (b_phis b0) (b_phis b1) &&
  reuse_refines_insts_b mode info global nm_empty (b_insts b0) (b_insts b1) &&
  term_eqb (enc_jump (b_jump b0)) (enc_jump (b_jump b1)).

(** Executable item refinement checks function headers and blocks or
    compares non-function items as encoded terms. *)
Definition reuse_refines_item_b (mode : reuse_mode) (it0 it1 : item) : bool :=
  match it0, it1 with
  | IFunc f0, IFunc f1 =>
      let mode' := match mode with RGetter => RForward | _ => mode end in
      let info := build_names_info f0 in
      let global := global_checks info (fn_blocks f0) in
      name_eqb (fn_name f0) (fn_name f1) &&
      term_eqb (fn_linkage f0) (fn_linkage f1) &&
      term_eqb (enc_ret (fn_ret f0)) (enc_ret (fn_ret f1)) &&
      forall2b (fun a b => class_eqb (fst a) (fst b) && name_eqb (snd a) (snd b))
               (fn_params f0) (fn_params f1) &&
      forall2b (reuse_refines_block_b mode' info global) (fn_blocks f0) (fn_blocks f1)
  | _, _ => term_eqb (enc_item it0) (enc_item it1)
  end.

(** Executable module refinement mirrors `check_reuse.pl`'s
    `reuse_refines/3`. *)
Definition reuse_refines_module_b (mode : reuse_mode) (md0 md1 : module) : bool :=
  forall2b (reuse_refines_item_b mode) md0 md1.

(** Executable term-level refinement decodes both modules and runs
    [reuse_refines_module_b]. *)
Definition reuse_refines_term (mode : reuse_mode) (m0 m1 : term) : bool :=
  match decode_module m0, decode_module m1 with
  | Some md0, Some md1 => reuse_refines_module_b mode md0 md1
  | _, _ => false
  end.

(** ## Examples

    Three concrete checked modules illustrate the three user-facing modes:
    plain scalar reuse across a constant pointer flight, forward reuse of
    a heap pointer load together with convex-hull coverage between two
    earlier checks, and getter-mode reuse preserved across a repeated
    module-local global copy. *)

Import IRNotation.
Local Open Scope string_scope.

(** In [example_reuse_plain_input], the first check verifies `[0, 8)` on
    `%"p"`, and after shifting to `%"q" = %"p" +p #4` a second check
    verifies `[0, 4)` on `%"q"`. *)
Definition example_reuse_plain_input : func :=
  ir_fn{ "export" "plain_reuse"(P %"p") -> (RClass W) {
    @"entry":
      %"c0" : A = (Check 0 8 Read 1) %"p";
      %"a" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
      %"q" = %"p" +p #4;
      %"c1" : A = (Check 0 4 Read 1) %"q";
      %"b" : W = (RawLoad (LdNarrow Sw) 0) %"c1";
      %"r" : W = Add %"a", %"b"
      => ret %"r"
  } }.

(** Running [reuse_checks_func] in [RPlain] deletes `%"c1"` and shifts the
    second load to read `%"c0"` at offset `4`. *)
Definition example_reuse_plain_output : func :=
  ir_fn{ "export" "plain_reuse"(P %"p") -> (RClass W) {
    @"entry":
      %"c0" : A = (Check 0 8 Read 1) %"p";
      %"a" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
      %"q" = %"p" +p #4;
      %"b" : W = (RawLoad (LdNarrow Sw) 4) %"c0";
      %"r" : W = Add %"a", %"b"
      => ret %"r"
  } }.

(** In [example_reuse_forward_input], two checks at `[0, 8)` and `[16, 24)`
    on `%"p"` span `[0, 24)` as a convex hull, covering a middle scalar
    load at `[8, 12)` as well as a repeated heap pointer load at `[0, 8)`. *)
Definition example_reuse_forward_input : func :=
  ir_fn{ "export" "hull_reuse"(P %"p") -> (RClass W) {
    @"entry":
      %"c0" : A = (Check 0 8 Read 8) %"p";
      %"p0" : P = (RawLoadPointer 0 load_effects) %"c0";
      %"c1" : A = (Check 16 24 Read 8) %"p";
      %"v1" : L = (RawLoad LdL 16) %"c1";
      %"c2" : A = (Check 8 12 Read 1) %"p";
      %"v2" : W = (RawLoad (LdNarrow Sw) 8) %"c2";
      %"c3" : A = (Check 0 8 Read 8) %"p";
      %"p1" : P = (RawLoadPointer 0 load_effects) %"c3"
      => ret %"v2"
  } }.

(** Running [reuse_checks_func] in [RForward] deletes both `%"c2"` (via
    the hull of `%"c1"` and `%"c0"`) and `%"c3"` (via `%"c0"`). *)
Definition example_reuse_forward_output : func :=
  ir_fn{ "export" "hull_reuse"(P %"p") -> (RClass W) {
    @"entry":
      %"c0" : A = (Check 0 8 Read 8) %"p";
      %"p0" : P = (RawLoadPointer 0 load_effects) %"c0";
      %"c1" : A = (Check 16 24 Read 8) %"p";
      %"v1" : L = (RawLoad LdL 16) %"c1";
      %"v2" : W = (RawLoad (LdNarrow Sw) 8) %"c1";
      %"p1" : P = (RawLoadPointer 0 load_effects) %"c0"
      => ret %"v2"
  } }.

(** In [example_reuse_getter_input], a second copy of local data symbol
    `$"g"` sits between two checks on `%"p"`. *)
Definition example_reuse_getter_input : module :=
  [ IData (TAtom "g") LLocal 8 [Item Wl 0];
    IFunc ir_fn{ "export" "getter_reuse"(P %"p") -> (RClass W) {
      @"entry":
        %"g0" : P = Copy $"g";
        %"c0" : A = (Check 0 4 Read 1) %"p";
        %"a" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
        %"g1" : P = Copy $"g";
        %"c1" : A = (Check 0 4 Read 1) %"p";
        %"b" : W = (RawLoad (LdNarrow Sw) 0) %"c1";
        %"r" : W = Add %"a", %"b"
        => ret %"r"
    } } ].

(** Running [reuse_checks_module] in [RGetter] keeps `%"c0"` alive across
    the repeated local getter `%"g1"` and deletes `%"c1"`. *)
Definition example_reuse_getter_output : module :=
  [ IData (TAtom "g") LLocal 8 [Item Wl 0];
    IFunc ir_fn{ "export" "getter_reuse"(P %"p") -> (RClass W) {
      @"entry":
        %"g0" : P = Copy $"g";
        %"c0" : A = (Check 0 4 Read 1) %"p";
        %"a" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
        %"g1" : P = Copy $"g";
        %"b" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
        %"r" : W = Add %"a", %"b"
        => ret %"r"
    } } ].

(** All three examples produce the expected output, pass executable
    refinement, and preserve [Validate.valid]. *)
Example example_reuse_checks :
  reuse_checks_module RPlain [IFunc example_reuse_plain_input] = [IFunc example_reuse_plain_output] /\
  reuse_refines_module_b RPlain [IFunc example_reuse_plain_input] [IFunc example_reuse_plain_output] = true /\
  Validate.valid [IFunc example_reuse_plain_input] = Some true /\
  Validate.valid [IFunc example_reuse_plain_output] = Some true /\
  reuse_checks_module RForward [IFunc example_reuse_forward_input] = [IFunc example_reuse_forward_output] /\
  reuse_refines_module_b RForward [IFunc example_reuse_forward_input] [IFunc example_reuse_forward_output] = true /\
  Validate.valid [IFunc example_reuse_forward_input] = Some true /\
  Validate.valid [IFunc example_reuse_forward_output] = Some true /\
  reuse_checks_module RGetter example_reuse_getter_input = example_reuse_getter_output /\
  reuse_refines_module_b RGetter example_reuse_getter_input example_reuse_getter_output = true /\
  Validate.valid example_reuse_getter_input = Some true /\
  Validate.valid example_reuse_getter_output = Some true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
