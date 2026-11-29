(** When an earlier heap capability check dominates a later check on the
    same object, the later check does not need to re-verify its byte bounds
    or alignment, even after an intervening call or safepoint has cleared
    live reuse facts. Replacing the later full check with a `renew` or
    `renew_hull` instruction keeps only the runtime test that the object
    has not been freed or marked read-only.

    This module ports the check-renewal pass from `check_reuse.pl` onto
    the typed checked-IR syntax of [Syntax](Syntax.v). It supports
    same-pointer renewal ([RNZero]), constant-distance renewal across
    single-definition flights ([RNAny]), and two-source convex-hull renewal
    ([RNHull]), leaving `c: setjmp` functions, unreachable blocks, data
    items, and functions outside the core subset unchanged. Every
    instruction stays at its original position in its block, preserving
    control flow and temporary definitions. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast Transport.
From Nanofil Require IRNotation.
From Backend Require Import Order IrTerm Nfb CheckReuse.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Renewal modes and dominator depths

    Renewal orders candidate source checks from shallowest to deepest in
    the dominator tree so that each replaced check prefers the topmost
    dominating source. This section defines the distance modes, computes
    dominator depths alongside the validator's dominator intervals, and
    classifies checks and accesses eligible for renewal. *)

(** A [renew_distance] mode chooses which earlier checks may authorize a
    renewal: [RNZero] requires distance zero from the same root, [RNAny]
    allows any constant flight distance between the two pointers, and
    [RNHull] runs [RNAny] first and then replaces remaining checks covered
    by two dominating checks with `renew_hull`. *)
Inductive renew_distance : Type :=
| RNZero
| RNAny
| RNHull.

(** Normalizing the distance mode for the single-source pass maps [RNHull]
    to [RNAny] and keeps [RNZero] and [RNAny] unchanged. *)
Definition renew_distance_pass (dist : renew_distance) : renew_distance :=
  match dist with
  | RNHull => RNAny
  | d => d
  end.

(** Walking the dominator tree from the entry block with [subtree_depths]
    assigns every reachable block its depth below the entry. *)
Fixpoint subtree_depths (fuel : nat) (kids : nmap (list name)) (l : name)
    (d : Z) (acc : nmap Z) : nmap Z :=
  let acc1 := nm_add l d acc in
  match fuel with
  | O => acc1
  | S f =>
      match nm_find l kids with
      | Some ks => fold_left (fun m k => subtree_depths f kids k (d + 1) m) ks acc1
      | None => acc1
      end
  end.

(** Computing both dominator depths and dominator intervals from a single
    control-flow graph and immediate-dominator table produces the tables
    used for source sorting and preorder traversal. *)
Definition dom_depths_intervals (bs : list block) : option (nmap Z * nmap (Z * Z)) :=
  match func_cfg bs with
  | None => None
  | Some g =>
      match cfg_idoms g with
      | None => None
      | Some idom =>
          match dom_children g idom, dom_intervals g idom with
          | Some kids, Some doms =>
              let depths := subtree_depths (S (length (cfg_rpo g))) kids (cfg_entry g) 0 nm_empty in
              Some (depths, doms)
          | _, _ => None
          end
      end
  end.

(** Recognizing a check operation eligible as a renewal source or target
    with [renewal_check] matches both plain heap checks and scheduled
    `check_ahead` instructions, returning their full proven span, rights,
    and alignment. *)
Definition renewal_check (o : op) : option (Z * Z * rights * Z) :=
  match o with
  | Check lo hi r al => Some (lo, hi, r, al)
  | CheckAhead lo hi r al _ => Some (lo, hi, r, al)
  | _ => None
  end.

(** Predicate [renewable_access] accepts the immediate accesses that a
    `renew` or `renew_hull` instruction may feed: scalar loads and stores,
    ordinary heap pointer loads carrying `load_effects`, and ordinary heap
    pointer stores carrying `store_effects`. *)
Definition renewable_access (i : inst) (q : name) : bool :=
  scalar_access i q ||
  match i with
  | Let _ P (RawLoadPointer _ es) [Tmp q'] =>
      name_eqb q' q && effects_eqb es load_effects
  | RawStorePointer _ _ (Tmp q') es =>
      name_eqb q' q && effects_eqb es store_effects
  | _ => false
  end.

(** ## Candidate renewal sources

    Each reachable heap check or scheduled check whose proof temporary and
    pointer temporary both have a single definition becomes a candidate
    renewal source indexed by its pointer's root and sorted by dominator
    depth, block label, and instruction index. *)

(** A [renew_src] record captures one single-definition check source: its
    dominator depth, block label, zero-based instruction index, proof
    temporary, checked byte span, alignment, checked pointer temporary,
    and constant offset from its root. *)
Record renew_src : Type := mkRenewSrc {
  rs_depth : Z;
  rs_label : name;
  rs_idx : Z;
  rs_q : name;
  rs_lo : Z;
  rs_hi : Z;
  rs_al : Z;
  rs_p : name;
  rs_k : Z
}.

(** Comparing two [renew_src] entries orders shallower dominator depths
    first, breaking ties by Prolog standard term order on the block label
    and then by instruction index. *)
Definition renew_src_compare (a b : renew_src) : Datatypes.comparison :=
  thenc (Z.compare (rs_depth a) (rs_depth b))
    (thenc (term_compare (rs_label a) (rs_label b))
      (Z.compare (rs_idx a) (rs_idx b))).

(** Testing [single_source] verifies that both the check's proof temporary
    and its checked pointer temporary have exactly one definition in the
    function. *)
Definition single_source (info : names_info) (q1 : name) (p1 : value) : option name :=
  match p1 with
  | Tmp n1 =>
      if (count_of (ni_defs info) q1 =? 1)%nat && (count_of (ni_defs info) n1 =? 1)%nat
      then Some n1 else None
  | _ => None
  end.

(** Collecting candidate renewal sources from one reachable block pairs
    each qualifying check with the encoded root key of its pointer. *)
Fixpoint block_renew_pairs (info : names_info) (depth : Z) (l : name)
    (idx : Z) (ins : list inst) : list (name * renew_src) :=
  match ins with
  | [] => []
  | i :: rest =>
      let here :=
        match i with
        | Let q1 A op [p1] =>
            match renewal_check op, single_source info q1 p1 with
            | Some (lo1, hi1, _, al1), Some n1 =>
                let '(root, k) := base_of info (Tmp n1) in
                [(root_key root, mkRenewSrc depth l idx q1 lo1 hi1 al1 n1 k)]
            | _, _ => []
            end
        | _ => []
        end in
      here ++ block_renew_pairs info depth l (idx + 1) rest
  end.

(** Grouping `(root_key, renew_src)` pairs into a [nmap] and sorting each
    root's bucket with [msort] produces the per-root source table queried
    during renewal. *)
Definition group_renew_sources (ps : list (name * renew_src)) : nmap (list renew_src) :=
  let '(keys, buckets) :=
    fold_left
      (fun acc p =>
         let '(ks, m) := acc in
         let '(rk, s) := p in
         match nm_find rk m with
         | Some ss => (ks, nm_add rk (s :: ss) m)
         | None => (rk :: ks, nm_add rk [s] m)
         end)
      ps ([], nm_empty) in
  fold_left
    (fun m rk =>
       match nm_find rk m with
       | Some ss => nm_add rk (msort renew_src_compare ss) m
       | None => m
       end)
    keys buckets.

(** Building [renew_sources] collects all reachable single-definition
    checks across a function's blocks and sorts each root bucket by
    dominator depth and instruction order. *)
Definition renew_sources (info : names_info) (bs : list block) (depths : nmap Z)
  : nmap (list renew_src) :=
  let ps :=
    flat_map
      (fun b =>
         match nm_find (b_label b) depths with
         | Some d => block_renew_pairs info d (b_label b) 0 (b_insts b)
         | None => []
         end)
      bs in
  group_renew_sources ps.

(** ## Single-source and hull renewal passes

    Both passes walk reachable blocks in dominator-tree preorder so that
    every candidate source is decided before any check it dominates, and
    record checks already turned into renewals in `removed` so no renewal
    can read another rewritten check. This section implements both passes
    and applies their recorded instruction replacements in place. *)

(** Encoding a `(label, index)` instruction site into a [term] gives an
    injective map key for per-site instruction replacements. *)
Definition site_key (l : name) (idx : Z) : name :=
  TApp "at" [l; TInt idx].

(** Ordering reachable blocks by their dominator-tree preorder number
    places every dominator block strictly before all blocks it dominates. *)
Definition preorder_blocks (doms : nmap (Z * Z)) (bs : list block) : list block :=
  let keyed :=
    flat_map
      (fun b =>
         match nm_find (b_label b) doms with
         | Some (pre, _) => [(pre, b)]
         | None => []
         end)
      bs in
  map snd (msort (fun a b => Z.compare (fst a) (fst b)) keyed).

(** Applying a site replacement table to one block's instruction list
    rewrites each recorded index in place and leaves all other
    instructions untouched. *)
Fixpoint apply_changes_insts (l : name) (changes : nmap inst) (idx : Z)
    (ins : list inst) : list inst :=
  match ins with
  | [] => []
  | i :: rest =>
      let i' := match nm_find (site_key l idx) changes with Some rep => rep | None => i end in
      i' :: apply_changes_insts l changes (idx + 1) rest
  end.

(** Applying a site replacement table across all blocks of a function
    preserves block labels, entry [[phi]] nodes, and jumps. *)
Definition apply_changes_blocks (changes : nmap inst) (bs : list block) : list block :=
  map (fun b =>
         mkBlock (b_label b) (b_phis b)
                 (apply_changes_insts (b_label b) changes 0 (b_insts b))
                 (b_jump b))
      bs.

(** Testing whether a candidate source at `(l1, idx1)` strictly precedes
    `(l, idx)` in dominance order compares indices within the same block
    and queries [dominates] across distinct blocks. *)
Definition source_dominates (doms : nmap (Z * Z)) (l1 : name) (idx1 : Z)
    (l : name) (idx : Z) : bool :=
  if name_eqb l1 l then idx1 <? idx else dominates doms l1 l.

(** Finding the first dominating single-source renewal for a check at
    `(l, idx)` skips any source already in `removed`, checks distance and
    subsumption ignoring rights, and confirms exact [pointer_distance]. *)
Definition find_renew_source (dist : renew_distance) (once : list (name * def))
    (doms : nmap (Z * Z)) (removed : nmap unit) (ss : list renew_src)
    (l : name) (idx : Z) (p : value) (k lo hi : Z) (r : rights) (al : Z)
  : option name :=
  first_some
    (fun s =>
       if nm_mem (rs_q s) removed then None else
       let od :=
         match dist with
         | RNZero => if k =? rs_k s then Some 0 else None
         | RNAny | RNHull => Some (k - rs_k s)
         end in
       match od with
       | None => None
       | Some d =>
           if source_dominates doms (rs_label s) (rs_idx s) l idx
              && subsumes (rs_lo s) (rs_hi s) Write (rs_al s) (lo + d) (hi + d) r al
           then
             match pointer_distance once p (Tmp (rs_p s)) with
             | Some d1 => if d1 =? d then Some (rs_q s) else None
             | None => None
             end
           else None
       end)
    ss.

(** Scanning one reachable block during pass 1 records each single-source
    renewal replacement in `changes` and marks its proof temporary in
    `removed` so later dominated checks cannot read it. *)
Fixpoint pass1_insts (dist : renew_distance) (info : names_info)
    (once : list (name * def)) (doms : nmap (Z * Z))
    (sources : nmap (list renew_src)) (l : name) (idx : Z)
    (removed : nmap unit) (changes : nmap inst) (ins : list inst)
  : nmap unit * nmap inst :=
  match ins with
  | [] => (removed, changes)
  | i :: rest =>
      let '(removed1, changes1) :=
        match i, rest with
        | Let q A op [p], access :: _ =>
            match renewal_check op with
            | Some (lo, hi, r, al) =>
                if renewable_access access q then
                  let '(root, k) := base_of info p in
                  match nm_find (root_key root) sources with
                  | Some ss =>
                      match find_renew_source dist once doms removed ss l idx p k lo hi r al with
                      | Some q1 =>
                          (nm_add q tt removed,
                           nm_add (site_key l idx) (Let q A (Renew lo hi r al) [Tmp q1; p]) changes)
                      | None => (removed, changes)
                      end
                  | None => (removed, changes)
                  end
                else (removed, changes)
            | None => (removed, changes)
            end
        | _, _ => (removed, changes)
        end in
      pass1_insts dist info once doms sources l (idx + 1) removed1 changes1 rest
  end.

(** Running pass 1 across a function walks reachable blocks in dominator
    preorder and applies the collected `renew` replacements in place. *)
Definition renew_pass1 (dist : renew_distance) (info : names_info)
    (once : list (name * def)) (depths : nmap Z) (doms : nmap (Z * Z))
    (bs : list block) : list block :=
  let sources := renew_sources info bs depths in
  let ordered := preorder_blocks doms bs in
  let '(_, changes) :=
    fold_left
      (fun st b =>
         let '(rem, ch) := st in
         pass1_insts dist info once doms sources (b_label b) 0 rem ch (b_insts b))
      ordered (nm_empty, nm_empty) in
  apply_changes_blocks changes bs.

(** Collecting every proof temporary already read by a `renew`,
    `renew_hull`, or `half_check` instruction prevents pass 2 from
    rewriting a check that an earlier renewal still depends on. *)
Definition renewing_readers (bs : list block) : nmap unit :=
  fold_left
    (fun m b =>
       fold_left
         (fun m1 i =>
            match i with
            | Let _ A (Renew _ _ _ _ | HalfCheck _ _ _ _ _) [Tmp q1; _] =>
                nm_add q1 tt m1
            | Let _ A (RenewHull _ _ _ _) [Tmp ql; Tmp qh; _] =>
                nm_add qh tt (nm_add ql tt m1)
            | _ => m1
            end)
         (b_insts b) m)
    bs nm_empty.

(** Searching a root's sorted sources for a two-source convex-hull pair
    mirrors `check_reuse.pl`'s `hull_pair/13` and the validator's
    [hull_renewable] condition, preferring the first qualifying low and
    high pair whose alignment suffices. *)
Definition hull_pair (ss : list renew_src) (removed : nmap unit)
    (idx : Z) (l : name) (doms : nmap (Z * Z)) (once : list (name * def))
    (p : value) (k lo hi al : Z) : option (name * name) :=
  let lim := 2 ^ 62 in
  if negb ((0 <? al) && (hi - lo <=? lim)) then None else
  let lows :=
    flat_map
      (fun s =>
         if negb (nm_mem (rs_q s) removed)
            && source_dominates doms (rs_label s) (rs_idx s) l idx
         then
           let d0 := k - rs_k s in
           let e := lo + d0 - rs_lo s in
           if (0 <=? e) && (e <=? lim) then
             match pointer_distance once p (Tmp (rs_p s)) with
             | Some dp => if dp =? d0 then [(rs_q s, d0, rs_lo s, rs_al s)] else []
             | None => []
             end
           else []
         else [])
      ss in
  let highs :=
    flat_map
      (fun s =>
         if negb (nm_mem (rs_q s) removed)
            && source_dominates doms (rs_label s) (rs_idx s) l idx
         then
           let d0 := k - rs_k s in
           let f := rs_hi s - hi - d0 in
           if (0 <=? f) && (f <=? lim) then
             match pointer_distance once p (Tmp (rs_p s)) with
             | Some dp => if dp =? d0 then [(rs_q s, d0, rs_lo s, rs_al s)] else []
             | None => []
             end
           else []
         else [])
      ss in
  first_some
    (fun lo_cand =>
       let '(ql, dl, lol, all_) := lo_cand in
       let lo_ok := (Z.modulo all_ al =? 0) && (Z.modulo (lo + dl - lol) al =? 0) in
       first_some
         (fun hi_cand =>
            let '(qh, dh, loh, alh) := hi_cand in
            if lo_ok || ((Z.modulo alh al =? 0) && (Z.modulo (lo + dh - loh) al =? 0))
            then Some (ql, qh)
            else None)
         highs)
    lows.

(** Scanning one reachable block during pass 2 turns each unreferenced
    check covered by [hull_pair] into a `renew_hull` and adds its proof
    temporary to `removed`. *)
Fixpoint hull_insts (info : names_info) (once : list (name * def))
    (doms : nmap (Z * Z)) (sources : nmap (list renew_src)) (used : nmap unit)
    (l : name) (idx : Z) (removed : nmap unit) (changes : nmap inst) (ins : list inst)
  : nmap unit * nmap inst :=
  match ins with
  | [] => (removed, changes)
  | i :: rest =>
      let '(removed1, changes1) :=
        match i, rest with
        | Let q A op [p], access :: _ =>
            match renewal_check op with
            | Some (lo, hi, r, al) =>
                if negb (nm_mem q used) && renewable_access access q then
                  let '(root, k) := base_of info p in
                  match nm_find (root_key root) sources with
                  | Some ss =>
                      match hull_pair ss removed idx l doms once p k lo hi al with
                      | Some (ql, qh) =>
                          (nm_add q tt removed,
                           nm_add (site_key l idx)
                                  (Let q A (RenewHull lo hi r al) [Tmp ql; Tmp qh; p]) changes)
                      | None => (removed, changes)
                      end
                  | None => (removed, changes)
                  end
                else (removed, changes)
            | None => (removed, changes)
            end
        | _, _ => (removed, changes)
        end in
      hull_insts info once doms sources used l (idx + 1) removed1 changes1 rest
  end.

(** Running pass 2 across a function recomputes remaining sources on `bs2`,
    protects proofs already read by renewals, walks reachable blocks in
    dominator preorder, and applies the `renew_hull` replacements. *)
Definition hull_blocks (info : names_info) (once : list (name * def))
    (depths : nmap Z) (doms : nmap (Z * Z)) (bs2 : list block) : list block :=
  let sources := renew_sources info bs2 depths in
  let used := renewing_readers bs2 in
  let ordered := preorder_blocks doms bs2 in
  let '(_, changes) :=
    fold_left
      (fun st b =>
         let '(rem, ch) := st in
         hull_insts info once doms sources used (b_label b) 0 rem ch (b_insts b))
      ordered (nm_empty, nm_empty) in
  apply_changes_blocks changes bs2.

(** Rewriting one core-subset function leaves `c: setjmp` functions,
    functions with duplicate block labels, and functions without
    dominator tables untouched, runs single-source renewal, and
    optionally runs [hull_blocks] in [RNHull] mode. *)
Definition renew_checks_func (dist : renew_distance) (f : func) : func :=
  if setjmp_func f || negb (no_dups (map b_label (fn_blocks f))) then f else
  match dom_depths_intervals (fn_blocks f) with
  | None => f
  | Some (depths, doms) =>
      let info := build_names_info f in
      let once := single_definitions_fast f in
      let bs2 := renew_pass1 (renew_distance_pass dist) info once depths doms (fn_blocks f) in
      let bs1 :=
        match dist with
        | RNHull => hull_blocks info once depths doms bs2
        | _ => bs2
        end in
      mkFunc (fn_name f) (fn_linkage f) (fn_ret f) (fn_params f) bs1
  end.

(** Rewriting one module item transforms core-subset functions and leaves
    data, aliases, and outside-subset functions untouched. *)
Definition renew_checks_item (dist : renew_distance) (it : item) : item :=
  match it with
  | IFunc f => IFunc (renew_checks_func dist f)
  | _ => it
  end.

(** Rewriting a whole typed checked module applies [renew_checks_item] to
    every item in order. *)
Definition renew_checks_module (dist : renew_distance) (md : module) : module :=
  map (renew_checks_item dist) md.

(** Decoding a ground module term, applying [renew_checks_module], and
    re-encoding it provides the term-level entry point compared against
    `check_reuse.pl`. *)
Definition renew_checks_term (dist : renew_distance) (m : term) : option term :=
  match decode_module m with
  | Some md => Some (enc_module (renew_checks_module dist md))
  | None => None
  end.

(** ## Structural refinement check

    The companion check `renew_refines` confirms that a module changed
    only by replacing plain heap checks in place with `renew` or
    `renew_hull` instructions of the exact same destination, pointer,
    range, rights, and alignment, referencing single-source heap checks
    whose pointers are related at the allowed distance. *)

(** Indexing every plain heap check in a function satisfying
    [single_source] maps each proof temporary to its checked pointer
    operand for [renew_refines_inst_b]. *)
Definition single_checks_map (info : names_info) (bs : list block) : nmap value :=
  fold_left
    (fun m b =>
       fold_left
         (fun m1 i =>
            match i with
            | Let q1 A (Check _ _ _ _) [p1] =>
                match single_source info q1 p1 with
                | Some _ => nm_add q1 p1 m1
                | None => m1
                end
            | _ => m1
            end)
         (b_insts b) m)
    bs nm_empty.

(** Executable instruction refinement matches `check_reuse.pl`'s
    `inst_renews/5`, accepting identical instructions or in-place
    replacements of `Check` by `Renew` (or `RenewHull` in [RNHull] mode)
    pointing at related single-source checks. *)
Definition renew_refines_inst_b (dist : renew_distance) (info : names_info)
    (checks : nmap value) (i0 i1 : inst) : bool :=
  term_eqb (enc_inst i0) (enc_inst i1) ||
  match i0, i1 with
  | Let q A (Check lo hi r al) [p], Let q' A (Renew lo' hi' r' al') [Tmp q1; p'] =>
      name_eqb q q' && (lo =? lo') && (hi =? hi') && rights_eqb r r'
      && (al =? al') && value_eqb p p' &&
      match nm_find q1 checks with
      | Some p1 =>
          match related info p p1 with
          | Some d => match dist with RNZero => d =? 0 | _ => true end
          | None => false
          end
      | None => false
      end
  | Let q A (Check lo hi r al) [p], Let q' A (RenewHull lo' hi' r' al') [Tmp ql; Tmp qh; p'] =>
      match dist with
      | RNHull =>
          name_eqb q q' && (lo =? lo') && (hi =? hi') && rights_eqb r r'
          && (al =? al') && value_eqb p p' &&
          match nm_find ql checks, nm_find qh checks with
          | Some pl, Some ph =>
              match related info p pl, related info p ph with
              | Some _, Some _ => true
              | _, _ => false
              end
          | _, _ => false
          end
      | _ => false
      end
  | _, _ => false
  end.

(** Executable block refinement compares block headers and checks
    instructions pairwise with [renew_refines_inst_b]. *)
Definition renew_refines_block_b (dist : renew_distance) (info : names_info)
    (checks : nmap value) (b0 b1 : block) : bool :=
  name_eqb (b_label b0) (b_label b1) &&
  forall2b (fun x y => term_eqb (enc_phi x) (enc_phi y)) (b_phis b0) (b_phis b1) &&
  forall2b (renew_refines_inst_b dist info checks) (b_insts b0) (b_insts b1) &&
  term_eqb (enc_jump (b_jump b0)) (enc_jump (b_jump b1)).

(** Executable item refinement checks function headers and blocks or
    compares non-function items as encoded terms. *)
Definition renew_refines_item_b (dist : renew_distance) (it0 it1 : item) : bool :=
  match it0, it1 with
  | IFunc f0, IFunc f1 =>
      let info := build_names_info f0 in
      let checks := single_checks_map info (fn_blocks f0) in
      name_eqb (fn_name f0) (fn_name f1) &&
      term_eqb (fn_linkage f0) (fn_linkage f1) &&
      term_eqb (enc_ret (fn_ret f0)) (enc_ret (fn_ret f1)) &&
      forall2b (fun a b => class_eqb (fst a) (fst b) && name_eqb (snd a) (snd b))
               (fn_params f0) (fn_params f1) &&
      forall2b (renew_refines_block_b dist info checks) (fn_blocks f0) (fn_blocks f1)
  | _, _ => term_eqb (enc_item it0) (enc_item it1)
  end.

(** Executable module refinement mirrors `check_reuse.pl`'s
    `renew_refines/3`. *)
Definition renew_refines_module_b (dist : renew_distance) (md0 md1 : module) : bool :=
  forall2b (renew_refines_item_b dist) md0 md1.

(** Executable term-level refinement decodes both modules and runs
    [renew_refines_module_b]. *)
Definition renew_refines_term (dist : renew_distance) (m0 m1 : term) : bool :=
  match decode_module m0, decode_module m1 with
  | Some md0, Some md1 => renew_refines_module_b dist md0 md1
  | _, _ => false
  end.

(** ## Examples

    Three concrete checked functions illustrate the three renewal modes
    across an intervening call that clears live reuse facts: same-pointer
    renewal in [RNZero], constant-flight renewal in [RNAny], and two-source
    hull renewal in [RNHull]. *)

Import IRNotation.
Local Open Scope string_scope.

(** In [example_renew_zero_input], a direct call sits between two checks
    of `%"p"`, clearing live evidence while leaving `%"c0"` dominating
    `%"c1"`. *)
Definition example_renew_zero_input : func :=
  ir_fn{ "export" "renew_zero"(P %"p") -> (RClass W) {
    @"entry":
      %"c0" : A = (Check 0 8 Read 1) %"p";
      %"a" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
      call void $"poke" ();
      %"c1" : A = (Check 0 4 Read 1) %"p";
      %"b" : W = (RawLoad (LdNarrow Sw) 0) %"c1";
      %"r" : W = Add %"a", %"b"
      => ret %"r"
  } }.

(** Running [renew_checks_func] in [RNZero] replaces `%"c1"` with a `renew`
    reading `%"c0"`. *)
Definition example_renew_zero_output : func :=
  ir_fn{ "export" "renew_zero"(P %"p") -> (RClass W) {
    @"entry":
      %"c0" : A = (Check 0 8 Read 1) %"p";
      %"a" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
      call void $"poke" ();
      %"c1" : A = (Renew 0 4 Read 1) %"c0", %"p";
      %"b" : W = (RawLoad (LdNarrow Sw) 0) %"c1";
      %"r" : W = Add %"a", %"b"
      => ret %"r"
  } }.

(** In [example_renew_any_input], `%"q" = %"p" +p #4` is checked at
    `[0, 4)` after a call, covered by `%"c0"` on `%"p"` at distance `4`. *)
Definition example_renew_any_input : func :=
  ir_fn{ "export" "renew_any"(P %"p") -> (RClass W) {
    @"entry":
      %"c0" : A = (Check 0 8 Read 1) %"p";
      %"a" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
      call void $"poke" ();
      %"q" = %"p" +p #4;
      %"c1" : A = (Check 0 4 Read 1) %"q";
      %"b" : W = (RawLoad (LdNarrow Sw) 0) %"c1";
      %"r" : W = Add %"a", %"b"
      => ret %"r"
  } }.

(** Running [renew_checks_func] in [RNAny] replaces `%"c1"` with a `renew`
    referencing `%"c0"`. *)
Definition example_renew_any_output : func :=
  ir_fn{ "export" "renew_any"(P %"p") -> (RClass W) {
    @"entry":
      %"c0" : A = (Check 0 8 Read 1) %"p";
      %"a" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
      call void $"poke" ();
      %"q" = %"p" +p #4;
      %"c1" : A = (Renew 0 4 Read 1) %"c0", %"q";
      %"b" : W = (RawLoad (LdNarrow Sw) 0) %"c1";
      %"r" : W = Add %"a", %"b"
      => ret %"r"
  } }.

(** In [example_renew_hull_input], two checks at `[0, 8)` and `[16, 24)`
    on `%"p"` precede a call, leaving a middle check at `[8, 12)` covered
    by their convex hull. *)
Definition example_renew_hull_input : func :=
  ir_fn{ "export" "renew_hull_ex"(P %"p") -> (RClass W) {
    @"entry":
      %"c0" : A = (Check 0 8 Read 8) %"p";
      %"v0" : L = (RawLoad LdL 0) %"c0";
      %"c1" : A = (Check 16 24 Read 8) %"p";
      %"v1" : L = (RawLoad LdL 16) %"c1";
      call void $"poke" ();
      %"c2" : A = (Check 8 12 Read 1) %"p";
      %"v2" : W = (RawLoad (LdNarrow Sw) 8) %"c2"
      => ret %"v2"
  } }.

(** Running [renew_checks_func] in [RNHull] replaces `%"c2"` with a
    `renew_hull` referencing `%"c0"` and `%"c1"`. *)
Definition example_renew_hull_output : func :=
  ir_fn{ "export" "renew_hull_ex"(P %"p") -> (RClass W) {
    @"entry":
      %"c0" : A = (Check 0 8 Read 8) %"p";
      %"v0" : L = (RawLoad LdL 0) %"c0";
      %"c1" : A = (Check 16 24 Read 8) %"p";
      %"v1" : L = (RawLoad LdL 16) %"c1";
      call void $"poke" ();
      %"c2" : A = (RenewHull 8 12 Read 1) %"c0", %"c1", %"p";
      %"v2" : W = (RawLoad (LdNarrow Sw) 8) %"c2"
      => ret %"v2"
  } }.

(** All three examples produce the expected output, pass executable
    refinement, and preserve [Validate.valid]. *)
Example example_renew_checks :
  renew_checks_module RNZero [IFunc example_renew_zero_input] = [IFunc example_renew_zero_output] /\
  renew_refines_module_b RNZero [IFunc example_renew_zero_input] [IFunc example_renew_zero_output] = true /\
  Validate.valid [IFunc example_renew_zero_input] = Some true /\
  Validate.valid [IFunc example_renew_zero_output] = Some true /\
  renew_checks_module RNAny [IFunc example_renew_any_input] = [IFunc example_renew_any_output] /\
  renew_refines_module_b RNAny [IFunc example_renew_any_input] [IFunc example_renew_any_output] = true /\
  Validate.valid [IFunc example_renew_any_input] = Some true /\
  Validate.valid [IFunc example_renew_any_output] = Some true /\
  renew_checks_module RNHull [IFunc example_renew_hull_input] = [IFunc example_renew_hull_output] /\
  renew_refines_module_b RNHull [IFunc example_renew_hull_input] [IFunc example_renew_hull_output] = true /\
  Validate.valid [IFunc example_renew_hull_input] = Some true /\
  Validate.valid [IFunc example_renew_hull_output] = Some true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
