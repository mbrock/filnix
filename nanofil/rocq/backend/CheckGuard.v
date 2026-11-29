(** A heap capability check inside a loop often tests a pointer formed by
    adding a bounded or constant offset to a loop-invariant base pointer.
    Rather than executing a full bounds check on every iteration, the
    compiler can place a single non-trapping `span_test` before the loop
    that tests whether the base object covers every byte the loop accesses,
    and replace each covered check inside the loop with a `renew_if`
    reading that guard flag.

    This module ports the range-guard pass from `check_reuse.pl` onto the
    typed checked-IR syntax of [Syntax](Syntax.v). It computes natural
    loops from [Cfg](Cfg.v)'s dominator tree, chooses a shared dominating
    placement block for related loops, clusters constant and ranged spans,
    generates fresh `guard.k` temporaries, appends `span_test`
    instructions to placement blocks, and rewrites the covered checks in
    place into `renew_if`. The loop-discovery, dominance-placement, and
    fresh-name helpers defined here are shared with hoisted bounds in
    [CheckHoist](CheckHoist.v). *)

From Stdlib Require Import String ZArith List Bool DecimalNat DecimalString.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast Transport.
From Nanofil Require IRNotation.
From Backend Require Import Order IrTerm Nfb CheckReuse CheckRenew.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Natural loops and block-loop maps

    A natural loop is determined by a header block and its back-edge
    latches: every reachable block that can reach a latch without passing
    through the header belongs to the loop body. This section constructs
    all natural loops of a function and maps each loop block to its
    enclosing loops ordered from outermost to innermost. *)

(** Grouping sorted `(key, value)` pairs by key mirrors Prolog's
    `group_pairs_by_key/2`, preserving the order of values within each
    consecutive run of equal keys. *)
Fixpoint group_by_key_go {K V : Type} (eqk : K -> K -> bool)
    (cur_k : K) (cur_vs : list V) (ps : list (K * V)) : list (K * list V) :=
  match ps with
  | [] => [(cur_k, rev cur_vs)]
  | (k, v) :: rest =>
      if eqk cur_k k then group_by_key_go eqk cur_k (v :: cur_vs) rest
      else (cur_k, rev cur_vs) :: group_by_key_go eqk k [v] rest
  end.

(** Grouping a sorted association list into `(key, values)` buckets
    returns the empty list on empty input and delegates non-empty inputs
    to [group_by_key_go]. *)
Definition group_by_key {K V : Type} (eqk : K -> K -> bool) (ps : list (K * V))
  : list (K * list V) :=
  match ps with
  | [] => []
  | (k, v) :: rest => group_by_key_go eqk k [v] rest
  end.

(** Walking predecessors backward from a header's latches with [loop_body]
    accumulates every reachable block in the natural loop without crossing
    the pre-marked header. *)
Fixpoint loop_body (fuel : nat) (preds : nmap (list name)) (doms : nmap (Z * Z))
    (pending : list name) (seen : nmap unit) (acc : list name) : list name :=
  match fuel, pending with
  | O, _ | _, [] => acc
  | S f, b :: rest =>
      if nm_mem b seen || negb (nm_mem b doms) then
        loop_body f preds doms rest seen acc
      else
        let ps := match nm_find b preds with Some xs => xs | None => [] end in
        loop_body f preds doms (ps ++ rest) (nm_add b tt seen) (b :: acc)
  end.

(** Computing the sorted body of one natural loop marks the header first
    and collects all reachable predecessors of its latches. *)
Definition natural_loop (g : cfg) (doms : nmap (Z * Z)) (h : name) (latches : list name)
  : list name :=
  let pred_sum :=
    fold_left
      (fun s b =>
         (s + match nm_find b (cfg_preds g) with Some ps => length ps | None => 0%nat end)%nat)
      (cfg_rpo g) 0%nat in
  let fuel := (length latches + pred_sum + 1)%nat in
  let raw := loop_body fuel (cfg_preds g) doms latches (nm_add h tt nm_empty) [h] in
  Order.sort term_compare raw.

(** Discovering all natural loops of control-flow graph `g` collects every
    back-edge `(header, latch)` where `header` dominates `latch`, groups
    latches by header in standard term order, and computes each loop body. *)
Definition natural_loops (g : cfg) (doms : nmap (Z * Z)) : list (name * list name) :=
  let edges0 :=
    flat_map
      (fun latch =>
         let ss := match nm_find latch (cfg_succs g) with Some xs => xs | None => [] end in
         flat_map
           (fun header =>
              if dominates_by_interval doms header latch then [(header, latch)] else [])
           ss)
      (cfg_rpo g) in
  let edges :=
    Order.sort (fun a b => thenc (term_compare (fst a) (fst b)) (term_compare (snd a) (snd b)))
               edges0 in
  let headers := group_by_key name_eqb edges in
  map (fun hl => (fst hl, natural_loop g doms (fst hl) (snd hl))) headers.

(** A [loop_info] record describes one natural loop whose header has an
    immediate dominator: its header label, its sorted body block labels,
    and its header's immediate dominator `li_idom`. *)
Record loop_info : Type := mkLoopInfo {
  li_header : name;
  li_body : list name;
  li_idom : name
}.

(** Building [build_block_loops] orders loops from largest body to
    smallest (outermost first) and maps every block inside a loop to its
    list of enclosing [loop_info] records in that outermost-first order. *)
Definition build_block_loops (loops : list (name * list name)) (idom : nmap name)
  : nmap (list loop_info) :=
  let with_idom :=
    flat_map
      (fun hb =>
         match nm_find (fst hb) idom with
         | Some ih => [mkLoopInfo (fst hb) (snd hb) ih]
         | None => []
         end)
      loops in
  let outermost :=
    msort (fun a b => Z.compare (- Z.of_nat (length (li_body a)))
                                (- Z.of_nat (length (li_body b))))
          with_idom in
  fold_right
    (fun lp m =>
       fold_left
         (fun m1 l =>
            let cur := match nm_find l m1 with Some xs => xs | None => [] end in
            nm_add l (lp :: cur) m1)
         (li_body lp) m)
    nm_empty outermost.

(** Extracting the innermost enclosing loop header for every loop block
    takes the last entry of its outermost-first [loop_info] list. *)
Definition build_loop_of (bs : list block) (bl : nmap (list loop_info)) : nmap name :=
  fold_left
    (fun m b =>
       match nm_find (b_label b) bl with
       | Some ls =>
           match rev ls with
           | innermost :: _ => nm_add (b_label b) (li_header innermost) m
           | [] => m
           end
       | None => m
       end)
    bs nm_empty.

(** ## Definitions, placement and fresh names

    Loop-invariant guards and hoisted limits share the same placement
    logic: a base temporary must be defined outside the loop and dominate
    the loop header's immediate dominator, and multiple loops in the same
    outer loop share their nearest common dominator as a placement block.
    This section defines those shared placement and fresh-name utilities. *)

(** Indexing every temporary defined by a [[phi]] node or instruction in a
    function maps each temporary name to its first defining block label. *)
Definition build_def_blocks (bs : list block) : nmap name :=
  let pairs0 :=
    flat_map
      (fun b =>
         map (fun ph => match ph with Phi d _ _ => (d, b_label b) end) (b_phis b) ++
         flat_map (fun i => map (fun dk => (fst dk, b_label b)) (inst_temp_defs i)) (b_insts b))
      bs in
  let pairs :=
    msort (fun a b => term_compare (fst a) (fst b)) pairs0 in
  fold_right
    (fun dl m => nm_add (fst dl) (snd dl) m)
    nm_empty pairs.

(** Collecting every temporary name defined or read anywhere in a function
    (parameters, [[phi]] nodes, instructions, and jumps) builds the
    exclusion set and fuel bound for fresh temporary generation. *)
Definition all_func_names (f : func) : list name :=
  map snd (fn_params f) ++
  flat_map
    (fun b =>
       flat_map (fun ph => match ph with Phi d _ ps => d :: value_temps (map snd ps) end)
                (b_phis b) ++
       flat_map (fun i => map fst (inst_temp_defs i) ++ inst_uses i) (b_insts b) ++
       jump_uses (b_jump b))
    (fn_blocks f).

(** Indexing [all_func_names] in a [nmap] gives logarithmic membership
    queries during fresh-name generation. *)
Definition all_func_names_set (f : func) : nmap unit :=
  fold_left (fun m n => nm_add n tt m) (all_func_names f) nm_empty.

(** Generating a fresh temporary name with prefix `prefix` increments the
    numeric suffix until it finds an atom absent from `names`, returning
    both the fresh name and the next counter. *)
Fixpoint fresh_prefixed_name (prefix : string) (names : nmap unit)
    (fuel : nat) (k : nat) : option (name * nat) :=
  match fuel with
  | O => None
  | S f =>
      let cand := TAtom (prefix ++ DecimalString.NilZero.string_of_uint (Nat.to_uint k))%string in
      if nm_mem cand names then fresh_prefixed_name prefix names f (S k)
      else Some (cand, S k)
  end.

(** Walking up the immediate-dominator tree from `b` until reaching a
    dominator of `a` computes the nearest common dominator of two
    reachable blocks. *)
Fixpoint nearest_common_dom (fuel : nat) (idom : nmap name) (doms : nmap (Z * Z))
    (a b : name) : name :=
  if dominates_by_interval doms b a then b
  else
    match fuel with
    | O => b
    | S f =>
        match nm_find b idom with
        | Some b1 => nearest_common_dom f idom doms a b1
        | None => b
        end
    end.

(** Finding the farthest base on a pointer's chain defined outside `body`
    and dominating `ih` mirrors `check_reuse.pl`'s `guard_base/8`, and
    also confirms that the validator's first occurrence on `chain` carries
    the same offset interval. *)
Definition guard_base (chain : list (value * (Z * Z))) (once : list (name * def))
    (def_blocks : nmap name) (body : list name) (doms : nmap (Z * Z)) (ih : name)
  : option (name * Z * Z) :=
  first_some
    (fun e =>
       match e with
       | (Tmp n, (olo, ohi)) =>
           match lookup n once with
           | Some d =>
               let outside :=
                 match d with
                 | DParam => true
                 | _ =>
                     match nm_find n def_blocks with
                     | Some dl => negb (mem dl body) && dominates_by_interval doms dl ih
                     | None => false
                     end
                 end in
               if outside then
                 match first_some
                         (fun e1 => if value_eqb (fst e1) (Tmp n) then Some (snd e1) else None)
                         chain with
                 | Some (olo', ohi') =>
                     if (olo' =? olo) && (ohi' =? ohi) then Some (n, olo, ohi) else None
                 | None => None
                 end
               else None
           | None => None
           end
       | _ => None
       end)
    (rev chain).

(** A [place_req] identifies one placement request `(base, tag, ih)`
    shared between range guards (where `tag` encodes constant vs ranged)
    and hoisted bounds (where `tag` encodes the limit size). *)
Record place_req : Type := mkPlaceReq {
  pr_base : name;
  pr_tag : term;
  pr_ih : name
}.

(** Encoding a `(base, tag, ih)` placement key into a [term] gives an
    injective lookup key in a [nmap]. *)
Definition place_key (b : name) (tag : term) (ih : name) : name :=
  TApp "place" [b; tag; ih].

(** Looking up the enclosing loop header of a block returns `None` when
    the block lies outside all natural loops. *)
Definition loop_of_block (loop_of : nmap name) (l : name) : option name :=
  nm_find l loop_of.

(** Comparing two optional loop headers places `None` (no enclosing loop)
    according to Prolog's atom `none` against block label terms. *)
Definition opt_loop_term (ol : option name) : term :=
  match ol with
  | Some h => h
  | None => TAtom "none"
  end.

(** Comparing two optional loop headers for equality distinguishes outer
    blocks from blocks inside a loop. *)
Definition opt_loop_eqb (a b : option name) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => name_eqb x y
  | _, _ => false
  end.

(** Computing [guard_places] maps each `(base, tag, ih)` request to the
    dominating placement block `X` where its `span_test` or `limit`
    instruction belongs: the nearest common dominator of all requests
    sharing `(base, tag, enclosing_loop)`, deepened to `base`'s defining
    block when deeper, and falling back to `ih` if the combined placement
    would fall into a different loop. *)
Definition guard_places (entry : name) (fuel : nat) (def_blocks : nmap name)
    (loop_of : nmap name) (idom : nmap name) (doms : nmap (Z * Z))
    (reqs : list place_req) : nmap name :=
  let ps0 :=
    map (fun r => (pr_base r, pr_tag r, loop_of_block loop_of (pr_ih r), pr_ih r)) reqs in
  let cmp :=
    fun (a b : name * term * option name * name) =>
      let '(b1, t1, l1, ih1) := a in
      let '(b2, t2, l2, ih2) := b in
      thenc (term_compare b1 b2)
        (thenc (term_compare t1 t2)
          (thenc (term_compare (opt_loop_term l1) (opt_loop_term l2))
            (term_compare ih1 ih2))) in
  let ps := Order.sort cmp ps0 in
  let groups :=
    group_by_key
      (fun a b =>
         let '(b1, t1, l1) := a in
         let '(b2, t2, l2) := b in
         name_eqb b1 b2 && term_eqb t1 t2 && opt_loop_eqb l1 l2)
      (map (fun p => let '(b, t, lk, ih) := p in ((b, t, lk), ih)) ps) in
  fold_left
    (fun m grp =>
       let '((b, tag, lk), ihs) := grp in
       match ihs with
       | [] => m
       | ih0 :: ihs1 =>
           let x0 := fold_left (fun acc ih => nearest_common_dom fuel idom doms ih acc) ihs1 ih0 in
           let dl := match nm_find b def_blocks with Some d => d | None => entry end in
           let x1 :=
             if negb (name_eqb dl x0) && dominates_by_interval doms x0 dl
             then dl else x0 in
           fold_left
             (fun m1 ih =>
                let x := if opt_loop_eqb (loop_of_block loop_of x1) lk then x1 else ih in
                nm_add (place_key b tag ih) x m1)
             ihs m
       end)
    groups nm_empty.

(** ## Range-guard candidates, clustering and rewriting

    Inside each loop block, a zero-based heap check followed by a
    renewable access qualifies for guarding when its pointer reaches a
    loop-invariant base within a valid signed 64-bit span (and at most
    256 KiB for variable offsets). This section collects candidates,
    clusters nearby constant spans, allocates fresh `guard.k` names, and
    rewrites the function. *)

(** A [guard_kind] distinguishes constant-offset field checks ([GKConst])
    from variable-offset array checks ([GKRanged]). *)
Inductive guard_kind : Type :=
| GKConst
| GKRanged.

(** Comparing two [guard_kind] values tests structural equality. *)
Definition guard_kind_eqb (a b : guard_kind) : bool :=
  match a, b with GKConst, GKConst | GKRanged, GKRanged => true | _, _ => false end.

(** Encoding a [guard_kind] as its Prolog atom orders `const` before
    `ranged`, matching `check_reuse.pl`. *)
Definition guard_kind_term (k : guard_kind) : term :=
  match k with GKConst => TAtom "const" | GKRanged => TAtom "ranged" end.

(** Checking [span_fits] verifies that `[lo, hi)` is non-empty and fits
    within signed 64-bit bounds, matching `Validate.valid_op` on
    `SpanTest`. *)
Definition span_fits (lo hi : Z) : bool :=
  (lo <? hi) && (- 2 ^ 63 <=? lo) && (hi <=? 2 ^ 63 - 1).

(** Checking [guard_worth] accepts any fitting constant-offset span and
    any fitting variable-offset span of at most 256 KiB. *)
Definition guard_worth (k : guard_kind) (lo hi : Z) : bool :=
  match k with
  | GKConst => span_fits lo hi
  | GKRanged => span_fits lo hi && (hi - lo <=? 262144)
  end.

(** A [guard_cand] records one guardable check inside a loop: its loop
    header's immediate dominator, its loop-invariant base temporary, its
    offset kind, its block label, its instruction index, and the base
    byte span `[gc_lo, gc_hi)` it requires. *)
Record guard_cand : Type := mkGuardCand {
  gc_ih : name;
  gc_base : name;
  gc_kind : guard_kind;
  gc_label : name;
  gc_idx : Z;
  gc_lo : Z;
  gc_hi : Z
}.

(** Scanning one loop block's instructions collects all guardable
    zero-based heap checks in instruction order, advancing by two when a
    check matches an enclosing loop's invariant base so its immediate
    access is skipped. *)
Fixpoint guard_candidates_insts (once : list (name * def)) (def_blocks : nmap name)
    (doms : nmap (Z * Z)) (outward : list loop_info) (l : name) (idx : Z)
    (ins : list inst) : list guard_cand :=
  match ins with
  | [] => []
  | i :: tail =>
      match i, tail with
      | Let q A (Check 0 hi _ _) [p], access :: rest =>
          if renewable_access access q then
            let chain := guard_chain once p in
            match first_some
                    (fun lp =>
                       match guard_base chain once def_blocks (li_body lp) doms (li_idom lp) with
                       | Some (b, olo, ohi) => Some (li_idom lp, b, olo, ohi)
                       | None => None
                       end)
                    outward with
            | Some (ih, b, olo, ohi) =>
                let hi1 := ohi + hi in
                let k := if olo =? ohi then GKConst else GKRanged in
                let here :=
                  if guard_worth k olo hi1
                  then [mkGuardCand ih b k l idx olo hi1]
                  else [] in
                here ++ guard_candidates_insts once def_blocks doms outward l (idx + 2) rest
            | None =>
                guard_candidates_insts once def_blocks doms outward l (idx + 1) tail
            end
          else guard_candidates_insts once def_blocks doms outward l (idx + 1) tail
      | _, _ => guard_candidates_insts once def_blocks doms outward l (idx + 1) tail
      end
  end.

(** Merging sorted constant-offset spans combines consecutive intervals
    that overlap or sit within 64 bytes of one another. *)
Fixpoint merged_spans (rest : list (Z * Z)) (lo hi : Z) : list (Z * Z) :=
  match rest with
  | [] => [(lo, hi)]
  | (lo1, hi1) :: tail =>
      if lo1 <=? hi + 64 then merged_spans tail lo (Z.max hi hi1)
      else (lo, hi) :: merged_spans tail lo1 hi1
  end.

(** Partitioning the spans of one `(place, base, kind)` group into
    guard intervals keeps each distinct ranged span separate and merges
    adjacent constant-offset spans within 64 bytes. *)
Definition span_clusters (k : guard_kind) (spans0 : list (Z * Z)) : list (Z * Z) :=
  let cmp := fun (a b : Z * Z) => thenc (Z.compare (fst a) (fst b)) (Z.compare (snd a) (snd b)) in
  match k with
  | GKRanged => Order.sort cmp spans0
  | GKConst =>
      match msort cmp spans0 with
      | [] => []
      | (lo, hi) :: rest => merged_spans rest lo hi
      end
  end.

(** A [guard_desc] describes one emitted `span_test` instruction: its
    fresh temporary name, its placement block, its base temporary, its
    offset kind, and its merged byte span `[gd_lo, gd_hi)`. *)
Record guard_desc : Type := mkGuardDesc {
  gd_name : name;
  gd_place : name;
  gd_base : name;
  gd_kind : guard_kind;
  gd_lo : Z;
  gd_hi : Z
}.

(** Allocating fresh `guard.k` names for every clustered `(place, base,
    kind, lo, hi)` group tracks all newly allocated names in `names` so
    that every generated guard temporary is distinct from all existing
    temporaries and from every other generated guard. *)
Fixpoint alloc_guards (names : nmap unit) (fuel : nat) (k : nat)
    (groups : list (name * name * guard_kind * Z * Z)) : option (list guard_desc) :=
  match groups with
  | [] => Some []
  | (x, b, gk, lo, hi) :: rest =>
      match fresh_prefixed_name "guard."%string names fuel k with
      | None => None
      | Some (gname, k1) =>
          match alloc_guards (nm_add gname tt names) (S fuel) k1 rest with
          | None => None
          | Some gs => Some (mkGuardDesc gname x b gk lo hi :: gs)
          end
      end
  end.

(** Appending one `span_test` instruction to the end of its placement
    block leaves all existing instruction indices unchanged. *)
Fixpoint append_guard_blocks (g : guard_desc) (bs : list block) : list block :=
  match bs with
  | [] => []
  | b :: rest =>
      if name_eqb (b_label b) (gd_place g) then
        mkBlock (b_label b) (b_phis b)
                (b_insts b ++ [Let (gd_name g) W (SpanTest (gd_lo g) (gd_hi g)) [Tmp (gd_base g)]])
                (b_jump b)
        :: rest
      else b :: append_guard_blocks g rest
  end.

(** Rewriting one block's instructions replaces each site recorded in
    `sites` from `Check` to `RenewIf` reading its assigned guard. *)
Fixpoint guarded_insts (sites : nmap name) (l : name) (idx : Z) (ins : list inst) : list inst :=
  match ins with
  | [] => []
  | i :: rest =>
      let i' :=
        match nm_find (site_key l idx) sites, i with
        | Some g, Let q A (Check lo hi r al) [p] =>
            Let q A (RenewIf lo hi r al) [p; Tmp g]
        | _, _ => i
        end in
      i' :: guarded_insts sites l (idx + 1) rest
  end.

(** Rewriting one core-subset function with [guard_checks_func] skips
    `c: setjmp` functions, functions with duplicate block labels, and
    loop-free functions; otherwise it computes guard placements, appends
    fresh `span_test` instructions, and rewrites covered checks to
    `renew_if`. *)
Definition guard_checks_func (f : func) : func :=
  if setjmp_func f || negb (no_dups (map b_label (fn_blocks f))) then f else
  match func_cfg (fn_blocks f) with
  | None => f
  | Some g =>
      match cfg_idoms g with
      | None => f
      | Some idom =>
          match dom_intervals g idom with
          | None => f
          | Some doms =>
              let loops := natural_loops g doms in
              match loops with
              | [] => f
              | _ =>
                  let once := single_definitions_fast f in
                  let def_blocks := build_def_blocks (fn_blocks f) in
                  let bl := build_block_loops loops idom in
                  let loop_of := build_loop_of (fn_blocks f) bl in
                  let cs :=
                    flat_map
                      (fun b =>
                         match nm_find (b_label b) bl with
                         | Some outward =>
                             guard_candidates_insts once def_blocks doms outward (b_label b) 0
                                                    (b_insts b)
                         | None => []
                         end)
                      (fn_blocks f) in
                  match cs with
                  | [] => f
                  | _ =>
                      let fuel_dom := S (length (cfg_rpo g)) in
                      let reqs :=
                        map (fun c => mkPlaceReq (gc_base c) (guard_kind_term (gc_kind c)) (gc_ih c))
                            cs in
                      let places :=
                        guard_places (cfg_entry g) fuel_dom def_blocks loop_of idom doms reqs in
                      let kvs0 :=
                        flat_map
                          (fun c =>
                             match nm_find (place_key (gc_base c) (guard_kind_term (gc_kind c))
                                                      (gc_ih c)) places with
                             | Some x => [((x, gc_base c, gc_kind c), (gc_lo c, gc_hi c))]
                             | None => []
                             end)
                          cs in
                      let kv_cmp :=
                        fun (a b : (name * name * guard_kind) * (Z * Z)) =>
                          let '((x1, b1, k1), (l1, h1)) := a in
                          let '((x2, b2, k2), (l2, h2)) := b in
                          thenc (term_compare x1 x2)
                            (thenc (term_compare (enc_value (Tmp b1)) (enc_value (Tmp b2)))
                              (thenc (term_compare (guard_kind_term k1) (guard_kind_term k2))
                                (thenc (Z.compare l1 l2) (Z.compare h1 h2)))) in
                      let kvs := msort kv_cmp kvs0 in
                      let groups0 :=
                        group_by_key
                          (fun a b =>
                             let '(x1, b1, k1) := a in
                             let '(x2, b2, k2) := b in
                             name_eqb x1 x2 && name_eqb b1 b2 && guard_kind_eqb k1 k2)
                          kvs in
                      let groups :=
                        flat_map
                          (fun grp =>
                             let '((x, b, k), sps) := grp in
                             map (fun lh => (x, b, k, fst lh, snd lh)) (span_clusters k sps))
                          groups0 in
                      let names_list := all_func_names f in
                      let names := all_func_names_set f in
                      match alloc_guards names (S (length names_list)) 0%nat groups with
                      | None => f
                      | Some guards =>
                          let bs1 :=
                            fold_left (fun bs gd => append_guard_blocks gd bs) guards (fn_blocks f) in
                          let sites :=
                            fold_left
                              (fun m c =>
                                 match nm_find (place_key (gc_base c) (guard_kind_term (gc_kind c))
                                                          (gc_ih c)) places with
                                 | Some x =>
                                     match first_some
                                             (fun gd =>
                                                if name_eqb (gd_place gd) x
                                                   && name_eqb (gd_base gd) (gc_base c)
                                                   && guard_kind_eqb (gd_kind gd) (gc_kind c)
                                                   && (gd_lo gd <=? gc_lo c)
                                                   && (gc_hi c <=? gd_hi gd)
                                                then Some (gd_name gd) else None)
                                             guards with
                                     | Some gn => nm_add (site_key (gc_label c) (gc_idx c)) gn m
                                     | None => m
                                     end
                                 | None => m
                                 end)
                              cs nm_empty in
                          let bs2 :=
                            map (fun b =>
                                   mkBlock (b_label b) (b_phis b)
                                           (guarded_insts sites (b_label b) 0 (b_insts b))
                                           (b_jump b))
                                bs1 in
                          mkFunc (fn_name f) (fn_linkage f) (fn_ret f) (fn_params f) bs2
                      end
                  end
              end
          end
      end
  end.

(** Rewriting one module item transforms core-subset functions and leaves
    data, aliases, and outside-subset functions untouched. *)
Definition guard_checks_item (it : item) : item :=
  match it with
  | IFunc f => IFunc (guard_checks_func f)
  | _ => it
  end.

(** Rewriting a whole typed checked module applies [guard_checks_item] to
    every item in order. *)
Definition guard_checks_module (md : module) : module :=
  map guard_checks_item md.

(** Decoding a ground module term, applying [guard_checks_module], and
    re-encoding it provides the term-level entry point compared against
    `check_reuse.pl`. *)
Definition guard_checks_term (m : term) : option term :=
  match decode_module m with
  | Some md => Some (enc_module (guard_checks_module md))
  | None => None
  end.

(** ## Structural refinement check

    The companion check `guard_refines` confirms that a module changed
    only by appending fresh `span_test` instructions to block ends and
    replacing existing heap checks in place with `renew_if` instructions
    reading those fresh guards. *)

(** Splitting a list at prefix length `n` separates the original
    instructions of a block from the appended trailing guards. *)
Fixpoint split_at {X : Type} (n : nat) (xs : list X) : option (list X * list X) :=
  match n, xs with
  | O, _ => Some ([], xs)
  | S n', x :: rest =>
      match split_at n' rest with
      | Some (pre, post) => Some (x :: pre, post)
      | None => None
      end
  | S _, [] => None
  end.

(** Checking one original instruction against its transformed counterpart
    accepts identical instructions or `Check` replaced in place by
    `RenewIf` with the same proof name, bounds, rights, alignment, and
    pointer. *)
Definition guard_refines_inst_b (i0 i1 : inst) : bool :=
  term_eqb (enc_inst i0) (enc_inst i1) ||
  match i0, i1 with
  | Let q A (Check lo hi r al) [p], Let q' A (RenewIf lo' hi' r' al') [p'; Tmp _] =>
      name_eqb q q' && (lo =? lo') && (hi =? hi') && rights_eqb r r'
      && (al =? al') && value_eqb p p'
  | _, _ => false
  end.

(** Extracting the fresh guard temporary names from the trailing
    instructions appended to a block fails if any trailing instruction is
    not a `span_test` of class `W`. *)
Fixpoint trailing_guards (extra : list inst) : option (list name) :=
  match extra with
  | [] => Some []
  | Let g W (SpanTest _ _) [_] :: rest =>
      match trailing_guards rest with
      | Some gs => Some (g :: gs)
      | None => None
      end
  | _ => None
  end.

(** Checking one block pair verifies matching headers, pairwise
    instruction refinement on the original prefix, and returns the list of
    trailing guard names appended to the block. *)
Definition guard_refines_block_b (b0 b1 : block) : option (list name) :=
  if negb (name_eqb (b_label b0) (b_label b1)
           && forall2b (fun x y => term_eqb (enc_phi x) (enc_phi y)) (b_phis b0) (b_phis b1)
           && term_eqb (enc_jump (b_jump b0)) (enc_jump (b_jump b1)))
  then None
  else
    match split_at (length (b_insts b0)) (b_insts b1) with
    | Some (pre, extra) =>
        if forall2b guard_refines_inst_b (b_insts b0) pre
        then trailing_guards extra
        else None
    | None => None
    end.

(** Verifying that every newly introduced `RenewIf` reads one of the
    allocated fresh guard names in `gset` mirrors `guard_reads/3`. *)
Fixpoint guard_reads_ok_insts (gset : nmap unit) (ins0 ins1 : list inst) : bool :=
  match ins0, ins1 with
  | [], _ => true
  | i0 :: rest0, i1 :: rest1 =>
      let ok :=
        match i0, i1 with
        | Let _ A (Check _ _ _ _) _, Let _ A (RenewIf _ _ _ _) [_; Tmp g] =>
            nm_mem g gset
        | _, _ => true
        end in
      ok && guard_reads_ok_insts gset rest0 rest1
  | _ :: _, [] => false
  end.

(** Executable item refinement checks function headers, block-level guard
    refinement, pairwise distinctness and freshness of all appended guard
    names, and that every introduced `RenewIf` reads one of those guards. *)
Definition guard_refines_item_b (it0 it1 : item) : bool :=
  match it0, it1 with
  | IFunc f0, IFunc f1 =>
      if negb (name_eqb (fn_name f0) (fn_name f1)
               && term_eqb (fn_linkage f0) (fn_linkage f1)
               && term_eqb (enc_ret (fn_ret f0)) (enc_ret (fn_ret f1))
               && forall2b (fun a b => class_eqb (fst a) (fst b) && name_eqb (snd a) (snd b))
                           (fn_params f0) (fn_params f1)
               && (length (fn_blocks f0) =? length (fn_blocks f1))%nat)
      then false
      else
        let fix collect (bs0 bs1 : list block) : option (list name) :=
          match bs0, bs1 with
          | [], [] => Some []
          | b0 :: r0, b1 :: r1 =>
              match guard_refines_block_b b0 b1, collect r0 r1 with
              | Some gs0, Some gs1 => Some (gs0 ++ gs1)
              | _, _ => None
              end
          | _, _ => None
          end in
        match collect (fn_blocks f0) (fn_blocks f1) with
        | None => false
        | Some gs =>
            let existing := all_func_names_set f0 in
            let gset := fold_left (fun m g => nm_add g tt m) gs nm_empty in
            no_dups gs
            && forallb (fun g => negb (nm_mem g existing)) gs
            && forall2b (fun b0 b1 => guard_reads_ok_insts gset (b_insts b0) (b_insts b1))
                        (fn_blocks f0) (fn_blocks f1)
        end
  | _, _ => term_eqb (enc_item it0) (enc_item it1)
  end.

(** Executable module refinement mirrors `check_reuse.pl`'s
    `guard_refines/2`. *)
Definition guard_refines_module_b (md0 md1 : module) : bool :=
  forall2b guard_refines_item_b md0 md1.

(** Executable term-level refinement decodes both modules and runs
    [guard_refines_module_b]. *)
Definition guard_refines_term (m0 m1 : term) : bool :=
  match decode_module m0, decode_module m1 with
  | Some md0, Some md1 => guard_refines_module_b md0 md1
  | _, _ => false
  end.

(** ## Examples

    A concrete checked loop reads a loop-invariant pointer `%"p"` at a
    constant offset inside the loop body, allowing [guard_checks_func] to
    append a single `span_test` to the entry block and replace the loop's
    full heap check with `renew_if`. *)

Import IRNotation.
Local Open Scope string_scope.

(** In [example_guard_input], the entry jumps into a counted loop that
    loads a 32-bit word from `%"p" + 4` on every iteration. *)
Definition example_guard_input : func :=
  ir_fn{ "export" "guard_loop"(P %"p", W %"n") -> (RClass W) {
    @"entry":
      => goto "loop";
    @"loop" [ %"i" : W = phi("entry" => %"n", "loop" => %"i1");
              %"acc" : W = phi("entry" => #0, "loop" => %"acc1") ]:
      %"q" = %"p" +p #4;
      %"c0" : A = (Check 0 4 Read 1) %"q";
      %"v" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
      %"acc1" : W = Add %"acc", %"v";
      %"i1" : W = Sub %"i", #1;
      %"go" : W = (Cmp Sgt W) %"i1", #0
      => br %"go" ? poll "loop" : "exit";
    @"exit":
      => ret %"acc1"
  } }.

(** Running [guard_checks_func] appends `%"guard.0" = SpanTest 4 8 %"p"`
    to `@"entry"` and rewrites `%"c0"` into `RenewIf 0 4 Read 1 %"q",
    %"guard.0"`. *)
Definition example_guard_output : func :=
  ir_fn{ "export" "guard_loop"(P %"p", W %"n") -> (RClass W) {
    @"entry":
      %"guard.0" : W = (SpanTest 4 8) %"p"
      => goto "loop";
    @"loop" [ %"i" : W = phi("entry" => %"n", "loop" => %"i1");
              %"acc" : W = phi("entry" => #0, "loop" => %"acc1") ]:
      %"q" = %"p" +p #4;
      %"c0" : A = (RenewIf 0 4 Read 1) %"q", %"guard.0";
      %"v" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
      %"acc1" : W = Add %"acc", %"v";
      %"i1" : W = Sub %"i", #1;
      %"go" : W = (Cmp Sgt W) %"i1", #0
      => br %"go" ? poll "loop" : "exit";
    @"exit":
      => ret %"acc1"
  } }.

(** The range-guard pass transforms [example_guard_input] into
    [example_guard_output], passes [guard_refines_module_b], and preserves
    [Validate.valid]. *)
Example example_guard_checks :
  guard_checks_func example_guard_input = example_guard_output /\
  guard_refines_module_b [IFunc example_guard_input] [IFunc example_guard_output] = true /\
  Validate.valid [IFunc example_guard_input] = Some true /\
  Validate.valid [IFunc example_guard_output] = Some true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
