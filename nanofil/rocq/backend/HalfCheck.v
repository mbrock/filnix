(** A heap capability check verifies that a pointer is non-null, that its
    lower bound sits at or below the start of the accessed range, and that
    its upper bound sits at or above the end of the range. When an earlier
    dominating check of the same object already established one of those
    endpoints through a pointer at a constant offset from a shared
    single-definition base, the later check only needs to test the
    remaining bound.

    This module ports `half_check.pl` onto the typed checked-IR syntax of
    [Syntax](Syntax.v). For each function without `c: setjmp`, it collects
    dominating heap check proofs keyed by their single-definition base
    pointers, sorts each bucket by dominator-tree preorder and instruction
    position, and replaces eligible `Check` instructions with `HalfCheck`
    instructions testing only the unknown bound. Every instruction keeps
    its position in its block, leaving unrelated items and functions
    outside the core subset unchanged. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast Transport.
From Nanofil Require IRNotation.
From Backend Require Import IrTerm Nfb.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Candidate check sources

    A later heap check can drop one of its bound tests only when an
    earlier heap check on the same object dominates it and both pointers
    sit at known constant offsets from a common single-definition base.
    This section extracts those candidate sources from reachable blocks
    and groups them by base pointer in dominator-tree preorder. *)

(** A [half_src] record captures one dominating heap check proof for a
    single-definition base pointer: the block's dominator preorder number,
    block label, instruction index, proof temporary, checked pointer
    temporary, proven byte span, and exact offset from the base. *)
Record half_src : Type := mkHalfSrc {
  hs_pre : Z;
  hs_label : name;
  hs_idx : Z;
  hs_q : name;
  hs_p : name;
  hs_lo : Z;
  hs_hi : Z;
  hs_k : Z
}.

(** Given an operation o and its operand list args, [proves_range]
    recognizes the four full-range heap check operations (`Check`,
    `CheckAhead`, `RenewIf`, and `CheckLimit`) on a temporary pointer and
    returns that pointer name together with its proven byte bounds. *)
Definition proves_range (o : op) (args : list value) : option (name * Z * Z) :=
  match o, args with
  | Check lo hi _ _, [Tmp p]
  | CheckAhead lo hi _ _ _, [Tmp p]
  | RenewIf lo hi _ _, [Tmp p; _]
  | CheckLimit lo hi _ _, [Tmp p; _] => Some (p, lo, hi)
  | _, _ => None
  end.

(** Comparing two candidate sources orders ancestors before descendants in
    the dominator tree by preorder number, breaking ties within a single
    block by instruction index. *)
Definition src_leb (a b : half_src) : bool :=
  if hs_pre a <? hs_pre b then true
  else if hs_pre b <? hs_pre a then false
  else hs_idx a <=? hs_idx b.

(** Merging two sorted source lists preserves ascending [src_leb] order
    with an explicit fuel bound for structural recursion. *)
Fixpoint merge_srcs (fuel : nat) (xs ys : list half_src) : list half_src :=
  match fuel with
  | O => xs ++ ys
  | S f =>
      match xs, ys with
      | [], _ => ys
      | _, [] => xs
      | x :: xs', y :: ys' =>
          if src_leb x y then x :: merge_srcs f xs' ys
          else y :: merge_srcs f xs ys'
      end
  end.

(** Merging adjacent sorted runs halves the number of runs on each pass. *)
Fixpoint merge_pairs (runs : list (list half_src)) : list (list half_src) :=
  match runs with
  | x :: y :: rest => merge_srcs (length x + length y)%nat x y :: merge_pairs rest
  | _ => runs
  end.

(** Repeatedly merging adjacent runs reduces any run list to a single
    sorted list within logarithmic passes. *)
Fixpoint merge_all (fuel : nat) (runs : list (list half_src)) : list half_src :=
  match runs with
  | [] => []
  | [xs] => xs
  | _ =>
      match fuel with
      | O => concat runs
      | S f => merge_all f (merge_pairs runs)
      end
  end.

(** Bottom-up merge sort [sort_srcs] orders a base bucket's candidate
    sources by dominator preorder and instruction index. *)
Definition sort_srcs (xs : list half_src) : list half_src :=
  merge_all (S (length xs)) (map (fun s => [s]) xs).

(** Indexing the keys of a single-definition table in a [nmap] gives
    logarithmic membership checks when scanning a function's instructions. *)
Definition once_set (once : list (name * def)) : nmap unit :=
  fold_left (fun m d => nm_add (fst d) tt m) once nm_empty.

(** Collecting candidate sources across one block walks its instructions
    with their zero-based indices and emits one `(base, half_src)` pair
    for each exact single-definition base on a qualifying check's
    [[guard-chain|guard chain]]. *)
Fixpoint block_source_pairs (once : list (name * def)) (oset : nmap unit)
    (pre : Z) (l : name) (idx : Z) (ins : list inst) : list (name * half_src) :=
  match ins with
  | [] => []
  | i :: rest =>
      let here :=
        match i with
        | Let q1 A o args =>
            match proves_range o args with
            | Some (p1, lo1, hi1) =>
                if nm_mem q1 oset && nm_mem p1 oset then
                  flat_map (fun e =>
                              match e with
                              | (Tmp bname, (k1, k1')) =>
                                  if (k1 =? k1') && nm_mem bname oset
                                  then [(bname, mkHalfSrc pre l idx q1 p1 lo1 hi1 k1)]
                                  else []
                              | _ => []
                              end) (guard_chain once (Tmp p1))
                else []
            | None => []
            end
        | _ => []
        end in
      here ++ block_source_pairs once oset pre l (idx + 1) rest
  end.

(** Collecting candidate sources across a function visits every reachable
    block in [fn_blocks] and concatenates its emitted `(base, half_src)`
    pairs. *)
Definition half_source_pairs (f : func) (once : list (name * def)) (doms : nmap (Z * Z))
  : list (name * half_src) :=
  let oset := once_set once in
  flat_map (fun b =>
              match nm_find (b_label b) doms with
              | Some (pre, _) => block_source_pairs once oset pre (b_label b) 0 (b_insts b)
              | None => []
              end) (fn_blocks f).

(** Grouping `(base, half_src)` pairs into a [nmap] and sorting each
    bucket produces the lookup table [half_sources] queried at each check
    instruction. *)
Definition group_sources (ps : list (name * half_src)) : nmap (list half_src) :=
  let '(keys, buckets) :=
    fold_left (fun acc p =>
                 let '(ks, m) := acc in
                 let '(b, s) := p in
                 match nm_find b m with
                 | Some ss => (ks, nm_add b (s :: ss) m)
                 | None => (b :: ks, nm_add b [s] m)
                 end) ps ([], nm_empty) in
  fold_left (fun m b =>
               match nm_find b m with
               | Some ss => nm_add b (sort_srcs ss) m
               | None => m
               end) keys buckets.

(** Building the complete source table for function f collects all
    reachable qualifying checks and sorts each base's bucket in preorder. *)
Definition half_sources (f : func) (once : list (name * def)) (doms : nmap (Z * Z))
  : nmap (list half_src) :=
  group_sources (half_source_pairs f once doms).

(** ## Selecting and rewriting half checks

    At each non-terminal heap check in a reachable block, the pass walks
    the pointer's exact bases in guard-chain order and selects the first
    dominating source whose proven range establishes one endpoint while
    agreeing with the validator's bounded [pointer_distance]. *)

(** Given a modular pointer distance and the new and earlier byte ranges,
    [known_bound] returns the single bound that still needs testing,
    preferring [Lower] when the upper bound is already established because
    a write check then merges its free and read-only flag tests. *)
Definition known_bound (dist lo hi lo1 hi1 : Z) : option bound :=
  if half_known Lower lo hi dist lo1 hi1 then Some Lower
  else if half_known Upper lo hi dist lo1 hi1 then Some Upper
  else None.

(** Searching the source table for a check at block l and index idx tries
    each exact base on p's guard chain and each candidate source in that
    base's sorted bucket, stopping at the first dominating match whose
    offset agrees modulo `2^64` with [pointer_distance]. *)
Definition find_half_source (once : list (name * def)) (doms : nmap (Z * Z))
    (sources : nmap (list half_src)) (l : name) (idx : Z) (p : value) (lo hi : Z)
  : option (name * bound) :=
  first_some
    (fun e =>
       match e with
       | (Tmp bname, (k, k')) =>
           if negb (k =? k') then None else
           match nm_find bname sources with
           | None => None
           | Some ss =>
               first_some
                 (fun s =>
                    if (if name_eqb (hs_label s) l then hs_idx s <? idx
                        else dominates doms (hs_label s) l)
                    then
                      match known_bound (k - hs_k s) lo hi (hs_lo s) (hs_hi s) with
                      | Some bd =>
                          match pointer_distance once p (Tmp (hs_p s)) with
                          | Some d =>
                              if Z.modulo (d - (k - hs_k s)) (2 ^ 64) =? 0
                              then Some (hs_q s, bd) else None
                          | None => None
                          end
                      | None => None
                      end
                    else None) ss
           end
       | _ => None
       end) (guard_chain once p).

(** Walking one reachable block's instructions replaces each non-terminal
    heap `Check` that has a qualifying dominating source with the
    corresponding `HalfCheck` reading that source's proof temporary. *)
Fixpoint half_insts (once : list (name * def)) (doms : nmap (Z * Z))
    (sources : nmap (list half_src)) (l : name) (idx : Z) (ins : list inst) : list inst :=
  match ins with
  | [] => []
  | i :: rest =>
      let i' :=
        match i, rest with
        | Let q A (Check lo hi r al) [p], _ :: _ =>
            match find_half_source once doms sources l idx p lo hi with
            | Some (q1, bd) => Let q A (HalfCheck bd lo hi r al) [Tmp q1; p]
            | None => i
            end
        | _, _ => i
        end in
      i' :: half_insts once doms sources l (idx + 1) rest
  end.

(** Rewriting one function leaves functions containing `c: setjmp` or
    lacking dominator intervals untouched, and rewrites every reachable
    block in place otherwise. *)
Definition half_checks_func (f : func) : func :=
  if setjmp_func f then f else
  match block_intervals (fn_blocks f) with
  | None => f
  | Some doms =>
      let once := single_definitions_fast f in
      let sources := half_sources f once doms in
      mkFunc (fn_name f) (fn_linkage f) (fn_ret f) (fn_params f)
             (map (fun b =>
                     if is_reachable doms (b_label b) then
                       mkBlock (b_label b) (b_phis b)
                               (half_insts once doms sources (b_label b) 0 (b_insts b))
                               (b_jump b)
                     else b) (fn_blocks f))
  end.

(** Rewriting one module item transforms core-subset functions and leaves
    data, aliases, and outside-subset functions untouched. *)
Definition half_checks_item (it : item) : item :=
  match it with
  | IFunc f => IFunc (half_checks_func f)
  | _ => it
  end.

(** Rewriting a whole typed checked module applies [half_checks_item] to
    every item in order. *)
Definition half_checks_module (md : module) : module :=
  map half_checks_item md.

(** Decoding a ground module term, applying [half_checks_module], and
    re-encoding it provides the term-level entry point compared against
    `half_check.pl`. *)
Definition half_checks_term (m : term) : option term :=
  match decode_module m with
  | Some md => Some (enc_module (half_checks_module md))
  | None => None
  end.

(** ## Structural refinement check

    The companion check `half_refines` confirms that a module changed only
    by replacing full heap checks in place with half checks carrying the
    same destination, pointer, range, rights, and alignment. *)

(** Two instructions satisfy [half_refines_inst] when they are identical or
    the second replaces a heap `Check` with a `HalfCheck` of the same
    pointer, range, rights, and alignment. *)
Definition half_refines_inst (i0 i1 : inst) : Prop :=
  i0 = i1 \/
  exists q bd lo hi r al q1 p,
    i0 = Let q A (Check lo hi r al) [p] /\
    i1 = Let q A (HalfCheck bd lo hi r al) [Tmp q1; p].

(** Two blocks satisfy [half_refines_block] when they keep the same label,
    phis, and jump while every instruction pair satisfies
    [half_refines_inst]. *)
Definition half_refines_block (b0 b1 : block) : Prop :=
  b_label b0 = b_label b1 /\
  b_phis b0 = b_phis b1 /\
  b_jump b0 = b_jump b1 /\
  Forall2 half_refines_inst (b_insts b0) (b_insts b1).

(** Two items satisfy [half_refines_item] when they are identical or are
    functions with matching headers whose blocks refine pairwise. *)
Definition half_refines_item (it0 it1 : item) : Prop :=
  match it0, it1 with
  | IFunc f0, IFunc f1 =>
      fn_name f0 = fn_name f1 /\
      fn_linkage f0 = fn_linkage f1 /\
      fn_ret f0 = fn_ret f1 /\
      fn_params f0 = fn_params f1 /\
      Forall2 half_refines_block (fn_blocks f0) (fn_blocks f1)
  | _, _ => it0 = it1
  end.

(** Two modules satisfy [half_refines_module] when their items refine
    pairwise. *)
Definition half_refines_module (md0 md1 : module) : Prop :=
  Forall2 half_refines_item md0 md1.

(** Executable instruction refinement matches `half_check.pl`'s
    `inst_refines/2` by comparing encoded terms when unchanged or checking
    the `Check` to `HalfCheck` fields directly. *)
Definition half_refines_inst_b (i0 i1 : inst) : bool :=
  term_eqb (enc_inst i0) (enc_inst i1) ||
  match i0, i1 with
  | Let q A (Check lo hi r al) [p], Let q' A (HalfCheck _ lo' hi' r' al') [Tmp _; p'] =>
      name_eqb q q' && (lo =? lo') && (hi =? hi') && rights_eqb r r' && (al =? al') && value_eqb p p'
  | _, _ => false
  end.

(** Executable pairwise list refinement checks two lists element by
    element. *)
Fixpoint forall2b {X : Type} (p : X -> X -> bool) (xs ys : list X) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => p x y && forall2b p xs' ys'
  | _, _ => false
  end.

(** Executable block refinement compares headers and checks instructions
    pairwise. *)
Definition half_refines_block_b (b0 b1 : block) : bool :=
  name_eqb (b_label b0) (b_label b1) &&
  forall2b (fun x y => term_eqb (enc_phi x) (enc_phi y)) (b_phis b0) (b_phis b1) &&
  forall2b half_refines_inst_b (b_insts b0) (b_insts b1) &&
  term_eqb (enc_jump (b_jump b0)) (enc_jump (b_jump b1)).

(** Executable item refinement checks function headers and blocks or
    compares non-function items as encoded terms. *)
Definition half_refines_item_b (it0 it1 : item) : bool :=
  match it0, it1 with
  | IFunc f0, IFunc f1 =>
      name_eqb (fn_name f0) (fn_name f1) &&
      term_eqb (fn_linkage f0) (fn_linkage f1) &&
      term_eqb (enc_ret (fn_ret f0)) (enc_ret (fn_ret f1)) &&
      forall2b (fun a b => class_eqb (fst a) (fst b) && name_eqb (snd a) (snd b))
               (fn_params f0) (fn_params f1) &&
      forall2b half_refines_block_b (fn_blocks f0) (fn_blocks f1)
  | _, _ => term_eqb (enc_item it0) (enc_item it1)
  end.

(** Executable module refinement mirrors `half_check.pl`'s
    `half_refines/2`. *)
Definition half_refines_module_b (md0 md1 : module) : bool :=
  forall2b half_refines_item_b md0 md1.

(** Executable term-level refinement decodes both modules and runs
    [half_refines_module_b]. *)
Definition half_refines_term (m0 m1 : term) : bool :=
  match decode_module m0, decode_module m1 with
  | Some md0, Some md1 => half_refines_module_b md0 md1
  | _, _ => false
  end.

(** ## Examples

    A concrete checked function with three accesses through a shared base
    pointer exercises both directions of [known_bound]: a check whose
    upper endpoint stays inside an earlier span drops its upper test to
    become a [Lower] half check, while a check extending past the earlier
    upper endpoint drops its lower test to become an [Upper] half check. *)

Import IRNotation.
Local Open Scope string_scope.

(** The input function checks `[0, 8)` on `%"p"`, shifts to `%"q" = %"p" +p #4`,
    and performs two more full checks: one at `[-8, 4)` on `%"q"` (whose
    upper end equals `%"p" + 8`) and one at `[4, 12)` on `%"p"` (whose
    lower end sits above `%"p" + 0`). *)
Definition example_half_input : func :=
  ir_fn{ "export" "bounds"(P %"p") -> (RClass W) {
    @"entry":
      %"chk0" : A = (Check 0 8 Read 1) %"p";
      %"a" : W = (RawLoad (LdNarrow Sw) 0) %"chk0";
      %"q" = %"p" +p #4;
      %"chk1" : A = (Check (-8) 4 Read 1) %"q";
      %"b" : W = (RawLoad (LdNarrow Sw) 0) %"chk1";
      %"chk2" : A = (Check 4 12 Read 1) %"p";
      %"c" : W = (RawLoad (LdNarrow Sw) 4) %"chk2";
      %"s" : W = Add %"a", %"b";
      %"r" : W = Add %"s", %"c"
      => ret %"r"
  } }.

(** Running [half_checks_func] turns `%"chk1"` into a [Lower] half check
    referencing `%"chk0"` and turns `%"chk2"` into an [Upper] half check
    referencing `%"chk0"`. *)
Definition example_half_output : func :=
  ir_fn{ "export" "bounds"(P %"p") -> (RClass W) {
    @"entry":
      %"chk0" : A = (Check 0 8 Read 1) %"p";
      %"a" : W = (RawLoad (LdNarrow Sw) 0) %"chk0";
      %"q" = %"p" +p #4;
      %"chk1" : A = (HalfCheck Lower (-8) 4 Read 1) %"chk0", %"q";
      %"b" : W = (RawLoad (LdNarrow Sw) 0) %"chk1";
      %"chk2" : A = (HalfCheck Upper 4 12 Read 1) %"chk0", %"p";
      %"c" : W = (RawLoad (LdNarrow Sw) 4) %"chk2";
      %"s" : W = Add %"a", %"b";
      %"r" : W = Add %"s", %"c"
      => ret %"r"
  } }.

(** The half-check pass transforms [example_half_input] into
    [example_half_output], passes [half_refines_module_b], and preserves
    [Validate.valid]. *)
Example example_half_checks :
  half_checks_func example_half_input = example_half_output /\
  half_refines_module_b [IFunc example_half_input] [IFunc example_half_output] = true /\
  Validate.valid [IFunc example_half_input] = Some true /\
  Validate.valid [IFunc example_half_output] = Some true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
