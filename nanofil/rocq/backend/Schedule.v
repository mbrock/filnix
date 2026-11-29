(** A scheduled check widens an earlier heap capability [[check]] so that
    it covers bytes every subsequent path will access through the same
    single-definition base object, turning later field checks along those
    paths into cheap renewals.

    This module ports the scheduled-checks pass from `schedule.pl` onto
    the typed checked-IR syntax of [Syntax](Syntax.v). It runs a backward
    anticipation walk over non-poll forward edges and crossable
    instructions to widen qualifying `check` instructions into
    `check_ahead`, runs any-distance renewal from [CheckRenew](CheckRenew.v),
    and repoints existing `renew` instructions whose source check was
    itself renewed. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast Transport.
From Nanofil Require IRNotation.
From Backend Require Import Order IrTerm Nfb CheckReuse CheckRenew.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Crossable instructions and backward need facts

    A check may widen past an instruction only when that instruction
    cannot call, allocate, store a pointer, invoke a global getter,
    divide, or otherwise exit before the later access runs. This section
    defines the closed [crossable] predicate, extracts heap accesses and
    proven pointers, and implements the backward need transfer and
    forward-edge meet matching `schedule.pl`. *)

(** Testing [crossable_op] accepts the `let` operations past which a
    scheduled check may safely anticipate a later access. *)
Definition crossable_op (o : op) (args : list value) : bool :=
  match o with
  | Check _ _ _ _ | CheckAhead _ _ _ _ _ | Renew _ _ _ _
  | RawLoad _ _ | Cmp _ _ | Ext _ | ExtF _
  | Add | Sub | Mul | And | Or | Xor | Sar | Shr | Shl | Neg | Ptoi | Cast => true
  | Copy => negb (existsb is_global args)
  | _ => false
  end.

(** Testing [crossable] accepts instructions that cannot exit, free
    memory, trap outside Fil-C bounds checks, or store a pointer. *)
Definition crossable (i : inst) : bool :=
  match i with
  | Loc _ _ | Touch _ | Flight _ _ _ _ => true
  | RawStore w _ _ _ => match w with Wp => false | _ => true end
  | Let _ P (RawLoadPointer _ es) _ => effects_eqb es load_effects
  | Let _ _ o args => crossable_op o args
  | _ => false
  end.

(** Extracting the temporary defined by a `let` or `flight` instruction
    identifies which base temporary's backward need must be killed. *)
Definition sched_defines (i : inst) : option name :=
  match i with
  | Let d _ _ _ | Flight d _ _ _ => Some d
  | _ => None
  end.

(** Extracting the proof temporary, access type, and byte offset of a
    raw heap access mirrors `schedule.pl`'s `heap_access/4`. *)
Definition sched_heap_access (i : inst) : option (name * access_type * Z) :=
  match i with
  | Let _ _ (RawLoad t off) [Tmp q] => Some (q, XLoad t, off)
  | RawStore w off _ (Tmp q) => Some (q, XWidth w, off)
  | Let _ P (RawLoadPointer off _) [Tmp q] => Some (q, XPtr, off)
  | _ => None
  end.

(** Extracting the checked pointer operand of a check or reuse operation
    mirrors `schedule.pl`'s `proven_pointer/3`. *)
Definition sched_proven_pointer (o : op) (args : list value) : option value :=
  match o, args with
  | Check _ _ _ _, [p] => Some p
  | Renew _ _ _ _, [_; p] => Some p
  | RenewIf _ _ _ _, [p; _] => Some p
  | CheckLimit _ _ _ _, [p; _] => Some p
  | _, _ => None
  end.

(** Collecting single-definition access proofs mapped to their checked
    pointers builds the table queried during backward need propagation. *)
Definition build_proven (once : list (name * def)) (bs : list block) : nmap value :=
  fold_left
    (fun m b =>
       fold_left
         (fun m1 i =>
            match i with
            | Let q A o args =>
                match sched_proven_pointer o args with
                | Some p => if once_has once q then nm_add q p m1 else m1
                | None => m1
                end
            | _ => m1
            end)
         (b_insts b) m)
    bs nm_empty.

(** Indexing every block label to its position in the function's block
    list allows the backward pass to distinguish forward edges from back
    edges in logarithmic time. *)
Fixpoint build_block_pos (bs : list block) (ix : nat) : nmap nat :=
  match bs with
  | [] => nm_empty
  | b :: rest => nm_add (b_label b) ix (build_block_pos rest (S ix))
  end.

(** Looking up the entry needs carried across one outgoing jump target
    keeps only plain edges to strictly later blocks; poll edges and back
    edges carry no needs. *)
Definition carried_edge (pos : nmap nat) (here : nat) (entries : nmap facts)
    (t : target) : facts :=
  match t with
  | Poll _ => []
  | To l =>
      match nm_find l pos, nm_find l entries with
      | Some there, Some need0 => if (here <? there)%nat then need0 else []
      | _, _ => []
      end
  end.

(** Stepping backward across one instruction clears all needs on a
    non-crossable instruction, otherwise kills the instruction's defined
    temporary and raises the needs of any raw heap access's exact bases. *)
Definition need_before (once : list (name * def)) (proven : nmap value)
    (i : inst) (after : facts) : facts :=
  if crossable i then
    let n1 := match sched_defines i with Some d => del d after | None => after end in
    match sched_heap_access i with
    | Some (q, x, off) =>
        match nm_find q proven with
        | Some p =>
            let size := fst (access_size_align x) in
            fold_left (raise_need once off size) (guard_chain once p) n1
        | None => n1
        end
    | None => n1
    end
  else [].

(** Computing the maximum of a non-empty list of integers returns `None`
    for an empty list. *)
Fixpoint max_z_list (xs : list Z) : option Z :=
  match xs with
  | [] => None
  | x :: rest =>
      match max_z_list rest with
      | Some y => Some (Z.max x y)
      | None => Some x
      end
  end.

(** ## Widening checks and repointing renewals

    Walking each block backward widens a heap `check` into `check_ahead`
    whenever its immediate access is crossable and some exact near base
    guarantees a strictly larger upper bound fitting within 31-bit check
    width. After widening, any-distance renewal turns covered later
    checks into `renew`, and a final pass repoints existing renewals
    whose source check became a renewal itself. *)

(** Attempting to widen one instruction replaces a heap `check` followed
    by a crossable access with `check_ahead` over the largest anticipated
    upper bound that fits within signed 32-bit check width. *)
Definition widened_inst (once : list (name * def)) (next : option facts)
    (acc : list inst) (i0 : inst) : inst :=
  match i0, next, acc with
  | Let q A (Check lo hi r al) [p], Some next_map, access :: _ =>
      if crossable access then
        let h1s :=
          flat_map
            (fun e =>
               match exact_base once e with
               | Some (b, k) =>
                   if near_offset k && near_offset (k + lo) then
                     match lookup b next_map with
                     | Some h => [h - k]
                     | None => []
                     end
                   else []
               | None => []
               end)
            (guard_chain once p) in
        match max_z_list h1s with
        | Some hi1 =>
            if (hi <? hi1) && (hi1 - lo <=? 2147483647) then
              Let q A (CheckAhead lo hi1 r al hi) [p]
            else i0
        | None => i0
        end
      else i0
  | _, _, _ => i0
  end.

(** Walking a reversed block instruction list widens qualifying checks
    using the need map immediately after their access while propagating
    backward needs to block entry. *)
Fixpoint need_walk (once : list (name * def)) (proven : nmap value)
    (rev_ins : list inst) (after : facts) (next : option facts)
    (acc : list inst) : facts * list inst :=
  match rev_ins with
  | [] => (after, acc)
  | i0 :: rev_rest =>
      let i := widened_inst once next acc i0 in
      let need := need_before once proven i0 after in
      need_walk once proven rev_rest need (Some after) (i :: acc)
  end.

(** Processing one block in reverse order computes its exit needs by
    meeting carried forward edges, widens its instructions with
    [need_walk], kills phi-defined bases, and records its entry needs. *)
Definition widened_block (once : list (name * def)) (proven : nmap value)
    (pos : nmap nat) (st : nmap facts * list block) (b : block)
  : nmap facts * list block :=
  let '(entries, done) := st in
  let here := match nm_find (b_label b) pos with Some ix => ix | None => 0%nat end in
  let carried := map (carried_edge pos here entries) (jump_targets (b_jump b)) in
  let exit_need := ahead_meet carried in
  let '(entry0, ins') := need_walk once proven (rev (b_insts b)) exit_need None [] in
  let entry := phis_end_needs (b_phis b) entry0 in
  (nm_add (b_label b) entry entries, mkBlock (b_label b) (b_phis b) ins' (b_jump b) :: done).

(** Checking whether a function contains at least one plain heap `check`
    skips functions that widening cannot change. *)
Definition has_heap_check (f : func) : bool :=
  existsb
    (fun b =>
       existsb (fun i => match i with Let _ A (Check _ _ _ _) _ => true | _ => false end)
               (b_insts b))
    (fn_blocks f).

(** Widening one core-subset function skips `c: setjmp` functions,
    functions with duplicate block labels, and functions without plain
    heap checks; otherwise it runs [widened_block] over reversed blocks. *)
Definition widened_func (f : func) : func :=
  if setjmp_func f || negb (no_dups (map b_label (fn_blocks f))) || negb (has_heap_check f)
  then f
  else
    let bs := fn_blocks f in
    let once := single_definitions_fast f in
    let proven := build_proven once bs in
    let pos := build_block_pos bs 0%nat in
    let '(_, bs') := fold_left (widened_block once proven pos) (rev bs) (nm_empty, []) in
    mkFunc (fn_name f) (fn_linkage f) (fn_ret f) (fn_params f) bs'.

(** Collecting pairs `(q, q1)` where a non-`renew` check proof `q` in
    `ins1` became a `renew` reading `q1` in `ins2` finds all moved
    renewal sources within one block pair. *)
Fixpoint moved_pairs_insts (ins1 ins2 : list inst) : list (name * name) :=
  match ins1, ins2 with
  | i1 :: r1, i2 :: r2 =>
      let here :=
        match i1, i2 with
        | Let q A o _, Let q' A (Renew _ _ _ _) [Tmp q1; _] =>
            match o with
            | Renew _ _ _ _ => []
            | _ => if name_eqb q q' then [(q, q1)] else []
            end
        | _, _ => []
        end in
      here ++ moved_pairs_insts r1 r2
  | _, _ => []
  end.

(** Collecting moved renewal sources across matching block lists scans
    each pair of blocks with [moved_pairs_insts]. *)
Fixpoint moved_pairs_blocks (bs1 bs2 : list block) : list (name * name) :=
  match bs1, bs2 with
  | b1 :: r1, b2 :: r2 => moved_pairs_insts (b_insts b1) (b_insts b2) ++ moved_pairs_blocks r1 r2
  | _, _ => []
  end.

(** Following a chain of moved renewal sources up to a step bound
    returns the surviving root proof temporary. *)
Fixpoint root_source (fuel : nat) (moved : nmap name) (s0 : name) : name :=
  match fuel with
  | O => s0
  | S f =>
      match nm_find s0 moved with
      | Some s1 => root_source f moved s1
      | None => s0
      end
  end.

(** Collecting surviving [renew_source] entries from `f2` into a [nmap]
    allows [repoint_covers] to verify repointed renewals in logarithmic
    time. *)
Definition build_repoint_sources (once : list (name * def)) (bs : list block)
  : nmap (name * Z * Z * Z) :=
  fold_left
    (fun m b =>
       fold_left
         (fun m1 i =>
            match renew_source once i with
            | Some (s, info) => nm_add s info m1
            | None => m1
            end)
         (b_insts b) m)
    bs nm_empty.

(** Checking [repoint_covers] verifies that surviving source `s` covers a
    `renew` of pointer `p` over `[lo, hi)` at alignment `al` via
    [pointer_distance]. *)
Definition repoint_covers (once : list (name * def)) (srcs : nmap (name * Z * Z * Z))
    (s : name) (p : value) (lo hi al : Z) : bool :=
  match nm_find s srcs with
  | Some (p1, lo1, hi1, al1) =>
      match pointer_distance once p (Tmp p1) with
      | Some d =>
          (lo1 <=? lo + d) && (hi + d <=? hi1) && (al1 mod al =? 0)
          && ((lo + d - lo1) mod al =? 0)
      | None => false
      end
  | None => false
  end.

(** Collecting every moved source `s0` for which some `renew` reading
    `s0` in `bs2` fails [repoint_covers] against its [root_source]
    identifies checks that must be restored from `f1`. *)
Definition find_bad_repoints (once : list (name * def)) (srcs : nmap (name * Z * Z * Z))
    (fuel : nat) (moved : nmap name) (bs2 : list block) : nmap unit :=
  fold_left
    (fun bad b =>
       fold_left
         (fun bad1 i =>
            match i with
            | Let _ A (Renew lo hi _ al) [Tmp s0; p] =>
                match nm_find s0 moved with
                | Some _ =>
                    let s := root_source fuel moved s0 in
                    if repoint_covers once srcs s p lo hi al then bad1
                    else nm_add s0 tt bad1
                | None => bad1
                end
            | _ => bad1
            end)
         (b_insts b) bad)
    bs2 nm_empty.

(** Repointing one instruction updates any `renew` proof source through
    [root_source] and leaves every other instruction unchanged. *)
Definition repointed_inst (fuel : nat) (moved : nmap name) (i : inst) : inst :=
  match i with
  | Let q A (Renew lo hi r al) [Tmp s0; p] =>
      Let q A (Renew lo hi r al) [Tmp (root_source fuel moved s0); p]
  | _ => i
  end.

(** Rewriting one block's instructions restores any moved check marked in
    `bad` back to its `f1` instruction and repoints all remaining
    renewals through `moved`. *)
Fixpoint repointed_or_restored_insts (bad : nmap unit) (fuel : nat) (moved : nmap name)
    (ins1 ins2 : list inst) : list inst :=
  match ins1, ins2 with
  | i1 :: r1, i2 :: r2 =>
      let i' :=
        match i1, i2 with
        | Let q1 A o1 _, Let q2 A (Renew _ _ _ _) _ =>
            match o1 with
            | Renew _ _ _ _ => repointed_inst fuel moved i2
            | _ =>
                if name_eqb q1 q2 && nm_mem q2 bad then i1
                else repointed_inst fuel moved i2
            end
        | _, _ => repointed_inst fuel moved i2
        end in
      i' :: repointed_or_restored_insts bad fuel moved r1 r2
  | _, _ => map (repointed_inst fuel moved) ins2
  end.

(** Applying [repointed_or_restored_insts] across matching block lists
    restores un-repointable checks and repoints remaining renewals. *)
Fixpoint repointed_or_restored_blocks (bad : nmap unit) (fuel : nat) (moved : nmap name)
    (bs1 bs2 : list block) : list block :=
  match bs1, bs2 with
  | b1 :: r1, b2 :: r2 =>
      mkBlock (b_label b2) (b_phis b2)
              (repointed_or_restored_insts bad fuel moved (b_insts b1) (b_insts b2))
              (b_jump b2)
      :: repointed_or_restored_blocks bad fuel moved r1 r2
  | _, _ =>
      map (fun b =>
             mkBlock (b_label b) (b_phis b)
                     (map (repointed_inst fuel moved) (b_insts b))
                     (b_jump b))
          bs2
  end.

(** Repointing all `renew` instructions in a function whose source check
    became a renewal during the renewal step restores any check whose
    readers cannot prove coverage against its root source. *)
Definition repointed_func (f1 f2 : func) : func :=
  let pairs0 := moved_pairs_blocks (fn_blocks f1) (fn_blocks f2) in
  match pairs0 with
  | [] => f2
  | _ =>
      let pairs :=
        Order.msort
          (fun a b => thenc (term_compare (fst a) (fst b)) (term_compare (snd a) (snd b)))
          pairs0 in
      let moved0 := fold_left (fun m qq => nm_add (fst qq) (snd qq) m) pairs nm_empty in
      let fuel := S (length pairs) in
      let once := single_definitions_fast f2 in
      let srcs := build_repoint_sources once (fn_blocks f2) in
      let bad := find_bad_repoints once srcs fuel moved0 (fn_blocks f2) in
      let kept := filter (fun qq => negb (nm_mem (fst qq) bad)) pairs in
      let moved := fold_left (fun m qq => nm_add (fst qq) (snd qq) m) kept nm_empty in
      mkFunc (fn_name f2) (fn_linkage f2) (fn_ret f2) (fn_params f2)
             (repointed_or_restored_blocks bad fuel moved (fn_blocks f1) (fn_blocks f2))
  end.

(** Running the full scheduled-checks pass on one core-subset function
    widens checks with [widened_func], runs any-distance renewal, and
    repoints moved renewal sources with [repointed_func]. *)
Definition schedule_checks_func (f0 : func) : func :=
  let f1 := widened_func f0 in
  let f2 := CheckRenew.renew_checks_func CheckRenew.RNAny f1 in
  repointed_func f1 f2.

(** Rewriting one module item transforms core-subset functions and leaves
    data, aliases, and outside-subset functions untouched. *)
Definition schedule_checks_item (it : item) : item :=
  match it with
  | IFunc f => IFunc (schedule_checks_func f)
  | _ => it
  end.

(** Rewriting a whole typed checked module applies [schedule_checks_item]
    to every item in order. *)
Definition schedule_checks_module (md : module) : module :=
  map schedule_checks_item md.

(** Decoding a ground module term, applying [schedule_checks_module], and
    re-encoding it provides the term-level entry point compared against
    `schedule.pl`. *)
Definition schedule_checks_term (m : term) : option term :=
  match decode_module m with
  | Some md => Some (enc_module (schedule_checks_module md))
  | None => None
  end.

(** ## Structural refinement check

    The companion check `schedule_refines` confirms that a module changed
    only by widening heap checks into `check_ahead` with strictly larger
    upper bounds, replacing heap checks with `renew` of at least the same
    range, or repointing an existing `renew`'s proof source. *)

(** Checking one original instruction against its scheduled counterpart
    mirrors `schedule.pl`'s `inst_refines/2`. *)
Definition schedule_refines_inst_b (i0 i1 : inst) : bool :=
  term_eqb (enc_inst i0) (enc_inst i1) ||
  match i0, i1 with
  | Let q A (Check lo hi r al) [p], Let q' A (CheckAhead lo' hi1 r' al' ahi) [p'] =>
      name_eqb q q' && (lo =? lo') && (hi =? ahi) && (hi <? hi1)
      && rights_eqb r r' && (al =? al') && value_eqb p p'
  | Let q A (Check lo hi r al) [p], Let q' A (Renew lo' hi1 r' al') [Tmp _; p'] =>
      name_eqb q q' && (lo =? lo') && (hi <=? hi1)
      && rights_eqb r r' && (al =? al') && value_eqb p p'
  | Let q A (Renew lo hi r al) [Tmp _; p], Let q' A (Renew lo' hi' r' al') [Tmp _; p'] =>
      name_eqb q q' && (lo =? lo') && (hi =? hi')
      && rights_eqb r r' && (al =? al') && value_eqb p p'
  | _, _ => false
  end.

(** Checking one block pair verifies matching labels, phis, jumps, and
    pairwise instruction refinement. *)
Definition schedule_refines_block_b (b0 b1 : block) : bool :=
  name_eqb (b_label b0) (b_label b1)
  && forall2b (fun x y => term_eqb (enc_phi x) (enc_phi y)) (b_phis b0) (b_phis b1)
  && forall2b schedule_refines_inst_b (b_insts b0) (b_insts b1)
  && term_eqb (enc_jump (b_jump b0)) (enc_jump (b_jump b1)).

(** Checking one function pair verifies matching headers and pairwise
    block refinement. *)
Definition schedule_refines_func_b (f0 f1 : func) : bool :=
  name_eqb (fn_name f0) (fn_name f1)
  && term_eqb (fn_linkage f0) (fn_linkage f1)
  && term_eqb (eret (fn_ret f0)) (eret (fn_ret f1))
  && forall2b (fun x y => class_eqb (fst x) (fst y) && name_eqb (snd x) (snd y))
              (fn_params f0) (fn_params f1)
  && forall2b schedule_refines_block_b (fn_blocks f0) (fn_blocks f1).

(** Checking one module item pair runs [schedule_refines_func_b] on
    core-subset functions and exact term equality on all other items. *)
Definition schedule_refines_item_b (it0 it1 : item) : bool :=
  match it0, it1 with
  | IFunc f0, IFunc f1 => schedule_refines_func_b f0 f1
  | _, _ => term_eqb (enc_item it0) (enc_item it1)
  end.

(** Checking two whole modules verifies pairwise item refinement across
    the entire module. *)
Definition schedule_refines_module_b (md0 md1 : module) : bool :=
  forall2b schedule_refines_item_b md0 md1.

(** Decoding two ground module terms and running
    [schedule_refines_module_b] matches `schedule_refines/2`. *)
Definition schedule_refines_term (m0 m1 : term) : bool :=
  match decode_module m0, decode_module m1 with
  | Some md0, Some md1 => schedule_refines_module_b md0 md1
  | _, _ => false
  end.

(** ## Concrete example

    A diamond that reads field 0 before branching and field 8 on both
    arms exercises both widening and any-distance renewal. Because every
    path through the branch reaches byte 16 of `%"p"`, the entry check
    widens to `CheckAhead 0 16 Read 1 8` and both arms' field-8 checks
    become `Renew` instructions from `%"q0"`. *)

Import IRNotation.
Local Open Scope string_scope.

(** Input function before check scheduling: entry checks `[0, 8)` of
    `%"p"`, and both branch arms check `[0, 8)` of `%"p" + 8`. *)
Definition example_schedule_input : func :=
  ir_fn{ "export" "sched_diamond"(P %"p", W %"c") -> (RClass L) {
    @"entry":
      %"q0" : A = (Check 0 8 Read 1) %"p";
      %"v0" : L = (RawLoad LdL 0) %"q0"
      => br %"c" ? "arm1" : "arm2";
    @"arm1":
      %"p1" = %"p" +p #8;
      %"q1" : A = (Check 0 8 Read 1) %"p1";
      %"v1" : L = (RawLoad LdL 0) %"q1"
      => ret %"v1";
    @"arm2":
      %"p2" = %"p" +p #8;
      %"q2" : A = (Check 0 8 Read 1) %"p2";
      %"v2" : L = (RawLoad LdL 0) %"q2"
      => ret %"v2"
  } }.

(** Expected output after [schedule_checks_func]: entry widens `%"q0"`
    to `[0, 16)` with own range `8`, and both arms renew from `%"q0"`. *)
Definition example_schedule_output : func :=
  ir_fn{ "export" "sched_diamond"(P %"p", W %"c") -> (RClass L) {
    @"entry":
      %"q0" : A = (CheckAhead 0 16 Read 1 8) %"p";
      %"v0" : L = (RawLoad LdL 0) %"q0"
      => br %"c" ? "arm1" : "arm2";
    @"arm1":
      %"p1" = %"p" +p #8;
      %"q1" : A = (Renew 0 8 Read 1) %"q0", %"p1";
      %"v1" : L = (RawLoad LdL 0) %"q1"
      => ret %"v1";
    @"arm2":
      %"p2" = %"p" +p #8;
      %"q2" : A = (Renew 0 8 Read 1) %"q0", %"p2";
      %"v2" : L = (RawLoad LdL 0) %"q2"
      => ret %"v2"
  } }.

(** Computing [schedule_checks_func] on [example_schedule_input]
    reproduces [example_schedule_output], passes refinement, and
    preserves module validity. *)
Example example_schedule_checks :
  schedule_checks_func example_schedule_input = example_schedule_output /\
  schedule_refines_module_b [IFunc example_schedule_input] [IFunc example_schedule_output] = true /\
  Validate.valid [IFunc example_schedule_input] = Some true /\
  Validate.valid [IFunc example_schedule_output] = Some true.
Proof. repeat split; vm_compute; reflexivity. Qed.
