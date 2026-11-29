(** When a loop indexes through a pointer whose capability [[lower]] comes
    from a loop-invariant base object at an arbitrary runtime address, a
    constant-span range guard cannot predict every offset the loop will
    touch. Instead, the compiler can hoist a single `limit` instruction
    before the loop that captures the base object's upper bound for a
    given access size, and replace each zero-based heap check in the loop
    with `check_limit` testing only the address against that hoisted
    limit.

    This module ports the hoisted-bounds pass from `check_reuse.pl` onto
    the typed checked-IR syntax of [Syntax](Syntax.v). It reuses the
    natural-loop discovery, dominating placement, and fresh-name helpers
    from [CheckGuard](CheckGuard.v), appends one fresh `limit.k`
    instruction per `(place, base, size)` group, and rewrites the covered
    loop checks in place into `check_limit`. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast Transport.
From Nanofil Require IRNotation.
From Backend Require Import Order IrTerm Nfb CheckReuse CheckRenew CheckGuard.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Lower chains and hoist candidates

    A `check_limit` instruction only requires the checked pointer to carry
    the capability [[lower]] of its loop-invariant base through
    single-definition [[flight|flights]], regardless of how those flights
    compute the address. This section walks lower-donor chains and
    collects eligible zero-based checks inside natural loops. *)

(** Walking single-definition [[flight]] lower donors with [lower_names]
    produces the zero-interval chain consumed by [guard_base]. *)
Fixpoint lower_names (once : list (name * def)) (fuel : nat) (p : value)
  : list (value * (Z * Z)) :=
  (p, (0, 0)) ::
  match fuel, p with
  | S f, Tmp x =>
      match lookup x once with
      | Some (DInst (Flight _ _ _ (LowerOf d))) => lower_names once f d
      | _ => []
      end
  | _, _ => []
  end.

(** A [hoist_cand] records one hoistable zero-based heap check inside a
    loop: the enclosing loop header's immediate dominator, the
    loop-invariant lower-donor base temporary, the check's byte size, and
    the check's block label and instruction index. *)
Record hoist_cand : Type := mkHoistCand {
  hc_ih : name;
  hc_base : name;
  hc_size : Z;
  hc_label : name;
  hc_idx : Z
}.

(** Scanning one loop block's instructions collects every zero-based heap
    check followed by a renewable access whose size fits a `limit`
    instruction and whose pointer reaches a loop-invariant base via
    [lower_chain], advancing by two on a match to skip the access. *)
Fixpoint hoist_candidates_insts (once : list (name * def)) (def_blocks : nmap name)
    (doms : nmap (Z * Z)) (outward : list loop_info) (l : name) (idx : Z)
    (ins : list inst) : list hoist_cand :=
  match ins with
  | [] => []
  | i :: tail =>
      match i, tail with
      | Let q A (Check 0 size _ _) [p], access :: rest =>
          if (0 <? size) && (size <=? 2 ^ 31 - 1) && renewable_access access q then
            let chain := lower_names once 65 p in
            match first_some
                    (fun lp =>
                       match guard_base chain once def_blocks (li_body lp) doms (li_idom lp) with
                       | Some (b, _, _) =>
                           if lower_chain once 64 p (Tmp b) then Some (li_idom lp, b) else None
                       | None => None
                       end)
                    outward with
            | Some (ih, b) =>
                mkHoistCand ih b size l idx
                :: hoist_candidates_insts once def_blocks doms outward l (idx + 2) rest
            | None =>
                hoist_candidates_insts once def_blocks doms outward l (idx + 1) tail
            end
          else hoist_candidates_insts once def_blocks doms outward l (idx + 1) tail
      | _, _ => hoist_candidates_insts once def_blocks doms outward l (idx + 1) tail
      end
  end.

(** ## Limit allocation and rewriting

    Each distinct `(place, base, size)` key receives one fresh `limit.k`
    temporary appended to the end of its dominating placement block, and
    every candidate check mapped to that key is rewritten in place into a
    `check_limit` reading that temporary. *)

(** A [limit_desc] describes one emitted `limit` instruction: its fresh
    temporary name, its placement block, its base pointer temporary, and
    its byte size. *)
Record limit_desc : Type := mkLimitDesc {
  ld_name : name;
  ld_place : name;
  ld_base : name;
  ld_size : Z
}.

(** Allocating fresh `limit.k` names for every sorted `(place, base,
    size)` key tracks newly allocated names in `names` so every generated
    limit temporary is distinct from all existing temporaries and from
    every other generated limit. *)
Fixpoint alloc_limits (names : nmap unit) (fuel : nat) (k : nat)
    (keys : list (name * name * Z)) : option (list limit_desc) :=
  match keys with
  | [] => Some []
  | (x, b, sz) :: rest =>
      match fresh_prefixed_name "limit."%string names fuel k with
      | None => None
      | Some (uname, k1) =>
          match alloc_limits (nm_add uname tt names) (S fuel) k1 rest with
          | None => None
          | Some us => Some (mkLimitDesc uname x b sz :: us)
          end
      end
  end.

(** Appending one `limit` instruction to the end of its placement block
    leaves all existing instruction indices unchanged. *)
Fixpoint append_limit_blocks (u : limit_desc) (bs : list block) : list block :=
  match bs with
  | [] => []
  | b :: rest =>
      if name_eqb (b_label b) (ld_place u) then
        mkBlock (b_label b) (b_phis b)
                (b_insts b ++ [Let (ld_name u) L (Limit (ld_size u)) [Tmp (ld_base u)]])
                (b_jump b)
        :: rest
      else b :: append_limit_blocks u rest
  end.

(** Rewriting one block's instructions replaces each site recorded in
    `sites` from `Check` to `CheckLimit` reading its assigned limit. *)
Fixpoint limited_insts (sites : nmap name) (l : name) (idx : Z) (ins : list inst) : list inst :=
  match ins with
  | [] => []
  | i :: rest =>
      let i' :=
        match nm_find (site_key l idx) sites, i with
        | Some u, Let q A (Check lo hi r al) [p] =>
            Let q A (CheckLimit lo hi r al) [p; Tmp u]
        | _, _ => i
        end in
      i' :: limited_insts sites l (idx + 1) rest
  end.

(** Rewriting one core-subset function with [hoist_checks_func] skips
    `c: setjmp` functions, functions with duplicate block labels, and
    loop-free functions; otherwise it computes shared placements with
    [guard_places], appends fresh `limit` instructions, and rewrites
    covered checks in place to `check_limit`. *)
Definition hoist_checks_func (f : func) : func :=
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
                             hoist_candidates_insts once def_blocks doms outward (b_label b) 0
                                                    (b_insts b)
                         | None => []
                         end)
                      (fn_blocks f) in
                  match cs with
                  | [] => f
                  | _ =>
                      let fuel_dom := S (length (cfg_rpo g)) in
                      let reqs :=
                        map (fun c => mkPlaceReq (hc_base c) (TInt (hc_size c)) (hc_ih c)) cs in
                      let places :=
                        guard_places (cfg_entry g) fuel_dom def_blocks loop_of idom doms reqs in
                      let keys0 :=
                        flat_map
                          (fun c =>
                             match nm_find (place_key (hc_base c) (TInt (hc_size c)) (hc_ih c))
                                           places with
                             | Some x => [(x, hc_base c, hc_size c)]
                             | None => []
                             end)
                          cs in
                      let key_cmp :=
                        fun (a b : name * name * Z) =>
                          let '(x1, b1, s1) := a in
                          let '(x2, b2, s2) := b in
                          thenc (term_compare x1 x2)
                            (thenc (term_compare (enc_value (Tmp b1)) (enc_value (Tmp b2)))
                              (Z.compare s1 s2)) in
                      let keys := Order.sort key_cmp keys0 in
                      let names_list := all_func_names f in
                      let names := all_func_names_set f in
                      match alloc_limits names (S (length names_list)) 0%nat keys with
                      | None => f
                      | Some limits =>
                          let bs1 :=
                            fold_left (fun bs u => append_limit_blocks u bs) limits (fn_blocks f) in
                          let sites :=
                            fold_left
                              (fun m c =>
                                 match nm_find (place_key (hc_base c) (TInt (hc_size c)) (hc_ih c))
                                               places with
                                 | Some x =>
                                     match first_some
                                             (fun u =>
                                                if name_eqb (ld_place u) x
                                                   && name_eqb (ld_base u) (hc_base c)
                                                   && (ld_size u =? hc_size c)
                                                then Some (ld_name u) else None)
                                             limits with
                                     | Some un => nm_add (site_key (hc_label c) (hc_idx c)) un m
                                     | None => m
                                     end
                                 | None => m
                                 end)
                              cs nm_empty in
                          let bs2 :=
                            map (fun b =>
                                   mkBlock (b_label b) (b_phis b)
                                           (limited_insts sites (b_label b) 0 (b_insts b))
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
Definition hoist_checks_item (it : item) : item :=
  match it with
  | IFunc f => IFunc (hoist_checks_func f)
  | _ => it
  end.

(** Rewriting a whole typed checked module applies [hoist_checks_item] to
    every item in order. *)
Definition hoist_checks_module (md : module) : module :=
  map hoist_checks_item md.

(** Decoding a ground module term, applying [hoist_checks_module], and
    re-encoding it provides the term-level entry point compared against
    `check_reuse.pl`. *)
Definition hoist_checks_term (m : term) : option term :=
  match decode_module m with
  | Some md => Some (enc_module (hoist_checks_module md))
  | None => None
  end.

(** ## Structural refinement check

    The companion check `hoist_refines` confirms that a module changed
    only by appending fresh `limit` instructions to block ends and
    replacing existing heap checks in place with `check_limit`
    instructions reading those fresh limits. *)

(** Checking one original instruction against its transformed counterpart
    accepts identical instructions or `Check` replaced in place by
    `CheckLimit` with the same proof name, bounds, rights, alignment, and
    pointer. *)
Definition hoist_refines_inst_b (i0 i1 : inst) : bool :=
  term_eqb (enc_inst i0) (enc_inst i1) ||
  match i0, i1 with
  | Let q A (Check lo hi r al) [p], Let q' A (CheckLimit lo' hi' r' al') [p'; Tmp _] =>
      name_eqb q q' && (lo =? lo') && (hi =? hi') && rights_eqb r r'
      && (al =? al') && value_eqb p p'
  | _, _ => false
  end.

(** Extracting the fresh limit temporary names from the trailing
    instructions appended to a block fails if any trailing instruction is
    not a `limit` of class `L`. *)
Fixpoint trailing_limits (extra : list inst) : option (list name) :=
  match extra with
  | [] => Some []
  | Let u L (Limit _) [_] :: rest =>
      match trailing_limits rest with
      | Some us => Some (u :: us)
      | None => None
      end
  | _ => None
  end.

(** Checking one block pair verifies matching headers, pairwise
    instruction refinement on the original prefix, and returns the list of
    trailing limit names appended to the block. *)
Definition hoist_refines_block_b (b0 b1 : block) : option (list name) :=
  if negb (name_eqb (b_label b0) (b_label b1)
           && forall2b (fun x y => term_eqb (enc_phi x) (enc_phi y)) (b_phis b0) (b_phis b1)
           && term_eqb (enc_jump (b_jump b0)) (enc_jump (b_jump b1)))
  then None
  else
    match split_at (length (b_insts b0)) (b_insts b1) with
    | Some (pre, extra) =>
        if forall2b hoist_refines_inst_b (b_insts b0) pre
        then trailing_limits extra
        else None
    | None => None
    end.

(** Verifying that every newly introduced `CheckLimit` reads one of the
    allocated fresh limit names in `uset` mirrors `limit_reads_from/3`. *)
Fixpoint limit_reads_ok_insts (uset : nmap unit) (ins0 ins1 : list inst) : bool :=
  match ins0, ins1 with
  | [], _ => true
  | i0 :: rest0, i1 :: rest1 =>
      let ok :=
        match i0, i1 with
        | Let _ A (Check _ _ _ _) _, Let _ A (CheckLimit _ _ _ _) [_; Tmp u] =>
            nm_mem u uset
        | _, _ => true
        end in
      ok && limit_reads_ok_insts uset rest0 rest1
  | _ :: _, [] => false
  end.

(** Executable item refinement checks function headers, block-level limit
    refinement, pairwise distinctness and freshness of all appended limit
    names, and that every introduced `CheckLimit` reads one of those
    limits. *)
Definition hoist_refines_item_b (it0 it1 : item) : bool :=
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
              match hoist_refines_block_b b0 b1, collect r0 r1 with
              | Some us0, Some us1 => Some (us0 ++ us1)
              | _, _ => None
              end
          | _, _ => None
          end in
        match collect (fn_blocks f0) (fn_blocks f1) with
        | None => false
        | Some us =>
            let existing := all_func_names_set f0 in
            let uset := fold_left (fun m u => nm_add u tt m) us nm_empty in
            no_dups us
            && forallb (fun u => negb (nm_mem u existing)) us
            && forall2b (fun b0 b1 => limit_reads_ok_insts uset (b_insts b0) (b_insts b1))
                        (fn_blocks f0) (fn_blocks f1)
        end
  | _, _ => term_eqb (enc_item it0) (enc_item it1)
  end.

(** Executable module refinement mirrors `check_reuse.pl`'s
    `hoist_refines/2`. *)
Definition hoist_refines_module_b (md0 md1 : module) : bool :=
  forall2b hoist_refines_item_b md0 md1.

(** Executable term-level refinement decodes both modules and runs
    [hoist_refines_module_b]. *)
Definition hoist_refines_term (m0 m1 : term) : bool :=
  match decode_module m0, decode_module m1 with
  | Some md0, Some md1 => hoist_refines_module_b md0 md1
  | _, _ => false
  end.

(** ## Examples

    A concrete checked loop indexes `%"p"` by an unbounded loop induction
    variable `%"off"`, so [hoist_checks_func] hoists a single 4-byte
    `limit` of `%"p"` into the entry block and replaces the loop's full
    heap check with `check_limit`. *)

Import IRNotation.
Local Open Scope string_scope.

(** In [example_hoist_input], the loop advances byte offset `%"off"` by
    four on each iteration and reads a 32-bit word from `%"p" + %"off"`. *)
Definition example_hoist_input : func :=
  ir_fn{ "export" "hoist_loop"(P %"p", L %"n") -> (RClass W) {
    @"entry":
      => goto "loop";
    @"loop" [ %"off" : L = phi("entry" => #0, "loop" => %"off1");
              %"acc" : W = phi("entry" => #0, "loop" => %"acc1") ]:
      %"q" = %"p" +p %"off";
      %"c0" : A = (Check 0 4 Read 1) %"q";
      %"v" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
      %"acc1" : W = Add %"acc", %"v";
      %"off1" : L = Add %"off", #4;
      %"go" : W = (Cmp Slt L) %"off1", %"n"
      => br %"go" ? poll "loop" : "exit";
    @"exit":
      => ret %"acc1"
  } }.

(** Running [hoist_checks_func] appends `%"limit.0" = Limit 4 %"p"` to
    `@"entry"` and rewrites `%"c0"` into `CheckLimit 0 4 Read 1 %"q",
    %"limit.0"`. *)
Definition example_hoist_output : func :=
  ir_fn{ "export" "hoist_loop"(P %"p", L %"n") -> (RClass W) {
    @"entry":
      %"limit.0" : L = (Limit 4) %"p"
      => goto "loop";
    @"loop" [ %"off" : L = phi("entry" => #0, "loop" => %"off1");
              %"acc" : W = phi("entry" => #0, "loop" => %"acc1") ]:
      %"q" = %"p" +p %"off";
      %"c0" : A = (CheckLimit 0 4 Read 1) %"q", %"limit.0";
      %"v" : W = (RawLoad (LdNarrow Sw) 0) %"c0";
      %"acc1" : W = Add %"acc", %"v";
      %"off1" : L = Add %"off", #4;
      %"go" : W = (Cmp Slt L) %"off1", %"n"
      => br %"go" ? poll "loop" : "exit";
    @"exit":
      => ret %"acc1"
  } }.

(** The hoisted-bounds pass transforms [example_hoist_input] into
    [example_hoist_output], passes [hoist_refines_module_b], and preserves
    [Validate.valid]. *)
Example example_hoist_checks :
  hoist_checks_func example_hoist_input = example_hoist_output /\
  hoist_refines_module_b [IFunc example_hoist_input] [IFunc example_hoist_output] = true /\
  Validate.valid [IFunc example_hoist_input] = Some true /\
  Validate.valid [IFunc example_hoist_output] = Some true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
