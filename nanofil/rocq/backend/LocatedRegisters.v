(** The register allocator preserves the value in the primary home of
    each live [[temporary]]. We instantiate its trace proof with the
    cells of the located program. A pointer also needs a separate proof
    for the slot that holds its [[capability]]. *)

From Stdlib Require Import List.
From Nanofil Require Import Maps.
From Backend Require Import Regs RegsProof Located.
Import ListNotations.

Theorem valid_alloc_cells :
  forall cmap param_tids rbs rm slot_of (tr : list (@cfg_edge_step Located.cell)) exit_ies,
  rblocks_wf rbs ->
  valid_alloc cmap param_tids rbs rm = true ->
  cfg_trace_valid rbs O tr exit_ies ->
  cfg_trace_slot_ok rm slot_of rbs O tr ->
  (forall t, zmap_find_nat t rm = None -> In t (cfg_trace_need rbs O tr) -> In t param_tids) ->
  no_dup_hregs rm (nset_of_list (filter_keep_acc (Some (rm_dom_map rm)) param_tids [])) = true /\
  (forall t, In t (cfg_trace_need rbs O tr) -> In t param_tids) /\
  (forall tenv0 ms0,
     state_agrees rm slot_of param_tids tenv0 ms0 ->
     cfg_trace_agrees rm slot_of rbs O tr exit_ies tenv0 ms0).
Proof. exact (@valid_alloc_sound Located.cell). Qed.
