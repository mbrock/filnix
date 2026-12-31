(** An adapter may need stack space to promote arguments before the
    callee reserves its frame. We check both costs against the same
    allowance. A short packet cannot reach the callee. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Layout Regs Amd64Machine Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge Amd64StaticUsesLines Amd64Flow.
From Backend Require SelectHomes SelectVariadicDepth BufferedOrigin FromMiss GenericMiss ImageViews SelectStack.
Local Open Scope Z_scope.
Definition fits md f args := let sy := Abi.module_symbols md in
  if Nat.ltb (List.length args) (List.length (fn_params f)) then true else
  match Abi.lower_function sy f with
  | Some pl => match allocated_context sy f pl with
    | Some rc => SelectVariadicDepth.promotion_depth args + stack_bytes (SelectHomes.stack_words f) +
      Z.max 0 (SelectRep.depth rc) <=? stack_slack
    | None => false end
  | None => false end.
Lemma missed {count extra} files locate relocate (V : @ImageViews.views count) L i p u j q D o how d inner site cfg F ys :
  let W := ImageViews.active_world V j d in let md := program (files j) in
  let child := BufferedOrigin.with_arguments inner ys in
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D o how d inner site cfg F ->
  BufferedOrigin.packet_entry W md child site (call_arguments inner) ->
  fits md (call_function inner) (site_args site) = true -> BufferedOrigin.room md child.
Proof.
  intros W md child (_ & _ & _ & (_ & Low & _) & _ & xs & g & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Child & _ & _ & _ & (_ & Floor & _) & _ & Bound)
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & words & K & ro & fr & (_ & Enough & _) & _ & (Base & Sep & _) & _) Fit pl rc Plan Context.
  unfold fits in Fit.
  destruct (Nat.ltb_spec (List.length (site_args site)) (List.length (fn_params (call_function inner)))) as [Short|Long].
  { exact (False_rect _ (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Short Enough))). }
  change (Abi.lower_function (Abi.module_symbols md) (call_function inner) = Some pl) in Plan.
  change (allocated_context (Abi.module_symbols md) (call_function inner) pl = Some rc) in Context.
  rewrite Plan,Context in Fit. apply Z.leb_le in Fit.
  subst inner. set (k := Amd64File.address_of (addr (files i)) (S p)).
  set (s := push_address u k).
  pose proof (proj2 (FromMiss.pushed u k Low Floor Sep)) as Eq.
  change (0 <= limit s - stack_slack) in Base.
  change (limit u <= stack s - 24 + SelectVariadicDepth.promotion_depth (site_args site)) in Bound.
  change (limit s = limit u) in Eq.
  change (Z.max (limit s - stack_slack) (SelectRep.depth rc) + 24 + stack_bytes (SelectHomes.stack_words g) <= stack s).
  cbn [call_function] in Fit. lia.
Qed.
