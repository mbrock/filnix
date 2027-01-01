(** Dispatch has one fast return address. The generic path can call
    a runtime helper to report a short result, but that helper never
    suspends the caller at another compiled function. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Asm Text Plan Abi Layout EmitInst Emit Regs Fuse Amd64StaticUsesLines
  Amd64Survives Amd64Compiled SelectDriver SelectImportLane SelectReservation SelectMixedSend
  SelectIndirectSetup SelectFastWindow SelectDynamicForm.
From Backend Require SelectExternal SelectResult SelectCall SelectMixedCaller SelectVariadicDepth
  SelectFastSetup SelectFastGuard SelectGenericSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Definition quiet allow := forallb (uninterrupted allow).

Local Lemma load_ok allow rc v k r : quiet allow (rload rc v k r) = true.
Proof.
  unfold rload. destruct v; try reflexivity; destruct (class_half k) as [half|]; try reflexivity.
  - destruct (nm_find _ _); [reflexivity|]. unfold with_slot. destruct (slot _ _); reflexivity.
  - unfold load_const_reg. destruct half; [reflexivity|].
    repeat match goal with |- context [if ?a && ?b then _ else _] => destruct (a && b) end; reflexivity.
Qed.

Local Lemma lower_ok allow rc v r : quiet allow (rlower_load rc v r) = true.
Proof. destruct v; try reflexivity. unfold rlower_load,lower_load,slot_load,with_slot. destruct (slot _ _); reflexivity. Qed.

Local Lemma store_ok allow rc r k : quiet allow (rstore_key rc r k) = true.
Proof.
  destruct k; cbn [rstore_key]; try (destruct (nm_find _ _); [reflexivity|]);
    unfold slot_store,with_slot; destruct (slot _ _); reflexivity.
Qed.

Local Lemma moves allow rc ws ls j :
  quiet allow (emit_args stack_lines (Caller rc) j ws ls) = true /\
  quiet allow (emit_args register_lines (Caller rc) j ws ls) = true.
Proof.
  assert (Load : forall src r, quiet allow (rword_reg_load rc src r) = true).
  { intros src r. destruct src; try reflexivity; try apply load_ok; apply lower_ok. }
  unfold quiet in *. revert ls j. induction ws as [|[k s] ws IH]; intros [|l ls] j; try (now split).
  destruct (IH ls (j+1)) as [Stack Reg]. cbn [emit_args]. rewrite !forallb_app,Stack,Reg,!andb_true_r.
  destruct l; cbn [stack_lines register_lines load]; rewrite ?forallb_app,?Load; split; try reflexivity; now destruct k.
Qed.

Local Lemma returns allow rc out : quiet allow (rfast_result rc Registers (channels_of out)) = true.
Proof.
  pose proof (store_ok allow rc) as Store. unfold quiet in *.
  destruct out as [[[n|]|n]|[|] n|n m]; cbn [channels_of SelectResult.result_slots SelectCall.channel
    SelectResult.pointer_channel rfast_result rreg_slot_stores_acc]; unfold rev';
    rewrite ?rev_append_rev,?app_nil_r,?rev_app_distr,?rev_involutive,?forallb_app,?Store; try reflexivity.
Qed.

Lemma resume rc b idx p sig ws out :
  single_resume (prefix rc b idx p sig ++ fast_send rc ws)
    (release (reservation ws) ++ rfast_result rc Registers (channels_of out)) = true.
Proof.
  set (allow := fun _ : string => false).
  assert (Reverse : forall ls, forallb (uninterrupted allow) (rev ls) = forallb (uninterrupted allow) ls).
  { intro ls. apply Bool.eq_true_iff_eq. rewrite !forallb_forall. now setoid_rewrite <- in_rev at 1. }
  assert (Before : quiet allow (prefix rc b idx p sig) = true).
  { unfold quiet,prefix,SelectFastSetup.guard_lines,rflight_load. rewrite !forallb_app.
    pose proof (load_ok allow rc (Tmp p) L "a") as Load. pose proof (lower_ok allow rc (Tmp p) "rcx") as Lower.
    unfold quiet in Load,Lower. rewrite Load,Lower.
    unfold slot_store,with_slot. destruct (slot _ _); reflexivity. }
  assert (Setup : quiet allow (SelectMixedCaller.setup rc ws) = true).
  { unfold quiet,SelectMixedCaller.setup. rewrite !forallb_app. destruct (moves allow rc ws (SelectMixedWire.locations ws) 0) as [S R].
    unfold quiet in S,R. rewrite S,R. unfold reserve. destruct (_ >? _); reflexivity. }
  unfold single_resume,fast_send,entry_call. rewrite !rev_app_distr. cbn [rev app].
  pose proof (returns allow rc out) as Result. unfold quiet in Setup,Before,Result.
  fold allow. rewrite !forallb_app, !Reverse,Setup,Before,Result.
  unfold slot_load,with_slot,release. destruct (slot _ KThread),(slot _ KAux),(_ >? _); reflexivity.
Qed.

Lemma short_resume rc b idx p sig args dst : (List.length (fast_args args) <= 4)%nat ->
  single_resume (invoke rc b idx p sig args) (rfast_result rc Registers (SelectResult.result_slots dst)) = true.
Proof.
  intro Short. pose proof (resume rc b idx p sig (fast_args args) (General dst)) as R.
  assert (Zero : reservation (fast_args args) = 0).
  { unfold reservation,typed_locations. pose proof (SelectVariadicDepth.spill_bound (map word_class (fast_args args))
      (form_short_regs Registers) 0 0 4 ltac:(reflexivity) ltac:(cbn; lia)) as Bound.
    rewrite length_map in Bound. set (top := snd (fst (bank_locations _ _ _ _))) in *.
    assert (top = 0) as E by lia. now rewrite E. }
  unfold invoke. rewrite split_send,Zero. change (release 0) with (@nil line). rewrite app_nil_r. now rewrite Zero in R.
Qed.

Local Lemma arguments rc cells : quiet SelectExternal.runtime_name (flat_map (rgeneric_call_arg rc) cells) = true.
Proof.
  pose proof (load_ok SelectExternal.runtime_name rc) as Load.
  pose proof (lower_ok SelectExternal.runtime_name rc) as Lower. unfold quiet in *.
  induction cells as [|[i k [v|s] low] cells IH]; [reflexivity| |now cbn [flat_map rgeneric_call_arg]; rewrite forallb_app,IH].
  cbn [flat_map rgeneric_call_arg]. rewrite !forallb_app,IH,Load. unfold cell_stores,slot_load,with_slot.
  destruct low as [[p|]|]; rewrite ?Lower; destruct (slot _ _),(i <? inline_cells); reflexivity.
Qed.

Local Lemma copies rc cells : quiet SelectExternal.runtime_name (flat_map (rgeneric_slot_copy rc) cells) = true.
Proof.
  pose proof (store_ok SelectExternal.runtime_name rc) as Store. unfold quiet in *.
  induction cells as [|[i k src low] cells IH]; [reflexivity|]. cbn [flat_map]. rewrite forallb_app,IH,andb_true_r.
  destruct src as [[d| |]|]; try reflexivity. cbn [rgeneric_slot_copy forallb]. rewrite forallb_app,Store.
  destruct low as [[[l| |]|]|]; try reflexivity. unfold slot_store,with_slot. destruct (slot _ _); reflexivity.
Qed.

Lemma slow rc b idx args out : forallb (uninterrupted SelectExternal.runtime_name) (slow_lines rc b idx args out) = true.
Proof.
  pose proof (arguments rc (generic_args args)) as Args. pose proof (copies rc) as Copies. unfold quiet in *.
  unfold slow_lines,SelectGenericSetup.setup,return_lines. destruct (generic_result _ ) as [need cells].
  rewrite !forallb_app,Args. cbn [forallb]. rewrite !forallb_app. unfold slot_load,with_slot.
  assert (Results : forallb (uninterrupted SelectExternal.runtime_name)
    (rgeneric_results rc need cells (local_label (rc_cx rc) b (decimal idx) "retok")) = true).
  { destruct cells; cbn [rgeneric_results]; [destruct (need =? 0); reflexivity|].
    rewrite !forallb_app,Copies. unfold slot_load,with_slot. destruct (slot _ _); reflexivity. }
  rewrite Results. destruct (slot _ KThread),(slot _ KAux); reflexivity.
Qed.

(** A packet with at most 32 cells fits in the inline buffer. The
    emitter therefore omits the call that grows the outline buffer. *)
Lemma lines x j eb off idx out p sig args size cells need results :
  action x = Instruction j eb off (dispatch idx out p sig args size cells need results) ->
  Z.eqb sig never_signature = false -> (List.length args <= 32)%nat ->
  size = 8 * Zlength args -> cells = generic_args args ->
  generic_result (binding_of (context x) out) = (need,results) ->
  let rc := context x in let b := eb_label eb in let ws := fast_args args in
  emitted x = (prefix rc b idx p sig ++ fast_send rc ws) ++
    (release (reservation ws) ++ rfast_result rc Registers (channels_of out)) ++ slow_lines rc b idx args out.
Proof.
  intros A N Short -> -> G rc b ws. unfold emitted. rewrite A. unfold dispatch,prefix,SelectFastSetup.guard_lines,
    SelectFastGuard.compare_lines,SelectFastGuard.signature_test,slow_lines,SelectGenericSetup.setup,return_lines.
  unfold rc,ws,b. rewrite G. cbn [reinst_lines rpinst_lines flat_map raction_lines app]. rewrite app_nil_r.
  unfold rindirect_call,outline_ensure. rewrite N,split_send,Zlength_correct.
  assert (Small : (8 * Z.of_nat (List.length args) >? inline_bytes) = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold inline_bytes; lia).
  rewrite Small. now rewrite <- !app_assoc.
Qed.
