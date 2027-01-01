(** A function can call a [[getter]] through the procedure linkage
    table. An alias or a [[thunk]] can make the same call outside any
    function body. We collect the targets from the compiler's plans,
    before the linker chooses a provider for any of them. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Fuse Layout EmitOps EmitInst EmitObject
  EmitThunk Emit EmitData EmitModule Regs Amd64EmitListing Amd64StaticUsesLines
  Amd64Compiled Amd64AuditCompiler Amd64Survives Amd64EmitSafety SelectCrossEdge ImageViews.
From Backend Require Gimso ColdScan DirectProvider DirectManifest NextChoice ImageFold.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** Compare the spellings that reach the assembler. For example, an
    integer and an atom containing its decimal digits can name the same
    symbol even though the two IR terms differ. *)
Definition action_names a := match a with
  | AGetter (GetExternal n) _ | AGetter (GetWeak n) _ => [DirectProvider.sym_of n]
  | _ => [] end.
Definition instruction_names i := match i with
  | EPlain _ (PAbi actions) => flat_map action_names actions
  | _ => [] end.
Definition block_names b := flat_map instruction_names (eb_insts b).
Definition item_names sy it := match it with
  | IFunc f => match lower_function sy f with
    | Some pl => flat_map block_names (allocated_blocks pl)
    | None => [] end
  | IAlias _ _ target => if alias_target_local sy target then [] else [DirectProvider.sym_of target]
  | _ => [] end.

(** A thunk calls through the procedure linkage table even when its
    entry is local. If the result channels have no layout, the emitter
    writes a diagnostic instead of the thunk. *)
Definition thunk_names t :=
  match channel_offsets (ar_copies (th_result t)), channel_offsets (ar_zeros (th_result t)) with
  | Some _, Some _ => [DirectProvider.sym_of (th_name t)]
  | _, _ => [] end.
Definition inventory md := let sy := module_symbols md in
  flat_map (item_names sy) md ++ match lower_thunks sy md with
  | Some ts => flat_map thunk_names ts
  | None => [] end.
Definition calls md n := existsb (String.eqb (DirectProvider.sym_of n)) (inventory md).

(** ## Excluding unrelated instructions

    The emitter also calls runtime helpers, sometimes in the middle
    of moving an argument. We check their spellings and the operand
    form of every call. The inventory itself never emits those moves. *)
Local Definition target l := match l with
  | Ins op None [OPlt (LSym s)] => if String.eqb op "call" && String.prefix "pizlonated_" s then [s] else []
  | _ => [] end.
Local Definition safe_line l := target l = [].
Local Definition clean := Forall safe_line.
Local Lemma skip ls : clean ls -> flat_map target ls = [].
Proof. intro C. induction C as [|l ls H _ IH]; [reflexivity|]. cbn [flat_map]. now rewrite H,IH. Qed.
Local Lemma joined xs ys : clean xs -> clean ys -> clean (xs ++ ys).
Proof. intros X Y. now apply Forall_app. Qed.
Local Lemma backwards xs ys : clean xs -> clean ys -> clean (rev_append xs ys).
Proof. intros X Y. rewrite rev_append_rev. apply joined; [now apply Forall_rev|exact Y]. Qed.
Local Lemma fragments {A} (f : A -> list line) xs :
  (forall x, clean (f x)) -> clean (flat_map f xs).
Proof. intro H. induction xs; [constructor|apply joined; auto]. Qed.

(** As in [SelectExternal], we split each emitter at concatenations
    and use induction for the fragments that process lists of words. *)
Local Ltac emitter xs := lazymatch xs with ?f _ => emitter f | _ => xs end.
Local Ltac fragment rules :=
  lazymatch goal with
  | |- clean [] => apply Forall_nil
  | |- clean (_ :: _) => apply Forall_cons
  | |- Forall safe_line ?xs => change (clean xs)
  | |- clean (_ ++ _) => apply joined
  | |- clean (rev_append _ _) => apply backwards
  | |- clean (rev' _) => unfold rev' at 1
  | |- clean (flat_map _ _) => apply fragments; intro
  | |- clean (map _ _) => apply Forall_map; apply Forall_forall; intros
  | |- safe_line (fixed_line ?m) => destruct m; reflexivity
  | |- safe_line (ins0 _ [target_operand ?t]) => destruct t; reflexivity
  | |- safe_line _ => reflexivity
  | |- clean (match ?x with _ => _ end) => destruct x
  | |- clean ?xs => first [rules | match goal with IH : _ |- _ => simple apply IH end |
      let f := emitter xs in unfold f at 1]
  end.
Local Ltac scan rules := repeat (cbn beta iota zeta; fragment rules).
Local Ltac listing := scan ltac:(fail).

Local Lemma adapter ts ls g : clean (adapter_stack ts ls g).
Proof. revert ls. induction ts; intros; cbn [adapter_stack]; listing. Qed.
Local Lemma registers ts ls g : clean (adapter_registers ts ls g).
Proof. revert ls. induction ts; intros; cbn [adapter_registers]; listing. Qed.
Local Lemma stores os rs : clean (generic_reg_stores os rs).
Proof. revert rs. induction os; intros; cbn [generic_reg_stores]; listing. Qed.
Local Lemma copies os i : clean (generic_buffer_copies os i).
Proof. revert i. induction os; intros; cbn [generic_buffer_copies]; listing. Qed.
Local Lemma integers rs os : clean (generic_typed_gprs rs os).
Proof. revert os. induction rs; intros; cbn [generic_typed_gprs]; listing. Qed.
Local Lemma floats rs os : clean (generic_typed_xmms rs os).
Proof. revert os. induction rs; intros; cbn [generic_typed_xmms]; listing. Qed.
Local Lemma objects cx p impl : clean (function_object_lines cx p impl).
Proof.
  scan ltac:(first [simple apply adapter | simple apply registers | simple apply stores |
    simple apply copies | simple apply integers | simple apply floats]).
Qed.

Local Lemma mixed ws ls ss : clean (save_mixed_words ws ls ss).
Proof. revert ls ss. induction ws; intros; cbn [save_mixed_words]; listing. Qed.
Local Lemma typed rs os : clean (thunk_typed_loads rs os).
Proof. revert os. induction rs; intros; cbn [thunk_typed_loads]; listing. Qed.
Local Lemma loads os rs : clean (thunk_reg_loads os rs).
Proof. revert rs. induction os; intros; cbn [thunk_reg_loads]; listing. Qed.
Local Lemma buffer os i : clean (thunk_buffer_copies os i).
Proof. revert i. induction os; intros; cbn [thunk_buffer_copies]; listing. Qed.

Local Lemma read_slot cx v k r : clean (load cx v k r).
Proof. listing. Qed.
Local Lemma read_reg rc v k r : clean (rload rc v k r).
Proof. scan ltac:(simple apply read_slot). Qed.
Local Lemma write_reg rc r k : clean (rstore_key rc r k).
Proof. listing. Qed.
Local Lemma read_into rc v h d e : clean (rload_into rc v h d e).
Proof. listing. Qed.
Local Ltac operands := first [simple apply read_slot | simple apply read_reg |
  simple apply write_reg | simple apply read_into].
Local Lemma word_read cx s r : clean (word_reg_load cx s r).
Proof. scan operands. Qed.
Local Lemma word_reg rc s r : clean (rword_reg_load rc s r).
Proof. scan operands. Qed.
Local Ltac words := first [operands | simple apply word_read | simple apply word_reg].
Local Lemma zeros n i : clean (zero_words n i).
Proof. revert i. induction n; intros; cbn [zero_words]; listing. Qed.
Local Lemma payload cx save ks i : clean (setjmp_payload_copy cx save ks i).
Proof. revert i. induction ks; intros; cbn [setjmp_payload_copy]; listing. Qed.

(** The allocator can reverse a group of register moves or spill a
    value to the stack. Neither choice introduces a call to a getter. *)
Local Lemma moves n ms acc : clean acc -> clean (compile_pmoves_fuel n ms acc).
Proof. revert ms acc. induction n; intros; cbn [compile_pmoves_fuel]; listing. Qed.
Local Lemma shim ws ls acc : clean acc -> clean (private_shim_acc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [private_shim_acc]; listing. Qed.
Local Lemma private_in rc p ws ls acc : clean acc -> clean (rtyped_incoming_acc rc p ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rtyped_incoming_acc]; scan words. Qed.
Local Lemma public_in rc ws ls acc : clean acc -> clean (rpublic_incoming_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rpublic_incoming_acc]; scan words. Qed.
Local Lemma lowers n i base skip : clean (rlower_entry_stores n i base skip).
Proof. revert i. induction n; intros; cbn [rlower_entry_stores]; listing. Qed.
Local Lemma clear_lowers n base skip : clean (rlowers_zeroing n base skip).
Proof.
  unfold rlowers_zeroing. pose proof (lowers (Z.to_nat n) 0%Z base skip) as H.
  destruct (rlower_entry_stores _ _ _ _); [constructor|constructor; [reflexivity|exact H]].
Qed.
Local Lemma head_lines f pl rc : clean (allocated_head f pl rc).
Proof. scan ltac:(first [words | simple apply shim | simple apply private_in | simple apply public_in | simple apply clear_lowers]). Qed.
Local Lemma tail_lines f pl rc : clean (allocated_tail f pl rc).
Proof. scan ltac:(first [words | simple apply objects]). Qed.

Local Lemma stack_in rc ws ls acc : clean acc -> clean (rtyped_stack_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rtyped_stack_args_acc]; scan words. Qed.
Local Lemma reg_in rc ws ls acc : clean acc -> clean (rtyped_register_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rtyped_register_args_acc]; scan words. Qed.
Local Lemma private_stack rc ws ls acc : clean acc -> clean (rprivate_stack_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rprivate_stack_args_acc]; scan words. Qed.
Local Lemma private_regs rc ws ls acc : clean acc -> clean (rprivate_reg_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rprivate_reg_args_acc]; scan words. Qed.
Local Lemma reg_out rc ks rs acc : clean acc -> clean (rreg_slot_stores_acc rc ks rs acc).
Proof. revert rs acc. induction ks; intros; cbn [rreg_slot_stores_acc]; scan words. Qed.
Local Lemma buffer_out rc ks i acc : clean acc -> clean (rbuffer_slot_copies_acc rc ks i acc).
Proof. revert i acc. induction ks; intros; cbn [rbuffer_slot_copies_acc]; scan words. Qed.
Local Lemma integer_out rc ts rs acc : clean acc -> clean (rtyped_result_gprs_acc rc ts rs acc).
Proof. revert rs acc. induction ts; intros; cbn [rtyped_result_gprs_acc]; scan words. Qed.
Local Lemma float_out rc ts rs acc : clean acc -> clean (rtyped_result_xmms_acc rc ts rs acc).
Proof. revert rs acc. induction ts; intros; cbn [rtyped_result_xmms_acc]; scan words. Qed.
Local Lemma arithmetic rc b i d k o args : clean (rlet_lines rc b i d k o args).
Proof. scan words. Qed.
Local Lemma access rc b i a : clean (rraw_access rc b i a).
Proof. scan words. Qed.
Local Lemma return_regs rc ws rs acc : clean acc -> clean (rtyped_return_loads_acc rc ws rs acc).
Proof. revert rs acc. induction ws; intros; cbn [rtyped_return_loads_acc]; scan words. Qed.
Local Lemma return_buffer rc ws i acc : clean acc -> clean (rbuffer_words_acc rc ws i acc).
Proof. revert i acc. induction ws; intros; cbn [rbuffer_words_acc]; scan words. Qed.
Local Lemma jump rc b next j : clean (rejump_lines rc b next j).
Proof. scan ltac:(first [words | simple apply return_regs | simple apply return_buffer | simple apply moves]). Qed.

(** A relocation record names a getter, but the record is data. The
    code that processes the records calls a runtime helper instead. *)
Local Lemma payload_lines items off rs : clean (fst (fst (payload_items items off rs))).
Proof.
  revert off rs. induction items as [|it items IH]; intros off rs; [constructor|].
  assert (First : clean (fst (fst (payload_item it off rs)))).
  { destruct it; try destruct w; cbn [payload_item fst]; listing. }
  cbn [payload_items]. destruct (payload_item it off rs) as [[ls off1] rs1].
  specialize (IH off1 rs1). destruct (payload_items items off1 rs1) as [[more off2] rs2].
  exact (joined ls more First IH).
Qed.
Local Lemma records rs n : clean (relocations rs n).
Proof.
  unfold relocations. apply joined; generalize 0%Z; induction rs; intro i;
    cbn [reloc_entries reloc_nodes]; listing.
Qed.
Local Lemma global n lk align items : clean (data_object n lk align items).
Proof.
  unfold data_object. destruct (linkage_flags lk) as [[l flags]|]; [|listing].
  pose proof (payload_lines items 0%Z []) as Payload.
  destruct (payload_items items 0%Z []) as [[ls size] rs]. cbn [fst] in Payload.
  scan ltac:(simple apply records).
Qed.
Local Lemma thread_local n lk align items : clean (thread_local_object n lk align items).
Proof.
  unfold thread_local_object. pose proof (payload_lines items 0%Z []) as Payload.
  destruct (payload_items items 0%Z []) as [[ls size] rs]. cbn [fst] in Payload.
  assert (Kept : clean (filter is_todo ls)).
  { apply Forall_forall. intros l Member. apply filter_In in Member as [InList _].
    exact (proj1 (Forall_forall _ _) Payload l InList). }
  destruct (rev' rs); scan ltac:(simple apply records).
Qed.
Local Lemma data n lk align items : clean (data_lines n lk align items).
Proof.
  destruct lk; try apply global; try apply thread_local.
  - destruct items as [|[| |s [| |]| |] [|i rest]]; try apply global.
    cbn [data_lines]. listing.
  - destruct items; [cbn [data_lines]; listing|apply global].
  - destruct items; [constructor|apply global].
Qed.

(** ## Matching the planned calls

    A weak getter can be null. Its guard can skip the call at run time,
    but the instruction still occurs in the file. We preserve the order
    and multiplicity of those instructions, including repeated names. *)
Local Lemma actions rc b i a : flat_map target (raction_lines rc b i a) = action_names a.
Proof.
  destruct a.
  9: { destruct g; cbn [raction_lines action_names]; unfold DirectProvider.sym_of,rgetter_call,
         rflight_store,rstore_key,slot_load,slot_store,with_slot; destruct (name_text s);
       repeat match goal with
       | |- context [nm_find ?n ?m] => destruct (nm_find n m)
       | |- context [slot ?cx ?k] => destruct (slot cx k)
       end; reflexivity. }
  all: apply skip; scan ltac:(first [words | simple apply stack_in | simple apply reg_in | simple apply private_stack |
    simple apply private_regs | simple apply reg_out | simple apply buffer_out | simple apply integer_out |
    simple apply float_out | simple apply payload | simple apply zeros]).
Qed.

Local Lemma collect {A} (emit : A -> list line) names xs :
  (forall x, flat_map target (emit x) = names x) ->
  flat_map target (flat_map emit xs) = flat_map names xs.
Proof.
  intro Each. induction xs as [|x xs IH]; [reflexivity|]. cbn [flat_map].
  now rewrite flat_map_app,Each,IH.
Qed.
Local Lemma instruction rc b ei : flat_map target (reinst_lines rc b ei) = instruction_names ei.
Proof.
  destruct ei as [i [fi|acts]|].
  2: { cbn [reinst_lines rpinst_lines instruction_names]. apply collect, actions. }
  all: apply skip; scan ltac:(first [words | simple apply arithmetic | simple apply access]).
Qed.
Local Lemma blocks rc bs : flat_map target (reblocks_lines_acc rc bs []) = flat_map block_names bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. rewrite emitted_cons,flat_map_app,IH,block_contents.
  cbn [flat_map target label app]. rewrite flat_map_app,(skip _ (jump _ _ _ _)),app_nil_r.
  unfold block_names. now rewrite (collect _ _ _ (instruction rc (eb_label b))).
Qed.

Local Lemma thunk_calls t : flat_map target (thunk_lines t) = thunk_names t.
Proof.
  unfold thunk_lines,thunk_names. cbn zeta.
  destruct (typed_locations _ _) as [[ls ns] nx].
  destruct (channel_offsets (ar_copies (th_result t))),
    (channel_offsets (ar_zeros (th_result t))); try reflexivity.
  rewrite !flat_map_app.
  repeat match goal with
  | |- context [flat_map target ?ls] =>
    rewrite (skip ls ltac:(solve [scan ltac:(first [simple apply mixed | simple apply typed |
      simple apply loads | simple apply buffer | simple apply adapter | simple apply registers])]))
  end.
  unfold DirectProvider.sym_of. destruct (th_ref t), (name_text (th_name t)); reflexivity.
Qed.

Local Lemma item_calls sy it ls : item_piece_allocated sy it tt = Some ls ->
  flat_map target (List.concat ls) = item_names sy it.
Proof.
  unfold item_piece_allocated,item_code_allocated,item_names.
  destruct it as [f| |n lk align items|n lk t]; try discriminate.
  - destruct (lower_function sy f) as [pl|]; [|discriminate]. cbn beta iota zeta.
    rewrite allocation_listing. destruct (allocated_context sy f pl) as [rc|]; [|discriminate].
    intros [= <-]. cbn [wrap_single_lines List.concat]. unfold allocated_listing.
    now rewrite app_nil_r,!flat_map_app,(skip _ (head_lines _ _ _)),(skip _ (tail_lines _ _ _)),blocks,app_nil_r.
  - intros [= <-]. cbn [wrap_single_lines List.concat]. rewrite app_nil_r. apply skip,data.
  - intros [= <-]. cbn [wrap_single_lines List.concat]. rewrite app_nil_r.
    unfold alias_lines,DirectProvider.sym_of,data_linkage_globl. cbn zeta.
    destruct (linkage_of lk), (alias_target_local sy t), (name_text t); reflexivity.
Qed.

Local Lemma pieces sy md items outputs :
  force_pieces (map (item_piece_allocated sy) items ++ [thunks_piece_allocated sy md; end_piece]) = Some outputs ->
  flat_map target (output_lines outputs) = flat_map (item_names sy) items ++
    match lower_thunks sy md with Some ts => flat_map thunk_names ts | None => [] end.
Proof.
  unfold force_pieces,output_lines. revert outputs. induction items as [|it items IH]; intros outputs.
  - unfold thunks_piece_allocated,end_piece. cbn [map app all_some].
    destruct (lower_thunks sy md) as [ts|]; [|discriminate]. intros [= <-].
    cbn [List.concat flat_map app]. rewrite concat_app,flat_map_app,<- flat_map_concat_map.
    rewrite (collect _ _ _ thunk_calls). now rewrite app_nil_r.
  - cbn [map app all_some]. destruct (item_piece_allocated sy it tt) as [ls|] eqn:Piece; [|discriminate].
    destruct (all_some _ _) as [rest|] eqn:Tail; [|discriminate]. intros [= <-].
    cbn [List.concat flat_map]. rewrite concat_app,flat_map_app.
    now rewrite (item_calls _ _ _ Piece),(IH rest eq_refl),app_assoc.
Qed.

(** The comparison needs only successful emission. It makes no claim
    that a call is reachable or that the linker can resolve its name. *)
Theorem emitted md outputs : force_pieces (module_code_allocated md) = Some outputs ->
  flat_map target (output_lines outputs) = inventory md.
Proof. apply pieces. Qed.

Local Lemma matches n l : In (DirectProvider.sym_of n) (target l) <-> l = ColdScan.line n.
Proof.
  split.
  - destruct l as [| |op [suffix|] [|arg args]|]; try contradiction.
    destruct arg; try contradiction. destruct s; try contradiction.
    destruct args; [|contradiction]. cbn [target].
    destruct (_ && _) eqn:Test; [|contradiction].
    apply andb_true_iff in Test as [Call _]. apply String.eqb_eq in Call.
    intros [Eq|[]]. subst. reflexivity.
  - intros ->. unfold ColdScan.line,DirectProvider.sym_of. destruct (name_text n); now left.
Qed.

Theorem calls_exact {count} (raw : Fin.t count -> file) V providers i n :
  Gimso.compiles_to_amd64 (program (raw i)) (code (raw i)) ->
  calls (program (raw i)) n = ColdScan.calls raw V providers i n.
Proof.
  intros (os & Built & Listing & _). unfold calls,ColdScan.calls.
  change (code (NextChoice.image raw (DirectManifest.owner providers) V i)) with (code (raw i)).
  rewrite Listing, <- (emitted _ _ Built). apply Bool.eq_true_iff_eq.
  rewrite !existsb_exists. split.
  - intros (s & Member & Eq). apply String.eqb_eq in Eq. subst s.
    apply in_flat_map in Member as (l & Here & Match). apply matches in Match. exists l.
    split; [exact Here|]. destruct (ImageFold.line_dec _ _); congruence.
  - intros (l & Here & Match). destruct (ImageFold.line_dec _ _) as [Eq|]; [|discriminate].
    exists (DirectProvider.sym_of n). split; [|apply String.eqb_refl].
    apply in_flat_map. exists l. split; [exact Here|now apply matches].
Qed.
