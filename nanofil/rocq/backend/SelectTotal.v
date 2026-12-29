(** A validated function can still fail to fuse a [[check]] with its
    access. We test the partial passes before printing any assembly.
    The test is necessary as well as sufficient for the backend to
    produce the whole file. *)

From Stdlib Require Import List Bool ZArith Permutation.
From Nanofil Require Import Term Maps Syntax Cfg.
From Nanofil Require Validate.
From Backend Require Import Asm Order Plan Fuse FrameSlots Abi Layout Emit EmitModule Regs
  Amd64Compiled Amd64Lowering Amd64EmitAllocation Amd64EmitListing Amd64StaticUsesLines.
From Backend Require CheckRenewProof.
Import ListNotations.
Local Open Scope list_scope.

Lemma collect_some {A B} (g : A -> option B) xs :
  (forall x, In x xs -> exists y, g x = Some y) -> exists ys, all_some g xs = Some ys.
Proof.
  induction xs as [|x xs IH]; intro All; [now exists []|].
  destruct (All x (or_introl eq_refl)) as [y Y].
  destruct (IH (fun a I => All a (or_intror I))) as [ys Ys].
  exists (y::ys). cbn [all_some]. now rewrite Y, Ys.
Qed.

(** ## Signatures and return channels

    An extended float can live in a temporary but cannot cross a function
    boundary. The validator also excludes proof parameters and results.
    The remaining classes all have digits in the fast calling convention. *)

Lemma signature_result r ks sig : signature r ks = Some sig ->
  (exists p, return_protocol r = Some p) /\ (exists a, adapter_return r = Some a) /\
  (exists rs, ret_kinds r = Some rs).
Proof.
  unfold signature, word_codes. destruct (ret_kinds r) as [rs|] eqn:Kinds; [|discriminate].
  destruct (all_some class_digit rs) as [ds|] eqn:Digits; [|discriminate]. intro Sig.
  assert (Protocol : exists p, return_protocol r = Some p).
  { unfold return_protocol. rewrite Kinds. cbn beta iota zeta.
    match goal with
    | |- context [all_some ?g rs] => assert (Words : exists ns, all_some g rs = Some ns)
    end.
    { apply collect_some. intros k I. destruct (all_some_in _ _ _ _ Digits I) as (d & D & _).
      destruct k; try discriminate; eexists; reflexivity. }
    destruct Words as [ns ->]. eexists. reflexivity. }
  split; [exact Protocol|]. split; [|now exists rs]. destruct Protocol as [p P].
  destruct r; unfold adapter_return; try rewrite P, Kinds; eexists; reflexivity.
Qed.

Lemma validated_signature md f : Validate.valid_func md f = true ->
  exists sig, signature (fn_ret f) (map fst (fn_params f)) = Some sig.
Proof.
  unfold Validate.valid_func. destruct (fn_blocks f) as [|b bs]; [discriminate|].
  destruct (block_intervals _) as [doms|]; [|discriminate]. intro Valid.
  repeat rewrite andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[[_ Ret] Ext] _] _] _] Proofs] _] _] _] _].
  unfold Validate.proof_class_defs in Proofs. apply andb_true_iff in Proofs as [Params _].
  unfold Validate.extended_crosses in Ext. apply negb_true_iff in Ext.
  apply orb_false_iff in Ext as [Bounds _]. apply orb_false_iff in Bounds as [R A].
  assert (Args : exists ds, all_some class_digit (map fst (fn_params f)) = Some ds).
  { apply collect_some. intros k I. apply in_map_iff in I as ([h n] & <- & InPs).
    apply forallb_forall with (x := (h,n)) in Params; [|exact InPs].
    assert (E : class_eqb h Extended = false).
    { destruct (class_eqb h Extended) eqn:E; [|reflexivity]. exfalso.
      apply Bool.diff_true_false. rewrite <- A. symmetry. apply existsb_exists. now exists (h,n). }
    destruct h; try discriminate; eexists; reflexivity. }
  destruct Args as [ds Args]. unfold signature, word_codes. rewrite Args.
  destruct (fn_ret f) as [k| |ks|]; try solve [eexists; reflexivity].
  - destruct k; try discriminate; eexists; reflexivity.
  - apply andb_true_iff in Ret as [_ Good].
    assert (D : exists digits, all_some class_digit ks = Some digits).
    { apply collect_some. intros k I. apply forallb_forall with (x := k) in Good; [|exact I].
      destruct k; try discriminate; eexists; reflexivity. }
    destruct D as [digits D]. cbn [ret_kinds]. rewrite D. eexists. reflexivity.
Qed.

(** The public adapter uses exactly the signature and return protocol
    that the private entry uses. *)
Lemma validated_abi md f : Validate.valid_func md f = true ->
  exists sig p obj, signature (fn_ret f) (map fst (fn_params f)) = Some sig /\
    return_protocol (fn_ret f) = Some p /\ public_object f = Some obj.
Proof.
  intro Valid. destruct (validated_signature _ _ Valid) as [sig Sig].
  destruct (signature_result _ _ _ Sig) as ([p P] & [a A] & _).
  exists sig, p. unfold public_object. rewrite A, Sig. destruct (variadic_func f); [|destruct (Z.eqb sig never_signature)];
    eexists; repeat split; assumption.
Qed.

(** ## Weak thunks

    The backend requests a thunk only after it has computed a signature.
    Sorting and dropping duplicate requests cannot introduce a new return
    type, so the adapter always exists. *)

Lemma sorted_source {A} cmp (xs : list A) x : In x (sort cmp xs) -> In x xs.
Proof.
  unfold sort. intro I. apply (Permutation_in x (CheckRenewProof.msort_perm cmp xs)).
  revert I. induction (msort cmp xs) as [|a rest IH]; [auto|].
  destruct rest as [|b rest]; [auto|]. cbn [dedup]. destruct (cmp a b); cbn [In]; intuition.
Qed.

Lemma request_source cs c : In c (one_per_symbol cs) -> exists key, In (key,c) cs.
Proof.
  induction cs as [|[key head] cs IH]; [contradiction|]. cbn [one_per_symbol].
  intros [<-|I]; [exists key; now left|].
  assert (Tail : In c (one_per_symbol cs)).
  { destruct cs as [|[k d] rest]; [contradiction|].
    destruct (_ && _) in I; [|exact I]. cbn [one_per_symbol] in *. now right. }
  destruct (IH Tail) as [k K]. exists k. now right.
Qed.

Lemma request_signature sy n r ks c : In c (thunk_call_of sy n r ks) ->
  exists sig, signature (tc_ret c) (tc_classes c) = Some sig.
Proof.
  unfold thunk_call_of. destruct (match nm_find n (sy_funcs sy) with
    | Some fe => negb (fe_variadic fe) && negb (weak_defined sy n) | None => false end);
    [contradiction|].
  destruct (signature r ks) as [s|] eqn:Sig; [|contradiction].
  destruct (Z.eqb s never_signature); [destruct (word_codes r ks); [|contradiction]|];
    intros [<-|[]]; exists s; exact Sig.
Qed.

Lemma inside_module md it : Validate.valid md = Some true -> In it md ->
  match it with IOutside _ _ => False | _ => True end.
Proof.
  unfold Validate.valid. destruct (existsb _ md) eqn:E; [discriminate|].
  intros _ I. destruct it; try constructor.
  apply Bool.diff_true_false. rewrite <- E. symmetry. apply existsb_exists.
  eexists. split; [exact I|reflexivity].
Qed.

Theorem thunks_total sy md : Validate.valid md = Some true ->
  exists ts, lower_thunks sy md = Some ts.
Proof.
  intro Valid. unfold lower_thunks. apply collect_some. intros c I.
  destruct (request_source _ _ I) as [key K]. apply sorted_source in K.
  apply in_map_iff in K as (d & Eq & Calls). injection Eq as _ E. subst d.
  apply in_flat_map in Calls as (it & Member & Calls).
  pose proof (inside_module _ _ Valid Member) as Core. destruct it as [f| | |]; try contradiction.
  apply in_flat_map in Calls as (b & _ & Calls). apply in_flat_map in Calls as (i & _ & Calls).
  destruct i; try contradiction. match type of Calls with
  | In _ (match ?v with _ => _ end) => destruct v; try contradiction
  end.
  destruct (request_signature _ _ _ _ _ Calls) as [sig Sig].
  destruct (signature_result _ _ _ Sig) as (_ & [a A] & [rs R]).
  unfold lower_thunk. rewrite A, R. eexists. reflexivity.
Qed.

(** ## The remaining partial passes

    Fusion can reject the shape of an access. Frame construction needs
    live ranges, and the ABI must lower every call and auxiliary operation.
    The register allocator can fail its liveness bound or reject its own
    assignment. The test stops at the first failing pass. *)

Inductive failure := Fusion | FrameLayout | Instructions | RegistersRejected.

(** The allocator reads only the plan blocks and the source numbering.
    We do not need to select a prologue or generate the body lines. *)
Definition register_check f blocks :=
  let '(tm,cm,_,_) := numbering f in
  let ebs := build_eblocks_acc (plan_read_counts_acc blocks nm_empty) blocks [] in
  let bm := number_eblocks_labels ebs O nm_empty in
  match allocate_regs cm (nm_find va_snapshot tm) (parameters f tm) (eblocks_to_r_acc tm bm O ebs []) with
  | Some _ => None
  | None => Some RegistersRejected
  end.

Definition rejected_by sy f :=
  match fused_blocks (fn_params f) (fn_blocks f) with
  | None => Some Fusion
  | Some bs =>
      match return_protocol (fn_ret f) with
      | None => Some Instructions
      | Some p =>
          match frame_of (setjmp_sites bs) (body_params f) bs p with
          | None => Some FrameLayout
          | Some fr =>
              match all_some (lower_block sy (snd (fst fr)) (fn_ret f) p (auxiliary_reads bs)) bs with
              | None => Some Instructions
              | Some blocks => if setjmp_func f then None else register_check f blocks
              end
          end
      end
  end.

Definition ready_item sy it :=
  match it with
  | IFunc f => match rejected_by sy f with Some _ => false | None => true end
  | _ => true
  end.

Definition backend_ready md := forallb (ready_item (module_symbols md)) md.

Lemma registers_exact sy f pl : register_check f (pl_blocks pl) = None <->
  exists lines, function_code_allocated sy f pl = Some lines.
Proof.
  rewrite allocation_listing. unfold allocated_context, register_check, numbering, parameters.
  destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  unfold Amd64Survives.allocated_blocks. cbn zeta. destruct (allocate_regs _ _ _ _).
  - split; [intro; eexists; reflexivity|reflexivity].
  - split; [discriminate|intros [ls E]; discriminate].
Qed.

Lemma item_exact md sy it : Validate.valid md = Some true -> In it md ->
  (ready_item sy it = true <-> exists ls, item_piece_allocated sy it tt = Some ls).
Proof.
  intros Valid Member. pose proof (inside_module _ _ Valid Member) as Core.
  destruct it as [f| | |]; try contradiction;
    try solve [split; [intro; eexists; reflexivity|reflexivity]].
  destruct (validated_abi _ _ (validated_function _ _ Valid Member)) as (sig & p & obj & Sig & P & Obj).
  unfold ready_item, item_piece_allocated, item_code_allocated, lower_function, rejected_by.
  rewrite Sig, P, Obj. destruct (fused_blocks _ _) as [bs|];
    [|split; [discriminate|intros [ls E]; discriminate]].
  destruct (frame_of _ _ _ _) as [fr|]; [|split; [discriminate|intros [ls E]; discriminate]].
  destruct (all_some _ _) as [blocks|]; [|split; [discriminate|intros [ls E]; discriminate]].
  cbn beta iota zeta. destruct (setjmp_func f); [split; [intro; eexists; reflexivity|reflexivity]|].
  match goal with
  | |- context [function_code_allocated _ _ ?pl] => pose proof (registers_exact sy f pl) as R
  end.
  cbn [pl_blocks] in R. destruct (register_check _ _) as [why|].
  - split; [discriminate|]. intros [ls E]. destruct (function_code_allocated _ _ _) in *;
      [|discriminate]. assert (Bad : Some why = None) by (apply R; eexists; reflexivity). discriminate.
  - destruct (proj1 R eq_refl) as [ls L]. rewrite L. split; [intro; eexists; reflexivity|reflexivity].
Qed.

(** Data and aliases always produce a list of lines. The validator
    excludes undecoded items, and the final stack directive cannot fail.
    Thus only the functions contribute tests to the module condition. *)
Theorem backend_total_iff md : Validate.valid md = Some true ->
  (backend_ready md = true <-> exists outputs, force_pieces (module_code_allocated md) = Some outputs).
Proof.
  intro Valid. unfold backend_ready, force_pieces, module_code_allocated. rewrite forallb_forall.
  split.
  - intro All. apply collect_some. intros piece I. apply in_app_iff in I as [Item|End].
    + apply in_map_iff in Item as (it & <- & Member).
      exact (proj1 (item_exact md _ _ Valid Member) (All it Member)).
    + destruct End as [<-|[<-|[]]].
      * destruct (thunks_total (module_symbols md) md Valid) as [ts Ts].
        unfold thunks_piece_allocated. rewrite Ts. eexists. reflexivity.
      * eexists. reflexivity.
  - intros [outputs Built] it Member. apply (item_exact md (module_symbols md) _ Valid Member).
    destruct (all_some_in _ _ _ (item_piece_allocated (module_symbols md) it) Built
      (in_or_app _ _ _ (or_introl (in_map _ _ _ Member)))) as (ls & L & _). now exists ls.
Qed.
