(** A function that returns two pointers has four words to give back, and the
    registers hold two. The compiler therefore asks the caller for memory. The
    caller reserves a result area on its own stack and passes the address, and
    the callee writes the words there.

    This works only if both sides plan the same area. In this file we say which
    return types need one and which row of the plan fills it. We then compare a
    direct call with its callee. If the call reserves an area, the callee uses
    an area of the same size. If the callee uses an area, the call reserves
    it, except when the call ignores the result. That exception is the
    condition that the later theorems need as a premise. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate Cfg.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Amd64StaticUsesLines.
From Backend Require Import Fuse.
From Backend Require Amd64ByteOpenLookup LocatedBindings.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Which results are large

    The validator accepts a tuple of two classes as a return type. A pointer
    takes two words, its address and its [[lower]] bound. A long takes one,
    and a floating-point number travels in a register of its own. So only
    three tuples are large, and an area has three or four words. *)
Definition large : list (list class * Z) := [([P;P],4);([P;L],3);([L;P],3)].
Lemma valid_member md f : Validate.valid md = Some true -> In (IFunc f) md -> Validate.valid_func md f = true.
Proof.
  unfold Validate.valid, Validate.valid_items. destruct (existsb _ _); [discriminate|]. intros V I. injection V as V. apply andb_prop in V as [_ V].
  exact (proj1 (forallb_forall _ _) V _ I).
Qed.
(** A validated function returns through an area exactly for these tuples. *)
Theorem large_result md f n : Validate.valid md = Some true -> In (IFunc f) md ->
  return_protocol (fn_ret f) = Some (Buffer n) <-> exists ks, fn_ret f = RTuple ks /\ In (ks,n) large.
Proof.
  intros V I. apply valid_member with (f := f) in V; [|exact I]. split.
  2: { intros (ks & -> & [E|[E|[E|[]]]]); injection E as <- <-; reflexivity. }
  unfold Validate.valid_func in V. destruct (fn_blocks f) as [|b bs]; [discriminate|]. destruct (Cfg.block_intervals _); [|discriminate].
  destruct (fn_ret f) as [k| |ks|]; try (intro R; vm_compute in R; discriminate).
  - destruct k; intro R; vm_compute in R; discriminate.
  - repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.
    destruct ks as [|k1 [|k2 [|]]]; try discriminate.
    destruct k1; try discriminate; destruct k2; try discriminate; intro R; vm_compute in R; try discriminate; injection R as <-; eexists; (split; [reflexivity|cbn; tauto]).
Qed.

(** ## The row in the plan

    A block that returns large results ends in a [PReturnBuffer] row, which
    lists the words to store. We show where such a row comes from. It holds
    the two returned values, split into their words, and its length is the
    size of the area. *)
Definition result_words ks v1 v2 := fast_args (map (fun kv : class * value => Arg (fst kv) (snd kv)) (combine ks [v1;v2])).
Lemma row_made ks n v1 v2 : In (ks,n) large -> lower_jump (RTuple ks) (Buffer n) (JRets [v1;v2]) = PReturnBuffer (result_words ks v1 v2) /\
  Z.of_nat (List.length (result_words ks v1 v2)) = n.
Proof. intros [E|[E|[E|[]]]]; injection E as <- <-; split; reflexivity. Qed.
Lemma all_some_in {X Y} (f : X -> option Y) xs ys y : all_some f xs = Some ys -> In y ys -> exists x, In x xs /\ f x = Some y.
Proof.
  revert ys. induction xs as [|x xs IH]; intros ys E I; cbn in E; [injection E as <-; contradiction|].
  destruct (f x) as [z|] eqn:F; [|discriminate]. destruct (all_some f xs) as [zs|]; [|discriminate]. injection E as <-.
  destruct I as [->|I]; [exists x; split; [now left|exact F]|]. destruct (IH _ eq_refl I) as (w & W & G). exists w. split; [now right|exact G].
Qed.
Lemma plan_return sy f p : lower_function sy f = Some p -> return_protocol (fn_ret f) = Some (pl_return p).
Proof.
  unfold lower_function. destruct (Fuse.fused_blocks _ _); [|discriminate]. destruct (signature _ _); [|discriminate]. destruct (return_protocol _); [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr pay] cnt]|]; [|discriminate]. destruct (all_some _ _) in |- *; [|discriminate]. destruct (public_object _) in |- *; [|discriminate]. intro E. now injection E as <-.
Qed.
(** Every such row in the plan of a validated function has this form. *)
Theorem row_in_plan md sy f p b ws : Validate.valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some p -> In b (pl_blocks p) ->
  pb_jump b = PReturnBuffer ws -> exists ks n v1 v2, fn_ret f = RTuple ks /\ In (ks,n) large /\ pl_return p = Buffer n /\ ws = result_words ks v1 v2.
Proof.
  intros V I Low B J. pose proof (plan_return _ _ _ Low) as R. unfold lower_function in Low. destruct (Fuse.fused_blocks _ _) as [bs|]; [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol (fn_ret f)) as [ret|] eqn:R'; [|discriminate]. destruct (frame_of _ _ _ _) as [[[fr payload] count]|]; [|discriminate].
  destruct (all_some _ _) as [blocks|] eqn:Bl in Low; [|discriminate]. destruct (public_object _) in Low; [|discriminate]. injection Low as <-. cbn [pl_blocks pl_return] in *.
  apply (all_some_in _ _ _ _ Bl) in B as (x & _ & X). unfold lower_block in X. destruct (all_some _ _) in X; [|discriminate]. injection X as <-. cbn [pb_jump] in J.
  destruct ret as [|n].
  { exfalso. destruct (fb_jump x); cbn [lower_jump] in J; try discriminate; destruct (fn_ret f); try discriminate. destruct (existsb _ _) in J; discriminate. }
  destruct (proj1 (large_result _ _ _ V I) R') as (ks & Ks & In0). rewrite Ks in J. exists ks, n.
  destruct (fb_jump x) as [?|? ? ?|?|vs| |]; cbn [lower_jump] in J; try discriminate. destruct (_ && _)%bool eqn:T in J; [|discriminate]. injection J as <-.
  apply andb_prop in T as [T _]. apply Z.eqb_eq in T. rewrite !Zlength_correct in T.
  destruct vs as [|v1 [|v2 [|]]]; try (destruct In0 as [E|[E|[E|[]]]]; injection E as <- <-; cbn in T; lia). now exists v1, v2.
Qed.

(** ## What the caller knows about its callee

    A direct call goes to the callee's fast entry when the module defines the
    callee. The compiler looks the name up in a table of symbols. We show that
    the table holds the entry of the function itself, because the validator
    rejects a module that defines a name twice. *)
Definition entry_of f := mkFentry (fn_linkage f) (signature (fn_ret f) (map fst (fn_params f))) (variadic_func f) (setjmp_func f).
Definition add_item := ltac:(let t := eval unfold module_symbols in module_symbols in match t with fun md => fold_left ?g md _ => exact g end).
Lemma symbol_stays md sy n e : nm_find n (sy_funcs sy) = Some e -> nm_find n (sy_funcs (fold_left add_item md sy)) = Some e.
Proof.
  revert sy. induction md as [|it md IH]; intros sy F; [exact F|]. cbn [fold_left]. apply IH.
  assert (Add : forall m x, nm_find n (sy_funcs (if nm_mem m (sy_funcs sy) then sy else mkSymbols (nm_add m x (sy_funcs sy)) (sy_data sy) (sy_weak sy))) = Some e).
  { intros m x. destruct (nm_mem m (sy_funcs sy)) eqn:M; [exact F|]. cbn [sy_funcs]. rewrite nm_find_add. destruct (name_eqb n m) eqn:E; [|exact F].
    apply term_eqb_eq in E as ->. unfold nm_mem in M. now rewrite F in M. }
  destruct it as [g|m t|m lk al its|m lk t]; cbn [add_item]; [apply Add|destruct (outside_entry t); [apply Add|exact F]| |exact F].
  destruct lk, its; try exact F; now destruct (nm_mem m (sy_data sy)).
Qed.
Lemma own_symbol md f : Validate.valid md = Some true -> In (IFunc f) md -> nm_find (fn_name f) (sy_funcs (module_symbols md)) = Some (entry_of f).
Proof.
  intros V I. pose proof (Amd64ByteOpenLookup.valid_member_direct _ _ V I) as D. clear I.
  assert (No : existsb (fun it => match it with IOutside _ _ => true | _ => false end) md = false) by (unfold Validate.valid in V; now destruct (existsb _ _)). clear V.
  change (module_symbols md) with (fold_left add_item md (mkSymbols nm_empty nm_empty nm_empty)).
  assert (Gen : forall sy, nm_find (fn_name f) (sy_funcs sy) = None -> nm_find (fn_name f) (sy_funcs (fold_left add_item md sy)) = Some (entry_of f)); [|now apply Gen].
  induction md as [|it md IH]; [discriminate|]. intros sy F. cbn [existsb] in No. apply orb_false_iff in No as [Here No]. cbn [fold_left].
  destruct it as [g|n t|n lk al its|n lk t]; try discriminate; cbn [Semantics.find_direct] in D; cbn [add_item].
  - destruct (name_eqb (fn_name g) (fn_name f)) eqn:N.
    + injection D as ->. apply symbol_stays. unfold nm_mem. rewrite F. cbn [sy_funcs]. rewrite nm_find_add. unfold name_eqb. now rewrite term_eqb_refl.
    + apply (IH D No). destruct (nm_mem _ _); [exact F|]. cbn [sy_funcs]. rewrite nm_find_add. destruct (name_eqb (fn_name f) (fn_name g)) eqn:N'; [|exact F].
      apply term_eqb_eq in N'. rewrite N' in N. unfold name_eqb in N. now rewrite term_eqb_refl in N.
  - apply (IH D No). destruct lk, its; try exact F; now destruct (nm_mem n (sy_data sy)).
  - now apply (IH D No).
Qed.

(** ## The two plans compared

    The validator compares the result that a call reads with the callee's
    return type. It accepts any return type when the call reads nothing. It
    also accepts any result from a [data] function, but such a function counts
    as variadic and never gets a fast call. *)
Lemma fast_target md f sig g s : Validate.valid md = Some true -> In (IFunc f) md -> direct_target (module_symbols md) (fn_name f) sig = Some (TImplementation g s) ->
  g = fn_name f /\ fn_ret f <> RData.
Proof.
  intros V I T. unfold direct_target in T. rewrite (own_symbol _ _ V I) in T. cbn [fe_variadic fe_sig entry_of] in T.
  destruct (variadic_func f) eqn:Va; [discriminate|]. destruct (_ && _)%bool; [|discriminate]. destruct (signature _ _); [|discriminate]. injection T as <- _.
  split; [reflexivity|]. intro E. unfold variadic_func in Va. rewrite E in Va. discriminate.
Qed.
(** A call that reads its result uses an area exactly when its callee does,
    and the sizes agree. *)
Theorem reader_agrees md classes r f args sig g s : Validate.valid md = Some true -> In (IFunc f) md ->
  Validate.valid_inst md classes (Call r (Global (fn_name f)) args) = true -> direct_target (module_symbols md) (fn_name f) sig = Some (TImplementation g s) ->
  r <> CVoid -> forall n, return_protocol (result_ret r) = Some (Buffer n) <-> return_protocol (fn_ret f) = Some (Buffer n).
Proof.
  intros V I Ok T Void n. destruct (fast_target _ _ _ _ _ V I T) as [_ Data]. cbn [Validate.valid_inst] in Ok. unfold Validate.valid_inst in Ok.
  assert (S : Validate.func_sig (fn_name f) md = Some (LocatedBindings.signature f)).
  { unfold Validate.func_sig. pose proof (LocatedBindings.direct_signature (fn_name f) md) as D. rewrite (Amd64ByteOpenLookup.valid_member_direct _ _ V I) in D. now rewrite D. }
  rewrite S in Ok. apply andb_prop in Ok as [Ok _]. apply andb_prop in Ok as [_ Ok]. apply andb_prop in Ok as [_ Ok].
  cbn [LocatedBindings.signature Validate.sig_ret] in Ok. pose proof (proj1 (large_result _ _ n V I)) as Big. unfold Validate.call_result_ok in Ok.
  assert (ND : term_eqb (Validate.eret (fn_ret f)) (TAtom "data") = false).
  { destruct (term_eqb _ _) eqn:E; [|reflexivity]. apply term_eqb_eq in E. destruct (fn_ret f) as [[]| | |]; try discriminate. now contradiction Data. }
  rewrite ND in Ok. cbn [orb] in Ok. destruct r as [|d k|rs]; [now contradiction Void| |].
  - apply andb_prop in Ok as [C _]. destruct (fn_ret f) as [k'| |ks|]; try discriminate. split; [destruct k; intro R; vm_compute in R; discriminate|intro R; destruct (Big R) as (ks & E & _); discriminate].
  - apply term_eqb_eq in Ok. destruct (fn_ret f) as [[]| |ks|] eqn:Rf; try discriminate. injection Ok as Ok.
    assert (ks = map snd rs) as ->; [|reflexivity]. clear - Ok. revert rs Ok. induction ks as [|k ks IH]; intros [|[d k'] rs] E; try discriminate; [reflexivity|].
    cbn [map snd] in E. injection E as K E. cbn [map snd]. f_equal; [destruct k, k'; try reflexivity; discriminate|now apply IH].
Qed.
Lemma call_void r : r = CVoid \/ r <> CVoid.
Proof. destruct r; [now left|right; discriminate..]. Qed.
(** This is the plan of a direct call. The last two parts compare the
    protocol q of the call with the callee. Only a call that ignores the
    result can miss an area that the callee expects. *)
Theorem direct_call md classes payload reads r f args acts g s q ws : Validate.valid md = Some true -> In (IFunc f) md ->
  Validate.valid_inst md classes (Call r (Global (fn_name f)) args) = true ->
  lower_inst (module_symbols md) payload reads (FPlain (Call r (Global (fn_name f)) args)) = Some (PAbi acts) -> In (AInvoke (TImplementation g s) q ws) acts ->
  g = fn_name f /\ (exists c, acts = [AOrigin;AReserveResult q;AInvoke (TImplementation g s) q ws;AResult q c;AReleaseResult q]) /\
  (forall n, q = Buffer n -> return_protocol (fn_ret f) = Some (Buffer n)) /\
  (forall n, return_protocol (fn_ret f) = Some (Buffer n) -> q = Buffer n \/ r = CVoid /\ q = Registers).
Proof.
  intros V I Ok L In0. cbn [lower_inst] in L. destruct (call_symbol_signature r args) as [sig|]; [|discriminate]. destruct (direct_target _ _ sig) as [target|] eqn:T; [|discriminate].
  unfold Abi.fast_result in L. destruct (return_protocol (result_ret r)) as [ret|] eqn:R; [|discriminate]. cbv beta iota zeta in L. cbn [fst snd] in L.
  assert (None' : small_copy (module_symbols md) (fn_name f) r args = None).
  { unfold small_copy,nm_mem. rewrite (own_symbol _ _ V I). repeat match goal with |- context [match ?e with _ => _ end] => is_var e; destruct e; try reflexivity end; cbn [negb]; now rewrite !andb_false_r. }
  rewrite None' in L. injection L as <-. cbn [In] in In0. destruct In0 as [E|[E|[E|[E|[E|[]]]]]]; try discriminate. injection E as -> -> <-.
  destruct (fast_target _ _ _ _ _ V I T) as [-> _]. split; [reflexivity|]. split; [eexists; reflexivity|].
  destruct (call_void r) as [->|Void].
  - cbn in R. vm_compute in R. injection R as <-. split; [discriminate|]. intros n _. right. now split.
  - pose proof (reader_agrees _ _ _ _ _ _ _ _ V I Ok T Void) as A. rewrite R in A. split; [intros n ->; now apply A|]. intros n B. apply A in B. left. congruence.
Qed.
(** The later theorems take this agreement as a premise. A call that reserves
    an area supplies it. *)
Corollary callee_agrees md classes payload reads r f args acts g s n ws p : Validate.valid md = Some true -> In (IFunc f) md ->
  Validate.valid_inst md classes (Call r (Global (fn_name f)) args) = true ->
  lower_inst (module_symbols md) payload reads (FPlain (Call r (Global (fn_name f)) args)) = Some (PAbi acts) ->
  In (AInvoke (TImplementation g s) (Buffer n) ws) acts -> lower_function (module_symbols md) f = Some p -> pl_return p = Buffer n.
Proof.
  intros V I Ok L In0 Low. destruct (direct_call _ _ _ _ _ _ _ _ _ _ _ _ V I Ok L In0) as (_ & _ & A & _). specialize (A n eq_refl). rewrite (plan_return _ _ _ Low) in A. congruence.
Qed.
