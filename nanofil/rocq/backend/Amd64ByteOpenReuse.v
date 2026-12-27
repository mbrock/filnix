(** We prove when the compiler redirects a checked byte
    load to an earlier word check. The argument uses the
    facts available at the load, so it need not know which
    blocks delivered them. We then derive these facts in
    a function with a symbolic name, literal and offset. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate ValidFast.
From Backend Require Import CheckReuse CheckRenew HalfCheck Checks.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Redirecting an access

    The optimizer groups earlier checks by the root of their
    pointer. If the newest check for this root covers the
    byte, we can delete the new check and redirect the read.
    The rest of the block sees the effect of defining the
    destination of the load. *)

Lemma word_covers_byte d :
  0 <= d < 8 -> subsumes 0 8 Write 1 (0 + d) (1 + d) Read 1 = true.
Proof.
  intro Range. unfold subsumes. rewrite !Z.mod_1_r.
  rewrite !andb_true_iff, !Z.leb_le. repeat split; try reflexivity; lia.
Qed.

Theorem forward_byte_tail info once rep st root k lo q x y guard pointer rest tail :
  0 <= k - lo < 8 -> single_proof info (TAtom q) = true ->
  base_of info (Tmp (TAtom x)) = (root,k) ->
  nm_find (root_key root) (fs_by_root st) =
    Some ((lo,mkFact (TAtom guard) pointer 0 8 Write 1) :: rest) ->
  let access := ir{ %y : W = (RawLoad (LdNarrow Ub) 0) %q } in
  reused_insts RForward once rep info st
    (ir{ %q : A = (Check 0 1 Read 1) %x } :: access :: tail) =
  let '(more,exit_) := reused_insts RForward once rep info (after_def info access st) tail in
  (ir{ %y : W = (RawLoad (LdNarrow Ub) (k - lo)) %guard } :: more,exit_).
Proof.
  intros Range Once Base Bucket. cbv zeta.
  cbn [reused_insts]. rewrite Base,Bucket.
  unfold reuse_access, scalar_access, name_eqb. rewrite term_eqb_refl.
  unfold covering. cbn [find_subsuming f_lo f_hi f_r f_al f_q].
  now rewrite (word_covers_byte _ Range), Once.
Qed.

(** ## The two blocks

    A first check at the store records a writable interval.
    The sole edge to the next block carries its fact. The
    pointer addition in that block preserves the root and
    supplies the displacement. *)

Definition before_reuse nm n d :=
  ir_fn{ "export" nm(P %"p") -> (RClass W) {
    @"entry":
      %"chk0" : A = (Check 0 8 Write 1) %"p";
      store Wl [%"chk0" + 0] <- #n
      => goto "next";
    @"next":
      %"a" = %"p" +p #d;
      %"chk1" : A = (Check 0 1 Read 1) %"a";
      %"y" : W = (RawLoad (LdNarrow Ub) 0) %"chk1"
      => ret %"y"
  } }.

Definition named_byte nm n d :=
  ir_fn{ "export" nm(P %"p") -> (RClass W) {
    @"entry":
      %"chk0" : A = (Check 0 8 Write 1) %"p";
      store Wl [%"chk0" + 0] <- #n
      => goto "next";
    @"next":
      %"a" = %"p" +p #d;
      %"y" : W = (RawLoad (LdNarrow Ub) d) %"chk0"
      => ret %"y"
  } }.

Definition byte_tail nm n d :=
  let f := before_reuse nm n d in
  let info := build_names_info f in
  let st := state_add info (mkFact (TAtom "chk0") (Tmp (TAtom "p")) 0 8 Write 1) state_empty in
  reused_insts RForward (single_definitions_fast f) nm_empty info st
    [ir{ %"chk1" : A = (Check 0 1 Read 1) %"a" };
     ir{ %"y" : W = (RawLoad (LdNarrow Ub) 0) %"chk1" }].

Lemma byte_tail_result nm n d :
  0 <= d < 8 ->
  fst (byte_tail nm n d) = [ir{ %"y" : W = (RawLoad (LdNarrow Ub) d) %"chk0" }].
Proof.
  intro Range. unfold byte_tail. cbv zeta.
  set (f := before_reuse nm n d).
  set (info := build_names_info f).
  set (st := state_add info _ state_empty).
  assert (Base : base_of info (Tmp (TAtom "a")) = (Tmp (TAtom "p"), d)).
  { change ((Tmp (TAtom "p"), d + 0) = (Tmp (TAtom "p"),d)). now rewrite Z.add_0_r. }
  rewrite (forward_byte_tail info (single_definitions_fast f) nm_empty st
    (Tmp (TAtom "p")) d 0 "chk1" "a" "y" "chk0" (Tmp (TAtom "p")) [] []
    ltac:(lia) eq_refl Base eq_refl). now rewrite Z.sub_0_r.
Qed.

Lemma forward_byte md nm n d :
  0 <= d < 8 ->
  reuse_checks_func md RForward (before_reuse nm n d) = named_byte nm n d.
Proof.
  intro Range. pose proof (byte_tail_result nm n d Range) as Result.
  change (mkFunc (TAtom nm) (TAtom "export") (RClass W) [(P,TAtom "p")]
    (ir_blk{ @"entry":
      %"chk0" : A = (Check 0 8 Write 1) %"p";
      store Wl [%"chk0" + 0] <- #n => goto "next" } ::
      (let '(ins,_) :=
        (let '(rest,exit_) := byte_tail nm n d in (ir{ %"a" = %"p" +p #d } :: rest,exit_))
        in [mkBlock (TAtom "next") [] ins ir{ ret %"y" }])) = named_byte nm n d).
  destruct (byte_tail nm n d) as [ins out]. cbn [fst] in Result. now rewrite Result.
Qed.

(** ## The combined passes act locally

    The forward mode does not consult the other items in
    the module. Renewal and half checks also operate on
    individual functions, so the entire selection is a map. *)

Definition combined_item it :=
  half_checks_item (renew_checks_item RNAny (reuse_checks_item [] RForward it)).

Theorem combined_items md : checks_module CMCombined md = map combined_item md.
Proof.
  unfold checks_module, combined_module, forwarded_module, half_checks_module,
    renew_checks_module, reuse_checks_module.
  rewrite !map_map. apply map_ext. intro it. destruct it; reflexivity.
Qed.

Theorem combined_byte nm n d :
  0 <= d < 8 ->
  combined_item (IFunc (before_reuse nm n d)) = IFunc (named_byte nm n d).
Proof.
  intro Range. unfold combined_item. cbn [reuse_checks_item].
  rewrite (forward_byte _ _ _ _ Range). reflexivity.
Qed.
