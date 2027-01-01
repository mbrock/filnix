(** A weak directive in the implementation namespace comes from a
    function header. That same header defines the label, so the
    assembler's check for duplicate labels identifies its owner. *)
From Stdlib Require Import List String Bool.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Abi Layout Emit EmitModule Regs Amd64Compiled Amd64AuditCompiler
  Amd64Labels Amd64Survives Amd64StaticUsesLines Amd64EmitListing SelectNames WeakLines.
From Backend Require WeakMoves WeakAdapters WeakBlocks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition symbol f pl rc := impl_symbol (pl_sig (entry_plan f pl)) (cx_name (rc_cx rc)).

Lemma defines sy f pl rc : lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  In (symbol f pl rc) (item_names sy (IFunc f)).
Proof.
  intros L C. cbn [item_names]. rewrite L,C. apply in_or_app. left.
  unfold allocated_head,symbol_lines. cbn zeta. rewrite !symbolic_labels_app.
  apply in_or_app. left. apply in_or_app. right. apply in_or_app. right. now left.
Qed.

Lemma header f pl rc name : direct name -> In (Dir (DWeak (LSym name))) (allocated_listing f pl rc) ->
  name = symbol f pl rc /\ pl_linkage (entry_plan f pl) = TAtom "weak".
Proof.
  intros D Hit. unfold allocated_listing,allocated_head,symbol_lines in Hit. cbn zeta in Hit.
  assert (Tail : clean (allocated_tail f pl rc)) by (scan ltac:(simple apply WeakAdapters.objects)).
  apply in_app_iff in Hit as [Head|Rest].
  2: { exfalso. exact (join _ _ (WeakBlocks.blocks _ _ _ empty) Tail name D Rest). }
  apply in_app_iff in Head as [Start|Entry].
  2: { exfalso. revert Entry.
       apply (fun ls (C : clean ls) => C name D).
       scan ltac:(first [simple apply WeakMoves.shim | simple apply WeakMoves.prologue]). }
  apply in_app_iff in Start as [[Bad|[Bad|[]]]|Start]; try discriminate.
  apply in_app_iff in Start as [Link|[Bad|[Bad|[]]]]; try discriminate.
  unfold linkage_globl in Link. destruct (pl_linkage _) as [a| | |]; try contradiction.
  destruct (String.eqb a "export"); [destruct Link as [Bad|[]]; discriminate|].
  destruct (String.eqb a "weak") eqn:W; [|contradiction]. apply String.eqb_eq in W.
  destruct Link as [Eq|[]]. injection Eq as <-. subst a. now split.
Qed.

Definition owner sy name it := exists f pl rc, it = IFunc f /\ lower_function sy f = Some pl /\
  allocated_context sy f pl = Some rc /\ name = symbol f pl rc /\ fn_linkage f = TAtom "weak".

Lemma piece sy it ls name : item_piece_allocated sy it tt = Some ls -> direct name ->
  In (Dir (DWeak (LSym name))) (List.concat ls) -> owner sy name it.
Proof.
  unfold item_piece_allocated,item_code_allocated. destruct it as [f| |n lk a xs|n lk t]; try discriminate.
  - destruct (lower_function sy f) as [pl|] eqn:L; [|discriminate]. rewrite allocation_listing.
    destruct (allocated_context sy f pl) as [rc|] eqn:C; [|discriminate]. injection 1 as <-.
    cbn [wrap_single_lines List.concat]. rewrite app_nil_r. intros D Hit.
    destruct (header _ _ _ _ D Hit) as [N Weak]. exists f,pl,rc. repeat split; try assumption.
    unfold entry_plan,share_param_lowers in Weak. destruct (shared_flights f); change (pl_linkage pl = TAtom "weak") in Weak;
      unfold lower_function in L;
      repeat match type of L with (match ?x with _ => _ end) = _ => destruct x; [|discriminate] end;
      injection L as <-; exact Weak.
  - injection 1 as <-. cbn [wrap_single_lines List.concat]. rewrite app_nil_r. intros D Hit.
    exact (False_rect _ (data _ _ _ _ name D Hit)).
  - injection 1 as <-. cbn [wrap_single_lines List.concat]. rewrite app_nil_r. intros D Hit.
    exact (False_rect _ (alias _ _ _ _ name D Hit)).
Qed.

Lemma emitted sy md its os name :
  force_pieces (map (item_piece_allocated sy) its ++ [thunks_piece_allocated sy md; end_piece]) = Some os ->
  direct name -> In (Dir (DWeak (LSym name))) (output_lines os) ->
  exists it, In it its /\ owner sy name it.
Proof.
  unfold force_pieces,output_lines. revert os. induction its as [|it its IH]; intros os.
  - unfold thunks_piece_allocated,end_piece. cbn [map app all_some].
    destruct (lower_thunks sy md) as [ts|]; [|discriminate]. injection 1 as <-.
    cbn [List.concat app]. rewrite concat_app,<- flat_map_concat_map. intros D Hit. exfalso.
    refine (join _ _ (each _ _ WeakAdapters.thunk) _ name D Hit). lines.
  - cbn [map app all_some]. destruct (item_piece_allocated sy it tt) as [ls|] eqn:P; [|discriminate].
    destruct (all_some _ _) as [rest|]; [|discriminate]. injection 1 as <-.
    cbn [List.concat]. rewrite concat_app,in_app_iff. intros D [Hit|Hit].
    + exists it. split; [now left|exact (piece _ _ _ _ P D Hit)].
    + destruct (IH rest eq_refl D Hit) as (x & X & Own). exists x. split; [now right|exact Own].
Qed.

Theorem private md os n : force_pieces (module_code_allocated md) = Some os ->
  ~ In (Dir (DWeak (LSym (private_label n)))) (output_lines os).
Proof.
  intros Built Hit. destruct (emitted _ _ _ _ _ Built (Private n) Hit) as (it & _ & f & pl & rc & _ & _ & _ & Bad & _).
  discriminate.
Qed.

Lemma separate (xs ys : list string) n : NoDup (xs ++ ys) -> In n xs -> In n ys -> False.
Proof.
  intros U I J. apply in_split in I as (pre & post & ->). rewrite <- app_assoc in U.
  apply NoDup_remove_2 in U. apply U. apply in_or_app. right. apply in_or_app. now right.
Qed.

Lemma unique sy its x y n : NoDup (flat_map (item_names sy) its) -> In x its -> In y its ->
  In n (item_names sy x) -> In n (item_names sy y) -> x = y.
Proof.
  induction its as [|it its IH]; [contradiction|]. cbn [flat_map]. intros U [<-|X] [<-|Y] A B.
  - reflexivity.
  - exfalso. eapply separate; [exact U|exact A|]. apply in_flat_map. now exists y.
  - exfalso. eapply separate; [exact U|exact B|]. apply in_flat_map. now exists x.
  - apply NoDup_app_remove_l in U. now apply IH.
Qed.

Theorem implementation md os f pl rc : force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  fn_linkage f <> TAtom "weak" -> ~ In (Dir (DWeak (LSym (symbol f pl rc)))) (output_lines os).
Proof.
  intros Built U F L C Strong Hit. apply unique_labels_spec in U.
  rewrite (file_names _ _ _ _ Built) in U. apply NoDup_app_remove_r in U.
  destruct (emitted _ _ _ _ _ Built (Implementation _ _) Hit) as (it & I & g & p & r & -> & Low & Alloc & E & Weak).
  pose proof (defines _ _ _ _ Low Alloc) as G. rewrite <- E in G.
  pose proof (unique _ _ _ _ _ U F I (defines _ _ _ _ L C) G) as Same.
  injection Same as <-. exact (Strong Weak).
Qed.
