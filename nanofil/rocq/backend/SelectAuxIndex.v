(** The [[collector]] counts up from the frame link, while the
    instruction uses an offset measured down from the base pointer.
    We relate both offsets to the position of the declaration. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan PlanTerm Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Gimso SelectAuxLayout.
From Backend Require Amd64AllocatedOffsets RegsProof.
Import ListNotations.
Local Open Scope Z_scope.

Lemma final_key base pre post tab start k : ~ In k post ->
  nm_find (key_term k) (fst (fold_left (lower_slot base) (pre ++ k::post) (tab,start))) =
    Some (base-16-8*(start+Zlength pre)).
Proof.
  intros Last. revert tab start. induction pre as [|x pre IH]; intros tab start.
  - assert (Keep : forall ks t j, ~ In k ks ->
      nm_find (key_term k) (fst (fold_left (lower_slot base) ks (t,j))) = nm_find (key_term k) t).
    { induction ks as [|a ks Step]; intros t j Miss; [reflexivity|]. cbn [fold_left lower_slot].
      rewrite Step by (intro Bad; apply Miss; now right). rewrite nm_find_add.
      destruct (name_eqb _ _) eqn:E; [|reflexivity]. apply term_eqb_eq,RegsProof.key_term_inj in E.
      subst a. elim Miss. now left. }
    cbn [app fold_left lower_slot]. rewrite Keep,nm_find_add,term_eqb_refl,Zlength_correct by assumption.
    cbn [length]. rewrite Z.add_0_r. reflexivity.
  - cbn [app fold_left lower_slot]. rewrite IH,!Zlength_correct. cbn [length]. f_equal. lia.
Qed.

Definition first_aux p := Zlength (fr_roots (pl_frame p)) - Zlength (pl_sites p) - pl_nlocals p.

Lemma named_index md f pl rc x n before after d : let sy := module_symbols md in
  validated md -> In (IFunc f) md -> lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  local_objects f = before ++ (x,n)::after -> slot (rc_cx rc) (KStackAux x) = Some d ->
  d = cx_base (rc_cx rc)-16-8*(first_aux (entry_plan f pl)+Zlength before).
Proof.
  intros sy Valid Fn Lower Ctx Decl Slot.
  destruct (suffix_layout _ _ _ Lower) as (pre & post & Roots & Sites & Size & End).
  assert (Start : first_aux (entry_plan f pl) = Zlength pre).
  { unfold first_aux. rewrite Roots,<- Sites,<- Size,!Zlength_correct,!length_app,length_map. lia. }
  rewrite Start. pose proof (proj1 (suffix _ _ _ x Lower)) as Alias.
  pose proof (last_declaration _ _ _ _ _ _ Valid Fn Decl) as Last.
  rewrite Decl,map_app in Roots.
  set (keys := fun l : name * Z => KStackAux (fst l)).
  assert (R : fr_roots (pl_frame (entry_plan f pl)) = (pre ++ map keys before) ++ KStackAux x :: (map keys after ++ post)).
  { rewrite Roots. unfold keys. now rewrite <- !app_assoc. }
  assert (Miss : ~ In (KStackAux x) (map keys after ++ post)).
  { rewrite in_app_iff. intros [H|H]; [|exact (End x H)]. apply in_map_iff in H as [[y k] [Eq Member]].
    unfold keys in Eq. injection Eq as Eq. cbn in Eq. subst y.
    apply Bool.diff_true_false. symmetry. rewrite <- Last. apply existsb_exists. exists (x,k). split; [exact Member|apply term_eqb_refl]. }
  unfold allocated_context in Ctx. destruct (number_func_blocks _ _) as [[[tm cm] names] total].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection Ctx as <-.
  unfold slot in Slot. cbn [rc_cx] in Slot |- *. set (p := entry_plan f pl) in *.
  unfold build_rctx in Slot |- *. cbn zeta in Slot |- *.
  destruct (fold_left plain_slot _ _) as [[slots locals] used]. destruct (place_callee_saves _ _ _) as [saves bytes].
  destruct (fold_left (lower_slot _) _ _) as [tab idx] eqn:Table in Slot |- *. cbn [cx_slots cx_base] in Slot |- *.
  destruct (Amd64AllocatedOffsets.source_key _ _ _ _ Slot) as (src & [<-|Bad] & Found); [|now elim (Alias src)].
  rewrite R in Table. match type of Table with fold_left (lower_slot ?base) _ _ = _ =>
    pose proof (final_key base (pre ++ map keys before) _ slots 0 _ Miss) as Key end.
  rewrite Table in Key. cbn [fst] in Key. rewrite Found in Key.
  replace (Zlength (pre ++ map keys before)) with (Zlength pre + Zlength before) in Key by
    (rewrite !Zlength_correct,length_app,length_map; lia).
  rewrite <- R in Key. now injection Key as ->.
Qed.

Lemma index_name sy f pl i : let p := entry_plan f pl in lower_function sy f = Some pl ->
  first_aux p <= i < Zlength (fr_roots (pl_frame p)) - Zlength (pl_sites p) ->
  exists before x n after, local_objects f = before ++ (x,n)::after /\ i = first_aux p + Zlength before.
Proof.
  intros p Lower Range. destruct (suffix_layout _ _ _ Lower) as (pre & post & Roots & Sites & Size & End).
  fold p in Size. assert (Len : 0 <= i-first_aux p < Zlength (local_objects f)) by (rewrite Size; unfold first_aux in *; lia).
  rewrite Zlength_correct in Len. destruct (nth_error (local_objects f) (Z.to_nat (i-first_aux p))) as [[x n]|] eqn:E.
  - apply nth_error_split in E as (before & after & Eq & L). exists before,x,n,after. split; [exact Eq|rewrite Zlength_correct; lia].
  - apply nth_error_None in E. lia.
Qed.
