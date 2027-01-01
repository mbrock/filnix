(** Converting a pointer to a long keeps only the address. The
    emitter can omit the move when the long inherits the pointer's
    register. A spilled result goes through RAX, which
    the allocator never assigns to a [[temporary]]. *)
From Stdlib Require Import List Bool String.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Emit Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled
  Located LocatedAllocation SelectDriver SelectLet SelectCompare SelectSpill
  SelectLoadForm SelectFlightInputs SelectAddress SelectFamilies.
From Backend Require LocatedBindings SelectOrigin SelectJumpInput SelectCopyItems
  SelectPointerCopyItems SelectObligations SelectIdentity.
Import ListNotations.

Lemma home x n k : word_input x k (Tmp n) = true ->
  kept x n = true /\ has_temp x n k = true /\ has_location (context x) n = true.
Proof.
  unfold word_input,register_input,spilled,kept,has_location.
  cbn [placement_of allocated_placement pm_home]. unfold temp_home,key_pm_loc.
  destruct (has_home _ _ _); [|discriminate]. destruct (nm_find _ _).
  - rewrite orb_false_r. auto.
  - destruct (slot _ _); [|discriminate]. cbn. auto.
Qed.

(** An empty address load also rules out a trailing store. Its target
    must be the source register, rather than the scratch register. *)
Lemma silent x n eb off idx d p :
  action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d L Ptoi [Tmp p])))) ->
  word_input x L (Tmp d) = true -> word_input x P (Tmp p) = true ->
  address_lines (context x) d (Tmp p) = [] -> fam_silent x = true.
Proof.
  intros Act D S Empty. destruct (home _ _ _ D) as (Kd & Td & _).
  destruct (home _ _ _ S) as (Kp & Tp & _).
  unfold address_lines in Empty. destruct (nm_find d _) as [r|] eqn:Dst.
  2: { unfold rload_into in Empty. destruct (nm_find p _) as [s|].
       - destruct s; discriminate.
       - unfold with_slot in Empty. destruct (slot _ _); discriminate. }
  destruct (SelectPointerCopyItems.address _ _ _ Empty) as (q & E & Src). injection E as <-.
  assert (Share : shared_register x d p = true).
  { unfold shared_register. cbn [placement_of allocated_placement pm_home].
    unfold temp_home,key_pm_loc. unfold kept in Kd,Kp. rewrite Kd,Kp,Dst,Src. destruct r; reflexivity. }
  assert (Lines : emitted x = []).
  { unfold emitted. rewrite Act,address_code. unfold address_lines. now rewrite Dst,Empty. }
  unfold fam_silent. rewrite Act. cbn [SelectIdentity.same_input]. unfold silent_word.
  now rewrite Td,Tp,Share,Lines.
Qed.

Lemma complete md sy x n eb off idx d k args :
  valid md = Some true -> In (IFunc (fn x)) md -> lower_function sy (fn x) = Some (lowered x) ->
  allocated_context sy (fn x) (lowered x) = Some (context x) -> In eb (allocated_blocks (lowered x)) ->
  In (EPlain idx (PInst (FPlain (Let d k Ptoi args)))) (eb_insts eb) ->
  action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k Ptoi args)))) ->
  fam_address x = true \/ fam_silent x = true.
Proof.
  intros V M Low C B I Act.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Let d k Ptoi args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  assert (Kind : k = L).
  { destruct k; try reflexivity; cbn [valid_inst] in U; repeat rewrite andb_true_iff in U;
      destruct U as [[[_ Bad] _] _]; discriminate. }
  subst k. cbn [valid_inst op_arg_classes] in U. repeat rewrite andb_true_iff in U.
  destruct U as [_ [Len Uses]]. destruct args as [|v [|w vs]]; try discriminate.
  cbn [combine forallb fst snd] in Uses. apply andb_true_iff in Uses as [Use _].
  assert (Def : In (d,L) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d L Ptoi [v]). split; [exact Src|now left]. }
  assert (Live : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact I|now left]. }
  pose proof (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Def eq_refl Live)) as D.
  destruct (home _ _ _ D) as (_ & _ & Dest).
  destruct v as [p|z|g]; [| |discriminate].
  2: { left. unfold fam_address,let_family. rewrite Act. cbn [address_ok]. rewrite Dest.
       destruct (address_lines (context x) d (Const z)) eqn:E; [|reflexivity].
       exfalso. exact (proj1 (SelectCopyItems.literal z false (nm_find d (rc_reg (context x)))) E). }
  unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (q & Name & Input). apply name_eqb_true in Name. subst q.
  assert (Ptr : h = P) by (destruct h; discriminate || reflexivity). subst h.
  pose proof (SelectCopyItems.material _ _ _ _ _ _ _ _ Low B I (or_introl eq_refl)
    (LocatedBindings.inventory_in _ _ Input) eq_refl) as Kept.
  pose proof (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Input eq_refl Kept)) as S.
  destruct (address_lines (context x) d (Tmp p)) eqn:Lines.
  - right. exact (silent _ _ _ _ _ _ _ Act D S Lines).
  - left. destruct (home _ _ _ S) as (K & T & Place).
    unfold fam_address,let_family. rewrite Act. cbn [address_ok arg_ok flight_arg_val].
    change (temp x p P = true) in T. rewrite Dest,Lines,K,T. unfold has_location in Place. unfold locate.
    destruct (nm_find _ _); [reflexivity|]. destruct (slot _ _); discriminate || reflexivity.
Qed.

Theorem enumerated borrowed enabled md os x n eb off idx d k args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k Ptoi args)))) ->
  family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act.
  assert (Covered : fam_address x = true \/ fam_silent x = true).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    set (x := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Let d k Ptoi args)))))).
    exact (complete md _ x n eb off idx d k args V (nth_error_In _ _ At) Low C
      (nth_error_In _ _ Block) (nth_error_In _ _ Op) eq_refl). }
  unfold family_with. destruct Covered as [H|H]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.
