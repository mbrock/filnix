(** A function can check a buffer once and then write several
    fields. The stores can overlap and the optimizer can send
    many of them through the same [[check]]. We ask whether
    the allocated AMD64 code still has permission for each
    store, even the ones that another store overwrites.

    We start with the checked IR. The input describes the
    size of the buffer, the value of its first word and
    an arbitrary list of updates. Validation must rule out
    offsets that would take a store outside the buffer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive field_size := ByteField | HalfField | IntField | LongField.

Definition field_width sz :=
  match sz with
  | ByteField => Wb | HalfField => Wh | IntField => Ww | LongField => Wl
  end.

Record field := Field {
  field_kind : field_size;
  field_off : Z;
  field_value : Z
}.

Definition write_field f :=
  ir{ store (field_width (field_kind f)) [%"span" + (field_off f)] <- #(field_value f) }.

Definition patch_insts n x fs :=
  ir[ %"span" : A = (Check 0 n Write 1) %"p";
      store Wl [%"span" + 0] <- #x ] ++ map write_field fs.

Definition patch_function n x fs :=
  ir_fn{ "export" "patch"(P %"p") -> RVoid {
    @"entry": code (patch_insts n x fs) => ret void
  } }.

Definition patch_module n x fs := [IFunc (patch_function n x fs)].

(** The upper limit comes from the signed immediate in
    the comparison sequence. The IR validator accepts
    larger checks that the backend cannot encode. *)
Definition patches md :=
  exists n x fs, n <= 2147483647 /\ md = patch_module n x fs.

Definition patch_examples :=
  [Field ByteField 7 255;Field HalfField 6 (-1);
   Field IntField 1 4294967295;Field LongField 0 (2^40)].

Example field_boundaries :
  valid (patch_module 8 0 patch_examples) = Some true /\
  valid (patch_module 8 0 [Field HalfField 7 1]) = Some false /\
  valid (patch_module 8 0 [Field ByteField (-1) 0]) = Some false /\
  valid (patch_module 7 0 []) = Some false /\
  valid (patch_module (2^31) 0 []) = Some true.
Proof. vm_compute. repeat split. Qed.

(** ## What validation proves

    The validator has two ways to justify a store. It can
    find a single covering check or use the hull
    of several ranges. Here the only range comes from the
    first store. Taking its hull cannot authorize more bytes. *)

Definition inside n f :=
  0 <= field_off f /\ field_off f + width_bytes (field_width (field_kind f)) <= n.

Lemma self_distance once p :
  pointer_distance once (Tmp p) (Tmp p) = None \/
  pointer_distance once (Tmp p) (Tmp p) = Some 0.
Proof.
  unfold pointer_distance, guard_chain, exact_base, once_has.
  generalize 63%nat. intro fuel.
  cbn [guard_chain_go first_some].
  destruct (lookup p once) as [d|] eqn:Def.
  - right. cbn [Z.eqb andb]. unfold name_eqb. now rewrite term_eqb_refl.
  - now left.
Qed.

Definition authority n := mkFact (TAtom "span") (Tmp (TAtom "p")) 0 n Write 1.

Lemma field_size_align f :
  access_size_align (XWidth (field_width (field_kind f))) =
    (width_bytes (field_width (field_kind f)),1).
Proof. now destruct f as [[] d v]. Qed.

Lemma field_test once n f :
  covered_access (write_field f) (TAtom "span") 0 n Write 1 ||
    hull_covered (write_field f) (TAtom "span") (Tmp (TAtom "p")) 0 1 [authority n] once = true ->
  inside n f.
Proof.
  unfold inside. rewrite orb_true_iff. intros [Direct|Hull].
  - unfold covered_access in Direct. cbn [write_field raw_access] in Direct.
    rewrite field_size_align, !andb_true_iff in Direct. rewrite !Z.leb_le in Direct. tauto.
  - pose proof (self_distance once (TAtom "p")) as Dist.
    unfold hull_covered in Hull. revert Dist Hull.
    generalize pointer_distance. intros distance Dist Hull.
    cbn [write_field raw_access] in Hull.
    rewrite field_size_align in Hull.
    cbn [flat_map authority f_p f_lo f_hi f_r] in Hull.
    destruct Dist as [Absent|Same].
    + rewrite Absent in Hull. cbn [app existsb] in Hull. now rewrite !andb_false_r in Hull.
    + rewrite Same, !Z.add_0_r in Hull.
      destruct (near_offset 0 && near_offset 0 && near_offset n);
        cbn [app existsb] in Hull.
      * rewrite !orb_false_r, !andb_true_iff, !Z.leb_le in Hull. tauto.
      * now rewrite !andb_false_r in Hull.
Qed.

Lemma field_rest s f fs n :
  checked_inst_rest s (write_field f) (map write_field fs) [authority n] =
    if covered_access (write_field f) (TAtom "span") 0 n Write 1 ||
       hull_covered (write_field f) (TAtom "span") (Tmp (TAtom "p")) 0 1 [authority n] (s_once s)
    then Some (map write_field fs,[authority n]) else None.
Proof. now destruct f as [[] d v]. Qed.

Lemma field_walk s n fs fuel out :
  checked_insts s fuel (map write_field fs) [authority n] = Some out ->
  Forall (inside n) fs.
Proof.
  revert fuel. induction fs as [|f fs IH]; intros fuel Checked; [constructor|].
  destruct fuel as [|fuel]; [discriminate|].
  cbn [map checked_insts] in Checked.
  rewrite field_rest in Checked. destruct (_ || _) eqn:Test; [|discriminate]. constructor.
  - exact (field_test _ _ _ Test).
  - exact (IH _ Checked).
Qed.

(** ## From module validation to byte intervals

    A module containing a check must pass the
    [[evidence-pass|evidence pass]]. For a single entry block the pass starts with
    no facts. The first store must fit in the checked range
    before any later store can reuse that fact. *)

Lemma validated_sources md f :
  valid md = Some true -> module_checked md = true -> In (IFunc f) md ->
  exists doms, evidence_pass (stage_sources md f doms) f = true.
Proof.
  unfold valid. intros Valid Stage Member.
  destruct (existsb _ md); [discriminate|]. injection Valid as Items.
  unfold valid_items in Items. apply andb_true_iff in Items as [_ Items].
  apply forallb_forall with (x := IFunc f) in Items; [|exact Member].
  change (valid_func md f = true) in Items. unfold valid_func in Items.
  destruct (fn_blocks f) as [|b bs]; [discriminate|].
  destruct (Cfg.block_intervals (b :: bs)) as [doms|]; [|discriminate].
  apply andb_true_iff in Items as [_ Pass]. rewrite Stage in Pass.
  cbn [negb orb] in Pass. unfold stage_func in Pass.
  apply andb_true_iff in Pass as [Pass _]. apply andb_true_iff in Pass as [Pass _].
  exists doms. exact Pass.
Qed.

Lemma validated_evidence md f :
  valid md = Some true -> module_checked md = true -> In (IFunc f) md ->
  exists s, evidence_pass s f = true.
Proof.
  intros Valid Stage Member.
  destruct (validated_sources _ _ Valid Stage Member) as (doms & Pass).
  eexists. exact Pass.
Qed.

Lemma patch_first s n x fs :
  checked_inst_rest s ir{ %"span" : A = (Check 0 n Write 1) %"p" }
    (ir{ store Wl [%"span" + 0] <- #x } :: map write_field fs) [] =
    if 8 <=? n then Some (map write_field fs,[authority n]) else None.
Proof.
  cbn [checked_inst_rest proof_use covered_access raw_access access_size_align width_bytes].
  rewrite Z.add_0_l. destruct (8 <=? n); reflexivity.
Qed.

Theorem patch_bounds n x fs :
  valid (patch_module n x fs) = Some true ->
  8 <= n /\ Forall (inside n) fs.
Proof.
  intro Valid.
  destruct (validated_evidence _ (patch_function n x fs) Valid eq_refl (or_introl eq_refl))
    as (s & Pass).
  unfold evidence_pass in Pass.
  cbn [patch_function fn_blocks fold_left b_insts] in Pass.
  destruct (checked_insts _ _ _ _) as [out|] eqn:Walk; [|discriminate].
  change (checked_insts s (S (List.length (patch_insts n x fs)))
    (patch_insts n x fs) [] = Some out) in Walk.
  cbn [patch_insts app checked_insts] in Walk.
  rewrite patch_first in Walk. destruct (8 <=? n) eqn:Size; [|discriminate].
  split; [now apply Z.leb_le|].
  eapply field_walk. exact Walk.
Qed.
