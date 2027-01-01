(** A call through a pointer consumes the proof that the pointer
    denotes a function. Fusion ignores source locations, but the
    [[validator]] requires the call to follow its check immediately.
    We recover the pair and the exact point where the caller resumes. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance Evidence Walk.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitInst Regs Amd64StaticUsesLines
  Amd64Survives Amd64EmitAllocation Amd64Compiled Amd64Lowering LocatedBranch SelectDriver
  SelectLayout SelectAccessSource SelectFamilies SelectWindows SelectOperands.
From Backend Require SelectDirect SelectPacket SelectPollLayout SelectRep SelectObligations
  SelectInvokeItems LocatedAbi Amd64FullCheck Amd64Word Amd64ReuseCursor Amd64ReusePosition.
Import ListNotations.
Local Open Scope Z_scope.

Definition actions p sig q ws c size cells need results :=
  [AOrigin; AReserveResult q; ADispatch p sig q ws c size cells need results; AReleaseResult q].

Lemma origin sy payload reads fi acts p sig q ws c size cells need results :
  lower_inst sy payload reads fi = Some (PAbi acts) -> In (ADispatch p sig q ws c size cells need results) acts ->
  exists d args, fi = FCall d p args /\ call_signature d args = Some sig /\ Abi.fast_result d = Some (q,c) /\
    fast_args args = ws /\ size = 8 * Zlength args /\ cells = generic_args args /\
    generic_result d = (need,results) /\ acts = actions p sig q ws c size cells need results.
Proof.
  intros L I. destruct fi as [i|o a|a|r ptr args]; try (cbn [lower_inst] in L; discriminate).
  - destruct i as [d k o xs| | | |r v args| |x sz| | | |]; [| | | |destruct v as [?|?|n]| | | | | |];
      cbn [lower_inst] in L; try discriminate.
    + destruct o; try discriminate; destruct k; try discriminate;
        repeat match type of L with context [match ?e with _ => _ end] => destruct e; try discriminate end;
        injection L as <-; cbn in I; intuition discriminate.
    + destruct (call_symbol_signature _ _) as [s|]; [|discriminate]. destruct (direct_target _ _ _); [|discriminate].
      destruct (Abi.fast_result _) as [[ret ch]|]; [|discriminate]. cbv beta iota zeta in L.
      destruct (small_copy _ _ _ _) as [a|] eqn:Small; injection L as <-.
      * destruct (LocatedAbi.copy_filter _ _ _ _ _ Small) as (dst & src & len & ->). cbn in I. intuition discriminate.
      * cbn in I. intuition discriminate.
    + injection L as <-. cbn in I. intuition discriminate.
  - cbn [lower_inst] in L. destruct (call_signature _ _) as [s|] eqn:S; [|discriminate].
    destruct (Abi.fast_result _) as [[ret ch]|] eqn:R; [|discriminate]. injection L as <-.
    cbn [In fst snd] in I. destruct I as [Bad|[Bad|[Hit|[Bad|[]]]]]; try discriminate.
    injection Hit as <- <- <- <- <- <- <- <- <-. exists r,args. now repeat split.
Qed.

Local Lemma pair chunk d p args : fusion chunk (FCall d p args) ->
  exists a, chunk = [Let a F CheckFunction [p]; RawCall d (Tmp a) args].
Proof.
  intro H. inversion H as [single pr src rest fi take Step]; subst.
  unfold fused_step in Step. match type of Step with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] end.
  - destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
  - unfold fused_inst in Step. repeat match type of Step with
    | (if name_eqb ?x ?y then _ else _) = _ => destruct (name_eqb x y) eqn:Same
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate.
    apply name_eqb_true in Same. subst. injection Step as <- <- <- <-. eexists. reflexivity.
Qed.

Local Lemma original xs k a p tail :
  skipn k (prepared_insts xs) = Let a F CheckFunction [p] :: tail ->
  exists pre rest, xs = pre ++ Let a F CheckFunction [p] :: rest /\
    SelectDirect.seek k xs = Let a F CheckFunction [p] :: rest /\ prepared_insts rest = tail.
Proof.
  revert k. induction xs as [|i xs IH]; intros k E; [now rewrite skipn_nil in E|].
  destruct (unlocated i) eqn:Real.
  - assert (P : prepared_insts (i::xs) = prepared_check i :: prepared_insts xs) by (destruct i; easy).
    rewrite P in E. destruct k as [|k].
    + injection E as I Raw. destruct (Amd64FullCheck.prepared_cases i) as [->|(? & ? & ? & ? & ? & ? & -> & _)] in I;
        [subst i|discriminate].
      exists [],xs. now repeat split.
    + destruct (IH k E) as (pre & rest & Eq & S & T). exists (i::pre),rest.
      split; [now rewrite Eq|]. split; [destruct i; easy|exact T].
  - destruct (IH k ltac:(destruct i; easy)) as (pre & rest & Eq & S & T).
    exists (i::pre),rest. split; [now rewrite Eq|]. split; [destruct i; easy|exact T].
Qed.

(** The validator may consume two instructions at once. A function
    check cannot be the second instruction of an earlier pair, so
    the validator must have checked the call at this position. *)
Local Lemma adjacent md f b pre a p rest : valid md = Some true -> In (IFunc f) md ->
  In b (fn_blocks f) -> b_insts b = pre ++ Let a F CheckFunction [p] :: rest ->
  exists d args tail, rest = RawCall d (Tmp a) args :: tail.
Proof.
  intros V M B Body.
  assert (Valid : checked_module md).
  { split; [exact V|]. apply existsb_exists. exists (IFunc f). split; [exact M|].
    apply existsb_exists. exists b. split; [exact B|]. apply orb_true_iff. left.
    apply existsb_exists. exists (Let a F CheckFunction [p]). split; [rewrite Body; apply in_or_app; right; now left|reflexivity]. }
  assert (At : skipn (length pre) (b_insts b) = Let a F CheckFunction [p] :: rest).
  { rewrite Body,skipn_app,Nat.sub_diag,skipn_all. reflexivity. }
  pose proof (Amd64ReuseCursor.position_step _ _ _ _ _ _ Valid M B At) as Scan.
  inversion Scan; subst.
  1,2: match goal with H : checked_inst_rest _ (Let _ _ _ _) _ _ = _ |- _ =>
    destruct (checked_inst_rest_function_rest _ _ _ _ _ _ _ H) as (_ & d & args & Eq); eauto end.
  match goal with H : checked_inst_rest _ _ (_ :: _) _ = _ |- _ =>
    pose proof (Amd64ReusePosition.checked_width _ _ _ _ _ _ H) as Width end.
  destruct (pass_special test); [destruct Width as (i & Eq & No); injection Eq as <-; discriminate|].
  apply (f_equal (@length _)) in Width. cbn in Width. lia.
Qed.

Lemma signature_of d args sig : call_signature d args = Some sig ->
  exists tag, call_symbol_signature d args = Some tag.
Proof.
  intro S. unfold call_symbol_signature. rewrite S. destruct (sig =? never_signature); [|eauto].
  unfold call_signature,signature in S. destruct (word_codes _ _); [eauto|discriminate].
Qed.

(** Each argument contributes a digit from one through eight in
    base eleven. A pointer contributes one digit even though the
    caller passes its address and [[lower]] separately. *)
Local Lemma digits ks ds : all_some class_digit ks = Some ds ->
  0 <= bijective_value ds < 11 ^ Z.of_nat (length ks).
Proof.
  revert ds. induction ks as [|k ks IH]; intros ds Eq; cbn [all_some] in Eq.
  - injection Eq as <-. split; reflexivity.
  - destruct (class_digit k) as [d|] eqn:D, (all_some class_digit ks) as [tail|]; try discriminate.
    injection Eq as <-. specialize (IH tail eq_refl). cbn [length bijective_value].
    rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. destruct k; inversion D; lia.
Qed.

(** The compiler packs at most sixteen argument digits above the
    return code. Both that number and the marker for a generic call
    fit in the word the AMD64 dispatch compares. *)
Theorem signature_range r ks sig : signature r ks = Some sig ->
  0 < sig < Amd64Word.size_modulus Amd64Word.S64.
Proof.
  unfold signature,word_codes. destruct (ret_kinds r) as [ret|]; [|discriminate].
  destruct (all_some class_digit ret) as [rs|] eqn:R; [|discriminate].
  destruct (all_some class_digit ks) as [ds|] eqn:A; [|discriminate].
  cbn [fst snd]. destruct (andb _ _) eqn:Small; injection 1 as <-; [|split; reflexivity].
  rewrite andb_true_iff,Z.leb_le,Z.ltb_lt,Zlength_correct in Small.
  pose proof (digits _ _ R). pose proof (digits _ _ A).
  assert (Bound : 11 ^ Z.of_nat (length ks) <= 11 ^ 16) by (apply Z.pow_le_mono_r; lia).
  change (0 < 1 + bijective_value rs + 133 * bijective_value ds < 2^64). lia.
Qed.

(** Even when the signature rules out the fast path, the generic
    entry makes a call. The allocator must link the caller's frame. *)
Local Lemma framed sy f pl rc eb idx acts p sig q ws c size cells need results :
  allocated_context sy f pl = Some rc -> In eb (allocated_blocks pl) ->
  In (EPlain idx (PAbi acts)) (eb_insts eb) -> In (ADispatch p sig q ws c size cells need results) acts ->
  rc_framed rc = true.
Proof.
  intros C B I D. enough (Reach : forall ctx, lines_reach_safepoint (reblocks_lines_acc ctx (allocated_blocks pl) []) = true).
  { unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] names] count].
    destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection C as <-. apply Reach. }
  intro ctx. destruct (emitted_instruction ctx _ [] _ _ B I) as (pre & post & ->).
  unfold lines_reach_safepoint. rewrite !existsb_app. apply orb_true_iff. right. apply orb_true_iff. left.
  cbn [reinst_lines rpinst_lines]. apply in_split in D as (before & after & ->).
  rewrite flat_map_app. cbn [flat_map]. rewrite !existsb_app. apply orb_true_iff. right. apply orb_true_iff. left.
  cbn [raction_lines]. unfold rindirect_call. rewrite !existsb_app. cbn [existsb ins ins0 String.eqb orb].
  repeat rewrite orb_true_r. reflexivity.
Qed.

Theorem source_at md x j eb off idx acts p sig q ws c size cells need results :
  valid md = Some true -> In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (ADispatch p sig q ws c size cells need results) acts ->
  In (IFunc (fn x)) md /\ allocated_context (module_symbols md) (fn x) (lowered x) = Some (context x) /\
  rc_framed (context x) = true /\ SelectRep.depth (context x) mod 16 = 0 /\ has_dispatch (pl_blocks (lowered x)) = true /\
  exists b a d args rest, nth_error (fn_blocks (fn x)) j = Some b /\
    SelectDirect.call_suffix b eb off = Let a F CheckFunction [p] :: RawCall d (Tmp a) args :: rest /\
    In (Let a F CheckFunction [p]) (b_insts b) /\ In (RawCall d (Tmp a) args) (b_insts b) /\
    valid_use (temp_defs (fn x)) P p = true /\
    valid_inst md (temp_defs (fn x)) (RawCall d (Tmp a) args) = true /\
    call_signature d args = Some sig /\ Abi.fast_result d = Some (q,c) /\
    fast_args args = ws /\ SelectPacket.unpack ws = Some args /\ size = 8 * Zlength args /\
    cells = generic_args args /\ generic_result d = (need,results) /\
    acts = actions p sig q ws c size cells need results /\
    forall payload reads, lower_inst (module_symbols md) payload reads (FCall d p args) = Some (PAbi acts).
Proof.
  intros V M Act D. apply item_origin in M as (i & f & pl & rc & At & _ & Low & C & Here).
  apply SelectObligations.actions in Here as (u & -> & Need). cbn [action] in Act. subst u.
  destruct Need as [E|[[_ E]|(k & block & B & [[_ E]|[(l & op & Op & E)|E]])]]; try discriminate.
  injection E as <- <- <- <-. apply nth_error_In in At. cbn [fn lowered context].
  split; [exact At|]. split; [exact C|]. split.
  - exact (framed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C (nth_error_In _ _ B) (nth_error_In _ _ Op) D).
  - split; [exact (SelectPollLayout.aligned _ _ _ _ C)|]. split.
    { apply nth_error_In in B,Op. rewrite allocated_blocks_map in B. apply in_map_iff in B as (pb & <- & Member).
      apply existsb_exists. exists pb. split; [exact Member|]. apply existsb_exists. exists (PAbi acts).
      split; [exact (proj1 (block_bound (fn_name f) _ pb nm_empty) idx _ Op)|].
      apply existsb_exists. eexists. split; [exact D|reflexivity]. }
    destruct (SelectInvokeItems.window _ _ _ _ _ _ _ _ Low B Op) as (b & chunk & tail & fi & payload & reads & Block & Skip & Fused & L).
    destruct (origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ L D) as (d & args & -> & S & R & W & Z & Cells & G & Acts).
    destruct (pair _ _ _ _ Fused) as [a ->].
    destruct (original _ _ _ _ _ Skip) as (pre & suffix & Body & Src & Next).
    destruct (adjacent _ _ _ _ _ _ _ V At (nth_error_In _ _ Block) Body) as (r & xs & rest & ->).
    change (RawCall r (Tmp a) xs :: prepared_insts rest = RawCall d (Tmp a) args :: tail) in Next.
    injection Next as -> -> _. exists b,a,d,args,rest. split; [exact Block|]. split; [exact Src|].
    assert (Check : In (Let a F CheckFunction [p]) (b_insts b)) by (rewrite Body; apply in_or_app; right; now left).
    assert (Raw : In (RawCall d (Tmp a) args) (b_insts b)) by (rewrite Body; apply in_or_app; right; right; now left).
    split; [exact Check|]. split; [exact Raw|]. apply nth_error_In in Block. split.
    + pose proof (validated_inst _ _ _ _ V At Block Check) as Use.
      cbn [valid_inst op_arg_classes combine forallb] in Use. now rewrite !andb_true_iff in Use; tauto.
    + split; [exact (validated_inst _ _ _ _ V At Block Raw)|]. split; [exact S|]. split; [exact R|].
      split; [exact W|]. split.
      * destruct (signature_of _ _ _ S) as [tag T]. rewrite <- W. exact (SelectInvokeItems.unpack _ _ _ T).
      * split; [exact Z|]. split; [exact Cells|]. split; [exact G|]. split; [exact Acts|]. intros. exact L.
Qed.
