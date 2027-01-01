(** Which global addresses can a function copy? The object encoder
    checks the stack adjustment at entry and the relocation count in
    each data getter. We can therefore decide the remaining selection
    questions from the source names and linkage alone. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout EmitData Regs Amd64Compiled Amd64AuditCompiler
  Amd64StaticUsesIndex SelectDriver SelectGetterItems SelectGetterSymbols SelectGetterAlias.
From Backend Require Encode Amd64Asm Amd64Word Amd64EmitFrame SelectFrameEncoding SelectPollLayout
  SelectRep SelectObligations SelectGetterForm SelectFamilies SelectExternal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The move into ECX accepts unsigned counts through the last
    32-bit value. The empty table needs no instruction. *)
Local Definition count_line n := ins "mov" "l" [imm n; reg "ecx"].

Local Lemma count_fits st next n :
  Encode.step Encode.reg_table Encode.form_table st (count_line n) = inl next ->
  Amd64Asm.immediate_fits Amd64Word.S32 n = true.
Proof.
  assert (Form : Encode.sm_find (Encode.mnemonic "mov" (Some "l")) Encode.form_table =
    Some (Encode.FMov Encode.W32)) by (vm_compute; reflexivity).
  assert (Args : Encode.dec_all Encode.reg_table [imm n; reg "ecx"] =
    Some [Encode.PImm n; Encode.PReg (Encode.mkreg 1 Encode.C32)]) by reflexivity.
  unfold count_line,ins,Encode.step. rewrite Form,Args.
  change (Amd64Asm.immediate_fits Amd64Word.S32 n) with ((-2147483648 <=? n) && (n <? 4294967296)).
  cbv beta iota delta [Encode.encode_form Encode.mov].
  change (Encode.has_xmm [Encode.PImm n; Encode.PReg (Encode.mkreg 1 Encode.C32)]) with false.
  change (Encode.gpr Encode.W32 (Encode.PReg (Encode.mkreg 1 Encode.C32))) with (Some 1).
  cbv beta iota delta [Encode.imm_norm].
  destruct ((-2147483648 <=? n) && (n <=? 4294967295)) eqn:E; [|discriminate].
  rewrite andb_true_iff,!Z.leb_le in E. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. lia.
Qed.

Local Lemma count_emitted x lk a xs l flags : linkage_flags lk = Some (l,flags) ->
  let rs := rev' (snd (payload_items xs 0 [])) in
  rs = [] \/ In (count_line (Zlength rs)) (data_object x lk a xs).
Proof.
  intro E. unfold data_object. rewrite E. destruct (payload_items xs 0 []) as [[payload size] rs].
  cbn [snd]. cbn zeta. destruct (rev' rs) as [|r rest]; [now left|]. right.
  do 11 (apply in_or_app; right). apply in_or_app. left. right. right. right. now left.
Qed.

Definition ordinary it := match it with
  | IFunc f => negb (setjmp_func f)
  | IData _ lk _ _ => match linkage_flags lk with Some _ => true | None => false end
  | _ => false end.

Definition object md n := existsb (fun it => names n it && ordinary it) md.

(** A weak definition can use an external call even though this file
    supplies its object. Only a genuine import must avoid the local
    getter labels. The runtime still has to supply its binding. *)
Definition target md k := match k with
  | GetLocal n => object md n
  | GetWeak _ => false
  | GetExternal n => if present (module_symbols md) n then object md n else
    match find_alias n md with
    | Some t => existsb (fun it => match it with
        | IAlias x (TAtom "weak") y => name_eqb n x && name_eqb t y
        | _ => false end) md && object md t
    | None => negb (is_free_name n) && SelectExternal.clear_spelling md (name_text n)
    end end.

Definition covered md := forallb (fun it => match it with
  | IFunc f => setjmp_func f || forallb (fun b => forallb (fun i => match i with
      | Let _ P Copy [Global n] => target md (getter_target (module_symbols md) n)
      | _ => true end) (b_insts b)) (fn_blocks f)
  | _ => true end) md.

Section File.
Context {md os pad obj} (Built : force_pieces (module_code_allocated md) = Some os)
  (Enc : Encode.encode_lines pad (output_lines os) = inl obj).

Lemma object_test n : accepts md n = object md n.
Proof.
  unfold accepts,object. apply eq_true_iff_eq. rewrite !existsb_exists.
  assert (Same : forall it, In it md -> supported it = ordinary it).
  { intros it M. destruct it as [| |x lk a xs|]; try reflexivity. unfold supported,ordinary.
    destruct (linkage_flags lk) as [[l flags]|] eqn:E; [|reflexivity].
    destruct (count_emitted x lk a xs l flags E) as [Empty|Here]; [now rewrite Empty|].
    apply In_nth_error in M as [i At].
    assert (Piece : nth_error (module_code_allocated md) i =
      Some (item_piece_allocated (module_symbols md) (IData x lk a xs))).
    { unfold module_code_allocated. rewrite nth_error_app1,nth_error_map.
      - now rewrite At.
      - rewrite length_map. apply nth_error_Some. congruence. }
    destruct (all_some_index _ _ _ _ _ Built Piece) as (ls & Pos & Emit).
    change (Some [data_lines x lk a xs] = Some ls) in Emit. injection Emit as <-.
    assert (Line : In (count_line (Zlength (rev' (snd (payload_items xs 0 []))))) (output_lines os)).
    { unfold output_lines. apply in_concat. exists (data_lines x lk a xs). split.
      - apply in_concat. exists [data_lines x lk a xs]. split; [exact (nth_error_In _ _ Pos)|now left].
      - destruct lk; discriminate || exact Here. }
    destruct (SelectFrameEncoding.runs _ _ _ _ Enc Line) as (st & next & Step).
    exact (count_fits _ _ _ Step). }
  split; intros (it & M & H); exists it; split; [exact M|now rewrite <- (Same it M)|exact M|now rewrite (Same it M)].
Qed.

Lemma target_test k : final_target md k = target md k.
Proof.
  destruct k as [n|n|n]; [apply object_test|reflexivity|]. unfold final_target,target.
  destruct (present _ _); [apply object_test|]. destruct (find_alias n md); [now rewrite object_test|reflexivity].
Qed.

Hypothesis V : valid md = Some true.

(** Even a leaf function subtracts its stack space at entry. Its
    aligned depth fits a signed immediate and bounds the origin slot. *)
Lemma base x : In x (items md) -> cx_base (rc_cx (context x)) <= 2147483632.
Proof.
  intro M. apply (SelectObligations.enumerated Built) in M as
    (i & f & pl & rc & code & u & At & _ & Low & C & _ & _ & -> & _).
  pose proof (nth_error_In _ _ At) as Member.
  pose proof (SelectFrameEncoding.module_bound _ _ _ _ _ _ _ Built Enc Member Low C) as Fit.
  apply (SelectFrameEncoding.frame_range _ _ _ _ _ V Member Low C) in Fit.
  pose proof (Amd64EmitFrame.base_bounds _ _ (SelectPollLayout.ready _ _ _ _ _ V Member Low C)).
  cbn [context]. unfold SelectRep.depth in Fit. lia.
Qed.

Theorem site x n eb off idx k d : In x (items md) -> action x = Instruction n eb off (get idx k d) ->
  (SelectGetterForm.fam_get md x = true <-> target md k = true).
Proof.
  intros M A. rewrite (final_site _ _ _ _ _ _ _ _ _ _ _ V Built Enc M A),target_test.
  pose proof (base _ M). split; [tauto|intro T; split; [exact T|lia]].
Qed.

(** Every getter in the plan comes from a pointer copy in a source
    block. The source scan need not reconstruct the fused instruction
    positions or inspect the allocated homes. *)
Theorem enumerated borrowed enabled x n eb off idx k d : covered md = true ->
  In x (items md) -> action x = Instruction n eb off (get idx k d) ->
  SelectFamilies.family_with borrowed enabled md x = true.
Proof.
  intros All M A. assert (Ok : SelectGetterForm.fam_get md x = true).
  { apply (site _ _ _ _ _ _ _ M A). apply (SelectObligations.enumerated Built) in M as
      (i & f & pl & rc & code & u & At & Plain & Low & C & _ & _ & -> & Need).
    cbn [action] in A. subst u.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    destruct (source_copy _ _ _ _ _ _ _ _ _ Low Block Op) as (b & Here & Src).
    apply nth_error_In,filter_In in Src as [Copy _]. unfold covered in All.
    rewrite forallb_forall in All. specialize (All _ (nth_error_In _ _ At)).
    cbn beta iota in All. rewrite Plain,orb_false_l in All.
    rewrite forallb_forall in All. specialize (All _ (nth_error_In _ _ Here)).
    rewrite forallb_forall in All. specialize (All _ Copy).
    rewrite <- (decision _ _ _ _ _ _ _ Low (nth_error_In _ _ Block) (nth_error_In _ _ Op)). exact All. }
  unfold SelectFamilies.family_with. rewrite Ok. repeat rewrite orb_true_r. reflexivity.
Qed.
End File.

Example routes : covered [IFunc fetch] = true /\ covered [IFunc fetch; alias] = true /\
  covered [IFunc fetch; IData (TAtom "1") LLocal 8 [Sym (TAtom "fetch") 0]] = true /\
  covered [IFunc fetch; IData (TInt 1) LLocal 8 [Zero 8]] = false /\
  covered [IFunc fetch; IData (TAtom "1") (LTls (TAtom "export")) 8 [Zero 8]] = false /\
  covered [IFunc fetch; IFunc saves] = false /\ covered [IFunc release] = false.
Proof. vm_compute. repeat split. Qed.
