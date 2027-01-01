(** The encoder rejects duplicate label definitions. This puts the
    alias [[getter]] at its own label. An imported name has no label
    of its own, so it needs a separate spelling argument. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout EmitData Regs Amd64Labels Amd64ProcedureLoop
  Amd64Compiled Amd64AuditCompiler Amd64StaticUsesIndex Amd64EncodeLabels SelectDriver
  SelectWindows SelectOutsideForm SelectWeak SelectGetterSymbols.
From Backend Require Encode SelectMemoryALU SelectExternal SelectGetterItems SelectGetterForm SelectObligations.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma listing md os i n lk t : force_pieces (module_code_allocated md) = Some os ->
  nth_error md i = Some (IAlias n lk t) ->
  exists pre post, output_lines os = pre ++ label (getter_symbol (name_text n)) :: alias_body md t ++ post /\
    file_offset os i <= List.length pre /\ file_offset os (S i) = S (List.length pre) + List.length (alias_body md t).
Proof.
  intros Built At. set (sy := module_symbols md).
  assert (Piece : nth_error (module_code_allocated md) i = Some (item_piece_allocated sy (IAlias n lk t))).
  { unfold module_code_allocated. rewrite nth_error_app1,nth_error_map.
    - now rewrite At.
    - rewrite length_map. apply nth_error_Some. congruence. }
  destruct (all_some_index _ _ _ _ _ Built Piece) as (ls & Here & Emit).
  change (Some [alias_lines sy n lk t] = Some ls) in Emit. injection Emit as <-.
  destruct (nth_error_split _ _ Here) as (before & after & E & Len).
  set (s := getter_symbol (name_text n)).
  set (prefix := [section_line SText] ++ data_linkage_globl lk s ++ [type_line s "function"]).
  assert (Body : alias_lines sy n lk t = prefix ++ label s :: alias_body md t).
  { unfold alias_lines,prefix,alias_body,sy,s. cbn zeta. rewrite <- !app_assoc.
    destruct (alias_target_local _ _); reflexivity. }
  exists (output_lines before ++ prefix),(output_lines after).
  unfold file_offset,output_lines. rewrite E,<- Len,!firstn_app,firstn_all,
    (firstn_all2 (n:=S (List.length before)) before) by lia. rewrite Nat.sub_diag,Nat.sub_succ_l by lia.
  rewrite Nat.sub_diag. cbn [firstn]. rewrite app_nil_r,!concat_app. cbn [List.concat app].
  rewrite Body,!app_nil_r,<- !app_assoc. split; [reflexivity|]. rewrite !length_app. cbn [List.length]. lia.
Qed.

(** A cut belongs to the piece of a function. Every instruction of
    the alias lies strictly inside a different piece. *)
Lemma interior md os i n lk t pc : force_pieces (module_code_allocated md) = Some os ->
  nth_error md i = Some (IAlias n lk t) -> file_offset os i < pc < file_offset os (S i) ->
  cuts os md pc = false.
Proof.
  intros Built Alias Range. destruct (cuts os md pc) eqn:Cut; [|reflexivity].
  apply existsb_exists in Cut as (x & X & Here). apply existsb_exists in Here as (j & Point & Eq).
  apply Nat.eqb_eq in Eq. subst j. apply item_origin in X as (k & f & p & r & At & Plain & Plan & Ctx & X).
  pose proof (file_bound os _ _ _ _ _ _ Built At Plain Plan Ctx X) as Bound.
  assert (Inside : start os x <= pc <= finish os x).
  { destruct Point as [<-|Resume]; [unfold finish; lia|pose proof (resume_bound os md _ _ Resume); lia]. }
  destruct (Nat.lt_trichotomy i k) as [Lt|[<-|Gt]]; [pose proof (file_mono os (S i) k Lt); lia|congruence|].
  pose proof (file_mono os (S k) i Gt). lia.
Qed.

Theorem encoded md os pad obj n lk t : force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj -> In (IAlias n lk t) md ->
  exists pc, label_pc (output_lines os) (getter_symbol (name_text n)) = Some pc /\
    span os md pc (alias_body md t) = true.
Proof.
  intros Built Enc Member. apply In_nth_error in Member as [i At].
  destruct (listing _ _ _ _ _ _ Built At) as (pre & post & File & Lo & Hi).
  exists (S (List.length pre)). split; [exact (label_pc_at _ _ _ _ (encode_lines_unique _ _ _ Enc) File)|].
  unfold span. rewrite File. replace (S (List.length pre)) with (List.length pre + 1) by lia.
  rewrite skipn_app,skipn_all2 by lia. rewrite Nat.add_sub_swap by lia.
  rewrite Nat.sub_diag. cbn [Nat.add skipn app]. rewrite firstn_app,firstn_all,Nat.sub_diag,app_nil_r.
  destruct (SelectMemoryALU.same_lines _ _); [|congruence]. rewrite quiet_eq,clear_span_eq,forallb_forall.
  intros j J. apply in_seq in J. apply negb_true_iff. apply (interior _ _ _ _ _ _ _ Built At). lia.
Qed.

Theorem weak_alias md os pad obj n t : force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj -> In (IAlias n (TAtom "weak") t) md ->
  alias_ok md os n t = accepts md t.
Proof.
  intros Built Enc I. destruct (encoded _ _ _ _ _ _ _ Built Enc I) as (pc & Pc & Span).
  unfold alias_ok. rewrite Pc,Span,andb_true_r.
  match goal with |- ?a && _ = _ => enough (a = true) as H by now rewrite H end.
  apply existsb_exists. eexists. split; [exact I|]. unfold name_eqb. now rewrite !term_eqb_refl.
Qed.

(** Only an import that would otherwise pass needs a spelling check.
    The encoder places each weak alias at its own label. A local
    definition already supplies the object that the caller wants. *)
Definition final_target md k := match k with
  | GetLocal n => accepts md n
  | GetWeak _ => false
  | GetExternal n =>
    if present (module_symbols md) n then accepts md n else
    match find_alias n md with
    | Some t => existsb (fun it => match it with
        | IAlias x (TAtom "weak") y => name_eqb n x && name_eqb t y
        | _ => false end) md && accepts md t
    | None => negb (is_free_name n) && SelectExternal.clear_spelling md (name_text n)
    end end.

Theorem final_lookup md os pad obj k : force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj -> remaining md os k = final_target md k.
Proof.
  intros Built Enc. destruct k as [n|n|n]; try reflexivity. unfold remaining,final_target.
  destruct (present _ _); [reflexivity|]. destruct (find_alias n md) as [t|] eqn:A.
  - assert (Member : exists lk, In (IAlias n lk t) md).
    { clear -A. induction md as [|it md IH]; [discriminate|]. destruct it as [| | |x lk y]; cbn [find_alias] in A.
      4: { destruct (name_eqb x n) eqn:E.
        - apply term_eqb_eq in E. subst x. injection A as ->. exists lk. now left.
        - destruct (IH A) as [l I]. exists l. now right. }
      all: destruct (IH A) as [l I]; exists l; now right. }
    destruct Member as [lk M]. destruct (encoded _ _ _ _ _ _ _ Built Enc M) as (pc & Pc & Span).
    unfold alias_ok. now rewrite Pc,Span,andb_true_r.
  - f_equal. apply eq_true_iff_eq. rewrite (SelectExternal.exact_spelling _ _ _ Built).
    unfold outside_code. destruct (label_pc _ _); intuition congruence.
Qed.

Theorem final_site md os pad obj x n eb off idx k d : valid md = Some true ->
  force_pieces (module_code_allocated md) = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  In x (items md) -> action x = Instruction n eb off (SelectGetterItems.get idx k d) ->
  (SelectGetterForm.fam_get md x = true <-> final_target md k = true /\
    (cx_base (rc_cx (context x)) <= 2147483656)%Z).
Proof.
  intros V Built Enc M A. rewrite (enumerated _ _ _ _ _ _ _ _ _ V Built M A).
  now rewrite (final_lookup _ _ _ _ _ Built Enc).
Qed.

(** The driver skips functions that call setjmp. In the other
    functions we check only copies that request an imported getter.
    Two imports can print alike because the runtime supplies their
    bindings separately from this file's label lookup. *)
Definition spelling md k := match k with
  | GetExternal n => if present (module_symbols md) n || is_free_name n then true else
    match find_alias n md with Some _ => true | None => SelectExternal.clear_spelling md (name_text n) end
  | _ => true end.

Definition spellings md := forallb (fun it => match it with
  | IFunc f => setjmp_func f || forallb (fun b => forallb (fun i => match i with
      | Let _ P Copy [Global n] => spelling md (getter_target (module_symbols md) n)
      | _ => true end) (b_insts b)) (fn_blocks f)
  | _ => true end) md.

Theorem screened md os x n eb off idx k d : force_pieces (module_code_allocated md) = Some os ->
  spellings md = true -> In x (items md) -> action x = Instruction n eb off (SelectGetterItems.get idx k d) ->
  spelling md k = true.
Proof.
  intros Built All Member Act. apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & u & At & Plain & Low & C & _ & _ & -> & Need).
  cbn [action] in Act. subst u.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-.
  destruct (SelectGetterItems.source_copy _ _ _ _ _ _ _ _ _ Low Block Op) as (b & Here & Src).
  apply nth_error_In,filter_In in Src as [Copy _]. unfold spellings in All.
  rewrite forallb_forall in All. specialize (All _ (nth_error_In _ _ At)).
  cbn beta iota in All. rewrite Plain,orb_false_l in All.
  rewrite forallb_forall in All. specialize (All _ (nth_error_In _ _ Here)).
  rewrite forallb_forall in All. specialize (All _ Copy).
  rewrite <- (decision _ _ _ _ _ _ _ Low (nth_error_In _ _ Block) (nth_error_In _ _ Op)). exact All.
Qed.

Example mixed_names :
  spellings [IFunc fetch; IData (TInt 1) LLocal 8 [Zero 8]] = false /\
  spellings [IFunc fetch; IData (TInt 2) LLocal 8 [Zero 8]] = true /\
  spellings [IFunc fetch; IData (TInt 1) LExternWeak 8 []] = true /\
  spellings [IFunc fetch; alias] = true.
Proof. vm_compute. repeat split. Qed.

(** A single label can intercept a reference even in a file that
    encodes successfully. Both IR names print as the string 1. *)
Example encoded_collision : let md := [IFunc fetch; IData (TInt 1) LLocal 8 [Zero 8]] in
  probe md = [(GetExternal (TAtom "1"),false,false)] /\
  match force_pieces (module_code_allocated md) with
  | Some os => match Encode.encode_lines false (output_lines os) with inl _ => true | _ => false end
  | _ => false end = true.
Proof. vm_compute. now split. Qed.
