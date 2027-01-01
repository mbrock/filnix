(** A call through a [[thunk]] fixes its signature before the linker
    chooses a provider. We use the original call to recover the result
    channel and to bound both copies of the argument packet. *)
From Stdlib Require Import List String Ascii Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Compiled Amd64AuditCompiler SelectDriver SelectFamilies
  SelectImportLane SelectInvoke SelectRep SelectImportPacket SelectVariadicDepth.
From Backend Require SelectInvokeItems SelectInvokeSource SelectInvokeDestination SelectDirect
  SelectLibraryRoom SelectLocalPrefix SelectFree SelectResult SelectCall Amd64Xmm MarkCall
  SelectLibrarySpan SelectNamedTarget SelectOutsideForm SelectStubGetter SelectLibrary
  Amd64EmitSymbols Text Amd64File.
Import ListNotations.
Local Open Scope Z_scope.

Local Lemma room args : (List.length args <= 32)%nat -> import_room args = true.
Proof.
  intro Count. destruct (mixed_depth _ Count) as (Pop & Alloc & Bound).
  unfold promotion_depth in Bound. unfold import_room,stack_slack. apply Z.leb_le. lia.
Qed.

(** A numeric signature can describe at most sixteen arguments.
    The compiler gives every longer call a label with two codes. *)
Local Lemma numeric d args sig : call_symbol_signature d args = Some (SigNumber sig) ->
  call_signature d args = Some sig /\ (sig =? never_signature) = false /\ import_room args = true.
Proof.
  unfold call_symbol_signature. destruct (call_signature _ _) as [s|] eqn:S; [|discriminate].
  destruct (s =? never_signature) eqn:N.
  - destruct (word_codes _ _); discriminate.
  - injection 1 as <-. split; [reflexivity|]. split; [exact N|]. apply room.
    unfold call_signature,signature in S. destruct (word_codes _ _) as [c|]; [|discriminate].
    destruct (_ && _)%bool eqn:Small in S.
    + apply andb_true_iff in Small as [Len _]. rewrite Z.leb_le,Zlength_correct,length_map in Len. lia.
    + injection S as <-. now rewrite Z.eqb_refl in N.
Qed.

Local Lemma long_room d args : SelectLibrary.long_capable d args = true -> import_room args = true.
Proof.
  unfold SelectLibrary.long_capable. destruct (call_symbol_signature _ _) as [[|r k]|]; try discriminate.
  destruct (result_ret d) as [j| | |]; try destruct j; try discriminate;
    rewrite !andb_true_iff; intros [[_ Len] _]; apply room, Nat.leb_le, Len.
Qed.

(** The selector checks the source shape before using this channel.
    Only void, integer, pointer and floating results reach the thunk. *)
Definition channel d := match d with
  | CResult n P => General (SelectResult.Pair n)
  | CResult n Single => Lane Amd64Xmm.SingleLane n
  | CResult n Double => Lane Amd64Xmm.DoubleLane n
  | CResult n _ => General (SelectResult.Plain (Some n))
  | _ => General (SelectResult.Plain None) end.

Local Lemma original x out : import_destination x out = true -> channel (binding_of (context x) out) = out.
Proof.
  intro Dest. destruct out as [[[n|]|n]|[|] n|i j]; try reflexivity; [|discriminate].
  cbn [binding_of SelectResult.result_binding SelectCall.destination_result]. now destruct (temp_is_w (context x) n).
Qed.

(** A long label starts its signature with the letter N. No numeric
    variadic thunk can have that label, even if two source names
    have the same spelling in assembly. *)
Local Lemma separate md n r k :
  variadic_thunk md (ins0 "call"%string [sym (SelectLibrarySpan.symbol_for n (SigNever r k))]) = false.
Proof.
  unfold variadic_thunk. cbn [Amd64File.helper_form ins0 sym plt].
  apply Bool.not_true_iff_false. intro Hit. apply existsb_exists in Hit as (call & _ & Hit).
  destruct (tc_sig call) as [sig|]; [|discriminate].
  destruct (String.eqb _ _) eqn:Eq in Hit; [|discriminate]. apply String.eqb_eq in Eq.
  unfold SelectLibrarySpan.symbol_for,entry_symbol in Eq. injection Eq as E.
  pose proof (Amd64EmitSymbols.decimal_excludes "N"%char sig eq_refl) as Clean.
  destruct (Text.decimal sig) as [|c s]; [discriminate|]. injection E as <- _. discriminate.
Qed.

Definition caller borrowed builtin variadic md f rest :=
  local_objects f = [] \/ borrowed = true /\ builtin = false /\
    (SelectLocalPrefix.declarations rest = [] \/ variadic = false /\ SelectLibraryRoom.nesting md = true).

Definition symbol (builtin : bool) n d args :=
  if builtin then match d,args with
  | CVoid,[Arg P src] => name_eqb n free_name && SelectFree.argument src
  | _,_ => false end else negb (is_free_name n).

(** The ordinary path checks the emitted fast path and any generic
    fallback. A named variadic call uses its local adapter instead.
    Neither test chooses an outside provider. *)
Definition route (extended builtin variadic : bool) os md rc n tag d args :=
  let out := channel d in
  match tag with
  | SigNumber sig => if variadic then match out with
      | General dest => SelectNamedTarget.accepts md n sig args rc dest
      | _ => false end
    else SelectOutsideForm.thunk_spans os md n sig args &&
      (builtin || SelectLibrarySpan.check os md n sig args rc out)
  | SigNever _ _ => extended && negb builtin && negb variadic &&
      (SelectLibrary.long_capable d args && SelectStubGetter.external md (output_lines os) RefStrong n &&
       SelectLibrarySpan.check_for os md n tag args rc out)
  end.

Local Lemma tag_of sy n sig tag : direct_target sy n sig = Some (TEntry n tag) -> sig = tag.
Proof.
  unfold direct_target. destruct (nm_find _ _) as [fe|]; [|now injection 1].
  destruct (_ && _)%bool; [destruct (fe_sig fe); discriminate|now injection 1].
Qed.

(** A successful check reads the call at the same block position
    that the compiler used. Removing the copy markers leaves just
    one invocation, so the source check cannot describe another call. *)
Local Lemma necessary borrowed extended builtin variadic md x j eb off idx acts n tag q ws c b d args rest :
  action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  unmark (EPlain idx (PAbi acts)) = EPlain idx (PAbi (MarkCall.invokes (TEntry n tag) q ws c)) ->
  nth_error (fn_blocks (fn x)) j = Some b ->
  SelectDirect.call_suffix b eb off = Call d (Global n) args :: rest ->
  thunk_with borrowed extended builtin variadic md x = true ->
  exists out, binding_of (context x) out = d /\ type_of (context x) out = result_ret d /\
    decode_named (unmark (EPlain idx (PAbi acts))) = Some (idx,out,TEntry n tag,args) /\
    source_ok (SelectDirect.call_suffix b eb off) (binding_of (context x) out) n args = true /\
    import_destination x out = true.
Proof.
  intros A U B S. unfold thunk_with. rewrite A,B.
  destruct (decode_named _) as [[[[i out] [|name ref]] xs]|] eqn:Dec; try discriminate.
  rewrite !andb_true_iff. intros [_ [[[[[[[_ _] _] Dest] _] Source] _] _]].
  pose proof (named_spec _ _ _ _ _ Dec) as E. rewrite U in E. injection E as <- _ <- <- _ _ _ _.
  destruct (source_spec _ _ _ _ Source) as (tail & Eq & _). rewrite S in Eq. injection Eq as Bind Args Tail.
  subst xs. exists out. split; [now symmetry|]. split; [|now repeat split].
  rewrite Bind. destruct out as [[[a|]|a]|p a|a u]; reflexivity.
Qed.

(** The same source conditions apply to ordinary, borrowed, builtin
    and variadic calls. Only the caller's local objects and the path
    through the thunk depend on which rule the selector tries. *)
Theorem entry md os x j eb off idx acts n tag q ws :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (AInvoke (TEntry n tag) q ws) acts ->
  exists b d args rest,
    nth_error (fn_blocks (fn x)) j = Some b /\
    SelectDirect.call_suffix b eb off = Call d (Global n) args :: rest /\
    fast_args args = ws /\ call_symbol_signature d args = Some tag /\
    forall borrowed extended builtin variadic,
      thunk_with borrowed extended builtin variadic md x = true <->
      SelectInvokeSource.accepts (TEntry n tag) rest d /\
      caller borrowed builtin variadic md (fn x) rest /\ symbol builtin n d args = true /\
      route extended builtin variadic os md (context x) n tag d args = true.
Proof.
  intros V Built M A Inv.
  destruct (SelectInvokeDestination.source _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (Frame & Align & b & d & args & rest & B & S & W & Mixed & Test).
  destruct (SelectInvokeItems.source_at _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (_ & _ & _ & _ & b' & d' & args' & sig & c & rest' & B' & S' & _ & _ & Sig & T & _ & _ & _ & U & _).
  rewrite B in B'. injection B' as <-. rewrite S in S'. injection S' as <- <- <-.
  rewrite (tag_of _ _ _ _ T) in Sig. exists b,d,args,rest.
  split; [exact B|]. split; [exact S|]. split; [exact W|]. split; [exact Sig|].
  intros borrowed extended builtin variadic.
  assert (Need : thunk_with borrowed extended builtin variadic md x = true -> SelectInvokeSource.accepts (TEntry n tag) rest d).
  { intro H. apply Test. exact (necessary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A U B S H). }
  enough (SelectInvokeSource.accepts (TEntry n tag) rest d ->
    (thunk_with borrowed extended builtin variadic md x = true <->
     caller borrowed builtin variadic md (fn x) rest /\ symbol builtin n d args = true /\
     route extended builtin variadic os md (context x) n tag d args = true)) as Rule.
  { split; [intro H; exact (conj (Need H) (proj1 (Rule (Need H)) H))|intros [Acc H]; exact (proj2 (Rule Acc) H)]. }
  intro Acc. destruct (proj1 Test Acc) as (out & Bind & _ & Dec & Source & Dest).
  pose proof (original _ _ Dest) as Ch. rewrite Bind in Ch. subst out.
  unfold thunk_with. rewrite A,B,Dec,Frame,Align,Z.eqb_refl,Dest,Mixed,Source,Bind.
  assert (Both : forall P Q R T : Prop, (P <-> R) -> (Q <-> T) -> (P /\ Q <-> R /\ T)) by tauto.
  rewrite andb_true_iff. apply Both.
  - unfold caller,done_call. rewrite S.
    change (SelectLocalPrefix.declarations (Call _ _ _ :: rest)) with (SelectLocalPrefix.declarations rest).
    destruct (local_objects (fn x)); [tauto|]. rewrite !andb_true_iff,orb_true_iff,!andb_true_iff,!negb_true_iff.
    destruct (SelectLocalPrefix.declarations rest); intuition congruence.
  - assert (Name : (if builtin then match channel d,args with
        | General (SelectResult.Plain None),[Arg P src] => name_eqb n free_name && SelectFree.argument src
        | _,_ => false end else negb (is_free_name n)) = symbol builtin n d args).
    { destruct Acc as [| | | | | |i m Head [a [s Bad]]]; reflexivity || discriminate. }
    rewrite Name,!andb_true_r. unfold route. destruct tag as [number|r k].
    + destruct (numeric _ _ _ Sig) as (Sign & Short & Room).
      rewrite Room,andb_true_r,Sign,Built,Short,Z.eqb_refl,andb_true_iff. now destruct extended.
    + rewrite Built. unfold SelectLibrarySpan.long_check. rewrite Bind,Sig,!Z.eqb_refl,separate.
      cbn [negb andb]. rewrite andb_true_r. destruct (SelectLibrary.long_capable d args) eqn:Long.
      * now rewrite (long_room _ _ Long),andb_true_r,andb_true_iff.
      * now rewrite !andb_false_r; intuition discriminate.
Qed.

(** The long family tests the tag before it tries the extended
    rule. The original signature decides this test even when the
    selector cannot decode the result channel. *)
Lemma long_family md x j eb off idx acts n tag q ws :
  valid md = Some true -> In x (items md) ->
  action x = Instruction j eb off (EPlain idx (PAbi acts)) -> In (AInvoke (TEntry n tag) q ws) acts ->
  fam_long md x = match tag with
  | SigNumber _ => false | SigNever _ _ => thunk_with false true false false md x end.
Proof.
  intros V M A Inv. destruct (SelectInvokeItems.source_at _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (_ & _ & _ & _ & b & d & args & sig & c & rest & _ & _ & _ & _ & _ & _ & _ & _ & _ & U & _).
  unfold fam_long,thunk_for,thunk_with. rewrite A.
  destruct (decode_named _) as [[[[i out] t] xs]|] eqn:Dec; [|now destruct tag].
  apply named_spec in Dec. rewrite U in Dec. injection Dec as _ _ <- _ _ _ _. now destruct tag.
Qed.
