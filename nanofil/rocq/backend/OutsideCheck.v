(** A library function can have the same tag as a pointer call even
    when the caller and the library use different integer widths. We
    check the entry that the machine selects and the return address
    that it saves. The runtime still owes the service at that entry
    and must rule out unnamed targets separately. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout SelectDriver SelectRuntime SelectCrossEdge ImageViews.
From Backend Require Abi DirectManifest NextChoice ImageEnvironment ImageRows Inventory
  OutsideChoice OutsideEntry OutsideFast OutsideRow OutsideDispatch OutsideSelected Hit
  RemoteSite SelectDynamicForm SelectImportLane FunctionImage LinkedPacket Regs Plan.
Local Open Scope Z_scope.

Section Image.
Context {count:nat} (raw:Fin.t count -> file) (locate:Z -> option (Fin.t count * nat))
  (V : @views count) (providers:list (name * Fin.t count)) (marks:Fin.t count -> bool)
  (T:ImageEnvironment.table) (shared:Z -> option string) (i:Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let w := at_file V i.

(** A mismatch needs a declaration for the adapter. A match must
    resolve the fast address to the same key in both maps. Only the
    name, result and arguments affect the binding. *)
Definition target tag d args n :=
  if tag =? OutsideRow.object_tag w n then
    match OutsideFast.bind files locate i w (mkCallSite n d n args nil JRetVoid) with
    | Some (g,t,(x,key)) => (t =? tag) && Hit.shape false n d args g &&
        match OutsideEntry.restrict files locate shared i x with
        | Some k => String.eqb k key | None => false end
    | None => false end
  else match OutsideRow.lookup w n with Some _ => true | None => false end.

(** The compiler checks compiled providers in a separate row. *)
Definition outside d args := match Abi.call_signature d args with
  | Some tag => forallb (fun r => match ImageEnvironment.provider r with
    | Some _ => true | None => target tag d args (ImageEnvironment.key r) end)
    (ImageEnvironment.functions T)
  | None => false end.

Variable row : call_result -> list arg -> Z -> name -> bool.
Definition check os x := OutsideSelected.window raw locate V providers i os x &&
  RemoteSite.check_by raw V providers locate marks T i row outside os x.

(** The saved return belongs to this instruction in this file. *)
Lemma window os x : check os x = true ->
  OutsideSelected.window raw locate V providers i os x = true /\
  exists q, OutsideDispatch.checked_pc (raw i) os x = Some q /\
    FunctionImage.unique_line files locate i (S q).
Proof.
  unfold check. rewrite andb_true_iff. intros [Win _]. split; [exact Win|].
  destruct (OutsideDispatch.checked_pc (raw i) os x) as [q|] eqn:At.
  - exists q. split; [reflexivity|]. exact (OutsideSelected.saved _ _ _ _ _ _ _ _ At Win).
  - unfold OutsideSelected.window in Win. rewrite At in Win. discriminate.
Qed.

Section Call.
Context (os:list (list (list line))) (x:plan_item) (ord:nat) (eb:Regs.eblock)
  (pos:nat) (op:Regs.einst) (idx:Z) (out:SelectImportLane.output) (p:name)
  (tag:Z) (args:list arg) (size:Z) (cells:list Plan.cell) (need:Z)
  (results:list Plan.cell) (d:call_result) (n:name) (base:Z).
Hypothesis Pass : check os x = true.
Hypothesis Act : action x = Instruction ord eb pos op.
Hypothesis Dec : SelectDynamicForm.decode op = Some (idx,out,p,tag,args,size,cells,need,results).
Hypothesis Result : d = SelectImportLane.binding_of (context x) out.
Hypothesis Named : Inventory.outside T n base.

Lemma tested : target tag d args n = true.
Proof.
  pose proof Pass as Both. unfold check in Both. apply andb_true_iff in Both as [_ Site].
  destruct (RemoteSite.decoded_by raw V providers locate marks T i row outside os x
    ord eb pos op idx out p tag args size cells need results d
    Site Act Dec Result) as (Sig & _ & Test & _).
  unfold outside in Test. rewrite Sig in Test.
  destruct Named as (r & At & Key & _ & External).
  destruct (ImageRows.named_spec _ _ _ At) as (_ & Member & _).
  apply forallb_forall with (x:=r) in Test; [|exact Member].
  now rewrite External,Key in Test.
Qed.

(** A matched object cannot fall back to the adapter if its address
    is missing. The same binding works for every caller frame. *)
Theorem hit : owner n = None -> tag = OutsideRow.object_tag w n ->
  exists q g entry key, OutsideDispatch.checked_pc (raw i) os x = Some q /\
    forall D s, site_name s = n -> site_result s = d -> site_args s = args ->
      OutsideChoice.selected owner files locate i (active_world V i D) shared s tag g entry key.
Proof.
  intros Own Same. pose proof tested as Test. unfold target in Test.
  rewrite (proj2 (Z.eqb_eq _ _) Same) in Test.
  destruct (OutsideFast.bind files locate i w (mkCallSite n d n args nil JRetVoid))
    as [[[g t] [entry key]]|] eqn:Bind; [|discriminate].
  destruct (OutsideEntry.restrict files locate shared i entry) as [k|] eqn:Key;
    [|now rewrite andb_false_r in Test].
  rewrite !andb_true_iff,Z.eqb_eq,String.eqb_eq in Test. destruct Test as [[-> Shape] ->].
  destruct (window os x Pass) as (_ & q & At & _).
  exists q,g,entry,key. split; [exact At|]. intros D s Name Res Args.
  apply OutsideChoice.select.
  - now rewrite Name.
  - unfold OutsideFast.bind,LinkedPacket.matched. rewrite Name,Res,Args. exact Bind.
  - exact Key.
  - now rewrite Name,Res,Args.
Qed.

(** The adapter still needs a runtime contract for the declaration. *)
Theorem miss : owner n = None -> tag <> OutsideRow.object_tag w n ->
  exists g, OutsideRow.lookup w n = Some g /\
    OutsideRow.route tag (OutsideRow.object_tag w n) = Some OutsideRow.Adapter.
Proof.
  intros _ Diff. pose proof tested as Test. unfold target in Test.
  apply Z.eqb_neq in Diff. rewrite Diff in Test. unfold OutsideRow.route. rewrite Diff.
  destruct (OutsideRow.lookup w n); [now eexists|discriminate].
Qed.
End Call.
End Image.
