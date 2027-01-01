(** A matching tag alone does not identify a destination. The checked image must place the fast entry in
    the file that owns the function. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Values Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64File SelectRuntime SelectDriver SelectImport SelectCrossEdge
  FunctionImage ImageViews.
From Backend Require DirectManifest NextChoice Sites Indirect PointerClass SelectDynamicForm
  SelectImportLane Hit SelectReservation RemoteSite RemoteVariadic ImageEnvironment Joint.
Local Open Scope Z_scope.
Section Image.
Context {extra:list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (marks:id -> bool) (abort:Indirect.decoder)
  (ptr:id -> list (list (list line)) -> plan_item -> bool).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Lemma fixed i D op idx out p sig size cells need results s j names :
  let w := active_world V i D in let A := files i in let n := site_name s in
  SelectDynamicForm.decode op = Some (idx,out,p,sig,site_args s,size,cells,need,results) ->
  i <> j -> owner n = Some j -> In n names -> Abi.call_signature (site_result s) (site_args s) = Some sig ->
  Hit.check files owner V locate i true names (site_result s) (site_args s) = true ->
  Sites.row raw V providers locate marks i (site_result s) (site_args s) sig n = true ->
  exists tag entry, fast_object w n = Some (tag,entry) /\
  (tag = sig -> exists q b, locate entry = Some (j,q) /\ line_at (addr A) entry = None /\
    table A n = Some b /\ find_fn (env (files j)) n = Some (Semantics.Defined (callee b)) /\
    direct_route L A (files j) s b q /\ symbol_name b = impl_symbol sig (name_text n) /\
    entry = address_of (addr (files j)) q /\ Hit.good s (callee b)).
Proof.
  intros w A n Dec Diff Owner InNames Sig Hits Rows.
  unfold Sites.row in Rows. fold owner files in Rows. rewrite Owner in Rows.
  destruct (find_fn (env (files j)) n) as [[f|]|] eqn:Find; try discriminate.
  destruct (Fin.eq_dec i j); [contradiction|]. apply andb_true_iff in Rows as [_ Rows].
  apply andb_true_iff in Rows as [_ Dest]. unfold Sites.destination in Dest.
  destruct (fast_object _ _) as [[t entry]|] eqn:Obj; [|discriminate].
  exists t,entry. split; [reflexivity|]. intros ->.
  pose proof (proj1 (proj2 (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec))) as Fast.
  rewrite Fast,Z.eqb_refl in Dest. cbn [negb andb] in Dest.
  destruct (locate entry) as [[k q]|] eqn:Loc; [|discriminate].
  apply andb_true_iff in Dest as [Eq Remote]. apply Z.eqb_eq in Eq. unfold Sites.remote in Remote.
  apply andb_true_iff in Remote as [Here Away]. apply NextChoice.located in Here. rewrite <- Eq in Here,Away.
  change (match line_at (addr A) entry with None => true | _ => false end = true) in Away.
  destruct (line_at (addr A) entry) eqn:NoneHere; [discriminate|].
  destruct (Hit.sound files owner V locate i L true _ s sig entry j q (PointerClass.agreement raw V providers i) Hits InNames Sig Obj Here Diff) as [b Facts].
  exists q,b. rewrite Loc in Here. rewrite <- Find. exact (conj Here (conj eq_refl Facts)).
Qed.
Lemma split i D os x ord eb pos op idx out p sig size cells need results s j base :
  let w := active_world V i D in let A := files i in let n := site_name s in
  Indirect.requires_roots raw locate V providers extra marks abort ptr ->
  ptr i os x = true -> SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,out,p,sig,site_args s,size,cells,need,results) ->
  site_result s = SelectImportLane.binding_of (context x) out ->
  function_lower w n = Some base -> i <> j -> owner n = Some j -> find_fn (env A) n = None ->
  0 <= SelectReservation.reservation (Abi.fast_args (site_args s)) <= SelectRep.stack_slack - 16 /\
  exists tag entry, fast_object w n = Some (tag,entry) /\
  (tag = sig -> exists q b, locate entry = Some (j,q) /\ line_at (addr A) entry = None /\
    table A n = Some b /\ find_fn (env (files j)) n = Some (Semantics.Defined (callee b)) /\
    direct_route L A (files j) s b q /\ symbol_name b = impl_symbol sig (name_text n) /\
    entry = address_of (addr (files j)) q /\ Hit.good s (callee b)).
Proof.
  intros w A n Need On Act Dec Res Pin Diff Owner Absent.
  destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x On)))) as (T & _ & _ & Low & _ & Full).
  pose proof (proj1 (Full i os x On)) as Ok. rewrite RemoteSite.original in Ok.
  pose proof (PointerClass.complete V T i Low n base Pin) as InNames.
  destruct (RemoteSite.decoded raw V providers locate marks T i _ os x ord eb pos op idx out p sig _ size cells need results _
    Ok Act Dec Res) as (Sig & Room & _ & Hits & Rows).
  split.
  - destruct (SelectMixedWire.wire_layout (Abi.fast_args (site_args s))) as (_ & _ & _ & Pos & _). exact (conj Pos Room).
  - exact (fixed i D _ _ _ _ _ _ _ _ _ s j _ Dec Diff Owner InNames Sig Hits (proj1 (forallb_forall _ _) Rows n InNames)).
Qed.

(** Only a remote object without a fast entry can take the new row.
    A fast object must still pass the original destination check. *)
Definition mixed read i d args tag n := match owner n,fast_object (at_file V i) n with
  | Some j,None => if Fin.eq_dec i j then Sites.row raw V providers locate marks i d args tag n else
    match find_fn (env (files j)) n with
    | Some (Semantics.Defined f) => name_eqb (Syntax.fn_name f) n && negb (is_free_name n) &&
      SelectDynamicForm.local_path (program (files j)) tag args (Abi.result_ret d) (Syntax.IFunc f) &&
      Joint.edge raw V providers marks i j && RemoteVariadic.check raw owner V locate read i j n f
        (mkCallSite n d n args nil Syntax.JRetVoid)
    | _ => false end
  | _,_ => Sites.row raw V providers locate marks i d args tag n end.
Lemma hit read outside T i D os x ord eb pos op idx out p sig size cells need results s j base entry :
  let w := active_world V i D in let A := files i in let n := site_name s in
  (forall k, function_lower (shared_world V) k = ImageEnvironment.lower T k) ->
  RemoteSite.check_by raw V providers locate marks T i (mixed read i) outside os x = true ->
  SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,out,p,sig,site_args s,size,cells,need,results) ->
  site_result s = SelectImportLane.binding_of (context x) out ->
  function_lower w n = Some base -> i <> j -> owner n = Some j -> fast_object w n = Some (sig,entry) ->
  exists q b, locate entry = Some (j,q) /\ line_at (addr A) entry = None /\
    table A n = Some b /\ find_fn (env (files j)) n = Some (Semantics.Defined (callee b)) /\
    direct_route L A (files j) s b q /\ symbol_name b = impl_symbol sig (name_text n) /\
    entry = address_of (addr (files j)) q /\ Hit.good s (callee b).
Proof.
  intros w A n Low Ok Act Dec Res Pin Diff Owner Obj.
  pose proof (PointerClass.complete V T i Low n base Pin) as InNames.
  destruct (RemoteSite.decoded_by raw V providers locate marks T i _ outside os x ord eb pos op idx out p sig _ size cells need results _
    Ok Act Dec Res) as (Sig & _ & _ & Hits & Rows).
  apply forallb_forall with (x:=n) in Rows; [|exact InNames].
  change (fast_object (at_file V i) n = Some (sig,entry)) in Obj.
  unfold mixed in Rows. rewrite Owner,Obj in Rows.
  destruct (fixed i D _ _ _ _ _ _ _ _ _ s j _ Dec Diff Owner InNames Sig Hits Rows) as (t & addr0 & Fast & Match).
  change (fast_object (at_file V i) n = Some (t,addr0)) in Fast. rewrite Obj in Fast. injection Fast as <- <-. exact (Match eq_refl).
Qed.
End Image.
