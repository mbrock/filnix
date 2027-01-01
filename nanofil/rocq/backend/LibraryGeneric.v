(** A function such as printf accepts calls with different argument
    lists. Its [[thunk]] copies each argument into the thread buffer
    and puts the packet size in RDX. We check the packet and require
    the runtime to return the result and memory of the same IR effect.

    The theorem says nothing about what printf itself reads. A bug
    like an out-of-bounds read in zreturn lies inside the trusted runtime. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop Amd64File SelectTerms
  SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews OpenIR LibraryMixed.
From Backend Require SelectLibrary SelectPacket SelectOutsideForm DirectManifest LibraryOffer ImageLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition binding_for ge n r key := Binding key
  (mkFunc n n (result r) (map (fun k => (k,n)) (params r)) []) ge.
Definition only ge n r key : imports := fun k => if term_eqb k n then Some (binding_for ge n r key) else None.

(** The manifest records the fixed parameters. The actual packet may
    contain more arguments, but the first cells must match those parameters. *)
Definition compatible r d args :=
  (if DirectManifest.ret_dec (result r) (Abi.result_ret d) then true else false) &&
  (if list_eq_dec DirectManifest.class_dec (params r)
    (firstn (List.length (params r)) (map SelectPacket.arg_class args)) then true else false).

Section Route.
Variable leaf : OpenIR.effect.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Let files := DirectManifest.image raw V providers.
Variable i : id.
Let A := files i.
Let w := at_file V i.

Definition check n sig d args :=
  match DirectManifest.owner providers n, library i n, fast_object w n,
    function_lower w n, find_fn (env A) n, symbol_address (rt A) (getter_symbol (name_text n)) with
  | None,Some r,None,Some _,None,Some g =>
    match locate (destination r), locate g, line_at (addr A) (destination r), external_at (addr A) (destination r) with
    | None,None,None,Some key =>
      match reporter_reason key with
      | None => negb (String.eqb key "filc_optimized_access_check_fail") &&
        Z.eqb (signature r) 0 && Z.eqb (getter r) g && compatible r d args &&
        external_target (env A) n && negb (is_free_name n) && SelectLibrary.generic_capable d args &&
        ImageLibrary.every (ImageLibrary.absent files n sig) &&
        ImageLibrary.local_entry files i relocate (SelectOutsideForm.target n sig)
      | _ => false end
    | _,_,_,_ => false end
  | _,_,_,_,_,_ => false end.

(** The manifest describes the header, but the loader supplies its
    bytes. The promise covers only the named function in this file.
    Several names can share the same physical entry. *)
Definition grant_by D c n := forall r obj key, library i n = Some r -> function_lower w n = Some obj ->
  external_at (addr A) (destination r) = Some key ->
  generic_header (active_world V i D) obj (destination r) /\
  SelectLibrary.library_imports (active_world V i D) (program A) (addr A) (env A)
    (only (env A) n r key) leaf c.

Variable units : id -> nat.
Lemma checked_by D c n sig d args : check n sig d args = true -> grant_by D c n ->
  let W := active_world V i D in let target := SelectOutsideForm.target n sig in
  exists table b obj dst g,
    SelectLibrary.library_imports W (program A) (addr A) (env A) table leaf c /\
    DirectManifest.lookup raw V providers (env A) n = None /\ table n = Some b /\
    find_fn (env A) n = None /\ external_target (env A) n = true /\ is_free_name n = false /\
    fn_ret (callee b) = Abi.result_ret d /\ fast_object W n = None /\ function_lower W n = Some obj /\
    generic_header W obj dst /\ entry_for (addr A) dst (symbol_name b) /\ SelectLibrary.generic_capable d args = true /\
    locate dst = None /\ symbol_address (rt A) (getter_symbol (name_text n)) = Some g /\ locate g = None /\
    (forall j q, ~ overrides files units i target j q) /\
    (forall z, ~ bound_outside files locate units relocate i target z).
Proof.
  unfold check. destruct (DirectManifest.owner _ _) eqn:Owner; [discriminate|].
  destruct (library i n) as [r|] eqn:Spec; [|discriminate].
  destruct (fast_object _ _) eqn:Fast; [discriminate|]. destruct (function_lower _ _) as [obj|] eqn:Obj; [|discriminate].
  destruct (find_fn _ _) eqn:Find; [discriminate|]. destruct (symbol_address _ _) as [g|] eqn:Get; [|discriminate].
  destruct (locate (destination r)) eqn:Out; [discriminate|]. destruct (locate g) eqn:Gone; [discriminate|].
  destruct (line_at _ _) eqn:Line; [discriminate|]. destruct (external_at _ _) as [key|] eqn:Key; [|discriminate].
  destruct (reporter_reason _) eqn:Report; [discriminate|].
  rewrite !andb_true_iff,!negb_true_iff,String.eqb_neq.
  intros [[[[[[[[Fail Zero] Getter] Types] Ext] Free] Cap] All] Here] Grant.
  destruct (Grant r obj key Spec Obj Key) as [Header Law].
  unfold compatible in Types. apply andb_true_iff in Types as [Ret _]. destruct (DirectManifest.ret_dec _ _) in Ret; [|discriminate].
  exists (only (env A) n r key),(binding_for (env A) n r key),obj,(destination r),g.
  split; [exact Law|]. split; [unfold DirectManifest.lookup,DirectManifest.binding_at; now rewrite Find,Owner|].
  split; [unfold only; now rewrite term_eqb_refl|]. split; [reflexivity|]. split; [exact Ext|]. split; [exact Free|].
  split; [assumption|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Header|].
  split; [split; [exact Line|exists key; repeat split; assumption]|].
  split; [exact Cap|]. split; [exact Out|]. split; [reflexivity|]. split; [exact Gone|]. split.
  - intros j q (_ & _ & _ & Public & _). pose proof (ImageLibrary.every_at _ All j) as H.
    apply andb_true_iff in H as [_ H]. apply negb_true_iff in H. apply Bool.not_true_iff_false in H. apply H.
    apply existsb_exists. eexists. split; [exact Public|apply String.eqb_refl].
  - intros z (p & k & (_ & _ & Lab) & _ & Rel & Diff & _).
    unfold ImageLibrary.local_entry in Here. rewrite Lab,Rel in Here. now apply Z.eqb_eq in Here.
Qed.
End Route.
Definition grant {count} := grant_by (E_roots extra) (count:=count).
Definition checked {count} := checked_by (E_roots extra) (count:=count).
End PrivateRoots.
