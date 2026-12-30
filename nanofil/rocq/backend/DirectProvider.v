(** A caller can take the address of a function or a data object in
    another file. The function [[getter]] returns the address just past
    the object's header. A data getter reads a cache, so both files
    must agree on its two words, the payload and the read-only bit. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Amd64ProcedureLoop Amd64Checks
  Gimso SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require ImageGetterBindings EmitData GetterReturn SelectFunctionGet.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The machine records the spelling of the symbol. Every explanation
    of this call must therefore use the same IR name. *)
Definition sym_of n := getter_symbol (name_text n).
Definition unambiguous md n := forallb (fun it => match it with
  | IFunc f => forallb (fun b => forallb (fun op => match op with
    | Let _ P Copy [Global k] | Call _ (Global k) _ => negb (String.eqb (sym_of n) (sym_of k)) || name_eqb n k
    | _ => true end) (b_insts b)) (fn_blocks f)
  | _ => true end) md.
Definition located_at a b := match a with Some x => Z.eqb x b | None => false end.
Definition cache_ok W n g flag := match data_cache W n with
  | Some (h,ro) => Z.eqb (address h) (address g) && Z.eqb (payload_base h) (payload_base g) &&
    Bool.eqb ro flag && negb (existsb (name_eqb n) (imported_data_names W))
  | None => false end.
Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable i : id.
Let A := files i.
Let md := program A.
Let W := at_file V i.
Definition row j q n g flag := let B := files j in
  match label_pc (code B) (sym_of n) with
  | Some r => Nat.eqb q r && existsb (ImageGetterBindings.exported n flag) (program B) &&
    located_at (symbol_address (rt B) (".LpizlonatedGP_" ++ name_text n)) (address g) &&
    located_at (symbol_address (rt B) (data_object_symbol (name_text n))) (payload_base g-16) &&
    cache_ok (at_file V j) n g flag && GetterReturn.checked files locate i n j
  | None => false end.

(** A private definition can emit the same getter instructions as an
    export. We check the definition's linkage and compare the provider's
    object address with the caller's function [[capability]]. *)
Definition function_row j q n := let B := files j in
  match label_pc (code B) (sym_of n), find_direct n (program B),
        function_lower W n, Term.lookup n (ge_globals (env A)) with
  | Some r,Some (Semantics.Defined f),Some b,Some (mkPtr x (Fn k)) =>
    Nat.eqb q r && name_eqb (fn_linkage f) (TAtom "export") &&
    SelectFunctionGet.function_ok (program B) n && imported W n &&
    Z.eqb b x && name_eqb n k &&
    located_at (symbol_address (rt B) (function_object_symbol (name_text n))) (b-16) &&
    GetterReturn.checked files locate i n j
  | _,_,_,_ => false end.

(** A direct call rules out a data object. It does not prevent the
    caller from passing the same function's address to another routine. *)
Definition check n := match relocate i (sym_of n) with
  | Some x => match locate x with
    | Some (j,q) => if Fin.eq_dec i j then false else
      located_at (symbol_address (rt A) (sym_of n)) x && unambiguous md n &&
      match imported_data W n with
      | Some (g,flag) => negb (existsb (fun it => Validate.calls_global it n) md) && row j q n g flag
      | None => function_row j q n end
    | None => false end
  | None => false end.
Variable D : footprint.
Let w := active_world V i D.
Definition contract c := forall n j q, check n = true -> getter_route files locate i j q n ->
  getter_binding files w i j n -> honest (active_world V j D) (rt (files j)) /\
  cold_sites files locate relocate w (active_world V j D) i c j q n.

Lemma same n j k : unambiguous md n = true -> sym_of n = sym_of k -> getter_binding files w i j k -> n = k.
Proof.
  intros Test Eq Bind.
  assert (Use : copies_global md k \/ outside_name md k).
  { destruct Bind as [(b & [Out|[[Copy _] _]] & _)|(g & [Copy _] & _)]; auto. }
  destruct Use as [(f & b & d & F & B & Op)|[(f & b & d & args & F & B & Op) _]];
    apply (proj1 (forallb_forall _ _) Test) in F; cbn beta iota in F;
    apply (proj1 (forallb_forall _ _) F) in B; apply (proj1 (forallb_forall _ _) B) in Op;
    cbn beta iota in Op; rewrite Eq,String.eqb_refl in Op; now apply term_eqb_eq.
Qed.

Lemma row_ok n j q g flag : row j q n g flag = true -> imported_data w n = Some (g,flag) ->
  value_only_import md n -> Term.lookup n (ge_globals (env A)) = Some (mkPtr (payload_base g) (object_cap (global_id (payload_base g)) flag)) ->
  GetterReturn.checked files locate i n j = true /\
  label_pc (code (files j)) (sym_of n) = Some q /\ data_binding files w i j n g /\
  no_relocations files j n flag /\ provider_row files w (at_file V j) i j n.
Proof.
  unfold row. cbv zeta. destruct (label_pc _ _) as [r|]; [|discriminate].
  rewrite !andb_true_iff,Nat.eqb_eq. intros [[[[[-> Body] GP] Obj] Cache] PC] Import Value Ptr.
  split; [exact PC|].
  unfold located_at in GP,Obj. destruct (symbol_address _ _) eqn:G in GP; [|discriminate].
  destruct (symbol_address _ _) eqn:O in Obj; [|discriminate]. apply Z.eqb_eq in GP,Obj. subst.
  apply existsb_exists in Body as (it & Mem & Test). destruct it; try discriminate.
  unfold ImageGetterBindings.exported in Test. apply andb_true_iff in Test as [Key Test]. apply term_eqb_eq in Key. subst.
  destruct (EmitData.linkage_flags _) as [[tag fs]|] eqn:Flags; [|discriminate].
  destruct (snd _) eqn:Empty; [|discriminate]. apply andb_true_iff in Test as [Tag RO].
  apply term_eqb_eq in Tag. subst tag. apply Bool.eqb_prop in RO.
  split; [reflexivity|]. split.
  - split; [exact Value|]. exists flag. split; [unfold defines_data; eauto 10|]. auto.
  - split; [unfold no_relocations; eauto 10|]. intros h bit _ Row. rewrite Import in Row. injection Row as <- <-.
    unfold cache_ok in Cache. destruct (data_cache _ _) as [[a b]|]; [|discriminate].
    rewrite !andb_true_iff,!Z.eqb_eq,negb_true_iff in Cache. destruct Cache as [[[X Y] R] N].
    apply Bool.eqb_prop in R. destruct a,g. cbn in X,Y. subst. now split.
Qed.

Lemma function_row_ok n j q : function_row j q n = true ->
  (value_only_import md n \/ outside_name md n) ->
  GetterReturn.checked files locate i n j = true /\ label_pc (code (files j)) (sym_of n) = Some q /\
  exists b, function_binding files w i j n b.
Proof.
  unfold function_row. cbv zeta. destruct (label_pc _ _) as [r|]; [|discriminate].
  destruct (find_direct _ _) as [[f|]|]; try discriminate.
  destruct (function_lower _ _) as [b|] eqn:Base; [|discriminate].
  destruct (Term.lookup _ _) as [[x cap]|] eqn:Ptr; [|discriminate]. destruct cap; try discriminate.
  rewrite !andb_true_iff,Nat.eqb_eq,Z.eqb_eq. intros [[[[[[[-> _] Local] Import] Eq] Name] Addr] PC] Kind.
  apply term_eqb_eq in Name. unfold located_at in Addr.
  destruct (symbol_address _ _) eqn:Obj in Addr; [|discriminate]. apply Z.eqb_eq in Addr. subst.
  split; [exact PC|]. split; [reflexivity|]. eexists. split.
  - destruct Kind as [Value|Outside]; [right; split; [exact Value|exact Ptr]|now left].
  - split; [exact Local|]. split; [exact Import|]. now split.
Qed.

Lemma resolved n u j q : check n = true -> environment_of md (rt A) (env A) -> honest w (rt A) ->
  (value_only_import md n \/ outside_name md n) ->
  foreign files locate relocate i (ins0 "call" [plt (sym_of n)]) u = Some (j,q) ->
  getter_route files locate i j q n /\ provider_row files w (at_file V j) i j n /\
  (forall p, nth_error (code A) p = Some (ins0 "call" [plt (sym_of n)]) -> getter_return_pc files locate i p j) /\
  (forall k, sym_of n = sym_of k -> getter_binding files w i j k -> n = k) /\
  ((exists b, function_binding files w i j n b) \/
   exists g flag, data_binding files w i j n g /\ imported_data w n = Some (g,flag) /\ no_relocations files j n flag).
Proof.
  intros Test Env Honest Kind Hit. unfold check in Test. unfold foreign in Hit.
  set (s := sym_of n) in *.
  assert (Dest : destination files locate relocate i (ins0 "call" [plt s]) u =
    match relocate i s with Some x => FunctionImage.lookup files locate i x | None => None end).
  { unfold destination,file_decode,local_call. cbn [helper_form ins0 plt].
    destruct (label_pc (code (files i)) s); reflexivity. }
  rewrite Dest in Hit. destruct (relocate i s) as [x|]; [|discriminate]. unfold FunctionImage.lookup in Hit.
  destruct (line_at _ _) in Hit; [destruct (Fin.eq_dec i i); congruence|].
  destruct (locate x) as [[k p]|] eqn:Found; [|discriminate].
  destruct (Fin.eq_dec i k) as [|Ne]; [discriminate|]. injection Hit as -> ->.
  rewrite !andb_true_iff in Test. destruct Test as [[Addr Unique] Test].
  unfold located_at in Addr. destruct (symbol_address _ _) eqn:Symbol in Addr; [|discriminate]. apply Z.eqb_eq in Addr. subst.
  destruct (imported_data W n) as [[g flag]|] eqn:Import.
  2: { destruct (function_row_ok _ _ _ Test Kind) as (PC & Label & Bind).
       split; [exact (conj Ne (conj Label (ex_intro _ x (conj Symbol Found))))|].
       split; [intros g bit _ Data; change (imported_data W n = Some (g,bit)) in Data; congruence|].
       split; [exact (GetterReturn.sound files locate i n j PC)|].
       split; [intros k; exact (same n j k Unique)|now left]. }
  rewrite andb_true_iff,negb_true_iff in Test. destruct Test as [NoCall Row].
  destruct Kind as [Value|[(f & b & d & args & F & B & Op) _]].
  2: { exfalso. apply Bool.diff_true_false. rewrite <- NoCall. symmetry. apply existsb_exists. exists (IFunc f). split; [exact F|].
       apply existsb_exists. exists b. split; [exact B|]. apply existsb_exists. exists (Call d (Global n) args).
       split; [exact Op|apply term_eqb_refl]. }
  assert (Ptr : Term.lookup n (ge_globals (env A)) = Some (mkPtr (payload_base g) (object_cap (global_id (payload_base g)) flag))).
  { apply (linked_imported_value _ _ _ Env n _ _ Value). change (imported_data w n = Some (g,flag)) in Import.
    unfold imported_data in Import. destruct (existsb _ _) eqn:Listed; [|discriminate].
    pose proof (linked_data _ _ Honest _ _ _ Import) as Link. rewrite Listed in Link. exact (proj2 (proj2 (proj2 Link))). }
  destruct (row_ok _ _ _ _ _ Row Import Value Ptr) as (PC & Label & Bind & Plain & Provider).
  split; [exact (conj Ne (conj Label (ex_intro _ x (conj Symbol Found))))|]. split; [exact Provider|].
  split; [exact (GetterReturn.sound files locate i n j PC)|].
  split; [intros k; exact (same n j k Unique)|]. right. exists g,flag. auto.
Qed.
End Image.
