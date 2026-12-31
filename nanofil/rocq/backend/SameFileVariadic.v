(** A caller and a variadic function can share a file even when the
    linker sends the call elsewhere. We check that the linker kept
    both the [[thunk]] and the [[getter]] in the caller's file. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Amd64ProcedureLoop Amd64File SelectTerms
  SelectCrossEdge FunctionImage SelectDriver SelectRuntime ImageViews SelectFamilies.
From Backend Require ImageOutside ImageLocalBindings ImageLibrary SelectInvoke SelectOutsideForm SelectImport.

Section File.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable i : id.
Let A := files i.
Let md := program A.
Let w := at_file V i.

(** A strong label stays in its file. For a weak thunk we also check
    the relocation and rule out a competing export in the same unit. *)
Definition strong name := match label_pc (code A) name with
  | Some p => Nat.ltb p (List.length (code A)) &&
      (negb (existsb (ImageLocalBindings.weak name) (code A)) ||
       (ImageLibrary.local_entry files i relocate name && ImageLibrary.every (fun j =>
         if Fin.eq_dec i j then true else negb (Nat.eqb (units i) (units j)) ||
           negb (existsb (fun l => match l with
             | Dir (DGlobl (LSym key)) => String.eqb key name
             | _ => false end) (code (files j))))))
  | None => false end.

Lemma local_label name : strong name = true ->
  ImageOutside.local_binding files locate units relocate i name.
Proof.
  unfold strong. destruct (label_pc _ _) as [p|] eqn:At; [|discriminate].
  rewrite andb_true_iff,Nat.ltb_lt,orb_true_iff. intros [Range Keep].
  exists p. split; [exact At|]. split; [exact Range|].
  destruct Keep as [No|Weak].
  2: { apply andb_true_iff in Weak as [Here All]. split.
       - intros j q (Other & Unit & _ & Public & _).
         pose proof (ImageLibrary.every_at _ All j) as Test.
         cbv beta in Test. destruct (Fin.eq_dec i j); [contradiction|]. rewrite Unit,Nat.eqb_refl in Test.
         cbn [negb orb] in Test. apply negb_true_iff in Test. apply Bool.not_true_iff_false in Test.
         apply Test. apply existsb_exists. eexists. split; [exact Public|apply String.eqb_refl].
       - intros x (r & key & (_ & _ & Label) & _ & Dest & Other & _).
         unfold ImageLibrary.local_entry in Here. fold A in Label,Here. rewrite At in Label,Here.
         injection Label as <-. rewrite Dest in Here. apply Other. now apply Z.eqb_eq. }
  apply negb_true_iff in No.
  assert (Absent : ~ In (Dir (DWeak (LSym name))) (code A)).
  { intro Hit. apply Bool.not_true_iff_false in No. apply No. apply existsb_exists.
    exists (Dir (DWeak (LSym name))). split; [exact Hit|apply String.eqb_refl]. }
  split.
  - now apply ImageLocalBindings.no_override.
  - now apply ImageLocalBindings.no_outside.
Qed.

(** The caller needs both the named thunk and the getter to stay in
    this file. We also check that the function object and adapter exist. *)
Definition check n sig := let key := name_text n in
  match find_direct n md, function_lower w n, label_pc (code A) (impl_symbol 0 key) with
  | Some (Semantics.Defined f), Some _, Some _ =>
      term_eqb (fn_name f) n && strong (SelectOutsideForm.target n sig) && strong (getter_symbol key)
  | _,_,_ => false end.

(** We check the target that the emitter chose for this instruction. *)
Definition selected x := match action x with
  | Instruction _ _ _ op => match SelectInvoke.decode_named (unmark op) with
    | Some (_,_,TEntry n (SigNumber sig),_) => check n sig
    | _ => false end
  | _ => false end.

(** The listing alone cannot tell us which addresses the processor reads.
    We assume the loader wrote zero at offset 16 of the function object
    and the adapter address at offset 8. The loader must also make the
    .body word readable and fill it with the private entry address. *)
Definition loader x := forall ord eb off op idx d name sig args g,
  action x = Instruction ord eb off op ->
  SelectInvoke.decode_named (unmark op) = Some (idx,d,TEntry name (SigNumber sig),args) ->
  SelectImport.variadic_site md name g -> SelectImport.variadic_link w md (addr A) name g.

(** The label checks rule out an override. The loader supplies the
    addresses that the machine reads after those two calls. *)
Theorem binding D x : selected x = true -> loader x ->
  ImageOutside.named_binding files locate units relocate V i D x.
Proof.
  intros Pick Load ord eb off op idx d name sig args g Act Decode Site.
  unfold selected in Pick. rewrite Act,Decode in Pick. unfold check in Pick.
  destruct Site as [Find Rest]. fold A md in Find. rewrite Find in Pick. cbv zeta in Pick.
  destruct (function_lower w name) as [base|] eqn:Base; [|discriminate].
  destruct (label_pc _ _) as [q|] eqn:At; [|discriminate].
  rewrite !andb_true_iff in Pick. destruct Pick as [[Name Target] Getter].
  split; [now apply local_label|]. split; [now apply local_label|].
  exact (Load _ _ _ _ _ _ _ _ _ _ Act Decode (conj Find Rest)).
Qed.
End File.
