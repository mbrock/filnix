(** A file can call a variadic function by name or through a pointer.
    A named import rules out one explanation of a pointer call, so we
    install a generic [[fast-generic-convention|adapter]] only when an
    instruction in this file calls the function by name. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64File Gimso SelectTerms SelectRuntime SelectImport
  SelectCrossEdge FunctionImage ImageViews.
From Backend Require LinkedIR LinkedRows.

Definition named md n := existsb (fun item => match item with
  | IFunc g => existsb (fun block => existsb (fun op => match op with
    | Call _ (Global k) _ => name_eqb k n
    | _ => false end) (b_insts block)) (fn_blocks g)
  | _ => false end) md.

Section Route.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable owner : name -> option id.
Variable V : @views count.
Variable i : id.
Let A := files i.
Let w := at_file V i.

(** The IR resolves the name independently of the entry convention.
    The machine uses the same provider for either entry. *)
Definition links : LinkedIR.links := fun ge n => match find_fn ge n, owner n with
  | None,Some j => let g := env (files j) in match find_fn g n with
    | Some (Semantics.Defined f) => Some (g,f) | _ => None end
  | _,_ => None end.

Definition imports n := match links (env A) n with
  | Some (g,f) => match fast_object w n with
    | Some (tag,_) => Some (Binding (impl_symbol tag (name_text n)) f g)
    | None => if variadic_func f && named (program A) n
              then Some (Binding (impl_symbol 0%Z (name_text n)) f g) else None end
  | None => None end.
Definition image := File (program A) (code A) (rt A) (addr A) (env A) imports.

Lemma environments : (forall j, built (files j)) -> (forall j, ge_free (env (files j)) = free_res) ->
  LinkedRows.environments links.
Proof.
  intros Built Free ge n dst f Hit. unfold links in Hit.
  destruct (find_fn ge n); [discriminate|]. destruct (owner n) as [j|]; [|discriminate].
  destruct (find_fn _ _) as [[g|]|]; try discriminate. injection Hit as <- <-.
  exact (conj (Free j) (proj2 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built j))))))).
Qed.
End Route.
