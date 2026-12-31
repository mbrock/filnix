(** A direct call names its destination in the instruction. A callback
    instead carries the address of a function object. We compare the
    two tables only where a direct call can use both, so a callback
    alone never needs a fast entry. *)
From Stdlib Require Import List ZArith Bool String.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Regs SelectDriver SelectRuntime SelectCrossEdge ImageViews ImageEnvironment.
From Backend Require ImageBuild ImageLines Ownership DirectManifest ImageLinks DirectSelect.
Import ListNotations.

(** The current image proofs use the direct table alone. Both paths
    through [DirectSelect.cases_by] reject the instruction that
    [Abi.lower_inst] emits for a checked indirect call. The file can
    still contain such a call outside the selected functions. *)
Lemma refuses_dispatch enabled provide os md i f pl rc n eb k idx p sig r ws ch size cells need results :
  let x := Item i f pl rc (Instruction n eb k (EPlain idx (PAbi [AOrigin; AReserveResult r;
    ADispatch p sig r ws ch size cells need results; AReleaseResult r]))) in
  DirectSelect.selected_by enabled provide os md x = false /\
  DirectSelect.mixed_by enabled provide os md x = false.
Proof. destruct n,enabled,r; split; reflexivity. Qed.

Section Image.
Variable T : ImageEnvironment.table.
Variable base : Z.
Variable source : nat -> Syntax.module.
Variable listing : nat -> list line.
Variable points : nat -> ImageLines.rows.
Variable count : nat.
Variable Accepted : ImageBuild.check T base source listing points count = true.
Variable choose : Fin.t count -> Z -> option string.
Variable H : helpers.
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Let raw := ImageBuild.files T base source listing points count Accepted choose H (fun _ _ => None).
Let direct := DirectManifest.lookup raw V providers.

(** The interpreter handles a local call before consulting either
    table. For an imported function object, both tables must select
    the same file or both must leave the call to the library. *)
Definition agrees i op := match op with
  | Call _ (Global n) _ => match find_fn (env (raw i)) n, named (functions T) n with
    | None, Some r => match provider r, DirectManifest.owner providers n,
                            fast_object (shared_world V) n with
      | Some k, Some j, Some _ => Nat.eqb k (Ownership.number count j)
      | None, None, _ => true
      | _, _, _ => false end
    | _, _ => true end
  | _ => true end.
Definition checked := forallb (DirectManifest.scan_by raw agrees) (Ownership.enumerate count).

Theorem restriction i n f block d args : checked = true ->
  In (IFunc f) (program (raw i)) -> In block (fn_blocks f) ->
  In (Call d (Global n) args) (b_insts block) ->
  ImageLinks.links T source direct (env (raw i)) n = direct (env (raw i)) n.
Proof.
  intros Good F B Site.
  pose proof (DirectManifest.inspect raw agrees i n f block d args Good F B Site) as Same.
  cbn [agrees] in Same. unfold ImageLinks.links,direct,DirectManifest.lookup.
  destruct (find_fn (env (raw i)) n); [reflexivity|].
  destruct (named (functions T) n) as [r|]; [|reflexivity].
  unfold DirectManifest.binding_at. destruct (provider r) as [k|],
    (DirectManifest.owner providers n) as [j|]; try discriminate; try reflexivity.
  destruct (fast_object (shared_world V) n) as [[sig dst]|]; [|discriminate].
  apply Nat.eqb_eq in Same. subst k. unfold ImageLinks.body.
  change (env (raw j)) with (ImageLinks.file_env T source (Ownership.number count j)).
  destruct (find_fn (ImageLinks.file_env T source (Ownership.number count j)) n) as [[g|]|]; reflexivity.
Qed.
End Image.
