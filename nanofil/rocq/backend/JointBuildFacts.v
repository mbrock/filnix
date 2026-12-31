(** The linker checks where each file sits and how its calls resolve.
    Those checks also let us rule out a return from the first function
    to an instruction in its own file. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin DirectManifest NextChoice Push Spine StackWindow Joint
  ImageBuild DirectBuild Ownership Resolution Placement ImageEnvironment ImageLines LinkedRows SelectReturn EntryCarry SelectInvoke.
Import ListNotations.
Section Builder.
Variable T : ImageEnvironment.table.
Variable base : Z.
Variable source : nat -> Syntax.module.
Variable listing : nat -> list line.
Variable points : nat -> ImageLines.rows.
Variable count : nat.
Local Abbreviation id := (Fin.t count).
Variable Accepted : ImageBuild.check T base source listing points count = true.
Variable choose : id -> Z -> option string.
Variable H : ImageEnvironment.helpers.
Variable unit_at : nat -> nat.
Variable patches : nat -> list (string * Z).
Variable pairs : list Ownership.span.
Variable V : @views count.
Variable providers : list (name * id).
Let raw := ImageBuild.files T base source listing points count Accepted choose H (fun _ _ => None).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let locate := Ownership.locate count points base.
Let relocate i := Resolution.resolve T patches (Ownership.number count i).
Let units i := unit_at (Ownership.number count i).
Variable start : id.
Variable first : function_call.
Hypothesis Resolve : Resolution.check T base listing points count unit_at patches choose = true.
Hypothesis Place : Placement.check T base source listing points count unit_at (Resolution.resolve T patches) pairs = true.
Hypothesis Library : ImageEnvironment.library_sound T H.
Hypothesis Outside : locate (SelectReturn.caller_pc (call_machine first)) = None.
Lemma world : (forall i, built (files i)) /\ placed files locate units relocate /\
  image_linked files locate units relocate /\ LinkedRows.environments L /\ returns_outside (addr (files start)) first.
Proof.
  destruct (Resolution.combined T base listing points count unit_at patches choose Resolve source Accepted H
    (NextChoice.imports raw owner V) pairs Place Library) as (Good & Placed & Linked).
  split; [exact Good|]. split; [exact Placed|]. split; [exact Linked|].
  split; [exact (NextChoice.environments files owner Good (fun _ => eq_refl))|].
  change (Amd64File.line_at (addr (files start)) (SelectReturn.caller_pc (call_machine first)) = None).
  destruct (Amd64File.line_at _ _) as [p|] eqn:At; [|reflexivity].
  destruct (proj2 Placed _ start p At) as [Hit|(j & q & Hit & _)]; unfold locate in Outside; rewrite Outside in Hit; discriminate.
Qed.
End Builder.
