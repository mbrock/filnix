(** To check an example against the emitted instructions, we run the
    image for a fixed number of steps. Every successful replay gives
    a proof that the machine reaches the reported state and log. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Backend Require Import Asm Amd64Machine Amd64File Gimso SelectTerms SelectRuntime
  SelectCrossEdge FunctionImage.
From Backend Require Regs Amd64Compiled Amd64AuditCompiler.
Import ListNotations.
Definition listing md := match Amd64Compiled.force_pieces (Regs.module_code_allocated md) with
  | Some os => Amd64AuditCompiler.output_lines os | _ => [] end.
Lemma compiled md : listing md <> [] -> Amd64Labels.unique_labels (listing md) = true ->
  compiles_to_amd64 md (listing md).
Proof.
  unfold compiles_to_amd64,listing. destruct (Amd64Compiled.force_pieces _) as [os|]; [|contradiction].
  intros _ U. exists os. auto.
Qed.

Section Replay.
Context {count : nat}.
Variable files : Fin.t count -> file.
Variable locate : Z -> option (Fin.t count * nat).
Variable relocate : Fin.t count -> string -> option Z.
Fixpoint replay (n:nat) log z pc v : option (list (@event count) * Fin.t count * nat * machine) :=
  match n with O => Some (log,z,pc,v) | S fuel =>
  match nth_error (code (files z)) pc with
  | Some (Label (LSym _)) => replay fuel log z (S pc) v
  | Some (Ins op suf args) => match FunctionImage.step files locate relocate z pc (fun _ => false) (Ins op suf args) v with
    | Some (next z' q change,t) => replay fuel (match change with Some e => e::log | None => log end) z' q t
    | _ => None end
  | _ => None end end.
Variable i : Fin.t count.
Variable first : function_call.
Local Abbreviation reached := (reaches files locate relocate i first).
Lemma sound n log z pc v : reached log z pc v -> forall l y q t,
  replay n log z pc v = Some (l,y,q,t) -> reached l y q t.
Proof.
  revert log z pc v. induction n as [|n IH]; intros log z pc v H l y q t; cbn [replay].
  - now intros [= <- <- <- <-].
  - destruct (nth_error _ _) as [[symb|fixed|op suf args|dir]|] eqn:Line; try discriminate.
    + destruct symb; try discriminate. apply IH. eapply FunctionImage.skip; eassumption.
    + destruct (FunctionImage.step _ _ _ _ _ _ _ _) as [[[j' q' change|why] u']|] eqn:Step; try discriminate.
      apply IH. eapply FunctionImage.execute; eassumption.
Qed.
End Replay.
