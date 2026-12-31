(** The sender and its variadic callee share one file. We build the
    image from its table, check the loader's words and follow the
    call through the adapter until the sender returns. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64ProcedureLoop
  Gimso SelectRuntime SelectRep SelectImport SelectCrossEdge FunctionImage PacketFixture
  PacketImage PacketHeap PacketRuntime LocalImage SelectDriver SelectFamilies ImageViews.
From Backend Require Joint LocalRule ImageBuild ImageEnvironment Resolution Ownership Placement
  NextChoice DirectManifest DirectEntry PacketManifest ImageLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition source (_:nat) := together.
Definition text (_:nat) := listing.
Definition points (_:nat) := LocalImage.rows.
Definition symbols := Eval vm_compute in flat_map (fun p => match nth_error listing p with
  | Some (Label (LSym n)) => [(n,ImageLines.offset LocalImage.rows (S p))]
  | _ => [] end) (seq 0 (List.length listing)).
Definition T := ImageEnvironment.Table (fun _ => symbols)
  [ImageEnvironment.Row (TAtom "leaf") (Some O) [] (ImageEnvironment.Function 41040)]
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => origins) 2064.
Definition runtime := ImageEnvironment.Helpers helper
  (fun n _ => if String.eqb n promote_name then Some Exhausted else None).
Definition root : Fin.t 1 := Fin.F1.
Definition choose (_:Fin.t 1) (_:Z) : option string := None.
Definition patches (_:nat) : list (string * Z) := [].
Definition units (_:Fin.t 1) := O.
Definition where_at := Ownership.locate 1 points 0.
Definition bind (i:Fin.t 1) := Resolution.resolve T patches (Ownership.number 1 i).
Definition V := @ImageViews.constant 1 shared.
Example build : ImageBuild.check T 0 source text points 1 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw := ImageBuild.files T 0 source text points 1 build choose runtime (fun _ _ => None).
Definition local view := LocalRule.arm raw units bind view [].
Definition checked view := Joint.checked_with raw units view [] where_at bind
  (fun _ _ => None) (fun _ _ => false) (fun _ => false).
Definition checks view c := [Resolution.check T 0 text points 1 (fun _ => O) patches choose;
  Placement.check T 0 source text points 1 (fun _ => O) (Resolution.resolve T patches) [];
  PacketManifest.providers_ok raw units view [] where_at bind;
  DirectEntry.check view c root together; checked view (local view) (local view)].
Example passes : checks V first = repeat true 5 /\ checked V (local V) Joint.disabled = false /\
  checked V Joint.disabled Joint.disabled = false.
Proof. vm_compute. repeat split. Qed.

Example loaded : LocalRule.targets_by raw units bind V [] (local V).
Proof.
  intros i os x A md w Build Member Enabled Hit ord eb off op idx d n sig args g b q body Act Dec Site Base Label Slot.
  destruct (PacketRuntime.pin empty_frame n b Base) as [-> ->].
  assert (E : i = root) by (refine (Fin.caseS' i (fun j => j = root) eq_refl _); apply Fin.case0).
  subst i. destruct Site as [Find _].
  change (Some (Semantics.Defined leaf) = Some (Semantics.Defined g)) in Find. injection Find as <-.
  vm_compute in Label. injection Label as <-. vm_compute in Slot. injection Slot as <-.
  split; [exact (generic empty_frame)|]. intros v t (_ & Fix & _).
  destruct (read_fixed v 41472 Fix ltac:(lia) ltac:(lia)) as [M H]. split; [exact M|].
  intros pl pc Lower At. vm_compute in Lower. injection Lower as <-. vm_compute in At. injection At as <-. exact H.
Qed.
Fixpoint visit view n pc v : option (list nat) := match n with
  | O => None | S fuel => option_map (cons pc) (match nth_error listing pc with
    | Some (Label (LSym _)) => visit view fuel (S pc) v
    | Some (Ins op suf args) => match FunctionImage.step (NextChoice.image raw (DirectManifest.owner []) view) where_at bind root pc quiet (Ins op suf args) v with
      | Some (next i q None,t) => if Fin.eq_dec i root then visit view fuel q t else None
      | Some (done (Procedure (Returned 0)),_) => Some []
      | _ => None end
    | _ => None end) end.
Example taken : option_map (List.filter (fun p => existsb (Nat.eqb p) milestones))
  (visit V 500 177 input) = Some milestones.
Proof. vm_compute. reflexivity. Qed.
