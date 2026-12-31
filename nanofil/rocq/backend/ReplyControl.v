(** A generic [[thunk]] must read the provider's reply even when the
    provider reports more bytes than the caller needs. We run the same
    caller twice. Both helpers replace the zero argument with 37. *)
From Stdlib Require Import List String ZArith.
From Backend Require Import Asm Layout Amd64Machine Amd64Memory Amd64Word
  SelectRuntime SelectRep SelectCrossEdge SelectDriver FunctionImage MachineReplay
  SelectIndirectLink SelectLibrary EchoFiles.
From Backend Require ImageEnvironment ImageBuild DirectManifest NextChoice Joint LinkedSafety EchoControl.
Import ListNotations.
Local Open Scope Z_scope.

Definition reply count u :=
  let data := write_at S64 (bytes u) (tls u + thread_cc_inline_buffer) 37 in
  echo count (set_bytes data u).
Definition helpers count := ImageEnvironment.Helpers
  (fun n u => if String.eqb n impl then Some (reply count u) else answer (Some count) n u)
  (ImageEnvironment.stop (runtime (Some count))).
Definition compiled count := ImageBuild.files T 0 source lines points 2 accepted choose (helpers count) (fun _ _ => None).
Definition linked count := NextChoice.image (compiled count) (DirectManifest.owner providers) V.
Definition generic count x := match Joint.choose_route (compiled count) units V providers locate relocate library below root x with
  | Joint.generic => true | _ => false end.

Definition visit count pc (P : machine -> Prop) := exists log u,
  reaches (linked count) locate relocate root first log root pc u /\ P u.
Lemma at_step count n pc P :
  match replay (linked count) locate relocate n [] root 5 s with
  | Some (_,i,q,u) => i = root /\ q = pc /\ P u | None => False end -> visit count pc P.
Proof.
  destruct (replay _ _ _ _ _ _ _ _) as [[[[log i] q] u]|] eqn:E; [|contradiction].
  intros (-> & -> & Good). exists log,u. split; [|exact Good].
  refine (MachineReplay.sound _ _ _ root first n [] root 5 s _ _ _ _ _ E). apply begin_at. reflexivity.
Qed.

Definition returned count :=
  LinkedSafety.check_image EchoControl.image EchoControl.choices (helpers count) V first = true /\
  existsb (generic count) (items (program (linked count root))) = true /\
  nth_error (lines O) 242 = Some generic_line /\
  visit count 242 (fun u => target u = 8193 /\ reg64_at u RDX = 8 /\ word_at u 256 = 0) /\
  visit count 243 (fun u => reg64_at u RAX = 0 /\ reg64_at u RDX = count /\ word_at u 256 = 37) /\
  visit count 30 (fun u => reg64_at u RDX = 37) /\
  visit count 45 (fun u => reg64_at u RSP = reg64_at s RSP).

Example both : returned 8 /\ returned 16.
Proof.
  split.
  all: unfold returned; repeat apply conj.
  all: try match goal with
    | |- visit _ 242 _ => apply (at_step _ 61)
    | |- visit _ 243 _ => apply (at_step _ 62)
    | |- visit _ 30 _ => apply (at_step _ 74)
    | |- visit _ 45 _ => apply (at_step _ 129)
    end.
  all: vm_compute; repeat split.
Qed.
