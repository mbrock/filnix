(** Each file has its own names for the data that a call may read.
    We check the names and frame records once at the root. At each
    reachable entry we use those checks to start the instruction proof. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64File Gimso SelectRep SelectRuntime SelectTerms
  SelectCrossEdge SelectImport FunctionImage ImageViews Amd64Compiled Regs.
From Backend Require LinkedIR LinkedRows SelectReturn PacketRoot ImageEnter Ownership ImageAdmission ImagePolicy.
From Backend Require DirectEntry DirectInventory DirectManifest.
Section Direct.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Let files := DirectManifest.image raw V providers.
Let L := DirectManifest.lookup raw V providers.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable start : id.
Variable first : function_call.
Let called := ImageEnter.called files locate units relocate V L start first.
Let W := active_world V.
Definition inventory := forallb (fun j => DirectEntry.check V first j (program (files j))) (Ownership.enumerate count).
Lemma entry : inventory = true -> forall j, DirectEntry.check V first j (program (files j)) = true.
Proof. intros Inv j. exact (proj1 (forallb_forall _ _) Inv j (Ownership.full _ j)). Qed.

(** Two IR calls can put the same words in the argument registers. The
    runtime must meet these obligations for every explanation of an entry
    that the machine reaches. A strictly lower stack pointer distinguishes
    nested calls from the initial call. *)
Definition resources_for (sites : world -> id -> function_call -> Prop) := PacketRoot.stack_space (at_file V start) first /\
  (forall i D c, called i D c -> ImageAdmission.entry_with files sites (W i D) i c -> ready (W i D) (program (files i)) c ->
    PacketRoot.overflow_backed (W i D) c) /\
  forall i D c, called i D c -> (stack (call_machine c) < stack (call_machine first))%Z ->
    DirectInventory.pending (W i D) (program (files i)) c /\ local_requirements (W i D) (program (files i)) c /\
    honest (W i D) (rt (files i)) /\ sites (W i D) i c.
Definition resources := resources_for (image_sites files locate relocate).
End Direct.
