(** A library can return a word from its argument packet without
    changing memory. The result must fit in the declared 32 bits. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalCalls ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64File
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectGenericSend SelectIndirectLink
  SelectImport SelectLibrary LibraryMixed LibraryGeneric OpenIR.
From Backend Require BufferedOrigin LinkedIR SelectFile SelectPacket ColdProduce.
Import ListNotations.
Local Open Scope Z_scope.

(** A helper that returns the original memory also preserves which
    addresses the caller must access atomically. *)
Lemma unchanged ge site xs m o : E_safe ge site xs m o m ->
  LinkedIR.accepted (ColdProduce.leaf []) ge site xs m o m.
Proof.
  intro Safe. split; [split; [exact Safe|intros p _ x _ _; reflexivity]|].
  exact (LinkedIR.E_safe_boundary _ _ _ _ _ _ Safe).
Qed.

Lemma scalar_effect ge site xs m z : LocatedMemory.canonical_memory m ->
  Abi.result_ret (site_result site) = RClass W -> 0 <= z < 2^32 ->
  E_safe ge site xs m (Ret (WInt z)) m.
Proof.
  intros Canon Result Range. exists [],m,[],[],[],[WInt z].
  split; [constructor|]. split; [intros s Bad; contradiction|]. split; [intros b Bad; contradiction|].
  split; [apply local_effect_refl|]. split; [exact Canon|]. split.
  - destruct (site_result site) as [|n k|ds]; try discriminate. injection Result as ->. repeat split; cbn in *; lia.
  - constructor; [exact I|constructor].
Qed.
