(** We run the validated byte function on a sixteen-byte
    object. A word can end at the last byte of the object.
    Advancing that address by one makes the check trap
    before it writes anything. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64HalfReachExamples
  Amd64NativeLoopHeapExamples Amd64ByteFamily Amd64ByteSource Amd64ByteIR
  Amd64ByteIRSteps Amd64ByteIRCaller Amd64ByteIRSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The last word

    The second half of the object starts at 8200. We
    store a literal larger than a machine word and read
    its highest surviving byte. A negative literal uses
    the same rule for its low bits. *)

Definition last_word := mkPtr 8200 (Obj (global_id 8192)).
Definition high_byte_literal := 2 ^ 64 + 17 * 2 ^ 56.

Lemma byte_example_fit : objects_fit (m_regions half_memory).
Proof.
  intros b r Here. destruct (example_region _ _ Here) as [-> ->]. cbn [r_end addr global_id]. lia.
Qed.

Example highest_byte :
  choose_store high_byte_literal = WideStore (17 * 2 ^ 56) /\
  byte_source_run (byte_source high_byte_literal 7) half_memory last_word
    (byte_written high_byte_literal half_memory last_word) (Ret (WInt 17)) /\
  load_bytes (byte_written high_byte_literal half_memory last_word) 8207 1 = 17.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - exact (byte_source_returns high_byte_literal 7 half_memory last_word
      ltac:(lia) byte_example_fit eq_refl).
  - vm_compute. reflexivity.
Qed.

Example negative_literal :
  byte_source_run (byte_source (-1) 0) half_memory last_word
    (byte_written (-1) half_memory last_word) (Ret (WInt 255)).
Proof.
  exact (byte_source_returns (-1) 0 half_memory last_word ltac:(lia) byte_example_fit eq_refl).
Qed.

(** ## Denied stores

    The first request runs past the end of the object.
    The second has a read-only capability and the third
    has no capability. None of these runs reaches a store. *)

Example denied_stores n d :
  0 <= d < 8 ->
  byte_source_run (byte_source n d) half_memory (mkPtr 8201 (Obj (global_id 8192))) half_memory
    (Trap OutOfBounds) /\
  byte_source_run (byte_source n d) half_memory (mkPtr 8200 (Ro (global_id 8192))) half_memory
    (Trap Readonly) /\
  byte_source_run (byte_source n d) half_memory (mkPtr 8200 CNone) half_memory
    (Trap NullCapability).
Proof.
  intro Range. split; [|split].
  all: apply byte_source_traps; [exact Range|cbn [ptr_addr]; lia|reflexivity].
Qed.
