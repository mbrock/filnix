(** Advancing a variadic cursor overwrites a word in the list object.
    The [[capability]] for that word identifies a retained object. Its
    bytes cannot overlap the stack slots that restore the caller. *)
From Backend Require BufferedBase BufferedHeld.

From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectGetter SelectHelper SelectCold SelectCopy
  SelectGetterFrame SelectFile SelectCollect SelectMap SelectMapHelper SelectScalar.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

From Backend Require Import SelectCursorHeap.
From Backend Require RootHeld PacketRoot PacketTransfer.
Lemma cursor_retained w md c l last v t K ro arrays rt :
  let m := lc_mem l in let next := lc_mem last in
  BufferedBase.ready w md c -> honest w rt -> valid_call w helper v -> borrows w (PacketTransfer.physical c) helper v ->
  call_helper rt helper v = Some t -> helper_prefix c v -> retained_on w md c l v K ro arrays ->
  borrowed_storage w (PacketTransfer.physical c) helper v t -> m_regions next = m_regions m -> represents_memory w t next ->
  keeps_heap w K (loans w helper v) v t m ro arrays K next ro arrays ->
  retained_on w md c last t K ro arrays /\
  lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).
Proof.
  intros m next Ready H Valid Loan Call Prefix [_ Lock Apart Private Data Meta Shadows Initial Held Hidden]
    (_ & _ & Locks & Same & Saved & _ & _ & Caches) Regions Hist (_ & _ & NewHandles & Rules & Protect & Space & Stable).
  set (d := PacketTransfer.physical c) in *. destruct (Locks Lock Apart) as [Lock' Apart']. split.
  - constructor; try assumption.
    + now apply (Stable d Loan).
    + change (cache_state w K next ro t). unfold cache_state. rewrite Regions.
      exact (cache_unchanged _ _ _ _ v t Data Caches).
    + exact (Protect d Loan Meta).
    + exact (Rules d Loan Shadows).
    + eapply keep_metadata; eassumption.
    + eapply BufferedHeld.helper with (name:=helper); [exact Ready|exact H|exact Valid|exact Loan|exact Call|exact Prefix|eassumption|exact Held|apply (Space d Loan)|auto|].
      intros lw cap Meta' Lower. eapply home_change; [exact Lower|exact Regions|auto|auto|auto|exact Meta'].
    + unfold next in Regions. rewrite Regions. exact Hidden.
  - apply Same. intros [Bad|[Bad|[Bad|[]]]]; discriminate.
Qed.
