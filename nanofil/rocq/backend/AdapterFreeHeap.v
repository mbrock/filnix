(** The adapter passes arguments in a buffer. Its loan to free covers
    the physical stack, while its roots still belong to the public call. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64NativeHeap Amd64Checks
  Amd64Published Located SelectTerms SelectRep SelectFootprint SelectRuntime SelectRetained SelectFree SelectFreeHeap.
From Backend Require PacketRoot PacketTransfer ColdOrigin.
Local Open Scope Z_scope.

Lemma retained_after_by w md c lender l next K ro arrays v t p :
  preservation w md c -> call_machine lender = call_machine c ->
  retained_on w md c l v K ro arrays -> helper_prefix c v ->
  free_res (WPtr p) (lc_mem l) = Some (ok,lc_mem next) ->
  borrowed_storage w lender implementation v t -> frame_unchanged (registered_frame w) v t ->
  represents_memory w t (lc_mem next) ->
  keeps_heap w K (fun d => d = lender) v t (lc_mem l) ro arrays K (lc_mem next) ro arrays ->
  retained_on w md c next t K ro arrays /\
  lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).
Proof.
  intros Ready Base [_ Lock Apart Storage Data Safe Rules Info Held Hidden] (SP & NZ & Low & ls & Prefix)
    Free Loan Saved Hist (_ & Shadows & Protect & Space & Private).
  destruct Loan as (_ & _ & Coherent & Same & Meta & Frames & _ & Caches).
  specialize (Shadows lender eq_refl). specialize (Protect lender eq_refl). specialize (Private lender eq_refl).
  unfold frame_storage in Frames. rewrite Base in Coherent,Same,Frames,Shadows,Protect,Private.
  destruct (Coherent Lock Apart) as [Lock' Apart'].
  split; [|apply Same; cbn; intuition discriminate].
  constructor; try assumption.
  - exact (Private Storage).
  - exact (cache_effect_after _ _ _ _ _ _ _ _ _ Free Caches Data).
  - exact (Protect Safe).
  - exact (Shadows Rules).
  - exact (keep_metadata _ _ _ _ Info Meta).
  - eapply held_change_by; [exact Ready|exact Held|exact Saved| | |auto|].
    + eapply helper_surviving_by; [exact Ready|exact (links_held _ _ _ _ _ _ _ _ Held)|eassumption..].
    + exact (Space lender eq_refl (space_held _ _ _ _ _ _ _ _ Held)).
    + intros lw cap. eapply lower_after; eassumption.
  - intros b B. destruct (Hidden b B) as [e F]. exists e.
    destruct (region_after _ _ _ _ _ Free F) as [At|[Bad _]]; [exact At|discriminate].
Qed.
