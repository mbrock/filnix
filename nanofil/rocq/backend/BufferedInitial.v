(** The adapter lends stack space to the fast call, but it keeps the
    caller's heap and stack map. We carry the same retained objects
    from the original packet to the private entry. *)
From Backend Require BufferBody BufferedBase BufferedOrigin.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Word Amd64Memory Amd64Flow Amd64File
  Amd64AuditCompiler Located Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectMap
  SelectMapLocal SelectStack SelectInv SelectHeap SelectFootprint.
Local Open Scope Z_scope.

Definition packet w c b K ro := let s := call_machine c in let u := call_machine b in let m := call_memory c in
  mapped u = mapped s /\ private_change s s u /\ public_packet w b K ro /\
  private_heap s K m ro (arrays_of s) s /\ caller_roots w K s m /\ cache_state w K m ro s /\
  shadow_rules w s K m (arrays_of s) s /\ protected_apart w s K m (arrays_of s) s /\
  BufferBody.registration (registered_frame w) w c K ro.

Lemma initial w md c b K ro l how : let s := call_machine c in let u := call_machine b in let m := call_memory c in
  BufferedOrigin.fixed_ready w md c how -> BufferedBase.setup w md c b -> packet w c b K ro -> lc_mem l = m ->
  retained_on w md c l u K ro (arrays_of s) /\ mapped_slots w s K m u /\ lock_state w (bytes u) (tls s) = released.
Proof.
  intros s u m Ready Setup (Map & Change & _ & Heap & Roots & Cache & Shadows & Apart &
    _ & _ & Space & Slots & Pins & Handles & Rows & Live) Mem.
  destruct Ready as (_ & site & xs & (_ & _ & _ & Body & Preserve & _) & _).
  pose proof (BufferBody.lock _ _ _ Body) as Free. fold s in Free.
  pose proof (BufferBody.memory_at_entry _ _ _ Body) as Start. fold s m in Start.
  assert (Held : retained_on w md c l s K ro (arrays_of s)).
  { constructor; fold s; try rewrite Mem; try assumption.
    - rewrite Free. split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
    - rewrite Free. intros g Bad. contradiction.
    - intros x M. split; reflexivity.
    - constructor; [intros x X|exact Slots|exact Space|intros p o Link|intros i P; exact (proj2 (Pins _ P))|exact Rows|
        intros k i P; exact (proj2 (Handles _ _ P))]; repeat split; reflexivity. }
  split; [exact (retained_change_by _ _ _ _ _ _ _ _ _ Preserve Held Map Change)|].
  split; [|exact (eq_trans (proj2 (entry_stable _ _ _ Preserve _ _ _ Start Change)) Free)].
  pose proof (BufferedBase.tables _ _ _ _ Setup) as Meta.
  destruct (BufferedBase.private_root _ _ _ _ Setup) as (_ & _ & _ & _ & Top & _).
  fold s u in Top,Map,Change,Roots. unfold mapped_slots. rewrite Top.
  pose proof (initial_map _ _ _ _ Roots) as Scan.
  destruct (initial_slots _ _ _ _ Roots) as (Old & _ & Aux).
  split; [unfold outer_mapped;now rewrite Map|]. split.
  - apply (saved_map w K m s s u Scan Meta). intros p Low Away NotCC. apply Change. intuition lia.
  - eapply private_aux with (low:=stack s+8) (u:=s); [lia|exact (proj1 Scan)|exact Aux|exact Meta|exact Map|].
    intros x Low Away NotCC. apply Change. intuition lia.
Qed.
