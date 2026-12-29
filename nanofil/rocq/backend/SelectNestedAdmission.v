(** A direct call suspends its caller before the callee checks the
    stack limit. We recover the arguments and saved [[root]] words
    at that point without asking the loader to start a new program. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditWorld Amd64AuditCompiler Amd64Survives Located LocatedAllocation Gimso
  SelectRep SelectStack SelectInstall SelectHomes SelectPacket SelectCall SelectDriver SelectRuntime
  SelectRetained SelectLiveness SelectEntry SelectInv SelectFramed SelectContext SelectProjection.
From Backend Require LocatedMemory LocatedReplay LocatedNeed SelectWire SelectFramedCall SelectMapActive.
Import ListNotations.
Local Open Scope Z_scope.

Lemma reached_bytes w md ge c l : program_ok md ge -> ready w md c -> reached md ge c l ->
  LocatedMemory.canonical_memory (lc_mem l).
Proof.
  intros (V & Plain & Reads & Env) Ready Path.
  destruct (reached_live _ _ _ _ _ V Plain Reads Env Ready Path)
    as (state & Inv & _ & fuel & init & first & (fr & st & Frame & Load & -> & _) & Steps).
  assert (Eq : lc_mem l = c_mem state) by (now destruct Inv).
  rewrite Eq. pose proof (initial_bytes _ _ _ Ready) as Bytes. destruct Env as [_ Env].
  change (LocatedMemory.canonical_memory (c_mem (mkConfig fr [] (call_memory c) fuel))) in Bytes.
  clear -Steps Bytes Env. induction Steps; auto. destruct H as [src dst S|src site xs o m e Site Args Safe Bind].
  - eapply LocatedMemory.memory_step; eassumption.
  - destruct Safe as (? & ? & ? & ? & ? & ? & _ & _ & _ & _ & Mem & _). exact Mem.
Qed.

(** The caller records the line after the call and the locations that
    the direct entry reads. The callee sees no names from the suspended
    frames. The caller keeps the correspondence for use on return. *)
Theorem nested_entered w md os {rt} (a : addresses rt (output_lines os)) ge c inner
    st first lf pd cs fuel rc s u e R args zs :
  let f := call_function inner in let xs := call_arguments inner in let v := call_machine inner in
  let callers := (lf,pd)::cs in let l := entry_state f st first callers (call_memory inner) fuel in
  program_ok md ge -> honest w rt -> ready w md c -> reached md ge c l -> LocatedReplay.replay md ge c l ->
  variadic_func f = false -> packed rc s u e R args xs zs -> map fst (fn_params f) = map arg_class args ->
  loaded (lo_place (layout_of md) f) (bindings f xs) st ->
  incoming_frame w md os a c inner callers fuel -> backed c v -> resident w md c l v ->
  exists resume ls K ro arrays,
    let footprint := projection md callers ls (call_machine c) v in
    let F := Context (call_machine c) (lent c) (address_of a resume) ls footprint K ro arrays (SelectWire.direct_args md f) in
    (resume < length (output_lines os))%nat /\ length callers = length ls /\
    registered w v ls footprint /\ entered F w inner.
Proof.
  intros f xs v callers l Program Honest Ready Path Replay Fixed Given Params Load Incoming Back Resident.
  pose proof (reached_bytes _ _ _ _ _ Program Ready Path) as Bytes.
  destruct Program as (V & Plain & Reads & Env). destruct Replay as [Fit [Empty _]].
  destruct (SelectFramedCall.pushed_packet w md os a c inner (lc_frame l) callers fuel
    ltac:(discriminate) (ex_intro _ (b_label first) eq_refl) Incoming Back Resident)
    as (_ & _ & Bound & Align & _ & Args & _ & Ret & _ & Loan & _ & _ & _ &
      (ls & Chain & Saves) & K & ro & arrays & Heap & Roots & Parents & Slots & Lock).
  change (chain md (call_machine c) callers v v ls) in Chain.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Below & Limit & TLS).
  pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix.
  assert (Top : top_link v v = top_link (call_machine c) v) by (unfold top_link; now rewrite TLS).
  rewrite Top in Prefix.
  destruct Parents as (ls' & All & Linked).
  assert (Same : ls = ls').
  { eapply prefix_unique; [exact Prefix|exact Linked|]. now rewrite <- (Forall2_length Saves),<- (Forall2_length All). }
  subst ls'.
  assert (Return : exists resume, (resume < length (output_lines os))%nat /\ SelectReturn.caller_pc v = address_of a resume).
  { destruct Ret as [(child & caller & d & resume & Child & _ & _ & _ & _ & Save & _)|
        (child & caller & d & resume & parent & before & rest & _ & _ & _ & _ & _ & _ & Window & _)].
    - destruct (Save (call_memory inner) fuel) as (_ & _ & _ & _ & _ & Range & PC & _).
      exists resume. split; [exact Range|unfold v; rewrite Child; exact PC].
    - unfold adapter_window in Window. destruct (Abi.generic_result _) in Window.
      destruct Window as (res & done & retok & exc & finish & last & _ & _ & _ & Range & PC & _).
      exists resume. exact (conj Range PC). }
  destruct Return as (resume & Range & PC).
  exists resume,ls,K,ro,arrays. split; [exact Range|]. split; [exact (Forall2_length Saves)|].
  split.
  - exact (projected_trace w md rt c l (lc_callers l) v v ls K ro arrays V Plain Reads Ready Honest Back Chain
      (Z.le_refl _) eq_refl Saves
      ltac:(rewrite <- Limit; exact Bound) Heap All).
  - unfold entered. cbn [SelectContext.outer SelectContext.continuation SelectContext.links saved kept readonly SelectContext.arrays].
    split; [exact PC|]. split; [exact Bound|]. split; [exact Align|]. split; [exact Back|].
    split; [destruct Loan as [Eq|Loan]; [left; rewrite Eq; split; reflexivity|now right]|].
    split; [exact Limit|]. split; [exact TLS|]. split; [exact Below|].
    split; [exact (project_heap w md c l v K ro arrays Heap)|]. split; [exact Lock|]. split; [exact Prefix|].
    split; [intros x cap Slot; exact (proj2 (projected_words _ _ _ _ _ _ _ _ _ _ Chain All x cap Slot))|].
    split.
    + intros x Private b obj Keep Found. change (stack v + 8 <= x < stack (call_machine c) + 8) in Private.
      change (limit v - stack_slack + 8 <= stack v) in Bound.
      assert (Space : reserved (call_machine c) x) by (left; lia).
      destruct (protected_at _ _ _ _ _ _ _ _ Heap x (protect_reserved _ _ _ _ _ _ _ Space) b obj Keep Found)
        as [Away Aux]. split; [lia|exact Aux].
    + split; [exact Bytes|]. split; [exact Fit|]. split; [exact Empty|].
      split; [exact (sent_classes _ _ _ _ _ _ _ _ _ Given Params)|].
      unfold packet_at. cbn [wire kept readonly].
      exact (SelectMapActive.nested_values w md K ro v (call_memory inner) f xs st _ _ Fixed Args Load Roots).
Qed.
