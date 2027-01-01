(** The adapter keeps the public stack limit and lowers the stack
    pointer. The private call can therefore use the same [[origin]]
    table and reserve its locals from the same address range. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64AuditInterface
  Amd64AuditWorld Gimso SelectTerms SelectRep SelectHeap SelectFootprint SelectStack SelectRuntime
  SelectRetained SelectContext SelectMapKeep SelectCrossHeap SelectCrossStack SelectRebase FixedInside.
From Backend Require BufferBody BufferEntry BufferedOrigin FixedSender FixedOlder FixedRegistered OriginStack SelectLocalSpace.
Local Open Scope Z_scope.

Lemma origins w md s u : static_link w md s (limit s) -> origin_tables w md s -> metadata_kept w s u ->
  (forall x, reserved u x -> reserved s x) -> origin_tables w md u.
Proof.
  intros Static (_ & _ & Space) Same Sub. split.
  - intros f Member which Kind.
    destruct (records _ _ _ _ Static f Member which Kind) as (p & info & Found & Counts).
    exists p,info. split; [exact Found|]. intros pl Plan. specialize (Counts pl Plan).
    assert (Listed : listed w p info) by (eexists; exact Found).
    pose proof (proj2 (listed_records _ _ _ _ Static p info Listed)) as Read.
    rewrite <- Read in Listed,Counts |- *. destruct (counts_kept _ _ _ _ Same Listed) as (_ & _ & Keep).
    unfold origin_counts. rewrite (proj1 (Keep 16 ltac:(auto))),(proj1 (Keep 36 ltac:(auto))),(proj1 (Keep 40 ltac:(auto))). exact Counts.
  - split.
    + intros p info L. destruct (listed_records _ _ _ _ Static p info L) as [NZ Read].
      split; [exact NZ|]. rewrite <- Read at 1. unfold word_at. apply read_at_agree. intros i I.
      change (0 <= i < 8) in I. apply Same. right. left. exists p,info. split; [exact L|lia].
    + intros x X. destruct (Space x X) as [Map Away]. split; [now rewrite (proj2 (Same x X))|auto].
Qed.

Lemma locals w md c b : local_requirements w md c -> call_function b = call_function c -> call_memory b = call_memory c ->
  limit (call_machine b) = limit (call_machine c) -> stack (call_machine b) < stack (call_machine c) -> local_requirements w md b.
Proof.
  intros [Own Room High Stable] Fn Mem Lim SP. constructor.
  - rewrite Fn,Mem. exact Own.
  - intro Nest. specialize (Room Nest). unfold local_credit,SelectLocalSpace.room in Room |- *.
    rewrite Fn,Mem,Lim. destruct (local_space w) as [lo hi]. destruct Room as (A & B & C & D & E).
    split; [exact A|]. split; [exact B|]. split; [lia|]. split; [exact D|]. intros x X. apply E. lia.
  - exact High.
  - now rewrite Fn.
Qed.

Theorem ready w md c how b K ro spec : let s := call_machine c in let u := call_machine b in let m := call_memory c in
  validated md -> BufferedOrigin.fixed_ready w md c how ->
  call_function b = call_function c -> call_memory b = m ->
  function_interface (Abi.module_symbols md) (call_function b) = Some spec -> call_label b = symbol spec ->
  8 <= stack_depth (bounds spec) <= stack u + 16 ->
  entered (context_at c b K ro) w b -> stack u < stack s -> mapped u = mapped s ->
  (forall x, stack s <= x -> bytes u x = bytes s x) -> top_link s u = top s -> private_change s s u ->
  private_heap s K m ro (arrays_of s) s -> caller_roots w K s m -> protected_apart w s K m (arrays_of s) s ->
  BufferBody.registration (registered_frame w) w c K ro -> SelectRuntime.ready w md b.
Proof.
  intros s u m Valid Ready Fn Mem Plan Label Depth Entry Below Map Above Head Change Private Roots Apart Registered.
  pose proof Ready as ((Laws & _) & site & xs & (Member & Fixed & Public & Body & Stable & Static & _ & _ &
    (thread & High & Bound) & _) & _).
  pose proof Entry as (_ & Low & _ & _ & _ & Lim & TLS & _ & State & Free & _ & _ & _ & Bytes & Fit & Empty & Classes & Packet).
  change (limit u = limit s) in Lim. change (tls u = tls s) in TLS. fold u in Low.
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta. change (metadata_kept w s u) in Meta.
  destruct (FixedOlder.scan w md c how u K m Ready Roots Map Above Head TLS Meta Change ro (arrays_of s) Valid
    (Private s eq_refl (fun _ _ => conj eq_refl eq_refl)) ltac:(fold s; lia)) as [New Cover].
  pose proof (cross_apart _ _ _ Entry Cover) as Protected.
  assert (Loan : forall x, lent b x -> BufferEntry.loan c x).
  { intros x X. apply (BufferEntry.buffer_loan c Public). exact (subloan _ _ _ Entry Below x X). }
  destruct (FixedSender.bounds _ _ _ _ Ready) as (Top & Inline & Base & Sep & Pages).
  fold s in Top,Base,Sep,Pages,High. assert (Range : stack s + 8 <= size_modulus S64 /\ tls s + 24 <= size_modulus S64 /\
    0 <= limit s - stack_slack /\ (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) /\
    forall x, limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24 -> mapped u x = true).
  { split; [exact Top|]. split; [pose proof (proj1 Inline) as Size; fold s in Size; lia|]. split; [exact Base|].
    split; [exact Sep|]. intros x X. rewrite Map. exact (proj2 (Pages x X)). }
  constructor.
  - split.
    + split; [now rewrite Fn|]. exists spec,(Amd64AuditWorld.World u (call_memory b) ro (fun _ => CNone)).
      split; [exact Plan|]. split; [exact Label|]. split; [reflexivity|]. split; [reflexivity|]. split; [|now rewrite Fn].
      destruct (OriginStack.cross_entry _ _ _ Entry Below Range _ Depth) as [Check Back].
      split; [exact Check|]. split; [|exact (conj Low Back)]. exists K.
      split; [exact (private_inside_heap _ _ _ Entry)|]. split.
      { intros x X i obj B O. destruct (Protected x (protect_reserved _ _ _ _ _ _ _ X) i obj B O) as [P [A _]]. exact (conj P A). }
      split; [exact (OriginStack.cross_inputs _ _ _ Entry Below c eq_refl Range K Inline (fun _ H => H))|].
      split; [rewrite Mem; exact New|]. split; [exact Packet|]. split; [exact (SelectContext.published _ _ _ _ _ _ _ State)|].
      split; [exact (origins _ _ _ _ Static (entry_origins _ _ _ Stable) Meta (subreserved _ _ _ Entry))|].
      split; [exact (cross_rules _ _ _ Entry Cover)|]. split; [exact Protected|].
      exact (FixedRegistered.carry w md c b K ro Stable Roots Registered Mem Loan Map Above Head TLS Meta Change Apart (Private u Map Change)).
    + split; [exact Classes|]. intros g i G I. fold u. rewrite Lim. exact (depths _ _ _ _ Static g i G I).
  - exact (history _ _ _ _ _ _ _ State).
  - intros n d x Pin X L. exact (BufferBody.objects _ _ _ Body n d x Pin X (Loan x L)).
  - exact Bytes.
  - exact (conj Fit Empty).
  - exact Free.
  - destruct (BufferBody.caches _ _ _ Body) as [Defs Caches]. split; [exact Defs|].
    intros n g flag Cache x X. destruct (Caches n g flag Cache x X) as [A B]. split; intro L.
    + exact (A (Loan x L)).
    + exact (B (subreserved _ _ _ Entry x L)).
  - exact (functions _ _ _ _ Static).
  - exact (BufferedOrigin.fast_names _ _ _ Laws).
  - exact (BufferedOrigin.imports _ _ _ Laws).
  - unfold value_imports. rewrite Mem. exact (BufferedOrigin.imported_values _ _ _ Laws).
  - intros v t mem H C. fold u. rewrite TLS. exact (entry_stable _ _ _ Stable _ _ _ H (private_inside _ _ _ _ _ Entry C)).
  - fold u. rewrite TLS. exact (BufferedOrigin.scalar _ _ _ Laws).
  - fold u. rewrite TLS. exact (BufferedOrigin.pointer _ _ _ Laws).
  - exact (locals _ _ _ _ (BufferBody.local _ _ _ Body) Fn Mem Lim Below).
  - destruct Inline as [Size Buffer]. unfold inline_space,cc. cbn zeta. fold u. rewrite TLS,Lim,Map.
    split; [exact Size|]. intros x X. destruct (Buffer x X) as [Read Outside]. fold s in Outside. split; [exact Read|lia].
  - exists thread. split; [fold u; lia|]. intros x X. destruct (Bound x X) as [R _].
    split.
    + unfold BufferedOrigin.lender in R. destruct (BufferedOrigin.buffered c) in R;
        change (stack s + 8 <= x < stack thread + 8) in R; fold u; lia.
    + intro L. exact (entry_private _ _ _ Stable x X (subloan _ _ _ Entry Below x L)).
Qed.
