(** The signature test decides where the other file receives its
    arguments. A matching call uses registers and stack slots. The adapter reads
    the thread buffer, even when the body needs stack arguments. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64AuditWorld Amd64AuditInterface Located LocatedAllocation Gimso SelectRep SelectStack SelectCall
  SelectPacket SelectInstall SelectHomes SelectRuntime SelectRetained SelectEntry SelectInv SelectProjection
  SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay SelectImport SelectImportEntry SelectImportPacket
  SelectIndirectLink SelectGenericSetup SelectImportRoots SelectFramed.
From Backend Require SelectGenericSend SelectAdapterCall SelectCrossCaller SelectCrossMap SelectMixed SelectGenericRead SelectIndirectWords
  BufferedBase BufferedOrigin FixedSender FixedPublic RootRecovery.
Import ListNotations.
Local Open Scope Z_scope.

Lemma relocate c w K m ro u v (R : Z -> cap -> Prop) :
  (forall lw cap, R lw cap -> home_lower w K m ro v lw cap) ->
  forall args xs i, SelectGenericSend.packet_at c R u i args xs ->
    SelectGenericSend.packet_at c (home_lower w K m ro v) u i args xs.
Proof.
  intros Move args. induction args as [|[k z] args IH]; intros [|x xs] i Given; try contradiction; [exact I|].
  destruct Given as [(data & aux & Cell & Desc) Rest]. split; [|now apply IH].
  exists data,aux. split; [exact Cell|]. destruct k,x; cbn in *; intuition auto.
Qed.

Theorem admit_indirect {how} w md ge {rt code} (a : addresses rt code) c root l site b pc links K ro arrays v symbol ys thread D
    rc s u e zs (fast : bool) :
  let base := call_machine c in let k := address_of a (S pc) in let m := lc_mem l in
  let entry := push_address v k in let inner := mkFunctionCall symbol (callee b) ys m entry in
  let F := Context base (BufferedOrigin.lent c) k links (local_projection md (waiting_calls l site) links m base entry) K ro arrays (args_of (callee b)) in let args := site_args site in
  let J := SelectCrossMap.live w K entry m in let R := home_lower w J m ro u in
  program_ok md ge -> FixedSender.ready w md c how -> BufferedBase.setup w md c root -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  (S pc < length code)%nat -> nth_error code pc = Some (if fast then fast_line else SelectAdapterCall.generic_line) ->
  (exists xs, SelectMixed.mixed rc s u e R args xs zs) ->
  (if fast then same_words (map fst (fn_params (callee b))) (map arg_class args) = true /\
     SelectGenericRead.adapted R (fn_params (callee b)) ys zs /\
     SelectMixedWire.packet (Abi.fast_args args) zs entry (stack entry + 8) /\
     stack entry + 8 + SelectRelease.packet_bytes inner <= stack base
   else (length args <= 32)%nat /\ get_reg S64 RDX v = 8 * Z.of_nat (length args) /\
     SelectGenericSend.packet_at c R v 0 (buffer_args args) ys) ->
  chain md (call_machine root) (waiting_calls l site) entry entry links -> limit base - stack_slack + 8 <= stack entry ->
  stack entry mod 16 = 8 -> FixedSender.backed c entry -> retained_on w md c l entry K ro arrays ->
  lock_state w (bytes entry) (tls base) = released -> valid_context w F inner ->
  (if fast then registered_at w thread inner F D else registered_generic w thread inner F D) ->
  typed (saved F) w K m ro entry -> separated (saved F) K m arrays entry ->
  metadata_kept w u entry -> stack entry < stack base -> surviving base entry ->
  SelectCrossMap.rows w md base entry (top entry) -> SelectMap.outer_mapped base entry ->
  (continuation F = address_of a (S pc) /\ (S pc < length code)%nat /\ valid_context w F inner /\
  (if fast then BufferedOrigin.fast w md c how F inner else BufferedOrigin.generic w md c how F inner (buffer_args args)) /\
  if fast then nth_error code pc = Some fast_line /\ wire F = args_of (call_function inner) /\ entered F w inner
  else nth_error code pc = Some generic_line /\ entered_generic F w inner (buffer_args args)) /\
  (if fast then registered_at w thread inner F D else registered_generic w thread inner F D).
Proof.
  intros base k m entry inner F args J R Program Facts Setup Reach Replay Bound Line Given Wire Chain Low Align Back Heap
    Lock Context Reg Typed Separate Meta Strict Older Rows Pages.
  pose proof (BufferedBase.public _ _ _ _ Setup) as G.
  pose proof (proj1 Facts) as Ready.
  assert (Canon : LocatedMemory.canonical_memory (lc_mem l)).
  { destruct Program as (V & Plain & Reads & Env).
    destruct (RootRecovery.open_reached_live _ _ _ _ _ V Plain Reads Env (BufferedBase.member _ _ _ G) Reach) as (state & Inv & _ & fr0 & fuel & _ & Steps).
    assert (E : lc_mem l = c_mem state) by (now destruct Inv). rewrite E.
    pose proof (proj1 (proj2 (FixedPublic.inputs w md c how V Facts))) as Bytes. destruct Env as [_ Env].
    change (LocatedMemory.canonical_memory (c_mem (mkConfig fr0 [] (call_memory c) fuel))) in Bytes.
    clear -Steps Bytes Env. induction Steps; [|exact Bytes|auto]. destruct H.
    - eapply LocatedMemory.memory_step; eassumption.
    - exact (LinkedIR.bytes_ok _ _ _ _ H1). }
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & Limit & TLS).
  destruct (BufferedBase.private_root _ _ _ _ Setup) as (_ & _ & Th & Lim & Head & _).
  rewrite Th in TLS. rewrite Lim in Limit. fold base in TLS,Limit.
  assert (High : stack entry <= stack base) by lia.
  pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix.
  replace (top_link (call_machine root) (call_machine root)) with (top_link base base) in Prefix by (unfold top_link; rewrite Th; symmetry; exact Head).
  replace (top_link entry entry) with (top_link base entry) in Prefix by (unfold top_link; now rewrite TLS).
  rewrite <- Limit in Low. rewrite <- TLS in Lock.
  assert (Move : forall lw cap, R lw cap -> home_lower w J m ro entry lw cap).
  { intros lw cap Root. eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta]. }
  assert (More : forall lw cap, home_lower w J m ro entry lw cap -> home_lower w K m ro entry lw cap).
  { intros lw cap Root. eapply home_change; [exact Root|reflexivity|intros b0 [H _]; auto|intros k0 i [H _]; auto|auto|intros x _; auto]. }
  assert (Common : continuation F = address_of a (S pc)) by reflexivity.
  assert (Source : BufferedOrigin.provenance w md c how F inner).
  { exact (conj (proj1 Program) (conj Ready (conj eq_refl (conj eq_refl (conj Strict (conj Older (conj Rows Pages))))))). }
  destruct fast.
  - destruct Wire as (Match & Params & Wire & Room). destruct Given as [xs Given].
    split; [|exact Reg].
    set (env := Amd64AuditWorld.World entry m ro (fun _ => CNone)).
    assert (Wide : Forall (fun z => wrap S64 z = z) zs).
    { clear -Given. induction Given; constructor; try assumption.
      - apply wrap_wider. destruct half; cbn; lia.
      - apply wrap_wrap.
      - now constructor. }
    pose proof (SelectIndirectWords.packet_words env _ _ _ _ _ _ _ _ (callee b) Given Match Wire) as Read.
    pose proof (SelectIndirectWords.entry_words env _ _ _ _ _ Params Move Wide Read) as [Classes Paired].
    split; [exact Common|]. split; [exact Bound|]. split; [exact Context|]. split.
    { split; [exact Source|].
      apply SelectCrossCaller.paired_sources. exact Paired. }
    split; [exact Line|]. split; [reflexivity|].
    split; [now apply saved_address|]. split; [exact Low|]. split; [exact Align|]. split; [exact Back|]. split.
    { right. intros i Stack. change (In (LocStack i) (inputs (callee b))) in Stack.
      destruct (SelectMixedWire.wire_layout (Abi.fast_params (fn_params (callee b)))) as (_ & _ & _ & _ & Slots).
      specialize (Slots i Stack). change (SelectReservation.reservation (Abi.fast_params (fn_params (callee b)))) with (SelectRelease.packet_bytes inner) in Slots.
      change (limit entry - stack_slack <= stack entry + 8 + 8*i /\ stack entry + 16 + 8*i <= stack base). lia. }
    split; [exact Limit|]. split; [exact TLS|]. split; [exact High|]. split; [exact (project_heap _ _ _ _ _ _ _ _ Heap)|].
    split; [exact Lock|]. split; [exact Prefix|]. split; [exact Typed|]. split; [exact Separate|].
    split; [exact Canon|]. split; [exact (proj1 Replay)|].
    split; [exact (proj1 (proj2 Replay))|]. split; [exact Classes|].
    exact (proj2 (SelectIndirectWords.entry_words env _ _ _ _ _ Params (fun lw cap H => More lw cap (Move lw cap H)) Wide Read)).
  - destruct Wire as (Len & Size & Packet). split; [|exact Reg].
    assert (Length : length (buffer_args args) = length args) by (unfold buffer_args; apply length_map).
    destruct (BufferedBase.limits _ _ _ G) as (_ & _ & _ & _ & Space & _). unfold inline_space in Space. fold base in Space.
    assert (Sent : SelectGenericSend.packet_at inner (home_lower w J m ro entry) entry 0 (buffer_args args) ys).
    { refine (move_packet c inner _ v entry TLS _ (buffer_args args) ys 0 ltac:(lia) ltac:(lia) (relocate _ _ _ _ _ _ _ _ Move _ _ _ Packet)).
      intros x Hit. pose proof (proj2 (proj2 Space x Hit)) as Away.
      unfold entry,push_address. cbn [bytes set_reg set_bytes]. unfold write_at. apply write_bytes_outside.
      assert (Pos : stack entry = wrap S64 (stack v - 8)).
      { unfold entry,stack,push_address. rewrite get_set_reg_same by easy. apply wrap_wrap. }
      rewrite <- Pos. change (Z.of_nat (size_bytes S64)) with 8. lia. }
    split; [exact Common|]. split; [exact Bound|]. split; [exact Context|]. split.
    { exact (conj Source Sent). }
    split; [exact Line|].
    split; [now apply saved_address|]. split; [exact Low|]. split; [exact Align|]. split; [exact Back|].
    split; [exact Limit|]. split; [exact TLS|]. split; [exact High|]. split; [exact (project_heap _ _ _ _ _ _ _ _ Heap)|].
    split; [exact Lock|]. split; [exact Prefix|]. split; [exact Typed|]. split; [exact Separate|].
    split; [exact Canon|]. split; [exact (proj1 Replay)|].
    split; [exact (proj1 (proj2 Replay))|].
    split.
    { unfold inline_space. change (call_machine inner) with entry. rewrite TLS,Limit. split; [exact (proj1 Space)|].
      intros x Hit. unfold cc in Hit. rewrite TLS in Hit. destruct (proj2 Space x Hit) as [Mapped Away].
      split; [rewrite Back; [exact Mapped|unfold BufferedOrigin.lent; destruct (BufferedOrigin.buffered c); right; now right]|lia]. }
    fold args. rewrite Length. split; [exact Len|]. split; [exact Size|].
    exact (relocate _ _ _ _ _ _ _ _ More _ _ _ Sent).
Qed.
