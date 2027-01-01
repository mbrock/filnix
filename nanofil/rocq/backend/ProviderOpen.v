(** At the public label, the adapter borrows only the stack below
    its return address. We follow its local instructions to the actual
    helper call before using the image's loan for that call. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard Amd64AuditCompiler Amd64Compiled
  Located Gimso SelectRep SelectFile SelectFragment SelectRuntime SelectRouting SelectGenericPosition
  SelectVariadicSave SelectVariadicStep SelectVariadicRoute SelectRetained SelectDriver SelectLayout SelectRoutes.
From Backend Require SelectRun SelectPromotion ImageOrigin PacketRoot ImageLibraryLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require ProviderCursor ProviderPrefix ProviderPromote SelectLocalStart.
From Backend Require Import SelectInv SelectMap.
From Backend Require ProviderScan History ColdOrigin.
Section Entry.
Context {rt code} (a : addresses rt code) (mode : routing a) (c : function_call) (continue : nat -> machine -> Prop).
Let s := call_machine c.
Let m := call_memory c.
Let xs := call_arguments c.
Let need := 8 * Z.of_nat (List.length (fn_params (call_function c))).
(** The helper copies the original packet. The continuation keeps the
    evidence for those same cells so it can convert the named arguments. *)
Definition admission w md (cells : tracked -> (oid -> bool) -> list arg -> Prop) :=
  preservation w md c /\ (forall x, private (registered_frame w) x -> ~ lent (ImageOrigin.lender c) x) /\
  0 <= limit s - stack_slack /\ Runtime.freed_empty (m_regions m) /\
  forall short l, lc_mem l = m -> exists args K ro, cells K ro args /\ (List.length args <= 32)%nat /\
    ProviderPrefix.saved a c (layout_of md) w md short l args K ro.

Lemma ordinary w md : PacketRoot.Generic.ready w md c -> admission w md (PacketRoot.cells w c).
Proof.
  intro Ready. assert (Source : ImageOrigin.source w md c) by (apply ColdOrigin.source_entry; now right).
  refine (conj (ColdOrigin.source_preservation _ _ _ Source) (conj (ColdOrigin.private_outside _ _ _ Source)
    (conj _ (conj (proj2 (PacketRoot.Generic.initial_regions _ _ _ Ready)) _)))).
  - destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & kept & flags & _ & _ & _ & _ & [Low _] & _).
    exact Low.
  - intros short l Mem. destruct (ProviderPrefix.start a c (layout_of md) w md short l Ready Mem)
      as (args & K & ro & Cells & Trace).
    exists args,K,ro. exact (conj Cells (conj (proj2 (proj1 (proj1 Cells))) Trace)).
Qed.

Theorem route w md outside dst name ws res cells :
  let body := tl (tl (tl (variadic_adapter name (name ++ ".body") need ws res))) in
  let after := (dst + List.length (check (name ++ ".short") need) + 1)%nat in
  admission w md cells -> honest w rt -> compiles_to_amd64 md code ->
  label_pc code (call_label c) = Some dst -> placed_at code dst body ->
  returns_outside a c -> sites_for_by (fun p u => SelectRouting.needs (code:=code) w p /\ reaches mode c p u /\
    forall x, nth_error code p = Some x -> stays mode x u) outside w md (ImageOrigin.lender c) a ->
  (forall args K ro v t (more : tracked) flags arr, let b := reg64_at t RAX in let next := SelectVariadicStep.promoted m xs b in
    cells K ro args -> protected s v -> tls v = tls s -> get_reg S64 RBX v = tls s ->
    borrowed_storage w (ImageOrigin.lender c) SelectPromotion.helper v t -> thread_call 0 None v t -> reg64_at t RDX = b ->
    forallb snapshot_word xs = true -> (xs <> [] -> fresh m (packet_request xs) b) ->
    (xs <> [] -> b + req_extent (packet_request xs) <= 2^48) -> (xs = [] -> b = 0) ->
    (xs <> [] -> more (new_id m b) /\ flags (new_id m b) = true) ->
    SelectPromotion.extends (SelectPromotion.small w K v m xs) m ro more next flags ->
    (forall cfg, lc_mem cfg = next -> retained_on w md c cfg t more flags arr) ->
    scan_shape w s (tls s) (stack s+8) (top s) (saved_origin s) ->
    callers_linked w s s t -> mapped_slots w s more next t -> top_link s t = top s ->
    lock_state w (bytes t) (tls s) = released -> History.paid w m next -> ProviderPromote.reserved_locals w md c next ->
    reaches mode c after t -> placed_at code after (rest name need ws res) ->
    continue after t) -> ProviderCursor.cursor a mode c continue dst s.
Proof.
  intros body after (Facts & Away & Low & Freed & Start) H Built Label Body NextOut Sites Next.
  destruct (split_adapter name need ws res) as [Split _]. unfold body in Body. rewrite Split in Body.
  destruct (placed_split _ _ _ _ Body) as [Prefix More]. destruct (placed_cons _ _ _ _ More) as [Call Rest].
  set (g := call_function c).
  set (l := mkLConfig (mkLFrame g (fun _ => CWord (WInt 0)) (SelectLocalStart.pending g) None
    (Snapshot xs (fn_name g))) [] m (-1)).
  destruct (Start (name ++ ".short")%string l eq_refl) as (args & K & ro & Cells & Count & Trace).
  refine (ProviderCursor.walk a mode c continue (layout_of md) l (fn_name g) eq_refl eq_refl _ _ _ _ Prefix
    (ImageLibraryLines.plain mode (check (name ++ ".short") need) eq_refl) (proj1 (SelectRouting.extends mode) c dst Label) Trace _).
  intros v (Saved & TLS & B & Size & Site & Head & Pack & State & Shape & Links & Scan & Lock) Reach.
  eapply ProviderPromote.call with (l:=l); [exact Facts|exact Away|exact Low|exact Freed|reflexivity|exact H|exact Built|
    exact Reach|exact Call|exact Site|exact Head|exact TLS|exact Size|exact Count|exact Pack|exact State|exact NextOut|exact Sites|].
  intros t more flags arr b next Storage Thread Pair W Fresh End Empty Root Ext Held Paid Reserved At.
  unfold after in Next. rewrite Nat.add_1_r in Next.
  assert (Post : callers_linked w s s t /\ mapped_slots w s more next t /\ top_link s t = top s /\
    lock_state w (bytes t) (tls s) = released).
  { pose proof (proj1 Saved) as SP. fold s in SP.
    pose proof (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ State)) as Live.
    pose proof (metadata_at _ _ _ _ _ _ _ _ State) as Meta.
    unfold ImageOrigin.lender in Storage. destruct (PacketRoot.adapter c).
    - exact (ProviderScan.after w (PacketTransfer.physical c) v t _ _ _ _ _ _ Shape Live Meta ltac:(change (stack v <= stack s);lia)
        TLS Head Links Scan Lock Storage Thread Ext).
    - exact (ProviderScan.after w c v t _ _ _ _ _ _ Shape Live Meta ltac:(change (stack v <= stack s);lia)
        TLS Head Links Scan Lock Storage Thread Ext). }
  destruct Post as (Parents & Slots & Top & Free).
  exact (Next args K ro v t more flags arr Cells Saved TLS B Storage Thread Pair W Fresh End Empty Root Ext Held
    Shape Parents Slots Top Free Paid Reserved At Rest).
Qed.
End Entry.
