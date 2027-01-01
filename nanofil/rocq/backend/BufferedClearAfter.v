(** Storing a pointer must leave the caller's stack intact. We check
    both places the processor writes: the field in the object and the
    matching word in the array that the collector just supplied. *)
From Backend Require BufferedStoreFrame BufferedStoreRetained.
From Backend Require BufferedAccess BufferedBase BufferedFrame.

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64File Amd64Checks Amd64StaticUsesLines Amd64NativeHeap Amd64AuditCompiler Amd64Published
  Located LocatedAllocation SelectRep SelectFile SelectFragment SelectHeap SelectRetained
  SelectStoreFrame SelectShadowWrite SelectStoreRetained SelectStore SelectInv SelectALU SelectSpill
  SelectAccessStep SelectCompare SelectDriver SelectRuntimePoll Gimso SelectMap SelectMapOuter.
From Backend Require RootSaved ProviderRoot.
From Backend Require Import Amd64Survives.
Import ListNotations.
Local Open Scope Z_scope.

Lemma clear_after w md os {rt} (a : addresses rt (output_lines os)) x c inner s st locals cs b ins rest j m fuel
    u v K ro arrays last addr value lw tag base obj :
  let f := fn x in let pm := lo_place (layout_of md) f in let rc := context x in
  let cur := cursor f (after_poll st u) locals cs b ins j m fuel in
  let next := cursor f (after_poll last u) locals cs b rest j (store_aux (store_bytes m addr 8 value) addr tag) fuel in
  let pos := arrays base + (addr-Values.addr base) in
  let t := set_bytes (write_at S64 (write_at S64 (bytes v) pos lw) addr value) v in
  BufferedAccess.setup w md c inner -> BufferedStoreRetained.pointer w c -> surviving (call_machine c) (call_machine inner) -> BufferedFrame.intact c inner u -> Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) ->
  allocated_context (Abi.module_symbols md) f (lowered x) = Some rc -> rc_framed rc = true ->
  active_frame w md os a inner s cur u -> body pm rc s (after_poll st u) u -> only_ghosts st last ->
  retained_on w md c cur u K ro arrays -> suspended_demands w md c cur u K ro ->
  mapped_slots w (call_machine c) K m u ->
  covered_shape w (call_machine c) u (stack u) (top_link (call_machine c) u) (SelectRuntime.word_at u (top_link (call_machine c) u+8)) ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  unchanged u v RAX -> K base -> object_region base (m_regions m) = Some obj -> r_life obj = Live ->
  pointer_position (Values.addr base) obj addr -> arrays base <> 0 -> ro base = false ->
  access_res m addr (Obj base) 8 Write 8 = Some ok ->
  SelectRuntime.home_lower w K m ro u lw tag -> 0 <= value < 2^64 -> body_demands w md next u K ro ->
  (local_roots w md c cur u K ro /\ SelectLocalState.live w md c cur u) ->
  BufferedFrame.intact c inner t /\ active_frame w md os a inner s next t /\ resident w md c next t /\
  SelectLocalKeep.local_words rc (allocated_placement f (lowered x) rc) s u t.
Proof.
  intros f pm rc cur next pos t Setup Stable Prior Intact Plan Ctx Framed Active Body Ghost H Parents Scanned Shape Free Same Kept Found Alive Pos NZ RW Pass Source Range Live [Local Installed].
  destruct (suspended_at _ _ _ _ _ _ _ _ Active) as [ls [Chain Callers]].
  pose proof (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) as Room.
  assert (FinalBody : body pm rc s (after_poll last u) u).
  { destruct Body as [Homes Frame]. destruct Ghost as (_ & Reg & Slot). constructor; [|exact Frame].
    intros name k h Member Occ. specialize (Homes _ _ _ Member Occ).
    destruct h as [r|d|]; [destruct r; cbn [after_poll] in *; now rewrite ?Reg|cbn [after_poll]; now rewrite Slot|exact I]. }
  pose proof (preserve_body _ _ _ _ _ _ Same FinalBody) as Mid.
  destruct Same as (Bytes & Map & _).
  assert (Store : forall y, bytes t y = write_at S64 (write_at S64 (bytes u) pos lw) addr value y).
  { intro y. unfold t. cbn [set_bytes bytes]. now rewrite Bytes. }
  pose proof (protected_at _ _ _ _ _ _ _ _ H) as Apart.
  assert (Away : forall y, SelectRuntime.protected_word w (call_machine c) K m arrays u y ->
    (y < addr \/ addr+8 <= y) /\ (y < pos \/ pos+8 <= y)).
  { intros y Word. destruct (Apart y Word _ _ Kept Found) as [Data Shadow].
    unfold pointer_position in Pos. unfold pos,in_array in *. lia. }
  assert (Reserve : forall y, reserved (call_machine inner) y -> reserved (call_machine c) y).
  { pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Setup)).
    destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & TLS & Lim & _).
    unfold reserved,cc. rewrite TLS,Lim. intuition lia. }
  split.
  { intros y Window. rewrite <- Intact by exact Window.
    assert (R : reserved (call_machine c) y).
    { left. unfold BufferedFrame.window in Window. destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & Floor & _). lia. }
    destruct (Away y (SelectRuntime.protect_reserved _ _ _ _ _ _ _ R)) as [Data Shadow].
    rewrite Store. unfold write_at. rewrite !write_bytes_outside; assumption || reflexivity. }
  destruct (store_frame md (call_machine inner) cs s v ls pm rc (after_poll last u) u S64 pos lw
    (chain_bytes _ _ _ _ _ _ _ Chain Bytes) Mid (SelectPanic.framed_link _ Framed) Room
    (fun y R => proj2 (Away y (SelectRuntime.protect_reserved _ _ _ _ _ _ _ (Reserve y R))))) as [Links State].
  destruct (store_frame md (call_machine inner) cs s _ ls pm rc (after_poll last u) u S64 addr value
    Links State (SelectPanic.framed_link _ Framed) Room (fun y R => proj1 (Away y (SelectRuntime.protect_reserved _ _ _ _ _ _ _ (Reserve y R))))) as [Saved Final].
  refine (BufferedStoreFrame.protected_before_result w md os a x c inner s (after_poll st u) locals cs b [] ins rest j m fuel u t K ro arrays ls (after_poll last u) (lc_mem next) (after_poll last u)
    Setup Prior Plan Ctx Active Body Chain Callers Parents Scanned Shape Free Saved Final Map eq_refl _ _ _ Live Local _).
  - eapply SelectPointerDemand.written_rows; [exact Kept|exact Found|reflexivity|].
    intros loc Outside. cbn [next cursor lc_mem store_aux store_bytes m_bytes m_aux]. unfold pointer_position in Pos.
    destruct (_ && _)%bool eqn:E; [rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in E; lia|].
    destruct (Z.eqb_spec loc addr); [lia|auto].
  - intros y Word. destruct (Away y Word) as [Data Shadow]. rewrite Store. unfold write_at.
    rewrite !write_bytes_outside; assumption || reflexivity.
  - exact (BufferedStoreRetained.retained_pointer w md c cur next u t K ro arrays base obj addr value lw tag (BufferedAccess.public _ _ _ _ Setup) Stable H eq_refl Source Kept
      Found Alive Pos NZ RW Pass Range Map Store).
  - intros y n d Y E i I Fit. cbn [next cursor lc_mem store_aux store_bytes m_aux].
    destruct (Z.eqb_spec (Values.addr d+8*i) addr) as [Eq|]; [|reflexivity].
    change (In (y,n) (local_objects f)) in Y.
    destruct (Installed ltac:(change (local_objects f <> []); intro Bad; now rewrite Bad in Y)) as (_ & _ & _ & _ & _ & _ & _ & _ & All).
    destruct (All _ _ Plan Ctx y n Y) as [_ Data]. destruct (existsb _ _) in Data.
    + destruct Data as [Empty _]. change (lookup y locals = Some None) in Empty. congruence.
    + destruct Data as (d' & At & _ & _ & _ & _ & Own & _). change (lookup y locals = Some (Some d')) in At.
      rewrite E in At. injection At as <-. exfalso. apply (proj1 Local y n d Y E).
      unfold pointer_position in Pos. rewrite <- (proj2 (Own (8*i) ltac:(lia)) base obj Found ltac:(lia)). exact Kept.
Qed.
Lemma loan_bounds w md c inner s : BufferedAccess.setup w md c inner -> within inner s ->
  within (PacketTransfer.physical c) s.
Proof.
  intros Ready [Low Lim]. pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)).
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & _ & Same & _).
  change (within c s). split; [lia|congruence].
Qed.
