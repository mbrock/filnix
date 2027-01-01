(** The callee sees live local objects at the return instruction.
    We tie that memory to the same run that frees the objects and restores the caller’s roots and allocation budget. *)
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectAdapterExit SelectRelease.
From Backend Require SelectInv SelectFileExit PacketRoot Ledger History SelectReserved BufferEntry BufferedOrigin.
From Backend Require Import SelectReleaseLocals SelectMapKeep.
From Nanofil Require Import Machine.
From Backend Require FixedActivation FixedSender BufferedBase BTied BufferedResult.
Import ListNotations.
Local Open Scope Z_scope.

(** The two adapters restore different registers. Once each has restored
    its caller, the same cleanup proof accounts for the returned cell. *)
Lemma returned E w md ge c l t o (K : tracked) ro arr :
  let s := call_machine c in let r := fn_ret (call_function c) in let m := lc_mem l in
  In (IFunc (call_function c)) md -> SelectInv.program_ok md ge -> open_reached E md ge c l ->
  lc_callers l = [] -> (forall n b, In (n,Some b) (lf_locals (lc_frame l)) -> ~ K b) ->
  (forall u, represents_memory w u m -> exists post, invalidate_locals (lf_locals (lc_frame l)) m = Some post /\ represents_memory w u post /\ released_locals K m post) ->
  same_exit (Returned (caller_pc s)) o -> objects_fit (m_regions m) -> SelectFileExit.packet r o ->
  lfinal ge (layout_of md) l o -> SelectFramed.restored c (caller_pc s) t ->
  (forall post, released_locals K m post -> forall dst, r = Abi.result_ret dst ->
    SelectIndirectLink.buffer_result w K post ro c t dst o o) ->
  retained_on w md c l t K ro arr -> SelectInv.callers_linked w s s t ->
  lock_state w (bytes t) (tls s) = SelectRuntime.released ->
  (forall x, BufferEntry.loan c x -> mapped t x = mapped s x) ->
  word_at t (tls s) = limit s -> context_slots w s K m t (stack t) -> Ledger.account w (call_memory c) m ->
  BTied.returned E w ge c (caller_pc s) t o m.
Proof.
  intros s r m Member (Valid & Plain & Reads & Env) (fuel & init & first & Neg & Start & Run)
    Empty Out Release Exit Fit Packet Final Restore Payload Heap Links Lock Back Limit Slots Account.
  destruct (Release t (history_at _ _ _ _ _ _ _ _ Heap)) as (post & End & Rep & Gone).
  destruct (open_allocated_sound E _ Valid Plain Reads _ _ _ _ _ _ _ (proj1 Env)
    Member Start l Run) as (ir & Steps & [[_ [Locals _]] [Parents [Memory _]]] & Done).
  rewrite Empty in Parents. inversion Parents. destruct Start as (fr & st & Start & Load & -> & _).
  exists post. split.
  2: { eapply Ledger.advance; [exact Account|]. eapply History.finish; [|exact End].
       split; [apply Identity.persists_refl|]. intros d older _ Spare. now apply SelectReserved.extend. }
  split; [|exact (conj (fit_after _ _ _ Gone Fit) Packet)]. exists fr,fuel,ir,K,ro,arr.
  split; [exact Start|]. split; [exact Neg|]. split; [exact Steps|]. split; [congruence|].
  split; [now apply Done|]. split; [exact Exit|]. rewrite Locals,Memory.
  split; [reflexivity|]. split; [exact End|]. split; [exact Out|]. split; [reflexivity|].
  split; [exact Restore|]. split; [exact Links|]. split; [exact (Payload post Gone)|].
  split; [exact (retained_after Gone _ _ _ _ _ Rep (project_heap _ _ _ _ _ _ _ _ Heap))|]. split; [exact Lock|].
  split; [exact Back|].
  split; [exact Limit|]. split; [|exact (held_after Gone _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap))].
  destruct Slots as (Shape & Slots & Arrays & Cover).
  split; [exact Shape|]. split; [exact (proj2 (slots_after Gone _ _ _ _ _ _ (conj Shape Slots)))|].
  split; [|exact Cover]. intros p origin Link. destruct (Arrays _ _ Link) as [Count Cells].
  split; [exact Count|]. intros i I. destruct (Cells i I) as (Good & Away & Items).
  split; [exact Good|]. split; [exact Away|]. cbn zeta. intros NZ j J.
  eapply classified_more with (v:=t) (K:=K) (m:=m); [intros; now split| |intros kind id HeldH; exact HeldH|exact (Items NZ j J)].
  intros b obj B O. split; [exact B|]. exists obj. now rewrite (kept_region _ _ _ Gone b B).
Qed.

Theorem deliver E w md ge c l v drop o (K : tracked) ro arr g h :
  let s := call_machine c in let r := fn_ret (call_function c) in let m := lc_mem l in
  let t := SelectAdapterExit.restored c r (released drop g v) s false h in
  BufferedBase.ready w md c -> BufferedOrigin.fixed_buffer c = true -> In r [RVoid;RClass W;RClass L;RClass P;RClass Double] -> SelectInv.program_ok md ge -> open_reached E md ge c l ->
  lc_callers l = [] -> (forall n b, In (n,Some b) (lf_locals (lc_frame l)) -> ~ K b) ->
  (forall u, represents_memory w u m -> exists post, invalidate_locals (lf_locals (lc_frame l)) m = Some post /\ represents_memory w u post /\ released_locals K m post) -> lfinal ge (layout_of md) l o ->
  same_exit (Returned (caller_pc s)) o -> objects_fit (m_regions m) -> SelectFileExit.packet r o ->
  0 <= drop -> stack v + drop = stack s - 8 ->
  (forall x, In x [RBP;R12;R13;R14;R15] -> get_reg S64 x v = get_reg S64 x s) -> top_link s v = top_link s s ->
  exit_registers K ro m (Returned (caller_pc s)) (staged r v) o ->
  (forall p, o = Ret (WPtr p) -> home_lower w K m ro t (get_reg S64 RCX v) (ptr_cap p)) ->
  retained_on w md c l t K ro arr -> SelectInv.callers_linked w s s t ->
  lock_state w (bytes t) (tls s) = SelectRuntime.released -> FixedSender.backed c t ->
  word_at t (tls s) = limit s -> context_slots w s K m t (stack t) -> Ledger.account w (call_memory c) m ->
  finished (BufferedBase.result E w ge) ge (layout_of md) c l (Procedure (Returned (caller_pc s))) t.
Proof.
  intros s r m t Ready Fixed Kind Program Path Empty Out Release Final Exit Fit Packet Low Gap Saved Top Words Pin Heap Links Lock Back Limit Slots Account.
  exists l,o. split; [apply rt_refl|]. split; [exact Final|]. split; [exact Exit|].
  unfold BufferedBase.result. rewrite Fixed.
  refine (returned E w md ge c l t o K ro arr (BufferedBase.member _ _ _ Ready) Program Path Empty Out Release
    Exit Fit Packet Final (BufferedResult.registers c v drop g h Low Gap Saved Top) _ Heap Links Lock _ Limit Slots Account).
  - intros post Gone. exact (BufferedResult.payload c v drop g h w K post m ro o Kind Packet Words
      (fun p Eq => SelectReleaseLocals.home Gone _ _ _ _ _ (Pin p Eq))).
  - intros x X. apply Back. unfold BufferedOrigin.lent. rewrite (proj1 Ready).
    unfold BufferEntry.loan,BufferEntry.stack_words in X.
    unfold BufferedOrigin.fixed_buffer in Fixed. apply Bool.andb_true_iff in Fixed as [F _]. rewrite F in X. exact X.
Qed.
