(** A slow [[poll]] may overwrite both scratch registers and change
    the origin in the top frame. The located step gives up the scratch
    homes. Selection must show that no saved word or occupied slot
    overlaps the origin. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File
  Amd64Poll Amd64AllocatedHome Amd64AuditRegisters Amd64AuditTransfer Amd64Checks
  Amd64NativeHeap Amd64Published Located LocatedAllocation SelectHeap SelectRep
  SelectFootprint SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## What the caller keeps

    The helper can change the machine word in either scratch home.
    We choose the matching integer cell after the call, as permitted
    by the allocator on polling edges. *)

Definition after_poll (st : store) t : store := fun h =>
  match h with
  | HReg HR10 => CWord (WInt (get_reg S64 R10 t))
  | HReg HR11 => CWord (WInt (get_reg S64 R11 t))
  | _ => st h
  end.

Lemma poll_loses sy f st t : loses (lo_poll (allocated_layout sy) f) st (after_poll st t).
Proof.
  intros [r|d|n low] Keep; try reflexivity. destruct r; try reflexivity;
    exfalso; apply Keep; unfold scratch_home; eexists; split; simpl; eauto.
Qed.

Definition protected pm rc s v :=
  reg64_at v RDI = tls s /\
  (forall a x, saved rc s a x -> a = tls s + 16 \/ stack_word v 0 (Some (top v + 8)) a) /\
  forall n k d, In (n,k) (pm_temps pm) -> occupies pm n k (HSlot d) ->
    stack_word v 0 (Some (top v + 8)) (at_slot s d).

Lemma poll_frame pm rc s m ro st v t : protected pm rc s v ->
  thread_call 0 (Some (top v + 8)) v t -> homes pm rc s m ro st v -> frame rc s v ->
  homes pm rc s m ro (after_poll st t) t /\ frame rc s t.
Proof.
  intros (Thread & Saved & Slots) [[Regs Stack] Link] Homes (BP & SP & Slot & Callee & Words).
  assert (Kept : forall r, In r callee_saved_hregs ->
    get_reg S64 (home_register r) t = get_reg S64 (home_register r) v).
  { intros r Member. destruct r; simpl in Member; try solve [intuition discriminate];
      apply Regs; simpl; intuition discriminate. }
  split.
  - intros n k h Member At. specialize (Homes n k h Member At). destruct h as [r|d|n' low].
    + destruct Homes as [Kind Cell]. split; [exact Kind|]. destruct r; try reflexivity;
        rewrite Kept by (simpl; tauto); exact Cell.
    + unfold contents in *. pose proof (proj1 (Stack _ (Slots n k d Member At))) as Same.
      unfold word_at in Same. rewrite Same. exact Homes.
    + exact I.
  - unfold frame, stack in *. rewrite (Regs RBP), (Regs RSP) by (simpl; intuition discriminate).
    split; [exact BP|]. split; [exact SP|]. split; [exact Slot|]. split.
    + intros r Member. rewrite Kept by exact Member. apply Callee. exact Member.
    + intros a x At. rewrite <- (Words a x At). destruct (Saved a x At) as [Eq|Safe].
      * unfold top in Link. rewrite Thread in Link. subst a. exact Link.
      * exact (proj1 (Stack _ Safe)).
Qed.

(** ## The emitted call

    The poll sequence tests the thread state and loads the origin
    before the slow call. A local definition of the helper name would
    take precedence, so the linker must leave this symbol external. *)

Definition call_pc cx pc := (pc + (List.length (slot_load cx KThread "rdi") + 3))%nat.

Section Poll.
Context {rt : Amd64Flow.linkage} {code : list line} (addrs : addresses rt code).
Variable w : world.
Hypothesis Runtime : honest w rt.
Hypothesis External : label_pc code poll_helper = None.

Theorem emitted_poll h pc block tag K pm rc s m ro arrays st v :
  placed_at code pc (rpollcheck (rc_cx rc) block tag) ->
  valid_call w poll_helper v -> represents_memory w v m ->
  protected pm rc s v -> rooted K v (reg64_at v RSI) m ->
  heap_on K m ro arrays v -> homes pm rc s m ro st v -> frame rc s v ->
  let i := call_pc (rc_cx rc) pc in
  exists l t, nth_error code i = Some l /\ file_step addrs h i l v = Some (Go (S i),t) /\
    represents_memory w t m /\ heap_on K m ro arrays t /\
    homes pm rc s m ro (after_poll st t) t /\ frame rc s t.
Proof.
  intros Placed Valid Memory Protected Roots Heap Homes Frame i.
  destruct (poll_returns _ _ Runtime v Valid) as [t Call].
  destruct (poll_ok _ _ Runtime K v t Valid Call) as [Convention Preserve].
  exists (ins0 "call" [plt poll_helper]), t. split.
  - apply Placed. unfold rpollcheck. rewrite nth_error_app2 by lia.
    rewrite Nat.add_comm, Nat.add_sub. reflexivity.
  - split.
    + rewrite ordinary_step; try reflexivity; try exact External;
        change (helper_form (ins0 "call" [plt poll_helper])) with (ins0 "call" [plt poll_helper]);
        rewrite procedure_helper by discriminate; rewrite Call; solve [reflexivity|discriminate].
    + destruct (Preserve m ro arrays Memory Roots Heap) as (Next & Kept & _).
      split; [exact Next|]. split; [exact Kept|]. now apply (poll_frame _ _ _ _ _ _ v).
Qed.

(** The current [body] requires exact shadow words throughout memory.
    We recover it when the whole heap is rooted and no shadow points
    to a freed region. [emitted_poll] needs neither restriction. *)
Definition exact_edges m ro := forall b obj a d target,
  object_region b (m_regions m) = Some obj -> pointer_position b obj a ->
  object_region d (m_regions m) = Some target -> r_life target = Freed ->
  aux_at m a <> object_cap d (ro d).

Lemma exact_heap m ro arrays t : exact_edges m ro -> heap_on (fun _ => True) m ro arrays t ->
  heap m ro arrays t.
Proof.
  intros Exact [Head Apart Data Map Array Space Shadow]. constructor.
  - intros b obj. apply Head. exact I.
  - intros b obj d other. apply Apart; exact I.
  - intros b obj. apply Data. exact I.
  - intros b obj. apply Map. exact I.
  - intros b obj. apply Array. exact I.
  - intros b obj Found x Inside d other. exact (Space b obj I Found x Inside d other I).
  - intros b obj Found a Pos. specialize (Shadow b obj I Found a Pos).
    unfold shadow_word, shadow_on in *. destruct (arrays b =? 0); [exact Shadow|].
    destruct Shadow as (Lo & Hi & Access & Even & [[Root _]|(d & target & D & FreedAt & _ & Eq & _)]).
    + exact (conj Lo (conj Hi (conj Access (conj Even Root)))).
    + exfalso. exact (Exact b obj a d target Found Pos D FreedAt Eq).
Qed.

Corollary poll_body sy f h pc block tag rc s m ro arrays st v :
  let pm := function_placement sy f in
  placed_at code pc (rpollcheck (rc_cx rc) block tag) ->
  valid_call w poll_helper v -> represents_memory w v m -> protected pm rc s v ->
  rooted (fun _ => True) v (reg64_at v RSI) m -> exact_edges m ro ->
  body pm rc s m ro arrays st v -> let i := call_pc (rc_cx rc) pc in
  exists l t st', nth_error code i = Some l /\ file_step addrs h i l v = Some (Go (S i),t) /\
    loses (lo_poll (allocated_layout sy) f) st st' /\ body pm rc s m ro arrays st' t.
Proof.
  intros pm Placed Valid Memory Protected Roots Exact [Heap Homes Frame Space Saved] i.
  destruct (emitted_poll h pc block tag _ pm rc s m ro arrays st v Placed Valid Memory
    Protected Roots (heap_on_all _ _ _ _ Heap) Homes Frame) as (l & t & Line & Step & _ & Kept & Cells & Next).
  exists l, t, (after_poll st t). split; [exact Line|]. split; [exact Step|].
  split; [apply poll_loses|]. constructor; try assumption. now apply exact_heap.
Qed.
End Poll.

(** ## A pointer across a poll

    This function polls before returning its sole pointer. The allocator
    places its lower 32 bytes below RBP and the frame link 48 bytes
    below RBP. The collector therefore reads the lower as root zero. *)

From Nanofil Require Import Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Abi Amd64StaticUsesLines LocatedLive LocatedNeed.
Import IRNotation.

Definition pass_pointer := ir_fn{ "export" "pass"(P %"p") -> (RClass P) {
  @"entry": => goto poll "next";
  @"next": => ret %"p"
} }.
Definition pass_symbols := module_symbols [IFunc pass_pointer].
Definition pass_pm := function_placement pass_symbols pass_pointer.
Definition pass_next := Exec (TAtom "next") [] (JRet (Tmp (TAtom "p"))).

Example pass_layout : Validate.valid [IFunc pass_pointer] = Some true /\
  map (fun emit => option_map (fun _ => true) (emit tt)) (module_code_allocated [IFunc pass_pointer]) =
    [Some true; Some true; Some true] /\
  match lower_function pass_symbols pass_pointer with
  | Some pl => option_map (fun rc => (cx_base (rc_cx rc),rc_framed rc,
        List.length (fr_roots (pl_frame pl)),List.length (pl_sites pl),pl_nlocals pl))
      (allocated_context pass_symbols pass_pointer pl) = Some (48,true,1%nat,0%nat,0)
  | None => False
  end /\ pm_lower pass_pm (TAtom "p") = HSlot 32.
Proof. vm_compute. repeat split. Qed.

Lemma pass_roots rc s m ro st v origin fuel b obj :
  homes pass_pm rc s m ro st v -> st (HSlot 32) = CCap (object_cap b (ro b)) ->
  object_region b (m_regions m) = Some obj -> top v = at_slot s 48 -> top v <> 0 -> origin <> 0 ->
  accessible S64 (at_slot s 32) v = true ->
  (let count off := read_at S32 (bytes v) (word_at v origin + off) in
    count 16 = 1 /\ count 36 = 0 /\ count 40 = 0) ->
  roots_at_exit (fun x => x = b) (allocated_layout pass_symbols)
    (mkLConfig (mkLFrame pass_pointer st [] None pass_next) [] m fuel) v origin [].
Proof.
  intros Homes Cell Found Link Nonzero Origin Mapped (Count & Sites & Locals).
  destruct pass_layout as (_ & _ & _ & Lower).
  assert (Member : In (TAtom "p",P) (pm_temps pass_pm)) by (vm_compute; auto).
  assert (Slot : occupies pass_pm (TAtom "p") P (HSlot 32)).
  { right. split; [reflexivity|exact (eq_sym Lower)]. }
  destruct (Homes _ _ _ Member Slot) as (_ & _ & _ & Root). rewrite Cell in Root.
  change (native_root m ro (contents s v 32) (object_cap b (ro b))) in Root.
  assert (Value : contents s v 32 = b).
  { clear - Root. remember (contents s v 32) as z. clear Heqz.
    inversion Root; unfold object_cap in *; destruct (ro b); try discriminate;
      match goal with H : context [if ro ?d then _ else _] |- _ => destruct (ro d); congruence end. }
  split.
  - clear - Nonzero Origin Count Sites Locals Link Mapped Value.
    intros x other Eq _. subst x. apply direct. exists (top v), origin.
    split; [exact (current v origin Nonzero)|]. split; [exact Origin|]. exists 0.
    rewrite Count, Sites, Locals. split; [lia|].
    replace (top v + 16 + 8 * 0) with (at_slot s 32) by (rewrite Link; unfold at_slot; lia).
    exact (conj Mapped Value).
  - split; [constructor|]. intros fr [Eq|Bad] n p Need Read; [subst fr|contradiction].
    change (needed pass_pointer pass_next n) in Need.
    assert (Name : n = TAtom "p").
    { clear - Need. unfold pass_next in Need. inversion Need; subst; repeat match goal with
      | H : route _ _ _ _ |- _ => inversion H; clear H
      end; simpl in *; intuition congruence. }
    subst n. change (read_temp pass_pm st (TAtom "p") P = Some (WPtr p)) in Read.
    unfold read_temp in Read. rewrite Lower, Cell in Read.
    change (consumed (fun x => x = b) m (ptr_cap p)). clear - Read Found.
    destruct (st (pm_home pass_pm (TAtom "p"))) as [[z|q|c size]| |c]; try discriminate Read.
    injection Read as E. subst p. cbn [ptr_cap]. unfold object_cap.
    destruct (ro b); exists obj; exact (conj Found eq_refl).
Qed.
