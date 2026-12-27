(** When an access can call a helper, the allocator gives the
    preceding [[flight]] a home of its own. Its address can live
    in a register or a spill. Its [[lower]] bound can share the
    input root or occupy a separate slot. We prove that the next
    access can recover both words. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Layout Amd64Checks Amd64Flight Amd64Flow
  Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedPointerLoad Amd64FlightAdd.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The lower bound

    When the two roots coincide the emitter can skip the copy.
    Otherwise it loads the source root before writing the new
    one. Both cases preserve the accumulator. *)

Definition copy_lines rc p d :=
  let cx := rc_cx rc in
  if shared_lower cx (LowerOf (Tmp p)) d then []
  else rlower_load rc (Tmp p) "rcx" ++ slot_store cx "rcx" (KLower (KTmp d)).

Record copied_root s u root base : Prop := {
  copied_word : read_at S64 (bytes u) (slot_address root u) = base;
  copied_bytes : bytes u = bytes s \/
    bytes u = write_at S64 (bytes s) (slot_address root s) base;
  copied_base : regs u RBP = regs s RBP;
  copied_map : mapped u = mapped s;
  copied_registers : forall r, regs u (home_register r) = regs s (home_register r)
}.

Local Lemma copy_lower rc p d s root base hs :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  slot cx (KLower (KTmp d)) = Some root ->
  (exists old, slot cx (KLower (KTmp p)) = Some old /\
               read_at S64 (bytes s) (slot_address old s) = base) ->
  exists u, run_check hs (copy_lines rc p d) s = Some (None,u) /\
    copied_root s u root base /\ get_reg S64 RAX u = get_reg S64 RAX s.
Proof.
  intros cx L E F Root Input. unfold copy_lines. fold cx.
  destruct (shared_lower cx (LowerOf (Tmp p)) d) eqn:Shared.
  - destruct Input as [old [Slot Value]]. unfold shared_lower in Shared.
    rewrite Slot, Root in Shared. apply andb_true_iff in Shared as [_ Same].
    apply Z.eqb_eq in Same. subst old. exists s.
    split; [reflexivity|]. split; [constructor; auto|reflexivity].
  - set (v := set_reg S64 RCX base s).
    pose proof (allocated_lower_load rc s p base hs "rcx" RCX eq_refl L E F Input) as Load.
    fold v in Load. rewrite run_check_app, Load.
    rewrite (slot_store_word cx v _ root "rcx" RCX _ L E F Root eq_refl).
    assert (Value : get_reg S64 RCX v = base).
    { unfold v. rewrite get_set_reg_same by reflexivity.
      destruct Input as [old [_ <-]]. apply wrap_small, read_at_range. }
    rewrite Value. eexists. split; [reflexivity|]. split; [constructor|reflexivity].
    + change (read_at S64 (write_at S64 (bytes s) (slot_address root s) base)
                (slot_address root s) = base).
      rewrite read_write_at_same. rewrite <- Value. apply wrap_small, get_reg_range.
    + now right.
    + reflexivity.
    + reflexivity.
    + intro r. destruct r; reflexivity.
Qed.

(** The input address may be spilled. Its slot must then lie
    outside the root that the code updates before the addition. *)
Lemma address_after_copy rc p d s u a root base :
  slots_laid_out (rc_cx rc) -> slot (rc_cx rc) (KLower (KTmp d)) = Some root ->
  key_pm_loc rc (KTmp p) <> Some (PmSlot root) ->
  allocated_word rc s p a -> copied_root s u root base ->
  allocated_word rc u p a.
Proof.
  intros L Root Apart [l [Loc <-]] [_ B BP _ G].
  exists l. split; [exact Loc|].
  pose proof (home_cases _ _ _ Loc) as H. destruct l as [r|off|]; [| |contradiction].
  - cbn [read_home]. unfold get_reg. now rewrite G.
  - cbn [read_home]. unfold slot_address. rewrite BP. destruct B as [-> | ->]; [reflexivity|].
    exact (read_other_slot _ _ _ _ _ _ _ _ L Root (proj2 H) ltac:(congruence)).
Qed.

(** ## The address

    For a register result the emitter copies the root first.
    For a spill it computes the address before copying the root.
    It writes the resulting address to its home last in both cases. *)

Definition flight_home rc s t d l root addr base :=
  pointer_destination rc d l root /\
  exists u, copied_root s u root base /\ home_written rc u t d l addr /\ mapped t = mapped u.

Definition add_lines rc p d delta :=
  rflight_lines rc d Add (flight_add_args p delta) (LowerOf (Tmp p)).

Local Lemma copied_after_add s v u root base addr :
  add_result None s v addr -> copied_root v u root base -> copied_root s u root base.
Proof.
  intros [_ [B [M G]]] [Word Bytes BP Map R].
  assert (Frame : regs v RBP = regs s RBP) by (apply G; discriminate).
  constructor.
  - exact Word.
  - unfold slot_address in Bytes. now rewrite B, Frame in Bytes.
  - congruence.
  - congruence.
  - intro r. rewrite R. apply G; destruct r; discriminate.
Qed.

Theorem separate_add_correct rt hs rc s p d a delta base l root :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> pointer_destination rc d l root ->
  key_pm_loc rc (KTmp p) <> Some (PmSlot root) ->
  exists t, run_flow rt hs (add_lines rc p d delta) s = Some (None,t,[]) /\
    flight_home rc s t d l root (raw_address a delta) base.
Proof.
  intros cx L E F [Address Input] Dest Apart.
  pose proof (proj1 Dest) as Loc. pose proof (proj1 (proj2 Dest)) as Root.
  pose proof (home_cases _ _ _ Loc) as Home.
  unfold add_lines, rflight_lines. fold (copy_lines rc p d).
  destruct l as [r|off|]; [| |contradiction].
  - rewrite Home.
    destruct (copy_lower rc p d s root base hs L E F Root Input) as [u [Copy [Saved _]]].
    pose proof (address_after_copy _ _ _ _ _ _ _ _ L Root Apart Address Saved) as A.
    destruct Saved as [V B BP M R].
    pose proof (frame_placed_preserved _ _ _ F BP M) as Placed.
    destruct (flight_address_into rt (advance hs (copy_lines rc p d)) rc u p a delta
                (Some r) L E Placed A) as [t [Add [Value [Bytes [Map G]]]]].
    exists t. split.
    + exact (flow_continue rt hs _ _ _ _ _ [] [] None (checked_flow _ _ _ _ _ Copy) Add).
    + split; [exact Dest|]. exists u. split; [now constructor|]. split; [|exact Map].
      constructor; [exact Loc|exact Value|exact Bytes|apply G; destruct r; discriminate|].
      intros other Distinct. apply G.
      * intro Same. apply Distinct. f_equal. now apply home_register_injective.
      * destruct other; discriminate.
  - destruct Home as [Spill Slot]. rewrite Spill.
    set (lines := rflight_addr_into rc Add (flight_add_args p delta) None "rax").
    destruct (flight_address_into rt hs rc s p a delta None L E F Address)
      as [v [Add Ready]].
    pose proof Ready as [Value [B [M G]]].
    assert (BP : regs v RBP = regs s RBP) by (apply G; discriminate).
    pose proof (frame_placed_preserved _ _ _ F BP M) as Placed.
    assert (Input' : exists old, slot cx (KLower (KTmp p)) = Some old /\
                       read_at S64 (bytes v) (slot_address old v) = base).
    { unfold slot_address. now rewrite B, BP. }
    destruct (copy_lower rc p d v root base (advance hs lines) L E Placed Root Input')
      as [u [Copy [Saved A]]].
    change (get_reg S64 RAX v = raw_address a delta) in Value. rewrite Value in A.
    pose proof (frame_placed_preserved _ _ _ Placed (copied_base _ _ _ _ Saved)
                  (copied_map _ _ _ _ Saved)) as U.
    pose proof (slot_store_word cx u _ off "rax" RAX
       (advance (advance hs lines) (copy_lines rc p d)) L E U Slot eq_refl) as Store.
    rewrite A in Store.
    eexists. split.
    + refine (flow_continue rt hs lines _ s v _ [] [] None Add _).
      exact (flow_continue _ _ _ _ _ _ _ [] [] None
               (checked_flow _ _ _ _ _ Copy) (checked_flow _ _ _ _ _ Store)).
    + split; [exact Dest|]. exists u. split; [eapply copied_after_add; eassumption|].
      split; [|reflexivity]. constructor; try reflexivity.
      * exact Loc.
      * cbn [read_home]. unfold slot_address. cbn [bytes regs set_bytes].
        rewrite read_write_at_same. rewrite <- A. apply wrap_small, get_reg_range.
Qed.

(** ## Reading the result

    The destination's root and spill occupy different slots.
    After the address write, the root therefore still holds the
    lower bound that the next check will load. *)

Lemma flight_home_pointer rc s t d l root addr base :
  slots_laid_out (rc_cx rc) -> flight_home rc s t d l root addr base ->
  allocated_pointer rc t d addr base.
Proof.
  intros L [[Loc [Root [Apart _]]] [u [[Word _ _ _ _] [[_ Value B BP _] _]]]].
  split; [exists l; now split|]. exists root. split; [exact Root|].
  assert (Same : slot_address root t = slot_address root u) by (unfold slot_address; now rewrite BP).
  rewrite Same, B. pose proof (home_cases _ _ _ Loc) as H.
  destruct l as [r|off|]; try exact Word. cbn [home_bytes].
  rewrite (read_other_slot _ _ _ _ _ _ _ _ L (proj2 H) Root ltac:(congruence)). exact Word.
Qed.

Lemma flight_home_frame rc s t d l root addr base :
  flight_home rc s t d l root addr base ->
  regs t RBP = regs s RBP /\ mapped t = mapped s.
Proof.
  intros [_ [u [[_ _ BP M _] [[_ _ _ R _] Map]]]]. split; congruence.
Qed.

(** To keep a byte it suffices to separate it from every slot
    in the frame. This covers both the payload of a heap object
    and the frame record that precedes the roots. *)
Lemma flight_home_byte rc s t d l root addr base a :
  flight_home rc s t d l root addr base ->
  (forall k i, slot (rc_cx rc) k = Some i ->
    a < slot_address i s \/ slot_address i s + 8 <= a) ->
  bytes t a = bytes s a.
Proof.
  intros [[Loc [Root _]] [u [[_ B BP _ _] [[_ _ Bytes _ _] _]]]] Apart.
  rewrite Bytes.
  assert (Same : bytes u a = bytes s a).
  { destruct B as [-> | ->]; [reflexivity|]. apply write_bytes_outside. exact (Apart _ _ Root). }
  pose proof (home_cases _ _ _ Loc) as H. destruct l as [r|off|]; try exact Same.
  rewrite <- Same. apply write_bytes_outside. unfold slot_address. rewrite BP.
  exact (Apart _ _ (proj2 H)).
Qed.
