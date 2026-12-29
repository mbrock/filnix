(** Clearing a pointer removes a reference from the collector's
    [[aux]] array. A later load can still recover a freed object's
    header through another field. We show that the store leaves
    the storage for every such header alone. *)

From Stdlib Require Import ZArith Lia Bool.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks Amd64Aux
  Amd64Published Amd64NativeHeap SelectHeap SelectFootprint SelectRep SelectRuntime SelectShadowWrite SelectScalar.
Local Open Scope Z_scope.

Section Clear.
Context (w : world) (s : machine) (K : Z -> Prop) (m : mem) (ro : Z -> bool)
  (arrays : Z -> Z) (v t : machine) (base : Z) (obj : region) (a addr : Z).
Let next := store_aux (store_bytes m a 8 addr) a CNone.
Hypothesis Heap : heap_on K m ro arrays v.
Hypothesis Keep : K base.
Hypothesis Found : object_region base (m_regions m) = Some obj.
Hypothesis Pos : pointer_position base obj a.
Hypothesis NZ : arrays base <> 0.
Hypothesis Store : forall x, bytes t x = write_at S64 (write_at S64 (bytes v) (arrays base + (a-base)) 0) a addr x.
Hypothesis Lock : lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s).

Lemma clear_apart : protected_apart w s K m arrays v -> protected_apart w s K next arrays t.
Proof.
  intros Apart x Word d other D F.
  destruct Word as [R|M|Frame|n g flag Entry Range|g Pending Range|u b r p lw Change B R P Array Read Out Range].
  - apply Apart; [now apply protect_reserved|exact D|exact F].
  - apply Apart; [now apply protect_metadata|exact D|exact F].
  - apply Apart; [now apply protect_frame|exact D|exact F].
  - apply Apart; [eapply protect_data; eassumption|exact D|exact F].
  - rewrite Lock in Pending. apply Apart; [eapply protect_pending; eassumption|exact D|exact F].
  - assert (Same : read_at S64 (bytes u) (arrays b + (p-b)) = read_at S64 (bytes t) (arrays b + (p-b))).
    { apply read_at_agree. intros i I. change (0 <= i < 8) in I. eapply proj1. apply Change.
      intro Private. assert (Reserved : reserved s (arrays b + (p-b) + i)) by (unfold reserved; lia).
      apply (proj2 (Apart _ (protect_reserved _ _ _ _ _ _ _ Reserved) b r B R)).
      unfold pointer_position in P. split; [exact Array|lia]. }
    rewrite Same,(shadow_written _ _ _ _ _ _ _ _ _ _ _ Heap Keep Found Pos NZ Store b r p B R P Array) in Read.
    destruct (p =? a) eqn:Equal.
    + change (lw = 0) in Read. pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap d other D F)).
      split; [lia|]. intros [_ Bounds]. rewrite <- (proj2 (array_on _ _ _ _ _ Heap _ _ D F)) in Bounds.
      unfold aux_address in Bounds. pose proof (Z.mod_pos_bound (read_at S64 (bytes v) (d-8)) (2^48) ltac:(lia)). lia.
    + apply Apart; try assumption. eapply protect_shadow with (u:=v) (b:=b) (obj:=r) (a:=p) (lw:=lw); try assumption.
      intros y _. split; reflexivity.
Qed.

Lemma clear_rules : shadow_rules w s K m arrays v -> mapped t = mapped v -> shadow_rules w s K next arrays t.
Proof.
  intros Rules Map.
  assert (Old : forall lw cap, shadow_ref K next arrays t lw cap ->
    (lw = 0 /\ cap = CNone) \/ shadow_ref K m arrays v lw cap).
  { intros lw cap (b & r & p & B & R & P & Array & Read & Cap).
    rewrite (shadow_written _ _ _ _ _ _ _ _ _ _ _ Heap Keep Found Pos NZ Store b r p B R P Array) in Read.
    unfold next,aux_at in Cap. cbn [store_aux store_bytes m_aux] in Cap. destruct (p =? a).
    - left. split; symmetry; assumption.
    - right. exists b,r,p. auto 8. }
  destruct Rules as [Rules Pin]. split.
  2: { intros lw n Ref. destruct (Old _ _ Ref) as [[_ Bad]|Before]; [discriminate|now apply Pin]. }
  intros lw b flag Ref. destruct (Old _ _ Ref) as [[_ Bad]|Before]; [destruct flag; discriminate|].
  destruct (Rules _ _ _ Before) as [Name Full]. split; [exact Name|]. intro Eq.
  destruct (Full Eq) as (Access & Apart & Other). split; [unfold accessible; now rewrite Map|]. split.
  - intros x Range Word. apply (Apart x Range).
    destruct Word as [R|M|Frame|n g flag' Entry Pos'|g Pending Pos'|u d r p word Change Bad].
    + now apply protect_reserved.
    + now apply protect_metadata.
    + now apply protect_frame.
    + eapply protect_data; eassumption.
    + rewrite Lock in Pending. eapply protect_pending; eassumption.
    + contradiction.
  - intros d cap New Diff. destruct (Old _ _ New) as [[-> _]|Previous]; [|eapply Other; eassumption].
    destruct Before as (b' & r & p & B & R & P & Array & Read & Cap).
    pose proof (shadows_on _ _ _ _ _ Heap _ _ B R p P) as Shadow. unfold shadow_on in Shadow.
    destruct (Z.eqb_spec (arrays b') 0); [contradiction|]. destruct Shadow as (_ & _ & _ & _ & Root).
    rewrite Read,Cap in Root. destruct (SelectScalar.lower_range_on _ _ _ _ _ _ _ Heap Root) as [[Zero _]|[Range _]]; lia.
Qed.

(** To account for a later spill, restore both old words while keeping
    the spill. Neither word lies on the stack, so repeating the pointer
    store in that machine gives the final bytes. *)
Lemma clear_private : private_heap s K m ro arrays v -> protected_apart w s K m arrays v ->
  mapped t = mapped v -> private_heap s K next ro arrays t.
Proof.
  intros Private Apart Map last M Change.
  set (slot := arrays base + (a-base)).
  set (inside := fun y x => (y <=? x) && (x <? y+8)).
  set (u := set_bytes (fun x => if inside a x || inside slot x then bytes v x else bytes last x) last).
  assert (Same : mapped u = mapped v) by (unfold u; cbn [mapped set_bytes]; congruence).
  assert (Old : private_change s v u).
  { intros x Out. rewrite Same. split; [|reflexivity]. unfold u. cbn [set_bytes bytes].
    destruct (inside a x || inside slot x) eqn:In; [reflexivity|].
    rewrite (proj1 (Change x Out)),Store. apply orb_false_iff in In as [A B].
    unfold write_at,write_bytes. change (Z.of_nat (size_bytes S64)) with 8. fold slot. unfold inside in *. now rewrite A,B. }
  refine (paired_heap _ _ _ _ u last _ _ a 0 addr (Private _ Same Old) Keep Found Pos NZ _ CNone
    eq_refl eq_refl eq_refl _ _).
  - intros x. unfold u,write_at,write_bytes. cbn [bytes set_bytes]. change (Z.of_nat (size_bytes S64)) with 8.
    fold slot. fold (inside a x) (inside slot x).
    destruct (inside a x || inside slot x) eqn:In.
    + assert (Out : ~ reserved s x).
      { intro R. destruct (Apart _ (protect_reserved _ _ _ _ _ _ _ R) _ _ Keep Found) as [Away Outside].
        unfold inside in In. rewrite orb_true_iff,!andb_true_iff,!Z.leb_le,!Z.ltb_lt in In.
        destruct In; [unfold pointer_position in Pos; lia|]. apply Outside. unfold slot in *. split; [exact NZ|].
        unfold pointer_position in Pos. lia. }
      rewrite (proj1 (Change x ltac:(unfold reserved in Out; lia))),Store. reflexivity.
    + apply orb_false_iff in In as [A B]. now rewrite A,B.
  - left. left. split; [constructor|now left].
  - intros b r B R p P Array lw x Range.
    exact (shadow_apart _ _ _ _ _ _ _ _ _ _ _ lw _ _ _ Apart Heap Old B R P Array eq_refl Range Keep Found).
Qed.
End Clear.
