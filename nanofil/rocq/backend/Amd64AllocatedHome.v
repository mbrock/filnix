(** The register allocator gives each live integer or pointer address
    a home in a machine register or a frame slot. A pointer keeps its
    [[lower]] bound in the frame even when its address lives in a
    register. We read both kinds of homes from a single machine state. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values.
From Nanofil Require Semantics Memory.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Flight Amd64Access.
Local Open Scope Z_scope.

(** ## Locations and values

    The parallel move scheduler uses a scratch register to break
    cycles. The allocator assigns only ordinary registers and slots
    to temporaries, so the scratch register is never a home. *)

Definition home_register (r : hreg) : gpr :=
  match r with
  | HR10 => R10 | HR11 => R11 | HRbx => RBX | HR12 => R12
  | HR13 => R13 | HR14 => R14 | HR15 => R15
  end.

Definition read_home (s : machine) (l : pm_loc) : Z :=
  match l with
  | PmReg r => get_reg S64 (home_register r) s
  | PmSlot off => read_at S64 (bytes s) (slot_address off s)
  | PmCycleTmp => get_reg S64 RCX s
  end.

Definition allocated_word rc s n v :=
  exists l, key_pm_loc rc (KTmp n) = Some l /\ read_home s l = v.

Definition allocated_pointer rc s p a base :=
  allocated_word rc s p a /\
  exists root, slot (rc_cx rc) (KLower (KTmp p)) = Some root /\
    read_at S64 (bytes s) (slot_address root s) = base.

Lemma home_register_injective r r' :
  home_register r = home_register r' -> r = r'.
Proof. destruct r, r'; cbn; congruence. Qed.

Lemma home_cases rc n l :
  key_pm_loc rc (KTmp n) = Some l ->
  match l with
  | PmReg r => nm_find n (rc_reg rc) = Some r
  | PmSlot off => nm_find n (rc_reg rc) = None /\ slot (rc_cx rc) (KTmp n) = Some off
  | PmCycleTmp => False
  end.
Proof.
  unfold key_pm_loc. destruct (nm_find n (rc_reg rc)).
  - intro H. now injection H as <-.
  - destruct (slot (rc_cx rc) (KTmp n)); [|discriminate].
    intro H. injection H as <-. auto.
Qed.

Lemma allocated_word_range rc s p a :
  allocated_word rc s p a -> 0 <= a < size_modulus S64.
Proof.
  intros [[] [_ <-]]; [apply get_reg_range | apply read_at_range | apply get_reg_range].
Qed.

(** The address in the IR already fits a machine word. Adding a
    zero displacement therefore leaves the address unchanged. *)
Lemma allocated_address_exact rc s p a base :
  allocated_pointer rc s p a base -> Memory.raw_address a 0 = a.
Proof.
  intros [P _]. unfold Memory.raw_address. rewrite Z.add_0_r.
  apply Z.mod_small. exact (allocated_word_range _ _ _ _ P).
Qed.

(** ## Live integers

    A live integer needs a home that holds its value. A load can
    reuse the home of a dead temporary. We describe which old
    bindings survive that write by comparing their homes. *)

Definition allocated_represents rc (live : name -> Prop) (e : Semantics.env) s :=
  forall n v, live n -> lookup n e = Some (WInt v) -> allocated_word rc s n (wrap S64 v).

Definition allocated_after rc (live : name -> Prop) d n :=
  n = d \/ (live n /\ key_pm_loc rc (KTmp n) <> key_pm_loc rc (KTmp d)).

Lemma allocated_represents_checked rc live e s q a c :
  allocated_represents rc live e s ->
  allocated_represents rc live (put q (WPtr (mkPtr a c)) e) s.
Proof.
  intros Rep n v L V. rewrite lookup_put_name in V.
  destruct (name_eqb n q); [discriminate|]. now apply Rep.
Qed.

(** Every spilled integer remains available to the emitter's
    ordinary frame operations. *)
Definition spilled rc (live : name -> Prop) n :=
  live n /\ nm_find n (rc_reg rc) = None.

Lemma spilled_represents rc live e s :
  allocated_represents rc live e s ->
  represents (rc_cx rc) (spilled rc live) e s.
Proof.
  intros Rep n v off [L Reg] V D.
  destruct (Rep n v L V) as [l [Home A]].
  unfold key_pm_loc in Home. rewrite Reg, D in Home. now injection Home as <-.
Qed.

(** A heap store may change memory outside the frame. Only the
    words in the frame and the allocated registers matter here. *)
Lemma allocated_word_preserved rc s t n v :
  slots_laid_out (rc_cx rc) -> regs t RBP = regs s RBP ->
  (forall r, regs t (home_register r) = regs s (home_register r)) ->
  (forall x, regs s RBP - cx_size (rc_cx rc) <= x < regs s RBP -> bytes t x = bytes s x) ->
  allocated_word rc s n v -> allocated_word rc t n v.
Proof.
  intros L BP G B [l [Loc <-]]. exists l. split; [exact Loc|].
  pose proof (home_cases _ _ _ Loc) as H. destruct l as [r|off|]; [| |contradiction].
  - cbn [read_home]. unfold get_reg. now rewrite G.
  - cbn [read_home]. unfold slot_address. rewrite BP. apply read_at_agree.
    intros j J. apply B. destruct (L _ _ (proj2 H)). cbn in J. lia.
Qed.

Lemma allocated_prefix_preserves rc live e s t :
  slots_laid_out (rc_cx rc) -> scratch_only s t -> bytes t = bytes s ->
  allocated_represents rc live e s -> allocated_represents rc live e t.
Proof.
  intros L [_ G] B Rep n v Live V.
  eapply allocated_word_preserved; [exact L| | | |exact (Rep n v Live V)].
  - apply G; discriminate.
  - intro r. apply G; destruct r; discriminate.
  - intros. now rewrite B.
Qed.

(** ## Writing a home

    A register destination leaves the frame intact. A spilled
    destination changes only its own slot. We can describe both
    writes using the location chosen by the allocator. *)

Definition home_bytes s l v :=
  match l with
  | PmSlot off => write_at S64 (bytes s) (slot_address off s) v
  | _ => bytes s
  end.

Record home_written rc s t d l v : Prop := {
  written_location : key_pm_loc rc (KTmp d) = Some l;
  written_value : read_home t l = v;
  written_bytes : bytes t = home_bytes s l v;
  written_base : regs t RBP = regs s RBP;
  written_keeps : forall r, PmReg r <> l -> regs t (home_register r) = regs s (home_register r)
}.

Lemma home_written_other rc s t d l v n old :
  slots_laid_out (rc_cx rc) -> home_written rc s t d l v ->
  key_pm_loc rc (KTmp n) <> key_pm_loc rc (KTmp d) ->
  allocated_word rc s n old -> allocated_word rc t n old.
Proof.
  intros L [D V B BP G] Apart [loc [N <-]].
  exists loc. split; [exact N|]. rewrite N, D in Apart.
  pose proof (home_cases _ _ _ N) as H. destruct loc as [r|off|]; [| |contradiction].
  - cbn [read_home]. unfold get_reg. now rewrite G by congruence.
  - cbn [read_home]. unfold slot_address. rewrite BP, B.
    pose proof (home_cases _ _ _ D) as K. destruct l; try reflexivity.
    exact (read_other_slot _ _ _ _ _ _ _ _ L (proj2 K) (proj2 H) ltac:(congruence)).
Qed.

Lemma home_written_represents rc s t d l v live e :
  slots_laid_out (rc_cx rc) -> home_written rc s t d l v ->
  allocated_represents rc live e s ->
  allocated_represents rc (allocated_after rc live d) (put d (WInt v) e) t.
Proof.
  intros L W Rep n x Live V. rewrite lookup_put_name in V.
  destruct (name_eqb n d) eqn:Eq.
  - apply term_eqb_eq in Eq. subst n. injection V as <-.
    destruct W as [D X B BP G]. exists l. split; [exact D|].
    rewrite X. symmetry. apply wrap_small.
    exact (allocated_word_range rc t d v (ex_intro _ l (conj D X))).
  - destruct Live as [->|[Live Apart]].
    + unfold name_eqb in Eq. now rewrite term_eqb_refl in Eq.
    + eapply home_written_other; [exact L|exact W|exact Apart|now apply Rep].
Qed.
