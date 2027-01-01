(** The emitter interleaves loads of the returned values with stores
    into the caller's area. We show that a later load still sees the
    same register or frame slot it would have read before the stores. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Frame Amd64Flight
  Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedReload.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The accumulator keeps the caller's address. Only the two scratch
    registers change while we fetch a word. The allocator never gives
    either register to a temporary. *)
Record during b u v : Prop := {
  accumulator : get_reg S64 RAX v = b;
  frame_base : regs v RBP = regs u RBP;
  mapping : mapped v = mapped u;
  homes : forall r, get_reg S64 (home_register r) v = get_reg S64 (home_register r) u;
  below : forall x, x < b -> bytes v x = bytes u x
}.

Definition wide rt rc u src z := match src with
  | Tmp p => allocated_word rc u p z
  | Const x => z = wrap S64 x
  | Global g => symbol_address rt (name_text g) = Some z /\ 0 <= z < size_modulus S64 end.
Definition lower rc u src z := match src with
  | Tmp p => exists d, slot (rc_cx rc) (KLower (KTmp p)) = Some d /\
      read_at S64 (bytes u) (slot_address d u) = z
  | Const _ => z = 0
  | Global _ => False end.
Definition source_at rt rc u w z := match w with
  | Wf L (SrcAddr src) | Wf L (SrcVal L src) => wide rt rc u src z
  | Wf L (SrcLower src) => lower rc u src z
  | _ => False end.

Definition fetch rc w := match w with
  | Wf _ (SrcAddr src) | Wf _ (SrcVal _ src) => rload rc src L "d"
  | Wf _ (SrcLower src) => rlower_load rc src "rcx"
  | _ => [] end.
Definition dest w := match w with Wf _ (SrcLower _) => RCX | _ => RDX end.
Definition spelling w := match w with Wf _ (SrcLower _) => "rcx" | _ => "rdx" end.

Section Reads.
Variables (rt : linkage) (rc : rctx) (b : Z) (u v : machine).
Hypothesis Layout : slots_laid_out (rc_cx rc).
Hypothesis Fits : frame_encodable (rc_cx rc).
Hypothesis Placed : frame_placed (rc_cx rc) u.
Hypothesis Before : regs u RBP <= b.
Hypothesis Same : during b u v.

Lemma slot_kept k d : slot (rc_cx rc) k = Some d ->
  read_at S64 (bytes v) (slot_address d v) = read_at S64 (bytes u) (slot_address d u).
Proof.
  intro S. destruct (Layout _ _ S) as [Range _]. unfold slot_address.
  rewrite (frame_base _ _ _ Same). apply read_at_agree. intros i I.
  change (0 <= i < 8) in I. apply (below _ _ _ Same). lia.
Qed.

Lemma wide_fetch src z hs : wide rt rc u src z ->
  forward rt hs (rload rc src L "d") None v = Some (None,set_reg S64 RDX z v,[]) /\
  0 <= z < size_modulus S64.
Proof.
  destruct src as [p|x|g].
  - intro W. split; [|exact (allocated_word_range _ _ _ _ W)].
    apply checked_flow. apply (allocated_address_load _ _ _ _ _ "d" RDX eq_refl Layout Fits).
    + exact (frame_placed_preserved _ _ _ Placed (frame_base _ _ _ Same) (mapping _ _ _ Same)).
    + destruct W as (l & Loc & <-). exists l. split; [exact Loc|].
      pose proof (home_cases _ _ _ Loc) as Cases. destruct l as [r|d|]; [apply (homes _ _ _ Same)| |contradiction].
      exact (slot_kept _ _ (proj2 Cases)).
  - intros ->. split; [apply checked_flow; exact (allocated_constant_address rc x v hs "d" RDX eq_refl eq_refl)|apply wrap_range].
  - intros [Addr Range]. split; [|exact Range]. cbn [rload forward].
    change (flow_step rt (hs O) _ v) with (symbolic_address rt (name_text g) "rdx" v).
    unfold symbolic_address. rewrite Addr. reflexivity.
Qed.

Lemma lower_fetch src z hs : lower rc u src z ->
  forward rt hs (rlower_load rc src "rcx") None v = Some (None,set_reg S64 RCX z v,[]) /\
  0 <= z < size_modulus S64.
Proof.
  destruct src as [p|x|g]; [|intros ->; split; [reflexivity|vm_compute; easy]|contradiction].
  intros (d & S & <-). split; [|apply read_at_range]. apply checked_flow.
  apply (allocated_lower_load _ _ _ _ _ "rcx" RCX eq_refl Layout Fits).
  - exact (frame_placed_preserved _ _ _ Placed (frame_base _ _ _ Same) (mapping _ _ _ Same)).
  - exists d. split; [exact S|]. exact (slot_kept _ _ S).
Qed.

Lemma load_word w z hs : source_at rt rc u w z ->
  forward rt hs (fetch rc w) None v = Some (None,set_reg S64 (dest w) z v,[]) /\
  0 <= z < size_modulus S64.
Proof.
  destruct w as [k src]. destruct k; try contradiction. destruct src; try contradiction.
  - apply wide_fetch.
  - apply lower_fetch.
  - destruct k; try contradiction. apply wide_fetch.
Qed.
End Reads.
