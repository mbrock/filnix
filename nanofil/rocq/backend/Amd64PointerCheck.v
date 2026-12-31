(** A pointer access first checks an eight-byte slot. On success
    the processor can read the address word, and the difference
    between the address and its [[lower]] bound gives the offset
    to use in the object's [[aux]] array.

    The check can leave the access through a branch. We follow
    that branch in the same machine model that handles local labels
    and runtime calls inside the pointer protocol. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Coverage.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Machine
  Amd64Frame Amd64Checks Amd64Flight Amd64Access Amd64Flow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The IR tests alignment after checking the bounds and permissions.
    A successful access must have passed that last test too. *)
Lemma access_aligned m a c n rights al :
  access_res m a c n rights al = Some ok -> a mod al = 0.
Proof.
  unfold access_res, cap_access_res.
  destruct c as [|base|base|f|name|token|]; try discriminate;
    destruct (object_region base (m_regions m)) as [r|]; try discriminate;
    destruct ((addr base <=? a) && (a + n <=? r_end r)); try discriminate;
    destruct rights; cbn [readonly_access_res]; try discriminate;
    intro H; injection H as H; apply Coverage.aligned_res_mod, H.
Qed.

(** A successful check has a non-null [[capability]]. The header
    puts its lower bound within the range of user addresses, and
    its lower bound cannot exceed the address of the access. *)
Lemma pointer_bounds cx s m a base c side rights :
  heap_operand cx s m a 8 base c side ->
  access_res m a c 8 rights 8 = Some ok ->
  16 <= base < 2 ^ 48 /\ base <= a /\ a mod 8 = 0.
Proof.
  intros O Access. destruct O as [|base r ro side H R Payload Prior].
  - discriminate Access.
  - split; [exact (lower_range _ _ _ _ H)|].
    split; [exact (proj1 (access_bounds _ _ _ _ _ _ _ _ R Access))|].
    eapply access_aligned. exact Access.
Qed.

(** A load from a slot emits no labels. Even the placeholder for a
    missing slot cannot catch a branch meant for the failure block. *)
Lemma avoids_slot_load dst cx k r :
  avoids dst (slot_load cx k r) = true.
Proof.
  unfold slot_load, with_slot. destruct (slot cx k); reflexivity.
Qed.

(** Neither word of the pointer nor its check needs a local label.
    Every branch in this prefix therefore leaves the prefix. *)
Lemma avoids_pointer_prefix dst cx p side rights :
  avoids dst (prefix_lines_aligned cx p side 8 rights 8) = true.
Proof.
  unfold prefix_lines_aligned, flight_load, avoids. rewrite !forallb_app.
  apply andb_true_iff. split.
  - apply andb_true_iff. split.
    + unfold load, with_slot. destruct (slot cx (KTmp p)); reflexivity.
    + apply avoids_slot_load.
  - destruct side as [[]|], rights; reflexivity.
Qed.

(** Both exits preserve the address and lower bound in their registers
    and leave the frame untouched. Only a successful check lets the
    pointer protocol start, and the check itself calls no helper. *)
Theorem pointer_prefix rt hs cx s m p a base c side rights :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a 8 base c side ->
  exists t, scratch_only s t /\ bytes t = bytes s /\ get_reg S64 RAX t = a /\
    get_reg S64 RCX t = base /\
    match access_res m a c 8 rights 8 with
    | Some (RVal _) =>
        run_flow rt hs (prefix_lines_aligned cx p side 8 rights 8) s = Some (None, t, []) /\
        ready cx t m a S64 /\ 16 <= base < 2 ^ 48 /\ base <= a /\ a mod 8 = 0
    | Some (RTrap _) =>
        run_flow rt hs (prefix_lines_aligned cx p side 8 rights 8) s =
          Some (Some (failure_label_aligned cx 8 rights 8), t, [])
    | _ => False
    end.
Proof.
  intros L E F P O.
  assert (N : supported_check 8 8) by (split; [cbv; easy|auto]).
  destruct (checked_prefix_aligned cx s m p a base c side S64 rights 8 hs N L E F P O)
    as [t [S [B [A [C H]]]]].
  exists t. split; [exact S|]. split; [exact B|]. split; [exact A|]. split; [exact C|].
  change (Z.of_nat (Amd64Memory.size_bytes S64)) with 8 in H.
  destruct (access_res m a c 8 rights 8) as [[[]|why|why]|] eqn:Access; try contradiction.
  - destruct H as [Run M]. split; [now apply checked_flow|].
    split; [exact M|]. exact (pointer_bounds _ _ _ _ _ _ _ _ O Access).
  - apply checked_exit; [exact H|apply avoids_pointer_prefix].
Qed.
