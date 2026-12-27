(** The checker accepts the two calls used to allocate
    a heap object. We recover the thread pointer and
    stack position from the ordinary register analysis.
    The aligned call must also receive a valid immediate
    alignment from the preceding instruction. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Validate.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditState
  Amd64AuditClaims Amd64AuditCheck Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditAlloc.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The stack and argument registers

    A call uses the original thread pointer. Its stack
    pointer lies below the caller's saved frame pointer,
    or at that word, and is aligned to sixteen bytes. *)

Definition allocation_stack a k :=
  match known_reg (words k) RSP with
  | Some (Origin RSP d) =>
      (-stack_depth a <=? d) && (d <=? -8) && ((d + 8) mod 16 =? 0)
  | _ => false
  end.

Definition allocation_alignment code (pc : nat) :=
  match pc with
  | O => false
  | S prev =>
      match nth_error code prev with
      | Some (Ins name suffix args) =>
          match audit_decode (Ins name suffix args) with
          | Some (Ordinary (IMov S32 (SImm n) RDX)) =>
              (16 <=? n) && Validate.alloc_align n
          | _ => false
          end
      | _ => false
      end
  end.

Definition allocation_call a code pc k op :=
  match op with
  | Invoke name =>
      at_input k RDI 0 && allocation_stack a k &&
      (String.eqb name alloc_plain ||
       (String.eqb name alloc_aligned && allocation_alignment code pc))
  | _ => false
  end.

Lemma allocation_stack_sound a w k v :
  well_placed a w -> sp w mod 16 = 8 ->
  holds_all a w k v -> allocation_stack a k = true ->
  sp w - stack_depth a <= get_reg S64 RSP v <= sp w - 8 /\
  get_reg S64 RSP v mod 16 = 0.
Proof.
  intros Layout Align (_ & Known & _) Test.
  unfold allocation_stack in Test.
  destruct (known_reg _ _) as [[r d]|] eqn:Pos; [|discriminate].
  destruct r; try discriminate. rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq in Test.
  rewrite (holds_reg _ _ _ Known _ _ Pos). unfold word_of. fold (sp w).
  pose proof (stack_extent _ _ Layout). pose proof (stack_top _ _ Layout).
  rewrite wrap_small by lia. split; [lia|].
  rewrite Z.add_mod, Align, Z.add_comm, Z.add_mod_idemp_l by lia. tauto.
Qed.

Lemma allocation_alignment_sound rt hs entry code s tick pc v :
  arrives rt hs entry code s tick pc v ->
  allocation_alignment code pc = true ->
  16 <= get_reg S64 RDX v /\ Validate.alloc_align (get_reg S64 RDX v) = true.
Proof.
  intros Here Test. destruct pc as [|pc]; [discriminate|].
  unfold allocation_alignment in Test. destruct (nth_error _ _) as [l|] eqn:At; [|discriminate].
  destruct l; try discriminate.
  destruct (audit_decode _) as [operation|] eqn:Decode; [|discriminate].
  destruct operation; try discriminate. destruct i; try discriminate.
  destruct z; try discriminate. destruct a; try discriminate. destruct d; try discriminate.
  apply andb_true_iff in Test as [Lo Valid]. apply Z.leb_le in Lo.
  destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Here At)
    as (k & u & _ & _ & Step).
  rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step.
  cbn [audit_step step] in Step. injection Step as <-.
  unfold get_reg. rewrite regs_set_reg_32. cbn [source_value].
  pose proof Valid as Size. unfold Validate.alloc_align in Size.
  rewrite !andb_true_iff, !Z.leb_le in Size.
  assert (W : wrap S32 n = n) by (apply wrap_small; change (0 <= n < 2 ^ 32); lia).
  rewrite W, W, wrap_small by (change (0 <= n < 2 ^ 64); lia). now split.
Qed.

Theorem allocation_call_sound a w rt hs entry code tick pc v k op :
  well_placed a w -> sp w mod 16 = 8 ->
  arrives rt hs entry code (initial w) tick pc v ->
  holds_all a w k v -> allocation_call a code pc k op = true ->
  exists name, op = Invoke name /\ allocation_arguments a w name v.
Proof.
  intros Layout Align Seen Known Test. destruct op; try discriminate.
  cbn [allocation_call] in Test. rewrite !andb_true_iff, orb_true_iff in Test.
  destruct Test as ((Thread & Stack) & Name).
  exists name. split; [reflexivity|]. split.
  - exact (input_matches _ _ _ _ (proj1 (proj2 Known)) Thread).
  - destruct (allocation_stack_sound _ _ _ _ Layout Align Known Stack) as [Range Aligned].
    split; [exact Range|]. split; [exact Aligned|].
    destruct Name as [Plain|Extended].
    + left. now apply String.eqb_eq.
    + right. rewrite andb_true_iff, String.eqb_eq in Extended.
      split; [exact (proj1 Extended)|].
      exact (allocation_alignment_sound _ _ _ _ _ _ _ _ Seen (proj2 Extended)).
Qed.

(** ## A call on this execution

    A result used at step [tick] must come from an earlier
    visit to the call site. We retain the actual input and
    output machines and the line in the procedure. *)

Definition allocation_occurred rt hs entry code a w tick e :=
  allocation_event a w rt e /\ allocation_result a w e /\
  exists earlier pc l, (earlier < tick)%nat /\
    arrives rt hs entry code (initial w) earlier pc (before_alloc e) /\
    nth_error code pc = Some l /\ audit_decode l = Some (Invoke (allocator e)) /\
    procedure_step rt (hs earlier pc) l (before_alloc e) = Some (Continue None,after_alloc e).

Lemma allocation_later rt hs entry code a w tick e :
  allocation_occurred rt hs entry code a w tick e ->
  allocation_occurred rt hs entry code a w (S tick) e.
Proof.
  intros (Event & Done & time & pc & l & Earlier & Rest).
  split; [exact Event|]. split; [exact Done|].
  exists time,pc,l. split; [lia|exact Rest].
Qed.
