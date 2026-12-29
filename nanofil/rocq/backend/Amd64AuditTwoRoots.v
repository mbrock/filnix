(** A caller passes two pointers to [reuse_extended]. What
    if the address in one of them points into the other
    object? Both objects can be writable. We prove that the
    procedure still needs the [[capability]] from the same
    argument as the address.

    We inspect every payload operand in the third function
    of the complete assembly file. At each visit we recover
    both input words and the exact permission established by
    their check. This includes the reload that reuses the
    first store's permission. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Validate.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64ProcedureExtended Amd64NativeHeap
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditEffect Amd64AuditPermit Amd64AuditCheck Amd64AuditSpans
  Amd64AuditControl Amd64AuditRun Amd64AuditABI Amd64AuditABIRun
  Amd64AuditExamples Amd64AuditModuleExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Which pointer does the instruction use?

    The procedure stores a constant through its first
    pointer and then reads it back through that pointer.
    It writes the resulting value through its second
    pointer. Each transfer uses ten bytes. *)

Inductive long_site := SourceStore | SourceReload | TargetStore.

Definition long_pc site :=
  match site with SourceStore => 358 | SourceReload => 360 | TargetStore => 378 end%nat.

Definition address_arg site :=
  match site with SourceStore | SourceReload => RDX | TargetStore => R8 end.

Definition lower_arg site :=
  match site with SourceStore | SourceReload => RCX | TargetStore => R9 end.

Definition long_line site :=
  ins (match site with SourceReload => "fld" | _ => "fstp" end) "t" [mem 0 "rax"].

Lemma long_instruction site :
  nth_error extended_lines (long_pc site) = Some (long_line site).
Proof. destruct site; vm_compute; reflexivity. Qed.

(** The emitted piece also contains a separate entry that
    loads arguments from a buffer. We keep only the lines
    that have a row in the table for the typed entry. *)
Local Definition third_context := named_context "reuse_extended".
Local Definition third_transfer := abi_transfer reuse_bounds extended_lines third_context.
Local Definition third_rows :=
  infer_table 2 extended_lines (extended_entry true) starts weaker third_transfer common.

Local Lemma third_checked :
  check_control extended_lines (extended_entry true) starts weaker third_transfer third_rows = true.
Proof. vm_compute. reflexivity. Qed.

Local Definition occupied pc :=
  match nth_error third_rows pc with Some (Some _) => true | _ => false end.

Local Definition is_payload pc :=
  occupied pc &&
  match nth_error extended_lines pc with
  | Some l =>
      match audit_decode l with
      | Some op =>
          match touches op with
          | Operand a _ _ => match area_of a with Payload => true | _ => false end
          | _ => false
          end
      | None => false
      end
  | None => false
  end.

Local Lemma all_payloads :
  filter is_payload (seq 323 167) = map long_pc [SourceStore;SourceReload;TargetStore].
Proof. vm_compute. reflexivity. Qed.

Local Lemma occupied_at rt hs s tick pc v :
  arrives rt hs (extended_entry true) extended_lines s tick pc v -> occupied pc = true.
Proof.
  intro Visit.
  assert (Edges : transfer_preserves rt hs (extended_entry true) extended_lines s
    third_transfer (fun _ _ => True)) by (unfold transfer_preserves; intros; exact I).
  destruct (control_sound rt hs (extended_entry true) extended_lines s starts weaker
    third_transfer third_rows (fun _ _ => True) third_checked I (fun _ _ _ _ _ => I)
    Edges _ _ _ Visit) as (k & Slot & _).
  unfold occupied. now rewrite Slot.
Qed.

Lemma payload_site rt hs s tick pc v l op addr width need :
  arrives rt hs (extended_entry true) extended_lines s tick pc v ->
  nth_error extended_lines pc = Some l -> audit_decode l = Some op ->
  touches op = Operand addr width need -> area_of addr = Payload ->
  exists site, pc = long_pc site.
Proof.
  intros Visit At Decode Touch Area.
  destruct third_procedure as (_ & _ & Inside & _).
  assert (Member : In pc (filter is_payload (seq 323 167))).
  { apply (proj2 (filter_In is_payload pc _)). split.
    - apply (proj2 (in_seq _ _ _)). specialize (Inside _ _ _ _ _ _ Visit). lia.
    - unfold is_payload. now rewrite (occupied_at _ _ _ _ _ _ Visit), At, Decode, Touch, Area. }
  rewrite all_payloads in Member. apply in_map_iff in Member as (site & <- & _).
  now exists site.
Qed.

(** ## Recovering both words

    We compute the table over the combined output. The
    table gives the origin of the accumulator and of the
    lower word in RCX. We ask for a write permission from
    that same pair even at the intervening read. *)

Local Definition uses_pair site k :=
  has_origin (Origin (address_arg site) 0) (known_reg (words k) RAX) &&
  has_origin (Origin (lower_arg site) 0) (known_reg (words k) RCX) &&
  knows (claims k) (Span (lower_arg site) (Origin (address_arg site) 0) 10 Write 8).

Local Lemma pair_found site :
  match nth_error third_rows (long_pc site) with
  | Some (Some pre) =>
      uses_pair site (learn reuse_bounds extended_lines (long_pc site) third_context pre)
  | _ => false
  end = true.
Proof. destruct site; vm_compute; reflexivity. Qed.

Local Opaque extended_lines third_rows.

Local Lemma pair_known site w rt hs tick v :
  well_placed reuse_bounds w -> poll_contract reuse_bounds w rt ->
  arrives rt hs (extended_entry true) extended_lines (initial w) tick (long_pc site) v ->
  exists k, holds_all reuse_bounds w k v /\ uses_pair site k = true.
Proof.
  intros Layout Contract Visit.
  pose proof (with_saves_preserves _ _ _ _ _ _ _ Layout
    (edge_safe reuse_bounds w rt hs (extended_entry true) extended_lines third_context
      Layout Contract)) as Edges.
  destruct (control_sound rt hs (extended_entry true) extended_lines (initial w) starts
    weaker third_transfer third_rows (holds_all reuse_bounds w) third_checked
    (starts_sound _ _) (weaker_sound _ _) Edges _ _ _ Visit)
    as (pre & Slot & Known & _).
  exists (learn reuse_bounds extended_lines (long_pc site) third_context pre). split.
  - exact (learn_sound _ _ _ _ _ _ _ _ _ _ _ Layout Visit Known).
  - pose proof (pair_found site) as Pair. now rewrite Slot in Pair.
Qed.

Theorem argument_pair site w rt hs tick v :
  well_placed reuse_bounds w -> poll_contract reuse_bounds w rt ->
  arrives rt hs (extended_entry true) extended_lines (initial w) tick (long_pc site) v ->
  get_reg S64 RAX v = get_reg S64 (address_arg site) (initial w) /\
  get_reg S64 RCX v = root_word w (lower_arg site) /\
  forall need, access_res (objects w) (get_reg S64 (address_arg site) (initial w))
    (authority w (lower_arg site)) 10 need 8 = Some ok.
Proof.
  intros Layout Contract Visit.
  destruct (pair_known _ _ _ _ _ _ Layout Contract Visit)
    as (k & (_ & Regs & _ & Claims) & Pair).
  unfold uses_pair in Pair. rewrite !andb_true_iff, !has_origin_eq, knows_spec in Pair.
  destruct Pair as ((Address & Lower) & SpanKnown).
  split; [rewrite (holds_reg _ _ _ Regs _ _ Address); apply input_word|].
  split; [rewrite (holds_reg _ _ _ Regs _ _ Lower); apply input_word|].
  apply Forall_forall with (x := Span (lower_arg site) (Origin (address_arg site) 0) 10 Write 8)
    in Claims; [|exact SpanKnown].
  destruct Claims as (Root & _ & _ & _ & WriteOk). cbn [claim_root] in Root.
  rewrite input_word in WriteOk.
  rewrite (payload_grant _ _ _ _ _ _ Layout Root WriteOk) in WriteOk |- *.
  intro need. exact WriteOk.
Qed.

(** ## A pointer into a different object

    A successful access through one root lies inside its
    own object. Object separation excludes every byte of
    every other object, including objects that the caller
    could write through another argument. *)

Theorem other_object_unreachable site w rt hs tick v other obj :
  well_placed reuse_bounds w -> poll_contract reuse_bounds w rt ->
  object_region other (m_regions (objects w)) = Some obj ->
  root_id w (lower_arg site) <> other ->
  addr other <= get_reg S64 (address_arg site) (initial w) < r_end obj ->
  ~ arrives rt hs (extended_entry true) extended_lines (initial w) tick (long_pc site) v.
Proof.
  intros Layout Contract Other Different Inside Visit.
  destruct (argument_pair _ _ _ _ _ _ Layout Contract Visit) as (_ & _ & Permit).
  specialize (Permit Write).
  assert (Root : In (lower_arg site) (root_registers reuse_bounds)).
  { destruct site; cbn [reuse_bounds root_registers lower_arg In]; auto. }
  rewrite (payload_grant _ _ _ _ _ _ Layout Root Permit) in Permit.
  unfold access_res, cap_access_res in Permit.
  destruct (object_region (root_id w (lower_arg site)) _) as [reg|] eqn:Here; [|discriminate].
  destruct (_ && _) eqn:Bounds; [|discriminate].
  rewrite andb_true_iff, !Z.leb_le in Bounds.
  destruct (objects_apart _ _ Layout _ _ _ _ Here Other Different); lia.
Qed.

Corollary cannot_borrow site w rt hs tick v other :
  well_placed reuse_bounds w -> poll_contract reuse_bounds w rt ->
  In other (root_registers reuse_bounds) ->
  root_word w (lower_arg site) <> root_word w other ->
  access_res (objects w) (get_reg S64 (address_arg site) (initial w))
    (authority w other) 10 Write 8 = Some ok ->
  ~ arrives rt hs (extended_entry true) extended_lines (initial w) tick (long_pc site) v.
Proof.
  intros Layout Contract Root Different Pass.
  rewrite (payload_grant _ _ _ _ _ _ Layout Root Pass) in Pass.
  unfold access_res, cap_access_res in Pass.
  destruct (object_region (root_id w other) _) as [reg|] eqn:Found; [|discriminate].
  destruct (_ && _) eqn:Bounds; [|discriminate].
  rewrite andb_true_iff, !Z.leb_le in Bounds.
  assert (InRoot : In (lower_arg site) (root_registers reuse_bounds)) by (destruct site; cbn [reuse_bounds root_registers lower_arg In]; auto).
  rewrite <- (root_address _ _ _ Layout InRoot), <- (root_address _ _ _ Layout Root) in Different.
  assert (Diff : root_id w (lower_arg site) <> root_id w other) by congruence.
  apply (other_object_unreachable _ _ _ _ _ _ _ _ Layout Contract Found Diff). lia.
Qed.
