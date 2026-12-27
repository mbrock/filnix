(** We start at one visit to a memory operand in the trace
    of a compiled procedure. The operand can read, write or
    exchange an integer. We compute its address from the
    machine state just before that instruction.

    We then work back through the [[raw-access|raw access]]
    to the guard on this visit. A store may have loaded a
    spilled value since the guard. An exchange may have moved
    the address into another register. Neither change can
    redirect the access to different bytes. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Access Amd64Guarded Amd64Procedure
  Amd64ProcedureFlow Amd64ProcedureLoop Amd64LoopPredecessor
  Amd64LoopGuard Amd64RawLoad Amd64RawStore Amd64CmpXchg
  Amd64LoopOperand Amd64LoopOperandStep.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The size and rights of the operand

    The result of a narrow load can occupy a whole register.
    The operand's source type determines how many bytes the
    guard must cover. A [[cas]] needs write permission even
    when the comparison fails. *)

Definition integer_kind ac :=
  match ac with
  | ALoad _ _ t _ _ => Some (Validate.XLoad t, Read)
  | AStore w _ _ _ => Some (Validate.XWidth w, Write)
  | ACas _ _ t _ _ _ _ => Some (Validate.XCas t, Write)
  | _ => None
  end.

Lemma selected_kind i q place ac x off need z :
  Fuse.proven_access Fuse.Heap i q place = Some ac ->
  Validate.raw_access i = Some (q,x,off,need) ->
  integer_payload ac = Some z ->
  integer_kind ac = Some (x,need).
Proof.
  unfold Fuse.proven_access.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t; try discriminate
  end; intros Found Raw Width; injection Found as <-; try discriminate;
    injection Raw as _ <- _ <-; reflexivity.
Qed.

Lemma payload_width ac x need z :
  integer_kind ac = Some (x,need) -> integer_payload ac = Some z ->
  fst (Validate.access_size_align x) = Z.of_nat (size_bytes z).
Proof.
  destruct ac as [d k t off p|w off v p| | | |d k t off p e n]; try discriminate.
  - intros Kind Width. injection Kind as <- <-.
    destruct t as [| | | |[]], k; try discriminate; injection Width as <-; reflexivity.
  - intros Kind Width. injection Kind as <- <-.
    destruct w; try discriminate; injection Width as <-; reflexivity.
  - intros Kind Width. injection Kind as <- <-.
    destruct t as [| |[]], k; try discriminate; injection Width as <-; reflexivity.
Qed.

(** ## The instruction at the payload address

    We count the moves before the memory operation. The
    trace counts executed instructions, and the assembly
    counts lines. These counts agree on the moves because
    there are no labels among them. *)

Lemma payload_at code pre rc b index ac post z :
  integer_payload ac = Some z ->
  code = pre ++ rraw_access rc b index ac ++ post ->
  exists op suffix args,
    nth_error code (List.length pre + payload_offset rc ac) = Some (Ins op suffix args) /\
    decoded_payload (Ins op suffix args) = Some (z, mkAddress (payload_register ac) 0).
Proof.
  intros Width ->.
  destruct (payload_layout rc b index ac z Width)
    as (moves & op & suffix & args & rest & Body & Count & Path & Decoded).
  exists op,suffix,args. split; [|exact Decoded].
  rewrite Body, <- Count, <- app_assoc, app_assoc, <- List.length_app.
  rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Lemma payload_event fuel rt hs entry code s why t tr rc b index ac z pre post n out :
  let pc := List.length pre + payload_offset rc ac in
  let k := n - payload_offset rc ac in
  let addr := mkAddress (payload_register ac) 0 in
  integer_payload ac = Some z ->
  code = pre ++ rraw_access rc b index ac ++ post ->
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  nth_error tr n = Some (Z.of_nat pc,out) ->
  n = k + payload_offset rc ac /\
  (exists first, nth_error tr k = Some (Z.of_nat (List.length pre),first)) /\
  effective_address addr (at_event s tr n) = get_reg S64 RAX (at_event s tr k) /\
  exists op suffix args action,
    nth_error code pc = Some (Ins op suffix args) /\
    decoded_payload (Ins op suffix args) = Some (z,addr) /\
    procedure_step rt (hs n pc) (Ins op suffix args) (at_event s tr n) = Some (action,out).
Proof.
  intros pc k addr Width Code Run Event.
  destruct (loop_operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Width Code Run Event)
    as (j & first & Count & Start & Address).
  assert (Index : k = j) by (unfold k; lia). rewrite Index.
  split; [exact Count|]. split; [exists first; exact Start|]. split.
  - unfold effective_address, at_event, addr. cbn [address_base address_displacement].
    rewrite Z.add_0_r, Address. apply wrap_small, get_reg_range.
  - destruct (payload_at _ _ _ _ _ _ _ _ Width Code) as (op & suffix & args & Line & Decoded).
    destruct (loop_event_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Event Line) as [action Step].
    exists op,suffix,args,action. exact (conj Line (conj Decoded Step)).
Qed.

(** ## Permission for the executed operand

    The event identifies the instruction that actually touches
    the object. Its position determines two earlier states on
    the same visit, one at the guard and one at the first
    instruction of the raw sequence. We take the [[capability]]
    at the guard and use it to authorize the decoded operand. *)

Definition operand_tick n rc ac := n - payload_offset rc ac.

Definition checked_operand code pc rt h u out m a c z need align :=
  exists op suffix args addr action,
    nth_error code pc = Some (Ins op suffix args) /\
    decoded_payload (Ins op suffix args) = Some (z,addr) /\
    procedure_step rt h (Ins op suffix args) u = Some (action,out) /\
    accessible z (effective_address addr u) u = true /\
    effective_address addr u = a /\
    access_res m (effective_address addr u) c (Z.of_nat (size_bytes z)) need align = Some ok.

Theorem guarded_operand fuel rt hs entry code s why t tr rc b index ac z pre post n out
    side size rights al failure m a base c x need :
  let prefix := guard_lines (rc_cx rc) side size rights al in
  let body := rraw_access rc b index ac in
  let first := List.length pre + List.length prefix in
  let pc := first + payload_offset rc ac in
  let k := operand_tick n rc ac in
  let begin := guard_start k prefix in
  integer_payload ac = Some z -> integer_kind ac = Some (x,need) ->
  code = pre ++ prefix ++ body ++ post ->
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  nth_error tr n = Some (Z.of_nat pc,out) ->
  guarded rt (flags_from hs begin (List.length pre)) (at_event s tr begin) prefix body
    failure m a base c size rights al x need ->
  n = begin + List.length prefix + payload_offset rc ac /\
  access_res m a c size rights al = Some ok /\
  checked_operand code pc rt (hs n pc) (at_event s tr n) out m a c z need
    (snd (Validate.access_size_align x)).
Proof.
  intros prefix body first pc k begin Width Kind Code Run Event Guard.
  assert (Cut : code = (pre ++ prefix) ++ body ++ post) by now rewrite <- app_assoc.
  assert (At : nth_error tr n = Some
      (Z.of_nat (List.length (pre ++ prefix) + payload_offset rc ac),out))
    by (rewrite List.length_app; exact Event).
  destruct (payload_event fuel rt hs entry code s why t tr rc b index ac z
    (pre ++ prefix) post n out Width Cut Run At)
    as (Count & (start & First) & Address & (op & suffix & args & action & Line & Decoded & Step)).
  rewrite List.length_app in First, Line, Step.
  rewrite Code in Run.
  destruct (visit_authorized fuel rt hs entry pre (rc_cx rc) side size rights al body post
    s why t tr k start failure m a base c x need Run First Guard)
    as (Length & _ & Pass & A & B & Bytes & Permission).
  split.
  - unfold begin, guard_start, k, operand_tick in *. fold prefix in Length. lia.
  - split; [exact Pass|].
    exists op,suffix,args,(mkAddress (payload_register ac) 0),action.
    split; [exact Line|]. split; [exact Decoded|]. split; [exact Step|].
    split; [eapply decoded_payload_accessible; eassumption|].
    fold k in Address. rewrite Address. split; [exact A|].
    rewrite <- (payload_width _ _ _ _ Kind Width).
    unfold authorized in Permission.
    destruct (Validate.access_size_align x). exact Permission.
Qed.
