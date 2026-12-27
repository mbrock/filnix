(** On each visit to a pointer load, the machine can attempt
    a header read, a shadow entry read, a boxed [[lower]] read
    and the main address read. We recover the exact operand
    for each attempt, even if an unmapped byte stops the
    machine before it records a trace event.

    The [[check]] covers the address in the object. A separate
    argument about the runtime must justify the addresses in
    the [[aux|shadow array]] and any [[box]] it refers to. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Procedure Amd64LoopGuard Amd64LoopAttempt
  Amd64LoopPointerEntry Amd64LoopPointerLoad Amd64NativePolicy Amd64NativeOperand
  Amd64NativeCompilation Amd64NativeTransfer Amd64PointerReadAttemptState
  Amd64PointerReadAttemptEntry.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## An attempted read

    The machine uses the same address, lower bound and byte
    map throughout the lookup. We identify each operand from
    those original inputs. On arrival at the address read we
    also know the lower bound that the lookup returned. *)

Definition read_path part w v :=
  match part with
  | HeaderPart => True
  | ArrayPart => has_array w
  | BoxPart => has_box w
  | AddressPart => resolved w v
  end.

Definition read_entry code entry first part :=
  part = AddressPart -> single_entry code entry first (first+16) = true.

Lemma part_arrival rt hs entry code s first cx b index part n v :
  placed_at code first (read_region cx b index) ->
  read_entry code entry first part ->
  arrives rt hs entry code s n (first + read_offset part) v ->
  exists k w,
    k <= n /\ arrives rt hs entry code s k first w /\
    load_input v = load_input w /\ read_path part w v /\
    read_operand part v = read_target part w.
Proof.
  intros Here Entry Seen.
  assert (Safe : exists limit, read_offset part < limit /\ limit <= 16 /\
      single_entry code entry first (first+limit) = true).
  { destruct part.
    4: { exists 16. split; [cbn; lia|]. split; [lia|now apply Entry]. }
    all: exists 11; split; [cbn; lia|]; split; [lia|];
      exact (metadata_entry _ _ _ _ _ _ Here). }
  destruct Safe as (limit & Bounds & Size & Check).
  destruct (read_arrival _ _ _ _ _ _ _ _ _ _ _ _ _ Here Size Check Seen ltac:(lia))
    as (k & w & Earlier & Start & Input & Stage).
  rewrite Nat.add_comm, Nat.add_sub in Stage.
  exists k,w. split; [exact Earlier|]. split; [exact Start|]. split; [exact Input|].
  split; [|exact (read_operand_exact _ _ _ Input Stage)].
  destruct part; cbn [read_offset read_stage] in Stage; [exact I|exact (proj1 Stage)|
    exact (proj1 Stage)|exact Stage].
Qed.

Definition examined_read rt hs entry code s first side part n v :=
  let pos := first + read_offset part in
  let l := read_instruction part in
  nth_error code pos = Some l /\
  exists k w,
    k <= n /\ arrives rt hs entry code s k first w /\
    native_policy w side 8 Read 8 /\
    load_input v = load_input w /\
    read_path part w v /\ read_operand part v = read_target part w /\
    procedure_step rt (hs n pos) l v = pointer_word_step part v (read_target part w) /\
    (part = AddressPart -> side = None ->
      full_transfer rt (hs n pos) l w v S64 (mkAddress RAX 0) Read 8).

Lemma checked_read rt hs entry code s first side cx b index part n v :
  placed_at code first (read_region cx b index) ->
  tested_entry rt hs entry code s first side Validate.XPtr Read ->
  read_entry code entry first part ->
  arrives rt hs entry code s n (first + read_offset part) v ->
  examined_read rt hs entry code s first side part n v.
Proof.
  intros Here Tested Safe Seen.
  destruct (part_arrival _ _ _ _ _ _ _ _ _ _ _ _ Here Safe Seen)
    as (k & w & Earlier & Start & Input & Path & Address).
  pose proof (Tested _ _ Start) as Tests.
  split; [apply Here; destruct part; reflexivity|]. exists k,w.
  split; [exact Earlier|]. split; [exact Start|]. split; [exact Tests|].
  split; [exact Input|]. split; [exact Path|]. split; [exact Address|]. split.
  - now rewrite read_instruction_step, Address.
  - intros -> ->. unfold load_input in Input. injection Input as Addr Base Bytes Map.
    apply full_transfer_decoded;
      [reflexivity|intros; reflexivity| |exact Bytes|exact Map|exact Tests].
    unfold effective_address. cbn [address_base address_displacement].
    rewrite Z.add_0_r, wrap_small by apply get_reg_range. exact Addr.
Qed.

(** ## The two emitters

    The register allocator and the stack emitter use the same
    lookup and address read. They can differ in where they
    save the two words after the address load succeeds. *)

Definition tested_pointer_reads rt hs entry code s first side ac :=
  forall d off place,
    ac = ALoadPointer d off load_effects place ->
    forall part n v,
      read_entry code entry first part ->
      arrives rt hs entry code s n (first + read_offset part) v ->
      examined_read rt hs entry code s first side part n v.

Lemma pointer_read_kind raw q v d off place x need :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) =
    Some (ALoadPointer d off load_effects place) ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  x = Validate.XPtr /\ need = Read.
Proof.
  unfold Fuse.proven_access.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t; try discriminate
  end; intros Found Raw; try discriminate Found; now injection Raw as _ <- _ <-.
Qed.

Lemma region_prefix code first cx b index rest :
  placed_at code first (read_region cx b index ++ rest) ->
  placed_at code first (read_region cx b index).
Proof.
  intros Here i l Line. apply Here.
  rewrite nth_error_app1; [exact Line|]. apply nth_error_Some. now rewrite Line.
Qed.

Theorem pointer_read_attempts rt hs entry code s first side x need rc b index ac raw q v :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  placed_at code first (rraw_access rc b index ac) ->
  tested_entry rt hs entry code s first side x need ->
  tested_pointer_reads rt hs entry code s first side ac.
Proof.
  intros Selected Raw Body Entry d off place -> part n u Safe Seen.
  destruct (pointer_read_kind _ _ _ _ _ _ _ _ Selected Raw) as [-> ->].
  eapply checked_read; [|exact Entry|exact Safe|exact Seen].
  exact (region_prefix code first (rc_cx rc) b index
    (ins "mov" "q" [reg "rsi"; reg "rcx"] :: rflight_store rc d) Body).
Qed.

Theorem stack_pointer_read_attempts rt hs entry code s first side x need cx b index ac raw q v :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  placed_at code first (EmitInst.raw_access cx b index ac) ->
  tested_entry rt hs entry code s first side x need ->
  tested_pointer_reads rt hs entry code s first side ac.
Proof.
  intros Selected Raw Body Entry d off place -> part n u Safe Seen.
  destruct (pointer_read_kind _ _ _ _ _ _ _ _ Selected Raw) as [-> ->].
  eapply checked_read; [|exact Entry|exact Safe|exact Seen].
  exact (region_prefix code first cx b index
    (ins "mov" "q" [reg "rsi"; reg "rcx"] :: flight_store cx d) Body).
Qed.
