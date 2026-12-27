(** Nanofil transfers a long double through the x87 stack.
    The emitted [fldt] and [fstpt] instructions each touch
    ten bytes. We prove which bytes they access and how a
    load and store carry all eighty bits through the stack.

    This model describes ordinary transfers. It omits
    floating-point arithmetic, exceptional results and the
    hardware tag word. An invalid stack depth or unmapped
    operand stops the modeled execution. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Decoding a transfer

    The decoder checks the base register and displacement
    before computing the address. Both directions use the
    same mapping test. Every byte must be accessible. *)

Lemma x87_step rt h (write : bool) d b s :
  procedure_step rt h (ins (if write then "fstp" else "fld") "t" [mem d b]) s =
  match x87_move write (LInt d) b s with
  | Some t => Some (Continue None,t)
  | None => None
  end.
Proof.
  destruct write; cbn [procedure_step ins mem]; unfold flow_step, check_step, extra_step, ins, mem;
    change (decode_line _) with (@None instr); destruct (x87_move _ _ _ _); reflexivity.
Qed.

Lemma x87_mapped_spec p s :
  x87_mapped p s = true <-> forall i, 0 <= i < 10 -> mapped s (p+i) = true.
Proof. exact (all_mapped_spec 10 (mapped s) p). Qed.

Lemma x87_unmapped rt h (write : bool) d b addr s :
  memory_operand (mem d b) = Some addr ->
  x87_mapped (effective_address addr s) s = false ->
  procedure_step rt h (ins (if write then "fstp" else "fld") "t" [mem d b]) s = None.
Proof.
  intros Decode Fault. rewrite x87_step. unfold x87_move, x87_transfer.
  unfold mem in Decode. now rewrite Decode, Fault.
Qed.

Lemma x87_bad_address rt h (write : bool) d b s :
  memory_operand (mem d b) = None ->
  procedure_step rt h (ins (if write then "fstp" else "fld") "t" [mem d b]) s = None.
Proof.
  intro Decode. rewrite x87_step. unfold x87_move.
  unfold mem in Decode. now rewrite Decode.
Qed.

(** ## The value on the stack

    A load pushes the little-endian word. A store writes
    the current top word and pops it. The complete result
    state also specifies the unchanged registers and flags. *)

Local Lemma continued v action t :
  Some (Continue None,v) = Some (action,t) <-> action = Continue None /\ t = (v : machine).
Proof. split; [intro Step; injection Step as <- <-; split; reflexivity|intros [-> ->]; reflexivity]. Qed.

Lemma fldt_ok rt h d b addr s action t :
  memory_operand (mem d b) = Some addr ->
  let p := effective_address addr s in
  procedure_step rt h (ins "fld" "t" [mem d b]) s = Some (action,t) <->
  x87_mapped p s = true /\ x87_room (x87 s) = true /\
  action = Continue None /\
  t = set_x87 (read_bytes 10 (bytes s) p :: x87 s) s.
Proof.
  intros Decode p. rewrite (x87_step rt h false d b s).
  unfold x87_move, x87_transfer. unfold mem in Decode. rewrite Decode. fold p.
  destruct (x87_mapped p s); [|split; [discriminate|intros [H _]; discriminate]].
  destruct (x87_room (x87 s)); [|split; [discriminate|intros (_ & H & _); discriminate]].
  split.
  - intro Step. split; [reflexivity|]. split; [reflexivity|]. now apply continued.
  - intros (_ & _ & Same). now apply continued.
Qed.

Lemma fstpt_ok rt h d b addr s action t :
  memory_operand (mem d b) = Some addr ->
  let p := effective_address addr s in
  procedure_step rt h (ins "fstp" "t" [mem d b]) s = Some (action,t) <->
  x87_mapped p s = true /\ action = Continue None /\
  exists word tail, x87 s = word :: tail /\ x87_room tail = true /\
    t = set_x87 tail (set_bytes (write_bytes 10 (bytes s) p word) s).
Proof.
  intros Decode p. rewrite (x87_step rt h true d b s).
  unfold x87_move, x87_transfer. unfold mem in Decode. rewrite Decode. fold p.
  destruct (x87_mapped p s); [|split; [discriminate|intros [H _]; discriminate]].
  destruct (x87 s) as [|word tail].
  - split; [discriminate|intros (_ & _ & w & rest & H & _); discriminate].
  - split.
    + destruct (x87_room tail) eqn:Room; [|discriminate].
      intro Step. injection Step as <- <-. split; [reflexivity|]. split; [reflexivity|].
      exists word,tail. exact (conj eq_refl (conj Room eq_refl)).
    + intros (_ & -> & w & rest & Values & Room & ->).
      injection Values as <- <-. now rewrite Room.
Qed.

(** ## Capacity and depth

    The stack holds at most eight words. We prove that both
    transfers preserve this bound and the width of every word.
    An empty stack cannot supply a value for a store. *)

Definition x87_valid stack :=
  (List.length stack <= 8)%nat /\ Forall (fun word => 0 <= word < 2 ^ 80) stack.

Lemma x87_valid_empty r f b m : x87_valid (x87 (mkMachine r f b m)).
Proof. split; [cbn; lia|constructor]. Qed.

Lemma fldt_full rt h d b s :
  (8 <= List.length (x87 s))%nat ->
  procedure_step rt h (ins "fld" "t" [mem d b]) s = None.
Proof.
  intro Full. rewrite (x87_step rt h false d b s). unfold x87_move, x87_transfer.
  destruct (memory_operand _) as [addr|]; [|reflexivity].
  unfold x87_room. rewrite (proj2 (Nat.ltb_ge _ _) Full).
  destruct (x87_mapped _ _); reflexivity.
Qed.

Lemma fstpt_empty rt h d b s :
  x87 s = [] ->
  procedure_step rt h (ins "fstp" "t" [mem d b]) s = None.
Proof.
  intro Empty. rewrite (x87_step rt h true d b s). unfold x87_move, x87_transfer.
  destruct (memory_operand _) as [addr|]; [|reflexivity].
  rewrite Empty. destruct (x87_mapped _ _); reflexivity.
Qed.

Local Lemma stack_push_valid word stack :
  x87_room stack = true -> 0 <= word < 2 ^ 80 ->
  x87_valid stack -> x87_valid (word :: stack).
Proof.
  unfold x87_room. rewrite Nat.ltb_lt. intros Room Range [_ Tail].
  split; [cbn [List.length]; lia|constructor; assumption].
Qed.

Local Lemma transfer_result s t :
  Some s = Some t -> x87_valid (x87 s) -> x87_valid (x87 t).
Proof. intro Same. now injection Same as <-. Qed.

Lemma x87_transfer_valid write p s t :
  x87_transfer write p s = Some t ->
  x87_valid (x87 s) -> x87_valid (x87 t).
Proof.
  unfold x87_transfer. destruct (x87_mapped _ _); [|discriminate].
  destruct write.
  - destruct (x87 s) as [|word tail]; [discriminate|].
    destruct (x87_room tail) eqn:Room; [|discriminate].
    intros Move [_ Valid]. apply (transfer_result _ _ Move).
    split; [unfold x87_room in Room; apply Nat.ltb_lt in Room; cbn [x87 set_x87]; lia|].
    now apply Forall_cons_iff in Valid as [_ Rest].
  - destruct (x87_room (x87 s)) eqn:Room; [|discriminate].
    intros Move Valid. apply (transfer_result _ _ Move).
    exact (stack_push_valid _ _ Room (read_bytes_range 10 (bytes s) p) Valid).
Qed.

Lemma x87_step_valid rt h (write : bool) d b s action t :
  procedure_step rt h (ins (if write then "fstp" else "fld") "t" [mem d b]) s =
    Some (action,t) ->
  x87_valid (x87 s) -> x87_valid (x87 t).
Proof.
  rewrite x87_step. unfold x87_move.
  destruct (memory_operand _) as [addr|]; [|discriminate].
  destruct (x87_transfer _ _ _) as [u|] eqn:Step; [|discriminate].
  intro Result. injection Result as _ <-. exact (x87_transfer_valid _ _ _ _ Step).
Qed.

(** Even for an arbitrary starting state, a successful transfer
    leaves a stack whose depth fits the machine. *)
Lemma x87_transfer_depth write p s t :
  x87_transfer write p s = Some t ->
  (List.length (x87 s) <= 8 /\ List.length (x87 t) <= 8)%nat.
Proof.
  unfold x87_transfer. destruct (x87_mapped _ _); [|discriminate].
  destruct write.
  - destruct (x87 s) as [|word tail]; [discriminate|].
    destruct (x87_room tail) eqn:Room; [|discriminate].
    intro Move. injection Move as <-. unfold x87_room in Room.
    apply Nat.ltb_lt in Room. cbn [x87 set_x87 List.length]. lia.
  - destruct (x87_room (x87 s)) eqn:Room; [|discriminate].
    generalize (read_bytes 10 (bytes s) p) as word. intros word Move.
    injection Move as <-. unfold x87_room in Room.
    apply Nat.ltb_lt in Room. cbn [x87 set_x87 List.length]. lia.
Qed.

(** ## The memory footprint

    Only a store can change memory. It writes the low eighty
    bits of the popped word and leaves every other byte intact.
    Both transfers preserve the register file, flags and mapping. *)

Lemma fldt_frame rt h d b addr s action t :
  memory_operand (mem d b) = Some addr ->
  procedure_step rt h (ins "fld" "t" [mem d b]) s = Some (action,t) ->
  let p := effective_address addr s in
  regs t = regs s /\ flags t = flags s /\ mapped t = mapped s /\ bytes t = bytes s /\
  x87 t = read_bytes 10 (bytes s) p :: x87 s.
Proof.
  intros Decode Step p. apply (fldt_ok _ _ _ _ _ _ _ _ Decode) in Step.
  destruct Step as (_ & _ & _ & ->). repeat split.
Qed.

Lemma fstpt_frame rt h d b addr s action t :
  memory_operand (mem d b) = Some addr ->
  procedure_step rt h (ins "fstp" "t" [mem d b]) s = Some (action,t) ->
  let p := effective_address addr s in
  regs t = regs s /\ flags t = flags s /\ mapped t = mapped s /\
  (forall a, a < p \/ p+10 <= a -> bytes t a = bytes s a) /\
  exists word, x87 s = word :: x87 t /\
    bytes t = write_bytes 10 (bytes s) p word /\
    read_bytes 10 (bytes t) p = word mod 2 ^ 80.
Proof.
  intros Decode Step p.
  destruct (proj1 (fstpt_ok _ _ _ _ _ _ _ _ Decode) Step)
    as (_ & _ & word & tail & Stack & _ & ->).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - intros a Away. exact (write_bytes_outside 10 _ _ _ _ Away).
  - exists word. split; [exact Stack|]. split; [reflexivity|].
    exact (read_write_bytes_same 10 (bytes s) p word).
Qed.

(** ## Moving a long double

    The destination may overlap the source. The store uses
    the word just read, and the final machine differs from
    the original only in the ten destination bytes. *)

Lemma x87_copy rt h h' d b e c src dst s :
  memory_operand (mem d b) = Some src ->
  memory_operand (mem e c) = Some dst ->
  let p := effective_address src s in
  let q := effective_address dst s in
  x87_room (x87 s) = true ->
  x87_mapped p s = true -> x87_mapped q s = true ->
  exists t, procedure_step rt h (ins "fld" "t" [mem d b]) s = Some (Continue None,t) /\
    procedure_step rt h' (ins "fstp" "t" [mem e c]) t =
      Some (Continue None,set_bytes (write_bytes 10 (bytes s) q (read_bytes 10 (bytes s) p)) s).
Proof.
  intros Load Store p q Room Read Write.
  set (word := read_bytes 10 (bytes s) p).
  exists (set_x87 (word :: x87 s) s). split.
  - apply (proj2 (fldt_ok _ _ _ _ _ _ _ _ Load)).
    exact (conj Read (conj Room (conj eq_refl eq_refl))).
  - apply (proj2 (fstpt_ok _ _ _ _ _ _ _ _ Store)).
    split; [exact Write|]. split; [reflexivity|].
    exists word,(x87 s). exact (conj eq_refl (conj Room eq_refl)).
Qed.

Lemma x87_copy_value b p q :
  read_bytes 10 (write_bytes 10 b q (read_bytes 10 b p)) q = read_bytes 10 b p.
Proof.
  transitivity (read_bytes 10 b p mod 2 ^ 80).
  - exact (read_write_bytes_same 10 b q (read_bytes 10 b p)).
  - apply Z.mod_small. exact (read_bytes_range 10 b p).
Qed.

(** ## Two ten-byte windows

    The examples map exactly the source and destination bytes.
    A negative displacement selects the destination. The source
    has a high bit set in its last byte, so a transfer of just
    eight bytes would lose part of the word. *)

Local Definition specimen := 2 ^ 79 + 2 ^ 63 + 13.

Local Definition windows hole :=
  mkMachine (fun r => match r with RAX => 1021 | RBP => 2064 | _ => 0 end)
    (fun _ => false)
    (write_bytes 10 (fun _ => 255) 1024 specimen)
    (fun p => (((1024 <=? p) && (p <? 1034)) || ((2048 <=? p) && (p <? 2058))) &&
              negb (p =? hole)).

Local Definition push_word :=
  procedure_step no_helpers (fun _ => false) (ins "fld" "t" [mem 3 "rax"]).
Local Definition pop_word :=
  procedure_step no_helpers (fun _ => false) (ins "fstp" "t" [mem (-16) "rbp"]).

Example x87_both_windows :
  match push_word (set_x87 [71] (windows 0)) with
  | Some (Continue None,t) =>
      x87 t = [specimen;71] /\
      match pop_word t with
      | Some (Continue None,u) =>
          x87 u = [71] /\ read_bytes 10 (bytes u) 2048 = specimen /\
          bytes u 2047 = 255 /\ bytes u 2058 = 255
      | _ => False
      end
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

Example x87_missing_last_byte :
  push_word (windows 1033) = None /\
  pop_word (set_x87 [specimen] (windows 2057)) = None.
Proof. vm_compute. split; reflexivity. Qed.

Example x87_depth_limits :
  push_word (set_x87 (repeat specimen 8) (windows 0)) = None /\
  pop_word (windows 0) = None /\
  pop_word (set_x87 (repeat specimen 9) (windows 0)) = None.
Proof. vm_compute. repeat split. Qed.

Example x87_rejects_bad_base :
  procedure_step no_helpers (fun _ => false)
    (ins "fld" "t" [mem 3 "eax"]) (windows 0) = None.
Proof. vm_compute. reflexivity. Qed.
