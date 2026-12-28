(** We prove the argument moves for a list of integer
    parameters that fits in the remaining parameter
    registers. The register allocator can give each
    parameter a register or a slot in the [[frame]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine Amd64Asm
  Amd64AuditClaims Amd64AuditInterface Amd64EmitHomes Amd64EmitStack
  Amd64EmitSequence Amd64EmitOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition integer_argument (a : class * name) := fst a = W \/ fst a = L.

Definition integer_parameters (rs : list string) ps :=
  Forall integer_argument ps /\ (List.length ps <= List.length rs)%nat.

Definition integer_parameter_test (rs : list string) (ps : list (class * name)) :=
  Nat.leb (List.length ps) (List.length rs) &&
    forallb (fun a => match fst a with W | L => true | _ => false end) ps.

Lemma integer_parameter_spec rs ps :
  integer_parameter_test rs ps = true <-> integer_parameters rs ps.
Proof.
  unfold integer_parameter_test, integer_parameters.
  rewrite andb_true_iff, Nat.leb_le, forallb_forall, Forall_forall.
  split; intros [First Second]; split; try assumption.
  - intros [k x] InList. specialize (Second _ InList). unfold integer_argument.
    destruct k; cbn [fst] in *; intuition discriminate.
  - intros [k x] InList. specialize (First _ InList). unfold integer_argument in First.
    destruct k; cbn [fst] in *; intuition discriminate.
Qed.

Definition parameter_locations (rs : list string) (ps : list (class * name)) :=
  map LocReg (firstn (List.length ps) rs).

Fixpoint integer_moves rc (rs : list string) (ps : list (class * name)) :=
  match rs,ps with
  | r :: more, (_,x) :: tail =>
      rstore_key rc (reg64 r) (KTmp x) ++ integer_moves rc more tail
  | _,_ => []
  end.

Lemma parameter_cons r rs k x ps :
  integer_parameters (r :: rs) ((k,x) :: ps) ->
  (k = W \/ k = L) /\ integer_parameters rs ps.
Proof.
  intros [All Fit]. split; [exact (Forall_inv All)|].
  split; [exact (Forall_inv_tail All)|now apply Nat.succ_le_mono].
Qed.

Lemma parameter_locations_fit rs ps x s :
  integer_parameters rs ps ->
  bank_locations (map word_class (fast_params ps)) rs x s =
    (parameter_locations rs ps,s,x).
Proof.
  revert rs. induction ps as [|[k n] ps IH]; intros rs Fit; [reflexivity|].
  destruct rs as [|r rs]; [destruct Fit as [_ Small]; inversion Small|].
  destruct (parameter_cons _ _ _ _ _ Fit) as [[->| ->] Tail].
  all: cbn [fast_params flat_map fst snd app map bank_locations float_class word_class];
    fold (fast_params ps); now rewrite (IH _ Tail).
Qed.

Lemma integer_no_lower rs ps :
  integer_parameters rs ps ->
  flat_map lower_input (combine (fast_params ps) (parameter_locations rs ps)) = [].
Proof.
  revert rs. induction ps as [|[k n] ps IH]; intros rs Fit; [reflexivity|].
  destruct rs as [|r rs]; [destruct Fit as [_ Small]; inversion Small|].
  destruct (parameter_cons _ _ _ _ _ Fit) as [[->| ->] Tail]; exact (IH _ Tail).
Qed.

Lemma parameter_digits ps :
  Forall integer_argument ps -> exists ds, all_some class_digit (map fst ps) = Some ds.
Proof.
  intro Args. induction Args as [|[k n] ps Kind More IH]; [now exists []|].
  destruct IH as (ds & Next). destruct Kind as [Kind|Kind]; cbn [fst] in Kind; subst k.
  all: cbn [map all_some fst class_digit]; rewrite Next; eexists; reflexivity.
Qed.

(** ## Receiving values in the frame

    All parameters in this list arrive in registers.
    The private entry therefore has no extra moves
    to do. Both paths use the same code to save the
    parameters in their assigned homes. *)

Lemma reverse_prefix {A} (xs acc : list A) :
  rev' (rev_append xs acc) = rev' acc ++ xs.
Proof.
  unfold rev'. rewrite <- !rev_alt, rev_append_rev, rev_app_distr, rev_involutive. reflexivity.
Qed.

Lemma integer_prologue rc rs ps acc :
  integer_parameters rs ps ->
  let ws := fast_params ps in
  let ls := parameter_locations rs ps in
  private_shim_acc ws ls acc = rev' acc /\
  rtyped_incoming_acc rc true ws ls acc = rev' acc /\
  rpublic_incoming_acc rc ws ls acc = rev' acc ++ integer_moves rc rs ps /\
  rtyped_incoming_acc rc false ws ls acc = rev' acc ++ integer_moves rc rs ps.
Proof.
  revert acc rs. induction ps as [|[k x] ps IH]; intros acc rs Fit.
  - destruct rs; cbn [integer_moves]; rewrite app_nil_r; repeat split.
  - destruct rs as [|r rs]; [destruct Fit as [_ Small]; inversion Small|].
    destruct (parameter_cons _ _ _ _ _ Fit) as [Kind Tail].
    destruct (IH acc _ Tail) as (Shim & Private & _).
    destruct (IH (rev_append (rstore_key rc (reg64 r) (KTmp x)) acc) _ Tail)
      as (_ & _ & Public & Incoming).
    rewrite reverse_prefix, <- app_assoc in Public, Incoming.
    destruct Kind as [->| ->].
    all: split; [exact Shim|]; split; [exact Private|split; [exact Public|exact Incoming]].
Qed.


Definition incoming_integer short :=
  exists r, spells (reg64 short) r /\
    register (reg32_of_full (reg64 short)) = Some (S32,r).

Definition incoming_rows (k : knowledge) (ps : list (class * name)) :=
  repeat (Some k) (List.length ps).

Theorem checked_integers a code table rc n k rs ps :
  active_frame a rc n -> base_known k ->
  Forall incoming_integer rs -> integer_parameters rs ps ->
  (forall c x, In (c,x) ps -> free_target rc x k) ->
  sequence_ok a code (rc_cx rc) table k (integer_moves rc rs ps) (incoming_rows k ps) (Some k).
Proof.
  intros Active Base. revert rs.
  induction ps as [|[c x] ps IH]; intros rs Registers Fit Free.
  - destruct rs; apply sequence_nil.
  - destruct rs as [|r rs]; [destruct Fit as [_ Small]; inversion Small|].
    destruct (Forall_inv Registers) as (src & Full & Low).
    pose proof (proj2 (parameter_cons _ _ _ _ _ Fit)) as Tail.
    unfold incoming_rows. cbn [integer_moves List.length repeat].
    eapply (sequence_join _ _ _ _ _ _ [Some k] k).
    + exact (save_integer _ _ _ _ _ _ _ _ _ Active Base (Free _ _ (or_introl eq_refl)) Full Low).
    + apply IH; [exact (Forall_inv_tail Registers)|exact Tail|].
      intros t y Here. apply (Free t). now right.
Qed.

Definition after_pointer := ["r8";"r9"].

Lemma after_pointer_registers : Forall incoming_integer after_pointer.
Proof.
  constructor; [exists R8; now split|].
  constructor; [exists R9; now split|constructor].
Qed.

Lemma fast_integer_registers : Forall incoming_integer (form_short_regs Plan.Registers).
Proof.
  constructor; [exists RDX; now split|].
  constructor; [exists RCX; now split|exact after_pointer_registers].
Qed.


(** ## Arguments after a pointer

    A leading pointer takes two registers. The other
    integer parameters introduce no capability slots.
    The interface therefore needs only RCX as the
    lower bound for the incoming object. *)

Definition pointer_params p ps := fast_params ((P,p) :: ps).

Lemma pointer_locations p ps :
  integer_parameters after_pointer ps ->
  typed_locations (pointer_params p ps) Plan.Registers =
    (LocReg "d" :: LocReg "c" :: parameter_locations after_pointer ps,0,0).
Proof.
  intro Fit. unfold typed_locations, pointer_params.
  cbn [fast_params flat_map fst snd app map bank_locations float_class word_class form_short_regs].
  fold (fast_params ps) after_pointer. now rewrite (parameter_locations_fit _ _ 0 0 Fit).
Qed.

Lemma input_capabilities p ps :
  integer_parameters after_pointer ps ->
  let ws := pointer_params p ps in
  let '(ls,_,_) := typed_locations ws Plan.Registers in
  flat_map lower_input (combine ws ls) = [RCX].
Proof.
  intro Fit. cbv zeta. rewrite (pointer_locations _ _ Fit).
  change (RCX :: flat_map lower_input
    (combine (fast_params ps) (parameter_locations after_pointer ps)) = [RCX]).
  now rewrite (integer_no_lower _ _ Fit).
Qed.

Lemma pointer_prologue rc p ps :
  integer_parameters after_pointer ps ->
  let ws := pointer_params p ps in
  let '(ls,_,_) := typed_locations ws Plan.Registers in
  let lines := (rstore_key rc "rdx" (KTmp p) ++
      slot_store (rc_cx rc) "rcx" (KLower (KTmp p))) ++ integer_moves rc after_pointer ps in
  private_shim_acc ws ls [] = [] /\
  rtyped_incoming_acc rc true ws ls [] = [] /\
  rpublic_incoming_acc rc ws ls [] = lines /\
  rtyped_incoming_acc rc false ws ls [] = lines.
Proof.
  intro Fit. cbv zeta. rewrite (pointer_locations _ _ Fit).
  destruct (integer_prologue rc _ _ [] Fit) as (Shim & Private & _).
  destruct (integer_prologue rc _ _
    (rev_append (slot_store (rc_cx rc) "rcx" (KLower (KTmp p)))
      (rev_append (rstore_key rc "rdx" (KTmp p)) [])) Fit) as (_ & _ & Public & Incoming).
  rewrite !reverse_prefix in Public, Incoming.
  split; [exact Shim|]. split; [exact Private|]. split; [exact Public|exact Incoming].
Qed.
