(** The machine starts with arbitrary values in its scratch
    registers. The checker uses their names in a separate
    table of input words. At entry we erase all facts about
    the real scratch registers. A load of a complete pointer
    word can then introduce its name into the table.

    The proof keeps the caller's bytes and stack pointer
    fixed. It interprets a name as the bytes in the original
    argument slot, even if the procedure has since changed
    the register that held the word. *)

From Stdlib Require Import List Bool ZArith Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64NativeHeap Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditTransfer
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditSpans Amd64AuditABI
  Amd64AuditArguments Amd64AuditIncoming Amd64AuditPointerArguments.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Interpreting a name

    We use the existing interpreter for register origins
    with a different table of initial values. We keep the
    caller's actual machine as the start of execution. *)

Definition pointer_inputs ps (args : list Z) :=
  args ++ map (@fst Z pointer_part) ps.

Definition input_table ps w :=
  let s := initial w in
  mkMachineState
    (fun r => match named_slot ps r with
              | Some (d,_) => read_at S64 (bytes s) (sp w + d)
              | None => regs s r
              end)
    (flags s) (bytes s) (mapped s) (x87 s) (xmm_bits s).

Definition pointer_view ps w :=
  World (input_table ps w) (objects w) (read_only w) (authority w).

Definition pointer_starts := Knowledge (forget initial_facts scratch_names) [].

Lemma scratch_unused ps w :
  kept_regs (initial (pointer_view ps w)) (initial w) scratch_names.
Proof.
  intros r Other. destruct r; try reflexivity;
    cbn [scratch_names In] in Other; tauto.
Qed.

Lemma pointer_starts_sound ps a w :
  holds_all a (pointer_view ps w) pointer_starts (initial w).
Proof.
  split; [apply preserves_same; reflexivity|]. split.
  - eapply forget_sound; [apply initial_holds|apply scratch_unused|].
    apply kept_slots_same. reflexivity.
  - split; [apply initial_inside|constructor].
Qed.

Lemma scratch_word ps w r d part :
  named_slot ps r = Some (d,part) ->
  root_word (pointer_view ps w) r = read_at S64 (bytes (initial w)) (sp w + d).
Proof.
  intro Found. unfold root_word, get_reg. cbn [pointer_view input_table initial regs].
  rewrite Found. apply wrap_small, read_at_range.
Qed.

Lemma scratch_slot ps args r d part :
  named_slot ps r = Some (d,part) -> In d (pointer_inputs ps args).
Proof.
  intro Found. apply in_or_app. right.
  apply in_map_iff. exists (d,part). exact (conj eq_refl (proj2 (named_slot_spec _ _ _ _ Found))).
Qed.

Lemma actual_saves ps w t :
  kept_regs (initial (pointer_view ps w)) t (RSP :: caller_saved) ->
  kept_regs (initial w) t (RSP :: caller_saved).
Proof.
  intros Saved r Other. rewrite (Saved _ Other). symmetry. apply scratch_unused.
  destruct r; cbn [caller_saved scratch_names In] in *; intuition discriminate.
Qed.

(** ## Recovering an input from a load

    A partial load or an unknown address yields no origin.
    A full load must name the exact slot relative to the
    entry stack pointer. *)

Definition slot_origin ps pre z addr :=
  match z, address_origin (words pre) addr with
  | S64, Some (Origin RSP d) => option_map (fun r => Origin r 0) (slot_name ps d)
  | _, _ => None
  end.

Definition pointer_post ps pre z addr dst :=
  Knowledge (remember_reg (words pre) dst (slot_origin ps pre z addr)) (claims pre).

Lemma slot_origin_spec ps pre z addr o :
  slot_origin ps pre z addr = Some o ->
  exists d r part, z = S64 /\ address_origin (words pre) addr = Some (Origin RSP d) /\
    named_slot ps r = Some (d,part) /\ o = Origin r 0.
Proof.
  destruct z; try discriminate. unfold slot_origin.
  destruct (address_origin _ _) as [[r d]|] eqn:At; [|discriminate].
  destruct r; try discriminate.
  destruct (slot_name ps d) as [r|] eqn:Name; [|discriminate].
  intro SomeValue. injection SomeValue as <-. destruct (slot_name_spec _ _ _ Name) as [part Found].
  exists d,r,part. now repeat split.
Qed.

Lemma slot_origin_sound ps args a w pre v z addr o :
  arguments_placed (pointer_inputs ps args) a (pointer_view ps w) ->
  holds_all a (pointer_view ps w) pre v ->
  slot_origin ps pre z addr = Some o ->
  read_at z (bytes (initial w)) (effective_address addr v) =
    word_of (initial (pointer_view ps w)) o.
Proof.
  intros Layout (_ & Known & _) Name.
  destruct (slot_origin_spec _ _ _ _ _ Name) as (d & r & part & -> & At & Found & ->).
  rewrite (address_origin_sound _ _ _ _ _ Known At), input_word,
    (scratch_word _ _ _ _ _ Found).
  change (word_of _ _) with (wrap S64 (sp w + d)).
  destruct (placed_words _ _ _ Layout _ (scratch_slot _ _ _ _ _ Found)) as [Low High].
  change (sp (pointer_view ps w)) with (sp w) in High.
  assert (0 <= sp w) by apply get_reg_range.
  now rewrite wrap_small by lia.
Qed.

Theorem pointer_post_sound ps args a w pre v z addr dst act t :
  arguments_placed (pointer_inputs ps args) a (pointer_view ps w) ->
  arguments_preserved (pointer_inputs ps args) (pointer_view ps w) v ->
  holds_all a (pointer_view ps w) pre v ->
  incoming_check (pointer_inputs ps args) pre z addr = true ->
  read_argument z addr dst v = Some (act,t) ->
  holds_all a (pointer_view ps w) (pointer_post ps pre z addr dst) t.
Proof.
  intros Layout Unchanged Known Test Step.
  destruct (incoming_post_sound _ _ _ _ _ _ _ _ _ Known Step)
    as (Safe & Rest & Slots & Claims).
  split; [exact Safe|]. split; [|exact (conj Slots Claims)].
  apply remember_reg_after_forget; [exact Rest|].
  intros o Name. pose proof (incoming_check_sound _ _ _ _ _ _ _ Layout Known Test) as Address.
  destruct (incoming_load_result _ _ _ _ _ _ _ _ Unchanged Address Step) as (_ & _ & _ & _ & Value).
  pose proof (slot_origin_sound _ _ _ _ _ _ _ _ _ Layout Known Name) as Read.
  destruct (slot_origin_spec _ _ _ _ _ Name) as (d & r & part & -> & _).
  exact (eq_trans Value Read).
Qed.

(** ## The caller's authority

    The caller supplies exactly one extra obligation for
    each lower bound in the table. The other half can carry
    an arbitrary address, as can every scratch register in
    the real machine. *)

Definition stack_authority ps w :=
  forall r d, named_slot ps r = Some (d,LowerWord) ->
    native_root (objects w) (read_only w)
      (read_at S64 (bytes (initial w)) (sp w + d)) (authority w r).

Theorem pointer_view_layout ps a w :
  (forall r, In r (root_registers a) -> ~ In r scratch_names) ->
  well_placed (pointer_bounds ps a) (pointer_view ps w) <->
    well_placed a w /\ stack_authority ps w.
Proof.
  intro Separate. split.
  - intro Layout. split.
    + destruct Layout as [Depth Top Thread Apart Frame ThreadFrame Objects Small Headers Roots].
      constructor; try assumption.
      * eapply headers_unchanged; [exact Headers|]. split; reflexivity.
      * intros r Here. unfold root_word. rewrite (scratch_unused ps w r (Separate _ Here)).
        apply Roots. apply in_or_app. now left.
    + intros r d Found. rewrite <- (scratch_word _ _ _ _ _ Found).
      apply (entry_roots _ _ Layout). apply in_or_app. right.
      apply lower_names_spec. now exists d.
  - intros [[Depth Top Thread Apart Frame ThreadFrame Objects Small Headers Roots] Extra].
    constructor; try assumption.
    + eapply headers_unchanged; [exact Headers|]. split; reflexivity.
    + intros r Here. apply in_app_or in Here as [Reg|Slot].
      * unfold root_word. rewrite <- (scratch_unused ps w r (Separate _ Reg)). now apply Roots.
      * apply lower_names_spec in Slot as (d & Found).
        rewrite (scratch_word _ _ _ _ _ Found). now apply Extra.
Qed.
