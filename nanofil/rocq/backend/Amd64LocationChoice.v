(** We ask which temporary and which parameter a
    location claim describes. The compiler numbers the
    temporaries before assigning registers. The calling
    convention assigns two consecutive input words to
    each pointer parameter.

    A hint names both indices and both register inputs.
    We compare it with the function's actual numbering,
    the parameter list and the emitter's frame layout. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine
  Amd64Asm Amd64Survives Amd64AllocatedHome Amd64AllocatedState
  Amd64AllocatedSpill Amd64AllocatedChoice Amd64AuditWorld
  Amd64AuditInterface Amd64Location.
From Backend Require RegsProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input pointer

    The source is a pointer parameter. The destination
    can be that parameter or a different temporary whose
    address has moved by a known number of bytes. *)

Record location_hint := LocationHint {
  hint_name : name;
  hint_number : nat;
  hint_parameter : name;
  hint_position : nat;
  hint_words : pointer_claim
}.

Definition incoming_words pl :=
  let ws := pl_incoming pl in
  combine ws (fst (fst (typed_locations ws (pl_return pl)))).

Definition register_word pl i :=
  match nth_error (incoming_words pl) i with
  | Some (Wf L (SrcSlot k),LocReg short) =>
      option_map (pair k) (sized_register S64 (reg (reg64 short)))
  | _ => None
  end.

Definition check_inputs pl h :=
  let i := hint_position h in
  let c := hint_words h in
  match register_word pl i, register_word pl (S i) with
  | Some (KTmp x,r),Some (KLower (KTmp y),b) =>
      name_eqb x (hint_parameter h) && name_eqb y (hint_parameter h) &&
      gpr_eqb r (hint_input c) && gpr_eqb b (hint_root c)
  | _,_ => false
  end.

Lemma register_word_spec pl i k r :
  register_word pl i = Some (k,r) ->
  exists short,
    nth_error (incoming_words pl) i = Some (Wf L (SrcSlot k),LocReg short) /\
    sized_register S64 (reg (reg64 short)) = Some r.
Proof.
  unfold register_word.
  destruct (nth_error _ _) as [[[cl src] loc]|]; [|discriminate].
  destruct cl; try discriminate. destruct src; try discriminate. destruct loc; try discriminate.
  destruct (sized_register _ _) as [input|] eqn:Found; [|discriminate].
  intro Eq. injection Eq as <- <-. eexists. exact (conj eq_refl Found).
Qed.

Definition argument_pair f pl h :=
  let c := hint_words h in
  let d := hint_parameter h in
  let i := hint_position h in
  In (P,d) (body_params f) /\
  In (hint_root c) (incoming_registers pl) /\
  exists r b,
    nth_error (incoming_words pl) i = Some (Wf L (SrcSlot (KTmp d)),LocReg r) /\
    nth_error (incoming_words pl) (S i) = Some (Wf L (SrcSlot (KLower (KTmp d))),LocReg b) /\
    sized_register S64 (reg (reg64 r)) = Some (hint_input c) /\
    sized_register S64 (reg (reg64 b)) = Some (hint_root c).

Lemma check_inputs_sound sy f pl h :
  lower_function sy f = Some pl -> check_inputs pl h = true -> argument_pair f pl h.
Proof.
  intro Lower. unfold check_inputs. cbv zeta.
  destruct (register_word _ _) as [[x r]|] eqn:Addr; [|discriminate].
  destruct x; try discriminate.
  destruct (register_word pl (S (hint_position h))) as [[y b]|] eqn:Root; [|discriminate].
  destruct y as [| | | | | | |y| |]; try discriminate.
  destruct y; try discriminate.
  repeat rewrite andb_true_iff. intros [[[X Y] R] B].
  apply term_eqb_eq in X, Y. apply gpr_eqb_eq in R, B. subst.
  destruct (register_word_spec _ _ _ _ Addr) as (ra & At & Num).
  destruct (register_word_spec _ _ _ _ Root) as (rb & Slot & Base).
  pose proof (nth_error_In _ _ Slot) as Member.
  split.
  - apply in_combine_l in Member. rewrite (lowered_words _ _ _ Lower) in Member.
    unfold fast_params in Member. apply in_flat_map in Member as ([k t] & Param & Part).
    destruct k; cbn in Part; intuition congruence.
  - split.
    + apply incoming_register_spec. exists (hint_parameter h),rb. exact (conj Member Base).
    + exists ra,rb. exact (conj At (conj Slot (conj Num Base))).
Qed.

(** ## The emitter's choices

    The destination must be a pointer in the allocator's
    class map. We check the assigned register or spill
    and look up its lower slot after the emitter has
    assigned any shared slots. *)

Definition location_numbers f :=
  number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)).

Definition check_number tm cm h :=
  match nm_find (hint_name h) tm, zmap_find_nat (hint_number h) cm with
  | Some i,Some P => Nat.eqb i (hint_number h)
  | _,_ => false
  end.

Definition check_homes rc h :=
  let k := KTmp (hint_name h) in
  let c := hint_words h in
  match key_pm_loc rc k,slot (rc_cx rc) (KLower k) with
  | Some loc,Some off =>
      pm_loc_eqb loc (hint_address c) && (off =? hint_lower c)
  | _,_ => false
  end.

Definition assigned_homes rc h :=
  let k := KTmp (hint_name h) in
  let c := hint_words h in
  key_pm_loc rc k = Some (hint_address c) /\
  slot (rc_cx rc) (KLower k) = Some (hint_lower c).

Lemma check_number_sound tm cm h :
  check_number tm cm h = true ->
  nm_find (hint_name h) tm = Some (hint_number h) /\
  zmap_find_nat (hint_number h) cm = Some P.
Proof.
  unfold check_number.
  destruct (nm_find _ _) as [i|]; [|discriminate].
  destruct (zmap_find_nat _ _) as [cl|]; [|discriminate].
  destruct cl; try discriminate. rewrite Nat.eqb_eq. intros ->. now split.
Qed.

Lemma check_homes_sound rc h : check_homes rc h = true -> assigned_homes rc h.
Proof.
  unfold check_homes, assigned_homes. cbv zeta.
  destruct (key_pm_loc _ _) as [loc|]; [|discriminate].
  destruct (slot _ _) as [off|]; [|discriminate].
  rewrite andb_true_iff, RegsProof.pm_loc_eqb_spec, Z.eqb_eq. intros [-> ->]. now split.
Qed.

Definition check_hint f pl rc table pc h :=
  let '(tm,cm,_,_) := location_numbers f in
  check_number tm cm h && check_inputs pl h && check_homes rc h &&
  locations_at table pc (hint_words h).

Lemma hint_checks sy f pl rc table pc h :
  lower_function sy f = Some pl -> check_hint f pl rc table pc h = true ->
  argument_pair f pl h /\ assigned_homes rc h /\ locations_at table pc (hint_words h) = true.
Proof.
  intro Lower. unfold check_hint. destruct (location_numbers f) as [[[tm cm] ns] count].
  repeat rewrite andb_true_iff. intros [[[_ Inputs] Homes] At].
  exact (conj (check_inputs_sound _ _ _ _ Lower Inputs) (conj (check_homes_sound _ _ Homes) At)).
Qed.

(** ## Relating names to the allocator's numbers

    One register map must justify all the hints. We
    use the map accepted by the allocation validator.
    For a spill, the slot function reads the actual
    offset from the same frame the emitter selected. *)

Definition numbered_pointer tm cm names rm rc h :=
  let i := hint_number h in
  let d := hint_name h in
  let spills := computed_slot_of rc names in
  nm_find d tm = Some i /\ nth_error names i = Some d /\
  zmap_find_nat i cm = Some P /\
  numbered_home rc rm spills i d /\
  numbered_location rm spills i = hint_address (hint_words h).

Definition numbered_pointers f pl rc hints :=
  let '(tm,cm,ns,_) := location_numbers f in
  let names := rev' ns in
  exists rm, accepted_map f pl tm cm rm /\
    forall h, In h hints -> numbered_pointer tm cm names rm rc h.

Theorem hints_numbered sy f pl rc table pc hints :
  lower_function sy f = Some pl -> context_selection sy f pl rc ->
  forallb (check_hint f pl rc table pc) hints = true ->
  numbered_pointers f pl rc hints.
Proof.
  intros Lower Selected.
  pose proof (selected_homes _ _ _ _ Lower Selected) as Homes.
  pose proof (function_numbered f) as Numbered.
  unfold check_hint, numbered_pointers, location_numbers, accepted_homes in *.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Numbered as (_ & _ & Names & _).
  destruct Homes as (rm & Allocated & Values).
  rewrite forallb_forall. intro Every.
  exists rm. split; [exact Allocated|].
  intros h Member. specialize (Every h Member).
  repeat rewrite andb_true_iff in Every. destruct Every as [[[Number _] Choice] _].
  destruct (check_number_sound _ _ _ Number) as [Index Class].
  pose proof (proj2 (Names _ _) Index) as Name.
  assert (Value : value_index cm (hint_number h)).
  { exists P. exact (conj Class eq_refl). }
  pose proof (value_home _ _ _ _ _ _ Values Value Name) as Home.
  split; [exact Index|]. split; [exact Name|]. split; [exact Class|]. split; [exact Home|].
  destruct (check_homes_sound _ _ Choice) as [Address _].
  unfold numbered_home in Home. rewrite Home in Address. now injection Address.
Qed.
