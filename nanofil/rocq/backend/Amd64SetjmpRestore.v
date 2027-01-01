(** A C function can call [setjmp], change its variables and then return to
    the same call through [longjmp]. The stack frame is still there, but it
    holds the new values. A compiled pointer makes this dangerous, because
    the frame keeps its address in one word and its [[lower]] in another.
    The runtime puts the old lowers back. If the addresses stayed new, the
    function would continue with an address from one object and the bounds of
    another.

    The compiled code therefore copies its values into a heap object, the
    snapshot, each time it reaches the call. When [setjmp] returns again, the
    code copies them back before it does anything else. We prove that the two
    copies fit together in every function that the compiler accepts. Each
    value has a slot of its own, the snapshot is large enough, and after the
    second return every saved value reads as it did when control reached the
    call. The copies leave all [[root|roots]] alone.

    The machine cannot return twice by itself, so the proof needs help from
    the runtime. The record [returned_again] lists what we ask of it. We do
    not prove here that the real [longjmp] satisfies that list, and we do not
    admit functions that call [setjmp] to the safety theorem. *)

From Stdlib Require Import String List ZArith Bool Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Abi Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Frame Amd64Layout Amd64Flow Amd64Origin
  Amd64SetjmpLayout Amd64SetjmpWrites Amd64StaticUsesLines.
From Backend Require Fuse Order FrameSlots OrderNames Amd64Lowering Amd64AllocatedPool SelectRoots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two copies

    The code for one call has a part that runs before [_setjmp] and a part
    that runs each time [_setjmp] returns. We name the lines of both parts,
    because the two copies must agree on the order of the values. The lines
    between them ask the runtime for a buffer and store it for the user. *)

(** This root holds the address of the snapshot. The function allocates one
    snapshot for each call when it starts. *)
Definition snapshot_root d := KLower (KSnapshot d).
(** The code saves the values and then loads the arguments for the runtime
    function that creates the buffer. *)
Definition save_lines cx d ks := slot_load cx (snapshot_root d) "rdx" ++ setjmp_payload_copy cx true ks 0.
Definition request_lines cx kind mask jb := slot_load cx KThread "rdi" ++
  [ins "lea" "q" [mem (- jb) "rbp"; reg "rsi"]; ins "mov" "l" [imm kind; reg "edx"]] ++ load cx mask W "c".
(** The runtime has returned a buffer, and the code stores it in the hidden
    word and through the user's pointer. *)
Definition publish_lines cx b index d buf := ins "mov" "q" [reg "rax"; reg "rcx"] ::
  flight_store cx (setjmp_buf d) ++ checked_pointer_store cx b index (Tmp (setjmp_buf d)) buf ++
  slot_load cx (buffer_root d) "rdi".
(** A zero result means that [setjmp] returned for the first time, and the
    code then jumps over the second copy. *)
Definition return_lines cx b index d ks :=
  [ins "test" "l" [reg "eax"; reg "eax"]; ins0 "jz" [sym (local_label cx b index "setjmp_done")]] ++
  slot_load cx (snapshot_root d) "rdx" ++ setjmp_payload_copy cx false ks 0 ++
  [label (local_label cx b index "setjmp_done")] ++ slot_store cx "rax" (KTmp d).

Lemma setjmp_lines_parts cx b index d kind buf mask ks jb : slot cx (buffer_root d) = Some jb ->
  setjmp_lines cx b index d kind buf mask ks =
    save_lines cx d ks ++ request_lines cx kind mask jb ++ ins0 "call" [plt "filc_jmp_buf_recreate"] ::
    publish_lines cx b index d buf ++ ins0 "call" [plt "_setjmp"] :: return_lines cx b index d ks.
Proof.
  intro S. unfold setjmp_lines, with_slot at 1. change (KLower (KTmp (setjmp_buf d))) with (buffer_root d). rewrite S.
  unfold save_lines, request_lines, publish_lines, return_lines, snapshot_root. cbn [app].
  repeat (rewrite <- app_assoc; cbn [app]). reflexivity.
Qed.

(** The optimizing emitter has no slot for the shadow of a [[phi]], so it
    leaves those out of the snapshot. *)
Definition saved_keys p := filter (fun k => match k with KShadow _ => false | _ => true end) (pl_payload p).

(** ## Running one copy

    Both copies move one word at a time through %rcx, and %rdx points at the
    snapshot. A later move must not read a word that an earlier one has
    overwritten. This holds because the slots of the [[frame]] do not overlap
    and the snapshot lies outside the frame. *)

Local Abbreviation rd s a := (read_at S64 (bytes s) a).

Local Lemma load_step rt h b B r R o s a :
  (b = "rbp" /\ B = RBP \/ b = "rdx" /\ B = RDX) -> (r = "rcx" /\ R = RCX \/ r = "rdx" /\ R = RDX) ->
  fits_signed S32 o = true -> effective_address (mkAddress B o) s = a -> accessible S64 a s = true ->
  flow_step rt h (ins "mov" "q" [mem o b; reg r]) s = Some (None, set_reg S64 R (rd s a) s, []).
Proof.
  intros Base Reg Fit <- Ok.
  assert (D : decode_line (ins "mov" "q" [mem o b; reg r]) = Some (ILoad S64 (mkAddress B o) R))
    by (destruct Base as [[-> ->]|[-> ->]], Reg as [[-> ->]|[-> ->]]; lazy -[fits_signed]; now rewrite Fit).
  unfold flow_step. cbn [check_step ins]. rewrite D. cbn [step]. now rewrite Ok.
Qed.
Local Lemma store_step rt h b B r R o s a :
  (b = "rbp" /\ B = RBP \/ b = "rdx" /\ B = RDX) -> (r = "rcx" /\ R = RCX \/ r = "rax" /\ R = RAX) ->
  fits_signed S32 o = true -> effective_address (mkAddress B o) s = a -> accessible S64 a s = true ->
  flow_step rt h (ins "mov" "q" [reg r; mem o b]) s =
    Some (None, set_bytes (write_at S64 (bytes s) a (get_reg S64 R s)) s, []).
Proof.
  intros Base Reg Fit <- Ok.
  assert (D : decode_line (ins "mov" "q" [reg r; mem o b]) = Some (IStore S64 R (mkAddress B o)))
    by (destruct Base as [[-> ->]|[-> ->]], Reg as [[-> ->]|[-> ->]]; lazy -[fits_signed]; now rewrite Fit).
  unfold flow_step. cbn [check_step ins]. rewrite D. cbn [step]. now rewrite Ok.
Qed.

(** One move copies a word from one address to another and changes no
    register except %rcx. *)
Definition move_word a b s := set_bytes (write_at S64 (bytes s) b (rd s a)) (set_reg S64 RCX (rd s a) s).
Local Lemma moved_word a b s : rd (move_word a b s) b = rd s a.
Proof. cbn [move_word set_bytes bytes]. rewrite read_write_at_same. apply wrap_small, read_at_range. Qed.
Local Lemma moved_outside a b s x : x < b \/ b + 8 <= x -> bytes (move_word a b s) x = bytes s x.
Proof. intro O. cbn [move_word set_bytes bytes]. apply write_bytes_outside. exact O. Qed.
Local Lemma moved_regs a b s r : r <> RCX -> regs (move_word a b s) r = regs s r.
Proof. intro N. destruct r; try reflexivity. contradiction. Qed.
Local Lemma same_word s t a : (forall x, a <= x < a + 8 -> bytes t x = bytes s x) -> rd t a = rd s a.
Proof. intro H. apply read_at_agree. intros i I. cbn in I. apply H. lia. Qed.

Local Lemma count_nonneg {A} (xs : list A) : 0 <= Zlength xs.
Proof. rewrite Zlength_correct. lia. Qed.
Local Lemma partner {A B} (R : A -> B -> Prop) xs ys i y : Forall2 R xs ys -> nth_error ys i = Some y ->
  exists x, nth_error xs i = Some x /\ R x y.
Proof.
  intro All. revert i. induction All as [|x z xs ys H All IH]; intros [|i] E; try discriminate; [injection E as <-; now exists x|].
  exact (IH _ E).
Qed.
Local Lemma partner' {A B} (R : A -> B -> Prop) xs ys i x : Forall2 R xs ys -> nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ R x y.
Proof.
  intro All. revert i. induction All as [|z y xs ys H All IH]; intros [|i] E; try discriminate; [injection E as <-; now exists y|].
  exact (IH _ E).
Qed.

Section Copy.
Variables (cx : ctx) (rt : linkage).
Hypothesis Laid : slots_laid_out cx.
Hypothesis Enc : frame_encodable cx.

Local Lemma home_facts k o s : frame_placed cx s -> slot cx k = Some o ->
  fits_signed S32 (- o) = true /\ effective_address (mkAddress RBP (- o)) s = regs s RBP - o /\
  accessible S64 (regs s RBP - o) s = true /\ 8 <= o <= cx_size cx.
Proof.
  intros F K. destruct (Laid _ _ K) as [R _]. unfold frame_encodable in Enc. split; [|split; [|split; [|exact R]]].
  - apply fits_signed_iff. change (-2147483648 <= - o < 2147483648). lia.
  - exact (slot_effective_address _ _ _ _ Laid F K).
  - exact (slot_accessible _ _ _ _ _ Laid F K).
Qed.

(** The snapshot occupies n words from the address q. It is mapped and lies
    outside the frame. *)
Definition room s q n := 0 <= q /\ q + 8 * n <= size_modulus S64 /\
  (forall a, q <= a < q + 8 * n -> mapped s a = true) /\
  (q + 8 * n <= regs s RBP - cx_size cx \/ regs s RBP <= q).

Local Lemma cell_facts s q n disp : room s (q + disp) n -> 1 <= n -> 0 <= q -> 0 <= disp < 2147483648 -> get_reg S64 RDX s = q ->
  fits_signed S32 disp = true /\ effective_address (mkAddress RDX disp) s = q + disp /\ accessible S64 (q + disp) s = true.
Proof.
  intros (Lo & Hi & Map & _) N Q D Ptr. split; [|split].
  - apply fits_signed_iff. change (-2147483648 <= disp < 2147483648). lia.
  - unfold effective_address. cbn [address_base address_displacement]. rewrite Ptr. apply wrap_small. lia.
  - apply all_mapped_spec. intros i I. cbn in I. apply Map. lia.
Qed.
Local Lemma room_tail s q n u : room s q (1 + n) -> 0 <= n -> regs u RBP = regs s RBP -> mapped u = mapped s -> room u (q + 8) n.
Proof. intros (A & B & C & D) N BP M. unfold room. rewrite BP, M. repeat split; try lia. intros a I. apply C. lia. Qed.

Local Lemma step_two hs l1 l2 rest s u t : flow_step rt (hs O) l1 s = Some (None,u,[]) -> flow_step rt (hs 1%nat) l2 u = Some (None,t,[]) ->
  run_flow rt hs (l1 :: l2 :: rest) s = run_flow rt (fun i => hs (S (S i))) rest t.
Proof. intros A B. unfold run_flow. cbn [forward]. rewrite A, B, !record_empty. reflexivity. Qed.

Lemma copy_out ks os : Forall2 (fun k o => slot cx k = Some o) ks os -> forall hs s q disp,
  frame_placed cx s -> get_reg S64 RDX s = q -> 0 <= q -> 0 <= disp -> disp + 8 * Zlength ks <= 2147483648 ->
  room s (q + disp) (Zlength ks) ->
  exists t, run_flow rt hs (setjmp_payload_copy cx true ks disp) s = Some (None,t,[]) /\
    (forall r, r <> RCX -> regs t r = regs s r) /\ mapped t = mapped s /\
    (forall i o, nth_error os i = Some o -> rd t (q + disp + 8 * Z.of_nat i) = rd s (regs s RBP - o)) /\
    (forall a, a < q + disp \/ q + disp + 8 * Zlength ks <= a -> bytes t a = bytes s a).
Proof.
  induction 1 as [|k o ks os K All IH]; intros hs s q disp F Ptr Q D Fit Room.
  - exists s. repeat split; try reflexivity. intros [|i] o E; discriminate.
  - rewrite Zlength_cons in *. pose proof (count_nonneg ks) as Pos.
    replace (Z.succ (Zlength ks)) with (1 + Zlength ks) in * by lia.
    destruct (home_facts _ _ _ F K) as (Fh & Eh & Ah & Rh).
    destruct (cell_facts _ _ _ _ Room ltac:(lia) Q ltac:(lia) Ptr) as (Fc & Ec & Ac).
    pose proof Room as (_ & _ & _ & Away). set (a := regs s RBP - o) in *. set (b := q + disp) in *.
    set (u := move_word a b s).
    assert (F' : frame_placed cx u) by exact (frame_placed_preserved _ _ _ F eq_refl eq_refl).
    destruct (IH (fun i => hs (S (S i))) u q (disp + eight) F' Ptr Q ltac:(unfold eight; lia) ltac:(unfold eight; lia))
      as (t & Run & Regs & Map & Words & Out).
    { unfold eight. rewrite Z.add_assoc. eapply room_tail; [exact Room|lia|reflexivity|reflexivity]. }
    exists t. split; [|split; [|split; [|split]]].
    + cbn [setjmp_payload_copy]. unfold slot_load, with_slot. rewrite K. cbn [app].
      erewrite step_two; [exact Run|eapply load_step; [now left|now left|exact Fh|exact Eh|exact Ah]|].
      rewrite (store_step rt (hs 1%nat) "rdx" RDX "rcx" RCX disp _ b); [|now right|now left|exact Fc|exact Ec|exact Ac].
      rewrite get_set_reg_same by reflexivity. rewrite wrap_small by apply read_at_range. reflexivity.
    + intros r N. rewrite Regs by exact N. now apply moved_regs.
    + rewrite Map. reflexivity.
    + intros [|i] o' E; cbn [nth_error] in E.
      * injection E as <-. rewrite Z.mul_0_r, Z.add_0_r. transitivity (rd u b); [|apply moved_word].
        apply same_word. intros x X. apply Out. unfold eight. lia.
      * replace (b + 8 * Z.of_nat (S i)) with (q + (disp + eight) + 8 * Z.of_nat i) by (unfold b, eight; lia).
        rewrite (Words _ _ E). change (regs u RBP) with (regs s RBP). apply same_word. intros x X. apply moved_outside.
        destruct (partner _ _ _ _ _ All E) as (k' & _ & K'). destruct (Laid _ _ K') as [R' _]. lia.
    + intros x X. rewrite Out by (unfold eight; lia). apply moved_outside. lia.
Qed.

Lemma copy_back ks os : Forall2 (fun k o => slot cx k = Some o) ks os -> NoDup os -> forall hs s q disp,
  frame_placed cx s -> get_reg S64 RDX s = q -> 0 <= q -> 0 <= disp -> disp + 8 * Zlength ks <= 2147483648 ->
  room s (q + disp) (Zlength ks) ->
  exists t, run_flow rt hs (setjmp_payload_copy cx false ks disp) s = Some (None,t,[]) /\
    (forall r, r <> RCX -> regs t r = regs s r) /\ mapped t = mapped s /\
    (forall i o, nth_error os i = Some o -> rd t (regs s RBP - o) = rd s (q + disp + 8 * Z.of_nat i)) /\
    (forall a, (forall o, In o os -> a < regs s RBP - o \/ regs s RBP - o + 8 <= a) -> bytes t a = bytes s a).
Proof.
  induction 1 as [|k o ks os K All IH]; intros Distinct hs s q disp F Ptr Q D Fit Room.
  - exists s. repeat split; try reflexivity. intros [|i] o E; discriminate.
  - inversion Distinct as [|? ? New Rest]; subst o os. rename x into o, l into os.
    rewrite Zlength_cons in *. pose proof (count_nonneg ks) as Pos.
    replace (Z.succ (Zlength ks)) with (1 + Zlength ks) in * by lia.
    destruct (home_facts _ _ _ F K) as (Fh & Eh & Ah & Rh).
    destruct (cell_facts _ _ _ _ Room ltac:(lia) Q ltac:(lia) Ptr) as (Fc & Ec & Ac).
    pose proof Room as (_ & _ & _ & Away). set (a := regs s RBP - o) in *. set (b := q + disp) in *.
    set (u := move_word b a s).
    assert (F' : frame_placed cx u) by exact (frame_placed_preserved _ _ _ F eq_refl eq_refl).
    destruct (IH Rest (fun i => hs (S (S i))) u q (disp + eight) F' Ptr Q ltac:(unfold eight; lia) ltac:(unfold eight; lia))
      as (t & Run & Regs & Map & Words & Out).
    { unfold eight. rewrite Z.add_assoc. eapply room_tail; [exact Room|lia|reflexivity|reflexivity]. }
    change (regs u RBP) with (regs s RBP) in *.
    exists t. split; [|split; [|split; [|split]]].
    + cbn [setjmp_payload_copy]. unfold slot_store, with_slot. rewrite K. cbn [app].
      erewrite step_two; [exact Run|eapply load_step; [now right|now left|exact Fc|exact Ec|exact Ac]|].
      rewrite (store_step rt (hs 1%nat) "rbp" RBP "rcx" RCX (- o) _ a); [|now left|now left|exact Fh|exact Eh|exact Ah].
      rewrite get_set_reg_same by reflexivity. rewrite wrap_small by apply read_at_range. reflexivity.
    + intros r N. rewrite Regs by exact N. now apply moved_regs.
    + rewrite Map. reflexivity.
    + intros [|i] o' E; cbn [nth_error] in E.
      * injection E as <-. rewrite Z.mul_0_r, Z.add_0_r. transitivity (rd u a); [|apply moved_word].
        apply same_word. intros x X. apply Out. intros o' I.
        destruct (In_nth_error _ _ I) as [i E]. destruct (partner _ _ _ _ _ All E) as (k' & _ & K').
        pose proof (slots_apart _ _ _ _ _ Laid K K' ltac:(intros ->; contradiction)). lia.
      * replace (b + 8 * Z.of_nat (S i)) with (q + (disp + eight) + 8 * Z.of_nat i) by (unfold b, eight; lia).
        rewrite (Words _ _ E). apply same_word. intros x X. apply moved_outside.
        assert (S i < S (length ks))%nat.
        { pose proof (Forall2_length All). apply -> Nat.succ_lt_mono. rewrite H. apply nth_error_Some. congruence. }
        rewrite Zlength_correct in *. unfold eight in X. lia.
    + intros x X. rewrite Out by (intros o' I; apply X; now right). apply moved_outside. apply X. now left.
Qed.
End Copy.

(** ## Every value has a place in the snapshot

    The copies above assume that each saved name has a slot and that no two
    names share one. A missing slot would print a line that the assembler
    rejects, and a shared slot would restore only one of two values. We
    derive both facts from the way the compiler lays out the [[frame]] of a
    function that calls [setjmp]. *)

Local Lemma ordered_distinct ns : OrderNames.canonical ns -> NoDup ns.
Proof.
  induction 1 as [|n ns _ IH Later]; constructor; [|exact IH]. intro I.
  rewrite Forall_forall in Later. pose proof (Later _ I) as B. exact (OrderNames.before_asym _ _ B B).
Qed.

(** The snapshot names each temporary once, and the frame declares all of
    these names. The result of the call is one of them. The address of the
    snapshot itself lives in a root. *)
Theorem payload_shape sy f p d : lower_function sy f = Some p -> In d (pl_sites p) ->
  NoDup (pl_payload p) /\ incl (pl_payload p) (fr_plain (pl_frame p)) /\ In (KTmp d) (pl_payload p) /\
  (forall k, In k (pl_payload p) -> exists n, k = KTmp n \/ k = KShadow n) /\
  In (snapshot_root d) (fr_roots (pl_frame p)).
Proof.
  unfold lower_function. intros L I.
  destruct (Fuse.fused_blocks _ _) as [bs|]; [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr payload] count]|] eqn:Frame in L; [|discriminate].
  destruct (all_some _ _) in L; [|discriminate]. destruct (public_object _) in L; [|discriminate].
  injection L as <-. cbn [pl_sites pl_payload pl_frame fst snd] in *.
  unfold frame_of in Frame. set (temps := Order.sort temp_compare _) in Frame.
  set (shadows := Order.sort temp_compare (flat_map _ bs)) in Frame.
  destruct (temp_storage _ _ _ _) as [[[keys lowers] als]|] eqn:Store; [|discriminate].
  injection Frame as <- <- _. cbn [fr_plain fr_roots].
  assert (Keys : keys = map (fun t => KTmp (fst t)) temps).
  { destruct (setjmp_sites bs) in I, Store; [contradiction|]. cbn [temp_storage] in Store.
    destruct (_ || _) in Store; [discriminate|]. now injection Store as <- _ _. }
  split; [|split; [|split; [|split]]].
  - apply NoDup_app.
    + apply NoDup_map_NoDup_ForallPairs; [intros a b _ _ E; now injection E|]. apply ordered_distinct, OrderNames.names_sorted.
    + apply NoDup_map_NoDup_ForallPairs; [intros a b _ _ E; now injection E|]. apply ordered_distinct, OrderNames.names_sorted.
    + intros k A B. apply in_map_iff in A as (a & <- & _). apply in_map_iff in B as (b & E & _). discriminate.
  - intros k K. apply in_app_or in K as [K|K]; apply in_map_iff in K as (n & <- & N);
      apply OrderNames.names_present, in_map_iff in N as (t & <- & T).
    + apply in_or_app. right. apply in_or_app. left. exact (in_map (fun s => KShadow (fst s)) _ _ T).
    + apply in_or_app. left. rewrite Keys. exact (in_map (fun t => KTmp (fst t)) _ _ T).
  - apply in_or_app. right. apply in_map, OrderNames.names_present. unfold temps.
    apply Amd64AllocatedPool.sort_names.
    { intros x y. unfold temp_compare. destruct (Order.term_compare _ _); congruence. }
    unfold setjmp_sites in I. apply in_flat_map in I as (b & B & I). apply in_flat_map in I as (i & Here & I).
    rewrite map_app. apply in_or_app. right. apply in_map_iff. exists (d,W). split; [reflexivity|].
    apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right. apply in_flat_map. exists i. split; [exact Here|].
    destruct i as [[n cl op args| | | | | | | | | | ]| | |]; try contradiction. destruct cl; try contradiction.
    destruct op; try contradiction. destruct I as [->|[]]. now left.
  - intros k K. apply in_app_or in K as [K|K]; apply in_map_iff in K as (n & <- & _); eauto.
  - rewrite !in_app_iff. right. right. left. exact (in_map snapshot_root _ _ I).
Qed.

(** The frame also holds a few words that the snapshot leaves out. They are
    the thread, the address for a large result, one scratch word, the
    addresses of the jump buffers and the headers of named local arrays. *)
Theorem nothing_else_is_left_out sy f p d k : lower_function sy f = Some p -> In d (pl_sites p) ->
  In k (fr_plain (pl_frame p)) -> In k (pl_payload p) \/ k = KThread \/ k = KAux \/ k = KRetbuf \/
    (exists e, In e (pl_sites p) /\ k = KTmp (setjmp_buf e)) \/ exists x n, k = KLocal x n.
Proof.
  unfold lower_function. intros L I.
  destruct (Fuse.fused_blocks _ _) as [bs|]; [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr payload] count]|] eqn:Frame in L; [|discriminate].
  destruct (all_some _ _) in L; [|discriminate]. destruct (public_object _) in L; [|discriminate].
  injection L as <-. cbn [pl_sites pl_payload pl_frame fst snd] in *.
  unfold frame_of in Frame. set (temps := Order.sort temp_compare _) in Frame.
  set (shadows := Order.sort temp_compare (flat_map _ bs)) in Frame.
  destruct (temp_storage _ _ _ _) as [[[keys lowers] als]|] eqn:Store; [|discriminate].
  injection Frame as <- <- _. cbn [fr_plain].
  assert (Keys : keys = map (fun t => KTmp (fst t)) temps).
  { destruct (setjmp_sites bs) in I, Store; [contradiction|]. cbn [temp_storage] in Store.
    destruct (_ || _) in Store; [discriminate|]. now injection Store as <- _ _. }
  rewrite Keys. intro K.
  apply in_app_or in K as [K|K]; [|apply in_app_or in K as [K|[<-|[<-|K]]];
    [|tauto|tauto|apply in_app_or in K as [K|K]; [|apply in_app_or in K as [K|K]]]].
  - apply in_map_iff in K as (t & <- & T). left. apply in_or_app. right. apply in_map, OrderNames.names_present, in_map, T.
  - apply in_map_iff in K as (t & <- & T). left. apply in_or_app. left. apply in_map, OrderNames.names_present, in_map, T.
  - destruct ret; [contradiction|]. destruct K as [<-|[]]. tauto.
  - apply in_map_iff in K as (e & <- & E). right. right. right. right. left. eauto.
  - apply in_map_iff in K as ([x n] & <- & _). right. right. right. right. right. eauto.
Qed.

(** The facts about one layout that the two copies need. The emitters place
    different payloads in the frame, so we prove these facts once for any
    payload that contains the saved names. *)
Record snapshot_fits cx p d ks : Prop := {
  fits_laid : slots_laid_out cx;
  fits_origin : origin_layout cx;
  fits_slots : forall k, In k ks -> exists o, slot cx k = Some o;
  fits_apart : forall k k' o, slot cx k = Some o -> slot cx k' = Some o -> k = k';
  fits_distinct : NoDup ks;
  fits_result : In (KTmp d) ks;
  fits_keys : forall k, In k ks -> exists n, k = KTmp n \/ k = KShadow n;
  fits_pointer : exists o, slot cx (snapshot_root d) = Some o;
  fits_size : Zlength ks <= Zlength (pl_payload p)
}.

Section Layout.
Variables (md : module) (sy : symbols) (f : func) (p : plan) (d : name).
Hypothesis Valid : Validate.valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some p.
Hypothesis Site : In d (pl_sites p).

Local Lemma fits kept ks : incl kept (fr_plain (pl_frame p)) -> incl ks kept -> incl ks (pl_payload p) -> NoDup ks ->
  In (KTmp d) ks -> snapshot_fits (plan_ctx (with_payload p kept)) p d ks.
Proof.
  intros Kept Inner Sub Distinct Result. destruct (payload_shape _ _ _ _ Low Site) as (_ & _ & _ & Shape & Root).
  destruct (site_roots _ _ _ _ Low Site) as [NoAls _].
  assert (Size : locals_sized (with_payload p kept)).
  { intros x n K. exact (Amd64Lowering.validated_locals sy md f p Valid Fn Low x n (Kept _ K)). }
  destruct (plan_frame_layout _ Size) as [Laid Origin]. constructor; try assumption.
  - intros k K. apply payload_has_slot; [exact NoAls|exact (Inner _ K)|].
    intros x n ->. destruct (Shape _ (Sub _ K)) as (m & [E|E]); discriminate.
  - intros k k' o. exact (slots_injective _ k k' o Size NoAls).
  - intros k K. exact (Shape _ (Sub _ K)).
  - destruct (site_roots _ _ _ _ Low Site) as [_ (pre & Roots)].
    assert (Away : ~ In (snapshot_root d) (map buffer_root (pl_sites p))).
    { intro I. apply in_map_iff in I as (e & E & _). discriminate. }
    rewrite Roots in Root. apply in_app_or in Root as [Root|Root]; [|contradiction].
    unfold slot, plan_ctx, with_payload. cbn [pl_frame fr_plain fr_roots fr_aliases pl_blocks pl_name]. rewrite NoAls, Roots.
    destruct (fold_left plain_slot _ _) as [[slots locals] bytes].
    destruct (SelectRoots.root_offset (bytes + sixteen + eight * Zlength (pre ++ map buffer_root (pl_sites p))) _ _ slots 0 _ Root Away)
      as (o & O & _).
    destruct (fold_left (lower_slot _) _ _) as [tab j]. exists o. exact O.
  - rewrite !Zlength_correct. apply inj_le. exact (NoDup_incl_length Distinct Sub).
Qed.

(** The optimizing emitter saves every temporary. Its frame has a slot for
    each of them, because it keeps no value in a register here. *)
Theorem optimized_snapshot_fits rc : allocated_context sy f p = Some rc ->
  snapshot_fits (rc_cx rc) p d (saved_keys p).
Proof.
  intro Chosen. destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (-> & _).
  destruct (payload_shape _ _ _ _ Low Site) as (Distinct & Sub & Result & Shape & _).
  apply fits.
  - intros k K. now apply filter_In in K.
  - intros k K. apply filter_In in K as [K Here]. unfold kept_payload, rplain_keys. apply filter_In. split; [exact (Sub _ K)|].
    destruct (Shape _ K) as (n & [->| ->]); [|discriminate]. cbn [rkey_needs_slot]. now rewrite nm_find_empty.
  - intros k K. now apply filter_In in K.
  - now apply NoDup_filter.
  - apply filter_In. now split.
Qed.
Theorem reference_snapshot_fits : snapshot_fits (plan_ctx p) p d (pl_payload p).
Proof.
  destruct (payload_shape _ _ _ _ Low Site) as (Distinct & Sub & Result & _).
  rewrite <- (own_payload p) at 1. apply fits; auto using incl_refl.
Qed.
End Layout.

(** ## What the runtime must bring back

    The first copy ends with the values in the snapshot. Much later, some
    other function calls [longjmp], and the runtime sends control back to the
    line after [_setjmp]. By then the program has changed the frame. We state
    what the machine must look like at that moment for the second copy to
    work. *)

(** This is the word that the frame holds for a name, if the name has a
    slot. *)
Definition held cx s k := option_map (fun o => rd s (slot_address o s)) (slot cx k).
(** The runtime restores every root except the hidden words, which name the
    buffers themselves. *)
Definition ordinary_root p k := In k (fr_roots (pl_frame p)) /\ ~ In k (map buffer_root (pl_sites p)).

(** The state c is the one in which the function asked for the buffer, and v
    is the one in which [_setjmp] returns again. The first, second and last
    fields describe what native [_longjmp] does with the registers and the
    stack. The runtime supplies the roots. The snapshot must still be mapped
    and unchanged, which needs the collector to keep it and every other store
    to miss it. A later visit to the same call overwrites the snapshot, so c
    must belong to the latest visit. We ask only for the words that the first
    copy saved. The snapshot can be longer, but the second copy never reads
    the rest. *)
Record returned_again cx p (ks : list key) q c v : Prop := {
  again_base : regs v RBP = regs c RBP;
  again_frame : frame_placed cx v;
  again_roots : forall k, ordinary_root p k -> held cx v k = held cx c k;
  again_mapped : room cx v q (Zlength ks);
  again_words : forall i, 0 <= i < Zlength ks -> rd v (q + 8 * i) = rd c (q + 8 * i);
  again_result : get_reg S32 RAX v <> 0
}.

(** This is the result we want. The state s is the one in which control
    reached the call, and out is the one in which the function continues.
    Saved values and roots agree with s. The new result replaces the old
    one. Everything else in memory is as the runtime left it. *)
Record resumed cx p d ks s v out : Prop := {
  resumed_base : regs out RBP = regs s RBP;
  resumed_mapped : mapped out = mapped v;
  resumed_values : forall k, In k ks -> k <> KTmp d -> held cx out k = held cx s k;
  resumed_roots : forall k, ordinary_root p k -> held cx out k = held cx s k;
  resumed_result : held cx out (KTmp d) = Some (get_reg S64 RAX v);
  resumed_rest : forall k, ~ In k ks -> held cx out k = held cx v k;
  resumed_outside : forall a, a < regs s RBP - cx_size cx \/ regs s RBP <= a -> bytes out a = bytes v a
}.

(** The runtime finds a root by its number. The compiler finds it by its
    offset below %rbp. This theorem gives the offset of root number i.
    It holds for any set of values that an emitter keeps in the frame. *)
Theorem ordinary_root_index sy f p d kept k : lower_function sy f = Some p -> In d (pl_sites p) -> ordinary_root p k ->
  let cx := plan_ctx (with_payload p kept) in
  exists i, (i < ordinary_roots p)%nat /\ slot cx k = Some (cx_base cx - 16 - 8 * Z.of_nat i).
Proof.
  intros Low Site [Root Away] cx. subst cx. destruct (site_roots _ _ _ _ Low Site) as [NoAls (pre & Roots)].
  rewrite Roots in Root. apply in_app_or in Root as [Root|Root]; [|contradiction].
  unfold ordinary_roots,slot,plan_ctx,with_payload. cbn [pl_frame fr_plain fr_roots fr_aliases pl_blocks pl_name]. rewrite NoAls,Roots.
  destruct (fold_left plain_slot _ _) as [[slots locals] n].
  pose proof (SelectRoots.root_offset (n + sixteen + eight * Zlength (pre ++ map buffer_root (pl_sites p))) _ _ slots 0 _ Root Away) as H.
  destruct (fold_left (lower_slot _) _ _) as [tab j]. destruct H as (o & O & i & Range & Eq). rewrite Zlength_correct in Range.
  exists (Z.to_nat i). split; [rewrite length_app,length_map; lia|]. rewrite Z2Nat.id by lia. subst o. exact O.
Qed.

(** ## Saving and restoring one frame *)

Section Site.
Variables (cx : ctx) (p : plan) (d : name) (ks : list key).
Hypothesis Fits : snapshot_fits cx p d ks.
Hypothesis Enc : frame_encodable cx.

Local Lemma numbered : exists os, Forall2 (fun k o => slot cx k = Some o) ks os /\ NoDup os.
Proof.
  destruct Fits as [_ _ Slots Apart Distinct _ _ _ _]. clear Fits.
  induction Distinct as [|k ks' New _ IH]; [exists []; split; constructor|].
  destruct (Slots k (or_introl eq_refl)) as [o K]. destruct (IH (fun x I => Slots x (or_intror I))) as (os & All & N).
  exists (o :: os). split; [now constructor|]. constructor; [|exact N]. intro I.
  destruct (In_nth_error _ _ I) as [i E]. destruct (partner _ _ _ _ _ All E) as (x & X & S).
  rewrite (Apart _ _ _ K S) in New. exact (New (nth_error_In _ _ X)).
Qed.
(** Distinct slots all lie in a frame of at most two to the 31 bytes, so the
    displacements into the snapshot fit their instruction field too. *)
Local Lemma short : 8 * Zlength ks <= 2147483648.
Proof.
  destruct numbered as (os & All & N). destruct Fits as [Laid _ _ _ _ _ _ _ _]. unfold frame_encodable in Enc.
  rewrite Zlength_correct, (Forall2_length All). set (n := Z.to_nat (cx_size cx / 8)).
  assert (I : incl os (map (fun i => 8 * Z.of_nat i) (seq 1 n))).
  { intros x X. destruct (In_nth_error _ _ X) as [i E]. destruct (partner _ _ _ _ _ All E) as (k & _ & K).
    destruct (Laid _ _ K) as [R M]. pose proof (Z.div_mod x 8 ltac:(lia)). apply in_map_iff. exists (Z.to_nat (x / 8)).
    pose proof (Z.div_le_mono x (cx_size cx) 8 ltac:(lia) ltac:(lia)).
    pose proof (Z.div_le_mono 8 x 8 ltac:(lia) ltac:(lia)) as One. change (8 / 8) with 1 in One.
    split; [rewrite Z2Nat.id by lia; lia|]. apply in_seq. unfold n. lia. }
  pose proof (NoDup_incl_length N I) as Len. rewrite length_map, length_seq in Len.
  pose proof (Z.div_le_mono (cx_size cx) 2147483648 8 ltac:(lia) Enc) as Max.
  change (cx_size cx / 8 <= 268435456) in Max. unfold n in Len. lia.
Qed.
Local Lemma enough s q : room cx s q (Zlength (pl_payload p)) -> room cx s q (Zlength ks).
Proof.
  destruct Fits as [_ _ _ _ _ _ _ _ Size]. intros (A & B & C & D). repeat split; try lia. intros a I. apply C. lia.
Qed.

(** Words of the frame keep their values when a change lies outside it. *)
Local Lemma held_same s t : frame_placed cx s -> regs t RBP = regs s RBP ->
  (forall a, regs s RBP - cx_size cx <= a < regs s RBP -> bytes t a = bytes s a) -> forall k, held cx t k = held cx s k.
Proof.
  intros F BP Same k. unfold held. destruct (slot cx k) as [o|] eqn:K; [|reflexivity]. cbn [option_map]. f_equal.
  unfold slot_address. rewrite BP. apply same_word. intros a A. destruct Fits as [Laid _ _ _ _ _ _ _ _].
  destruct (Laid _ _ K) as [R _]. apply Same. lia.
Qed.

Local Lemma load_pointer rt hs s q : frame_placed cx s -> held cx s (snapshot_root d) = Some q ->
  run_flow rt hs (slot_load cx (snapshot_root d) "rdx") s = Some (None, set_reg S64 RDX q s, []).
Proof.
  intros F Ptr. destruct Fits as [Laid _ _ _ _ _ _ [o Here] _].
  destruct (home_facts cx Laid Enc _ _ _ F Here) as (Fit & Ea & Ok & _).
  unfold held in Ptr. rewrite Here in Ptr. cbn [option_map] in Ptr. injection Ptr as Ptr.
  unfold slot_load, with_slot. rewrite Here. unfold run_flow. cbn [forward].
  rewrite (load_step rt (hs O) "rbp" RBP "rdx" RDX (- o) s _ (or_introl (conj eq_refl eq_refl)) (or_intror (conj eq_refl eq_refl)) Fit Ea Ok).
  unfold slot_address in Ptr. rewrite Ptr. reflexivity.
Qed.

(** The first copy fills the snapshot and changes nothing else in memory. *)
Theorem save_lines_run rt hs s q : frame_placed cx s -> held cx s (snapshot_root d) = Some q ->
  room cx s q (Zlength (pl_payload p)) ->
  exists t, run_flow rt hs (save_lines cx d ks) s = Some (None,t,[]) /\
    regs t RBP = regs s RBP /\ mapped t = mapped s /\
    (forall i k, nth_error ks i = Some k -> held cx s k = Some (rd t (q + 8 * Z.of_nat i))) /\
    (forall a, a < q \/ q + 8 * Zlength ks <= a -> bytes t a = bytes s a) /\
    forall k, held cx t k = held cx s k.
Proof.
  intros F Ptr Room. apply enough in Room. destruct numbered as (os & All & _). pose proof short as Short.
  pose proof Fits as [Laid _ _ _ _ _ _ _ _]. set (u := set_reg S64 RDX q s).
  assert (Range : 0 <= q < size_modulus S64).
  { unfold held in Ptr. destruct (slot cx _); [|discriminate]. injection Ptr as <-. apply read_at_range. }
  assert (Q : get_reg S64 RDX u = q) by (unfold u; rewrite get_set_reg_same by reflexivity; now apply wrap_small).
  destruct (copy_out cx rt Laid Enc ks os All (advance hs (slot_load cx (snapshot_root d) "rdx")) u q 0) as (t & Run & Regs & Map & Words & Out);
    try assumption; try lia; [now rewrite Z.add_0_r|].
  assert (BP : regs t RBP = regs s RBP) by (rewrite Regs by discriminate; reflexivity).
  assert (Keep : forall a, a < q \/ q + 8 * Zlength ks <= a -> bytes t a = bytes s a).
  { intros a A. rewrite Out by lia. reflexivity. }
  exists t. split; [|split; [exact BP|split; [rewrite Map; reflexivity|split; [|split; [exact Keep|]]]]].
  - unfold save_lines. rewrite run_flow_app, (load_pointer _ _ _ _ F Ptr), record_empty. exact Run.
  - intros i k E. destruct (partner' _ _ _ _ _ All E) as (o & O & K). unfold held. rewrite K. cbn [option_map].
    f_equal. symmetry. rewrite <- (Z.add_0_r q). rewrite (Words _ _ O). reflexivity.
  - apply held_same; [exact F|exact BP|]. intros a A. apply Keep. destruct Room as (_ & _ & _ & Away). lia.
Qed.

(** The second copy runs when the result is not zero. It brings the saved
    values back and then stores the result. *)
Theorem return_lines_run rt hs b index s c v q : regs c RBP = regs s RBP -> frame_placed cx s ->
  (forall k, held cx c k = held cx s k) -> held cx s (snapshot_root d) = Some q ->
  (forall i k, nth_error ks i = Some k -> held cx s k = Some (rd c (q + 8 * Z.of_nat i))) ->
  ordinary_root p (snapshot_root d) -> (forall k, ordinary_root p k -> ~ In k ks) ->
  returned_again cx p ks q c v ->
  exists out, run_flow rt hs (return_lines cx b index d ks) v = Some (None,out,[]) /\ resumed cx p d ks s v out.
Proof.
  intros BC F Keep Ptr Saved Pointer Separate [Base Fv Roots Room Words Result].
  destruct numbered as (os & All & N). pose proof short as Short. pose proof Fits as [Laid _ _ Apart _ Here _ _ _].
  destruct (In_nth_error _ _ Here) as [j J]. destruct (partner' _ _ _ _ _ All J) as (r & R & Kd).
  assert (BP : regs v RBP = regs s RBP) by congruence.
  set (v1 := set_flags (hs O) (binary_flags BTest S32 (get_reg S32 RAX v) (get_reg S32 RAX v)) v).
  assert (Test : flow_step rt (hs O) (ins "test" "l" [reg "eax"; reg "eax"]) v = Some (None,v1,[])) by reflexivity.
  assert (Jump : flow_step rt (hs 1%nat) (ins0 "jz" [sym (local_label cx b index "setjmp_done")]) v1 = Some (None,v1,[])).
  { change (Some (if Z.land (get_reg S32 RAX v) (get_reg S32 RAX v) =? 0 then Some (local_label cx b index "setjmp_done") else None, v1,
      @nil (string * machine)) = Some (None,v1,[])). rewrite Z.land_diag. apply Z.eqb_neq in Result. now rewrite Result. }
  assert (Fv1 : frame_placed cx v1) by exact (frame_placed_preserved _ _ _ Fv eq_refl eq_refl).
  assert (P1 : held cx v1 (snapshot_root d) = Some q).
  { change (held cx v (snapshot_root d) = Some q). now rewrite (Roots _ Pointer), Keep. }
  set (u := set_reg S64 RDX q v1).
  assert (Range : 0 <= q < size_modulus S64).
  { unfold held in Ptr. destruct (slot cx _); [|discriminate]. injection Ptr as <-. apply read_at_range. }
  assert (Q : get_reg S64 RDX u = q) by (unfold u; rewrite get_set_reg_same by reflexivity; now apply wrap_small).
  set (hs2 := fun i => hs (S (S i))).
  destruct (copy_back cx rt Laid Enc ks os All N (advance hs2 (slot_load cx (snapshot_root d) "rdx")) u q 0) as (t & Run & Regs & Map & Values & Out);
    try assumption; try lia; [now rewrite Z.add_0_r|]. change (regs u RBP) with (regs v RBP) in *.
  assert (BT : regs t RBP = regs v RBP) by (rewrite Regs by discriminate; reflexivity).
  assert (AX : get_reg S64 RAX t = get_reg S64 RAX v) by (unfold get_reg; rewrite Regs by discriminate; reflexivity).
  assert (Ft : frame_placed cx t) by exact (frame_placed_preserved _ _ _ Fv BT Map).
  destruct (home_facts cx Laid Enc _ _ _ Ft Kd) as (Fit & Ea & Ok & Rr). rewrite BT in Ea, Ok.
  set (out := set_bytes (write_at S64 (bytes t) (regs v RBP - r) (get_reg S64 RAX t)) t).
  assert (Last : forall a, a < regs v RBP - r \/ regs v RBP - r + 8 <= a -> bytes out a = bytes t a).
  { intros a A. apply write_bytes_outside. exact A. }
  assert (Other : forall k o, slot cx k = Some o -> k <> KTmp d -> held cx out k = Some (rd t (regs v RBP - o))).
  { intros k o K Ne. unfold held, slot_address. rewrite K. cbn [option_map]. f_equal. change (regs out RBP) with (regs t RBP). rewrite BT.
    apply same_word. intros a A. apply Last. pose proof (slots_apart _ _ _ _ _ Laid K Kd) as Gap.
    destruct (Z.eq_dec o r) as [->|Neq]; [contradiction (Ne (Apart _ _ _ K Kd))|]. specialize (Gap Neq). lia. }
  assert (Rest : forall k, ~ In k ks -> held cx out k = held cx v k).
  { intros k No. destruct (slot cx k) as [o|] eqn:K; [|unfold held; now rewrite K].
    rewrite (Other _ _ K) by (intros ->; contradiction). unfold held, slot_address. rewrite K. cbn [option_map]. f_equal.
    apply same_word. intros a A. rewrite Out; [reflexivity|]. intros o' I. destruct (In_nth_error _ _ I) as [i E].
    destruct (partner _ _ _ _ _ All E) as (k' & E' & K'). pose proof (slots_apart _ _ _ _ _ Laid K K') as Gap.
    destruct (Z.eq_dec o o') as [->|Neq]; [|specialize (Gap Neq); lia].
    rewrite (Apart _ _ _ K K') in No. contradiction (No (nth_error_In _ _ E')). }
  exists out. split.
  - unfold return_lines. cbn [app]. rewrite (step_two rt hs _ _ _ _ _ _ Test Jump). fold hs2.
    rewrite run_flow_app, (load_pointer rt hs2 _ _ Fv1 P1), record_empty. fold u.
    match goal with |- forward _ ?h ?ls None _ = _ => change (run_flow rt h ls u = Some (None,out,[])) end.
    rewrite run_flow_app, Run, record_empty.
    unfold slot_store, with_slot. rewrite Kd. cbn [app]. unfold run_flow. cbn [forward].
    match goal with |- context [flow_step rt ?h (label ?l) t] =>
      change (flow_step rt h (label l) t) with (Some (@None string, t, @nil (string * machine))) end. cbv iota beta.
    rewrite (store_step rt _ "rbp" RBP "rax" RAX (- r) t _ (or_introl (conj eq_refl eq_refl)) (or_intror (conj eq_refl eq_refl)) Fit Ea Ok).
    reflexivity.
  - constructor.
    + change (regs t RBP = regs s RBP). congruence.
    + exact Map.
    + intros k I Ne. destruct (In_nth_error _ _ I) as [i E]. destruct (partner' _ _ _ _ _ All E) as (o & O & K).
      rewrite (Other _ _ K Ne), (Values _ _ O), (Saved _ _ E). f_equal. rewrite Z.add_0_r.
      change (rd v (q + 8 * Z.of_nat i) = rd c (q + 8 * Z.of_nat i)). apply Words.
      pose proof (proj1 (nth_error_Some ks i) ltac:(congruence)). rewrite Zlength_correct. lia.
    + intros k O. rewrite (Rest _ (Separate _ O)), (Roots _ O). apply Keep.
    + unfold held, slot_address. rewrite Kd. cbn [option_map]. f_equal. change (regs out RBP) with (regs t RBP). rewrite BT.
      unfold out. cbn [set_bytes bytes]. rewrite read_write_at_same, AX. apply wrap_small, get_reg_range.
    + exact Rest.
    + intros a A. rewrite <- BP in A. rewrite Last by lia. rewrite Out; [reflexivity|]. intros o I.
      destruct (In_nth_error _ _ I) as [i E]. destruct (partner _ _ _ _ _ All E) as (k & _ & K).
      destruct (Laid _ _ K) as [Ro _]. lia.
Qed.
End Site.

(** ## The lines between the two copies

    The runtime copies the roots when the function asks for the buffer. That
    request comes after the first copy, so we must know that the lines in
    between leave the frame alone. They only load the three arguments. *)

Local Definition plain l := forall rt h a dst b now, flow_step rt h l a = Some (dst,b,now) ->
  dst = None /\ now = [] /\ bytes b = bytes a /\ mapped b = mapped a /\ regs b RBP = regs a RBP.
Local Lemma plain_load op sf z o r R :
  (op,sf,z,r,R) = ("mov","q",S64,"rdi",RDI) \/ (op,sf,z,r,R) = ("mov","l",S32,"ecx",RCX) ->
  plain (ins op sf [mem o "rbp"; reg r]).
Proof.
  intros Case rt h a dst b now E.
  assert (D : decode_line (ins op sf [mem o "rbp"; reg r]) = if fits_signed S32 o then Some (ILoad z (mkAddress RBP o) R) else None)
    by (destruct Case as [C|C]; injection C as -> -> -> -> ->; lazy -[fits_signed]; now destruct (fits_signed S32 o)).
  assert (More : extra_step rt h (ins op sf [mem o "rbp"; reg r]) a = None)
    by (destruct Case as [C|C]; injection C as -> -> -> -> ->; reflexivity).
  assert (Ne : R <> RBP) by (destruct Case as [C|C]; injection C as _ _ _ _ ->; discriminate).
  assert (Check : check_step h (ins op sf [mem o "rbp"; reg r]) a =
    match decode_line (ins op sf [mem o "rbp"; reg r]) with
    | Some i => match step h i a with Next t => Some (None,t) | Fault _ => None end | None => None end)
    by (destruct Case as [C|C]; injection C as -> -> -> -> ->; reflexivity).
  unfold flow_step in E. rewrite More, Check, D in E. destruct (fits_signed S32 o); [|discriminate]. cbn [step] in E.
  destruct (accessible _ _ _); [|discriminate]. injection E as <- <- <-. repeat split.
  destruct R; try reflexivity. contradiction.
Qed.
Local Lemma plain_immediate n r R : (r,R) = ("edx",RDX) \/ (r,R) = ("ecx",RCX) -> plain (ins "mov" "l" [imm n; reg r]).
Proof.
  intros Case rt h a dst b now E.
  assert (D : decode_line (ins "mov" "l" [imm n; reg r]) = if immediate_fits S32 n then Some (IMov S32 (SImm n) R) else None)
    by (destruct Case as [C|C]; injection C as -> ->; lazy -[immediate_fits]; now destruct (immediate_fits S32 n)).
  assert (More : extra_step rt h (ins "mov" "l" [imm n; reg r]) a = None) by reflexivity.
  assert (Check : check_step h (ins "mov" "l" [imm n; reg r]) a =
    match decode_line (ins "mov" "l" [imm n; reg r]) with
    | Some i => match step h i a with Next t => Some (None,t) | Fault _ => None end | None => None end) by reflexivity.
  unfold flow_step in E. rewrite More, Check, D in E. destruct (immediate_fits S32 n); [|discriminate]. cbn [step] in E.
  injection E as <- <- <-. destruct Case as [C|C]; injection C as _ ->; repeat split.
Qed.
Local Lemma plain_lea o : plain (ins "lea" "q" [mem o "rbp"; reg "rsi"]).
Proof.
  intros rt h a dst b now E.
  change (match memory_operand (mem o "rbp") with
    | Some m => Some (@None string, set_reg S64 RSI (effective_address m a) a, @nil (string * machine))
    | None => None end = Some (dst,b,now)) in E.
  destruct (memory_operand _); [|discriminate]. injection E as <- <- <-. repeat split.
Qed.
Local Lemma plain_symbol name : plain (ins "lea" "q" [rip name; reg "rcx"]).
Proof.
  intros rt h a dst b now E.
  change (match symbol_address rt name with
    | Some m => Some (@None string, set_reg S64 RCX m a, @nil (string * machine)) | None => None end = Some (dst,b,now)) in E.
  destruct (symbol_address _ _); [|discriminate]. injection E as <- <- <-. repeat split.
Qed.
Local Lemma plain_missing what : Forall plain (todo what).
Proof. constructor; [|constructor]. intros rt h a dst b now E. discriminate E. Qed.

Lemma request_keeps_memory rt hs cx kind mask jb s g t tr :
  run_flow rt hs (request_lines cx kind mask jb) s = Some (g,t,tr) ->
  g = None /\ tr = [] /\ bytes t = bytes s /\ mapped t = mapped s /\ regs t RBP = regs s RBP.
Proof.
  assert (All : Forall plain (request_lines cx kind mask jb)).
  { unfold request_lines. apply Forall_app. split; [|constructor; [|constructor]].
    - unfold slot_load, with_slot. destruct (slot cx KThread); [|apply plain_missing].
      constructor; [|constructor]. eapply plain_load. now left.
    - apply plain_lea.
    - eapply plain_immediate. now left.
    - destruct mask as [n|n|n]; cbn [load class_half].
      + unfold with_slot. destruct (slot cx (KTmp n)); [|apply plain_missing].
        constructor; [|constructor]. eapply plain_load. now right.
      + constructor; [|constructor]. eapply plain_immediate. now right.
      + constructor; [|constructor]. apply plain_symbol. }
  revert hs s g t tr. induction All as [|l ls P _ IH]; intros hs s g t tr Run.
  - injection Run as <- <- <-. repeat split.
  - unfold run_flow in Run. cbn [forward] in Run. destruct (flow_step rt (hs O) l s) as [[[dst b] now]|] eqn:E; [|discriminate].
    destruct (P _ _ _ _ _ _ E) as (-> & -> & B & M & R). rewrite record_empty in Run.
    destruct (IH _ _ _ _ _ Run) as (-> & -> & B' & M' & R'). repeat split; congruence.
Qed.

(** ## The lines that store the buffer

    The runtime saves the registers when the function calls [_setjmp], but
    the first copy ran earlier, before the function asked for its buffer. A
    jump therefore brings back the right frame only if %rbp is the same at
    both calls. The lines in between store the buffer for the user. That
    store can call two more functions of the runtime. We prove that the lines
    never write %rbp and that they call nothing else. Each of the two
    functions owes the same about %rbp, as every C function does. *)
Definition store_helpers := ["filc_object_ensure_aux_ptr_outline";"filc_store_barrier_for_lower_slow"].
Local Abbreviation rbp s := (get_reg S64 RBP s).
(** A line either leaves %rbp alone and calls nothing, or it is a call of
    one of the two functions. *)
Local Definition steady l := forall rt h a dst b now, flow_step rt h l a = Some (dst,b,now) ->
  (now = [] /\ rbp b = rbp a) \/ exists f, In f store_helpers /\ now = [(f,a)] /\ call_helper rt f a = Some b.

(** One machine instruction spares %rbp unless it names it as its target. *)
Local Definition spares i := let other d := negb (gpr_eqb d RBP) in match i with
  | IMov _ _ d | ILoad _ _ d => other d
  | IStore _ _ _ => true
  | IBinary o _ _ d => negb (binary_writes o) || other d
  | _ => false end.
Local Lemma other_reg z d x s : negb (gpr_eqb d RBP) = true -> rbp (set_reg z d x s) = rbp s.
Proof. destruct d; try discriminate; intros _; destruct z; reflexivity. Qed.
Local Lemma spared h i s t : spares i = true -> step h i s = Next t -> rbp t = rbp s.
Proof.
  destruct i; try discriminate; cbn [spares step]; intros Sp E.
  - injection E as <-. now apply other_reg.
  - destruct (accessible _ _ _); [|discriminate]. injection E as <-. now apply other_reg.
  - destruct (accessible _ _ _); [|discriminate]. now injection E as <-.
  - injection E as <-. change (rbp (set_flags ?h ?f ?u)) with (rbp u).
    destruct (binary_writes _); [|reflexivity]. cbn [negb orb] in Sp. now apply other_reg.
Qed.

Local Lemma steady_decoded l : (forall i, decode_line l = Some i -> spares i = true) ->
  (forall h s, check_step h l s = match decode_line l with Some i => match step h i s with Next t => Some (None,t) | Fault _ => None end | None => None end) ->
  (forall rt h s, extra_step rt h l s = None) -> steady l.
Proof.
  intros Sp Ck Ex rt h a dst b now E. unfold flow_step in E. rewrite Ck,Ex in E.
  destruct (decode_line l) as [i|]; [|discriminate]. destruct (step h i a) eqn:St; [|discriminate]. injection E as <- <- <-.
  left. split; [reflexivity|exact (spared _ _ _ _ (Sp _ eq_refl) St)].
Qed.
Local Ltac decoded := apply steady_decoded; [intros i D; lazy -[fits_signed immediate_fits wide_immediate_fits] in D;
  repeat match type of D with context [if ?x then Some _ else None] => destruct x end; cbv iota in D; try discriminate D; injection D as <-; reflexivity|
  reflexivity|reflexivity].
Local Lemma steady_jump op target : In op ["jz";"jnz";"jb";"ja";"je"] -> steady (ins0 op [sym target]).
Proof.
  intros I rt h a dst b now E. cbn [In] in I.
  repeat destruct I as [<-|I]; try contradiction; unfold flow_step in E; cbn in E; injection E as _ <- <-; now left.
Qed.
Local Lemma steady_label x : steady (label x).
Proof. intros rt h a dst b now E. unfold flow_step in E. cbn in E. injection E as _ <- <-. now left. Qed.
Local Lemma steady_call f : In f store_helpers -> steady (ins0 "call" [plt f]).
Proof.
  intros I rt h a dst b now E.
  change (match call_helper rt f a with Some t => Some (@None string,t,[(f,a)]) | None => None end = Some (dst,b,now)) in E.
  destruct (call_helper rt f a) as [t|] eqn:H; [|discriminate]. injection E as <- <- <-. right. exists f. auto.
Qed.
Local Lemma steady_lea o b r R : sized_register S64 (reg r) = Some R -> R <> RBP -> steady (ins "lea" "q" [mem o b; reg r]).
Proof.
  intros D N rt h a dst c now E.
  change (match memory_operand (mem o b), sized_register S64 (reg r) with
    | Some m, Some x => Some (@None string, set_reg S64 x (effective_address m a) a, @nil (string * machine)) | _,_ => None end = Some (dst,c,now)) in E.
  rewrite D in E. destruct (memory_operand _); [|discriminate]. injection E as <- <- <-. left. split; [reflexivity|]. apply other_reg. now destruct R.
Qed.
Local Lemma steady_symbol op name r R : (op = "lea" \/ op = "mov") -> sized_register S64 (reg r) = Some R -> R <> RBP ->
  steady (ins op "q" [if String.eqb op "lea" then rip name else gotpcrel name; reg r]).
Proof.
  intros Op D N rt h a dst c now E.
  assert (E' : symbolic_address rt name r a = Some (dst,c,now)) by (destruct Op as [->| ->]; exact E).
  unfold symbolic_address in E'. rewrite D in E'. destruct (symbol_address _ _); [|discriminate]. injection E' as <- <- <-.
  left. split; [reflexivity|]. apply other_reg. now destruct R.
Qed.
Local Lemma steady_index_store d : steady (ins "mov" "q" [reg "rsi"; mem_index d "rdx" "r8"]).
Proof.
  intros rt h a dst c now E. change (indexed_move true (LInt d) "rdx" "r8" "rsi" a = Some (dst,c,now)) in E.
  unfold indexed_move in E. destruct (indexed_address _ _ _ _); [|discriminate]. destruct (sized_register _ _); [|discriminate].
  destruct (accessible _ _ _); [|discriminate]. injection E as <- <- <-. now left.
Qed.
Local Lemma steady_memory_compare : steady (ins "cmp" "l" [imm 0; mem 0 "rax"]).
Proof.
  intros rt h a dst c now E.
  change (match memory_operand (mem 0 "rax") with
    | Some m => let p := effective_address m a in
        if immediate_fits S32 0 && accessible S32 p a then
          Some (@None string, set_flags h (binary_flags BCmp S32 (read_at S32 (bytes a) p) (wrap S32 0)) a, @nil (string * machine)) else None
    | None => None end = Some (dst,c,now)) in E.
  destruct (memory_operand _); [|discriminate]. cbv zeta in E. destruct (_ && _); [|discriminate]. injection E as <- <- <-. now left.
Qed.
Local Lemma steady_flag_test n o : steady (ins "test" "b" [imm n; mem o "rcx"]).
Proof.
  intros rt h a dst c now E. unfold flow_step in E.
  change (match match memory_operand (mem o "rcx") with
    | Some m => let p := effective_address m a in
        if immediate_fits S8 n && accessible S8 p a then
          Some (@None string, set_flags h (binary_flags BTest S8 (read_at S8 (bytes a) p) (wrap S8 n)) a) else None
    | None => None end with Some (g,t) => Some (g,t,@nil (string * machine)) | None => extra_step rt h (ins "test" "b" [imm n; mem o "rcx"]) a end
    = Some (dst,c,now)) in E.
  destruct (memory_operand _); [|discriminate E]. cbv zeta in E. destruct (_ && _); [|discriminate E]. injection E as <- <- <-. now left.
Qed.
Local Lemma steady_todo what : Forall steady (todo what).
Proof. constructor; [|constructor]. intros rt h a dst b now E. discriminate E. Qed.

Local Lemma steady_slot cx k f : (forall o, steady (f o)) -> Forall steady (with_slot cx k (fun o => [f o])).
Proof. intro H. unfold with_slot. destruct (slot cx k); [constructor; [apply H|constructor]|apply steady_todo]. Qed.
Local Lemma steady_slot_load cx k r : In r ["rax";"rcx";"rdx";"rsi";"rdi";"r8";"r9"] -> Forall steady (slot_load cx k r).
Proof. intro I. apply steady_slot. intro o. cbn [In] in I. repeat destruct I as [<-|I]; try contradiction; decoded. Qed.
Local Lemma steady_slot_store cx k r : In r ["rax";"rcx";"rdx"] -> Forall steady (slot_store cx r k).
Proof. intro I. apply steady_slot. intro o. cbn [In] in I. repeat destruct I as [<-|I]; try contradiction; decoded. Qed.
Local Lemma steady_constant n r : In r ["rax";"r9"] -> steady (ins "movabs" "q" [imm n; reg r]).
Proof. cbn [In]. intro I. repeat destruct I as [<-|I]; try contradiction; decoded. Qed.
Local Lemma steady_lower cx v r : In r ["rcx";"rsi"] -> Forall steady (lower_load cx v r).
Proof.
  intro I. destruct v; cbn [lower_load]; [apply steady_slot_load; cbn [In] in *; tauto| |apply steady_todo].
  constructor; [|constructor]. cbn [In] in I. repeat destruct I as [<-|I]; try contradiction; decoded.
Qed.
Local Lemma steady_word cx v r : In r ["a";"r9"] -> Forall steady (load cx v L r).
Proof.
  intro I. destruct v; cbn [load class_half].
  - apply steady_slot. intro o. cbn [In] in I. repeat destruct I as [<-|I]; try contradiction; decoded.
  - constructor; [|constructor]. apply steady_constant. cbn [In] in I |- *. repeat destruct I as [<-|I]; try contradiction; cbn; tauto.
  - constructor; [|constructor]. cbn [In] in I. repeat destruct I as [<-|I]; try contradiction;
      [apply (steady_symbol "lea" _ _ RAX)|apply (steady_symbol "lea" _ _ R9)]; try discriminate; try reflexivity; now left.
Qed.
Local Lemma steady_flight cx v : Forall steady (flight_load cx v).
Proof. apply Forall_app. split; [apply steady_word|apply steady_lower]; cbn; tauto. Qed.

Local Lemma publish_steady cx b index d buf : Forall steady (publish_lines cx b index d buf).
Proof.
  unfold publish_lines,checked_pointer_store.
  cbn [access_check upper_check write_check align_check ck_size ck_write ck_align app Z.eqb Pos.eqb orb
    flat_map Validate.store_effects pointer_store_effect aux_of_lower].
  repeat first [apply steady_slot_load; cbn; tauto|apply steady_slot_store; cbn; tauto|apply steady_flight|apply steady_lower; cbn; tauto
    |apply steady_word; cbn; tauto|apply Forall_app; split|apply Forall_cons|apply Forall_nil
    |apply steady_jump; cbn; tauto|apply steady_label|apply steady_call; cbn; tauto|apply steady_index_store|apply steady_flag_test
    |apply steady_memory_compare|apply (steady_lea _ _ _ RSI); [reflexivity|discriminate]
    |apply (steady_symbol "mov" _ _ RAX); [now right|reflexivity|discriminate]|apply steady_constant; cbn; tauto|decoded].
Qed.
(** These functions return with the %rbp that they were given. *)
Definition callees_keep rt (tr : calls) := forall f v t, In (f,v) tr -> call_helper rt f v = Some t -> rbp t = rbp v.
Local Lemma steady_run rt ls : Forall steady ls -> forall hs g s g' t tr, forward rt hs ls g s = Some (g',t,tr) ->
  (forall f v, In (f,v) tr -> In f store_helpers) /\ (callees_keep rt tr -> rbp t = rbp s).
Proof.
  induction 1 as [|l ls One _ IH]; intros hs g s g' t tr Run.
  - injection Run as _ <- <-. split; [intros f v []|reflexivity].
  - cbn [forward] in Run. destruct g as [x|]; [exact (IH _ _ _ _ _ _ Run)|].
    destruct (flow_step rt (hs O) l s) as [[[dst u] now]|] eqn:E; [|discriminate].
    destruct (forward _ _ ls dst u) as [[[g1 t1] tr1]|] eqn:Rest; [|discriminate]. injection Run as <- <- <-.
    destruct (IH _ _ _ _ _ _ Rest) as [Names Keep].
    destruct (One _ _ _ _ _ _ E) as [[-> Same]|(f & I & -> & Call)].
    + split; [exact Names|]. intro K. now rewrite (Keep K).
    + split; [intros f' v [Eq|J]; [injection Eq as <- _; exact I|exact (Names _ _ J)]|].
      intro K. rewrite Keep by (intros f' v w J; apply K; now right). exact (K _ _ _ (or_introl eq_refl) Call).
Qed.
(** Every function that the lines call is one of the two, and %rbp changes
    only if one of them changes it. *)
Theorem publish_keeps_base rt hs cx b index d buf s g t tr : run_flow rt hs (publish_lines cx b index d buf) s = Some (g,t,tr) ->
  (forall f v, In (f,v) tr -> In f store_helpers) /\ (callees_keep rt tr -> rbp t = rbp s).
Proof. apply steady_run, publish_steady. Qed.

(** ## Every compiled function

    We now put the pieces together for the code that the compiler prints.
    The caller supplies a mapped frame of at most two to the 31 bytes and a
    snapshot at the address in its root. The function's entry code asks the
    collector for one word per name in the plan, and that is the size we use
    when control first reaches the call. *)

Local Lemma roots_are_lowers sy f p k : lower_function sy f = Some p -> In k (fr_roots (pl_frame p)) ->
  (exists n, k = KLower n) \/ exists x, k = KStackAux x.
Proof.
  unfold lower_function. intros L. destruct (Fuse.fused_blocks _ _) as [bs|]; [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr payload] count]|] eqn:Frame in L; [|discriminate].
  destruct (all_some _ _) in L; [|discriminate]. destruct (public_object _) in L; [|discriminate].
  injection L as <-. cbn [pl_frame fst snd]. unfold frame_of in Frame.
  destruct (temp_storage _ _ _ _) as [[[keys lowers] als]|] eqn:Store; [|discriminate].
  injection Frame as <- _ _. cbn [fr_roots]. rewrite !in_app_iff. intros [K|[K|[K|[K|K]]]].
  - left. destruct (setjmp_sites bs); cbn [temp_storage] in Store.
    + destruct (FrameSlots.temp_slots _ _ _) in Store; [|discriminate]. injection Store as _ <- _.
      apply in_map_iff in K as (m & <- & _). eauto.
    + destruct (_ || _) in Store; [discriminate|]. injection Store as _ <- _.
      apply in_flat_map in K as ([m cl] & _ & K). destruct cl; try contradiction. destruct K as [<-|[]]. eauto.
  - left. apply in_flat_map in K as ([m cl] & _ & K). destruct cl; try contradiction. destruct K as [<-|[]]. eauto.
  - left. apply in_map_iff in K as (m & <- & _). eauto.
  - right. apply in_map_iff in K as (m & <- & _). eauto.
  - left. apply in_map_iff in K as (m & <- & _). eauto.
Qed.

Local Lemma whole_visit sy f p d cx ks rt hs s q : lower_function sy f = Some p -> In d (pl_sites p) ->
  snapshot_fits cx p d ks -> frame_encodable cx ->
  frame_placed cx s -> held cx s (snapshot_root d) = Some q -> room cx s q (Zlength (pl_payload p)) ->
  exists t, run_flow rt hs (save_lines cx d ks) s = Some (None,t,[]) /\ (forall k, held cx t k = held cx s k) /\
    forall hs1 kind mask jb g c tr, run_flow rt hs1 (request_lines cx kind mask jb) t = Some (g,c,tr) ->
      g = None /\ tr = [] /\ (forall k, held cx c k = held cx s k) /\
      forall hs2 b index v, returned_again cx p ks q c v ->
        exists out, run_flow rt hs2 (return_lines cx b index d ks) v = Some (None,out,[]) /\ resumed cx p d ks s v out.
Proof.
  intros Low Site Fits Enc F Ptr Room.
  destruct (save_lines_run _ _ _ _ Fits Enc rt hs s q F Ptr Room) as (t & Run & BP & _ & Words & _ & Keep).
  exists t. split; [exact Run|]. split; [exact Keep|]. intros hs1 kind mask jb g c tr Req.
  destruct (request_keeps_memory _ _ _ _ _ _ _ _ _ _ Req) as (-> & -> & B & _ & R).
  assert (Keep' : forall k, held cx c k = held cx s k).
  { intro k. rewrite <- Keep. unfold held, slot_address. now rewrite B, R. }
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Keep'|]. intros hs2 b index v Back.
  apply (return_lines_run _ _ _ _ Fits Enc rt hs2 b index s c v q); try assumption.
  - congruence.
  - intros i k E. rewrite B. exact (Words i k E).
  - destruct (payload_shape _ _ _ _ Low Site) as (_ & _ & _ & _ & I). split; [exact I|].
    intro Bad. apply in_map_iff in Bad as (e & E & _). discriminate.
  - intros k [I _] K. destruct (fits_keys _ _ _ _ Fits _ K) as (n & E).
    destruct (roots_are_lowers _ _ _ _ Low I) as [[m ->]|[x ->]]; destruct E; discriminate.
Qed.

Section Compiled.
Variables (md : module) (sy : symbols) (f : func) (p : plan) (d : name).
Hypothesis Valid : Validate.valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some p.
Hypothesis Site : In d (pl_sites p).

(** The optimizing emitter prints these lines for the call. It adds one
    store at the end, because a signal handler can run while the frame names
    an origin that cannot catch an exception and can jump back from there.
    The store puts the call's own [[origin]] back. *)
Theorem optimized_site_lines rc : allocated_context sy f p = Some rc -> exists jb,
  slot (rc_cx rc) (buffer_root d) = Some jb /\
  forall b index kind buf mask, raction_lines rc b index (AReturnsTwice d kind buf mask (pl_payload p)) =
    save_lines (rc_cx rc) d (saved_keys p) ++ request_lines (rc_cx rc) kind mask jb ++
    ins0 "call" [plt "filc_jmp_buf_recreate"] :: publish_lines (rc_cx rc) b index d buf ++
    ins0 "call" [plt "_setjmp"] :: return_lines (rc_cx rc) b index d (saved_keys p) ++ origin_store (rc_cx rc) "c".
Proof.
  intro Chosen. destruct (setjmp_frame _ _ _ _ _ _ Valid Fn Low Chosen Site) as [Only _].
  destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (Cx & _).
  destruct (hidden_root_index _ _ _ (kept_payload p) _ Low Site) as (n & _ & _ & S & _). rewrite <- Cx in S.
  eexists. split; [exact S|]. intros b index kind buf mask. cbn [raction_lines]. rewrite Only.
  fold (saved_keys p). rewrite (setjmp_lines_parts _ _ _ _ _ _ _ _ _ S).
  repeat (rewrite <- app_assoc; cbn [app]). reflexivity.
Qed.

(** This is the main theorem. The code reaches the call in the state s and
    saves its values. It asks the runtime for a buffer in the state c. At
    any later time [_setjmp] can return again, in a state v that meets the
    demands on the runtime. The function then continues with the saved
    values, the restored roots, the new result and its own origin. *)
Theorem optimized_second_return rc rt hs origin s q : allocated_context sy f p = Some rc ->
  let cx := rc_cx rc in let ks := saved_keys p in
  frame_encodable cx -> call_origin rt cx origin ->
  frame_placed cx s -> held cx s (snapshot_root d) = Some q -> room cx s q (Zlength (pl_payload p)) ->
  exists t, run_flow rt hs (save_lines cx d ks) s = Some (None,t,[]) /\ (forall k, held cx t k = held cx s k) /\
    forall hs1 kind mask jb g c tr, run_flow rt hs1 (request_lines cx kind mask jb) t = Some (g,c,tr) ->
      g = None /\ tr = [] /\ (forall k, held cx c k = held cx s k) /\
      forall hs2 b index v, returned_again cx p ks q c v ->
        exists out, run_flow rt hs2 (return_lines cx b index d ks ++ origin_store cx "c") v = Some (None,out,[]) /\
          resumed cx p d ks s v out /\ rd out (origin_address cx out) = origin.
Proof.
  intros Chosen cx ks Enc Org F Ptr Room. subst cx ks.
  pose proof (optimized_snapshot_fits _ _ _ _ _ Valid Fn Low Site _ Chosen) as Fits.
  destruct (whole_visit _ _ _ _ _ _ rt hs s q Low Site Fits Enc F Ptr Room) as (t & Run & Keep & Next).
  exists t. split; [exact Run|]. split; [exact Keep|]. intros hs1 kind mask jb g c tr Req.
  destruct (Next _ _ _ _ _ _ _ Req) as (G & T & Keep' & Back). split; [exact G|]. split; [exact T|]. split; [exact Keep'|].
  intros hs2 b index v Again. destruct (Back hs2 b index v Again) as (w & Ret & [A B C D E G' H]).
  pose proof Fits as [_ Above _ _ _ _ _ _ _].
  assert (Fw : frame_placed (rc_cx rc) w).
  { eapply frame_placed_preserved; [exact (again_frame _ _ _ _ _ _ Again)| |exact B].
    rewrite A. destruct (request_keeps_memory _ _ _ _ _ _ _ _ _ _ Req) as (_ & _ & _ & _ & R).
    destruct (save_lines_run _ _ _ _ Fits Enc rt hs s q F Ptr Room) as (t' & Run' & BP & _).
    pose proof (eq_trans (eq_sym Run) Run') as Eq. injection Eq as <-. rewrite (again_base _ _ _ _ _ _ Again). congruence. }
  exists (with_origin (rc_cx rc) w origin). split; [|split].
  - rewrite run_flow_app. rewrite Ret, record_empty. exact (origin_store_correct rt _ _ w origin Enc Fw Above Org).
  - assert (Same : forall k, held (rc_cx rc) (with_origin (rc_cx rc) w origin) k = held (rc_cx rc) w k).
    { intro k. unfold held. destruct (slot (rc_cx rc) k) as [o|] eqn:K; [|reflexivity]. cbn [option_map]. f_equal.
      exact (slot_after_origin _ w origin k o Above K). }
    constructor; try (intros; rewrite Same; auto; fail).
    + exact A.
    + exact B.
    + intros a O. rewrite <- (H a O). apply write_bytes_outside. unfold origin_address, eight. destruct Above as [Base _].
      rewrite A. change (Z.of_nat (size_bytes S64)) with 8. lia.
  - exact (proj2 (proj2 (proj2 (with_origin_saved rt _ w origin Org)))).
Qed.

(** The reference emitter prints the same two copies. It also saves the
    shadows of the phis and does not store the origin again. *)
Theorem reference_second_return rt hs s q :
  let cx := plan_ctx p in let ks := pl_payload p in frame_encodable cx ->
  frame_placed cx s -> held cx s (snapshot_root d) = Some q -> room cx s q (Zlength ks) ->
  exists t, run_flow rt hs (save_lines cx d ks) s = Some (None,t,[]) /\ (forall k, held cx t k = held cx s k) /\
    forall hs1 kind mask jb g c tr, run_flow rt hs1 (request_lines cx kind mask jb) t = Some (g,c,tr) ->
      g = None /\ tr = [] /\ (forall k, held cx c k = held cx s k) /\
      forall hs2 b index v, returned_again cx p ks q c v ->
        exists out, run_flow rt hs2 (return_lines cx b index d ks) v = Some (None,out,[]) /\ resumed cx p d ks s v out.
Proof.
  intros cx ks Enc F Ptr Room.
  exact (whole_visit _ _ _ _ _ _ rt hs s q Low Site (reference_snapshot_fits _ _ _ _ _ Valid Fn Low Site) Enc F Ptr Room).
Qed.
End Compiled.

(** ## A pointer that changes before the jump

    The theorem would say nothing if no machine met its demands. We compile a
    function that has a pointer and a number in its frame and run both copies
    on a concrete machine. Between them we overwrite every saved word, as a
    program could before it calls [longjmp]. *)
Import IRNotation.
Definition held_over := ir_fn{ "export" "held_over"(P %"a", P %"p", W %"x") -> (RClass W) {
  @"start": %"r" : W = (Setjmp SjSetjmp) %"a", #0;
    %"t" : W = Add %"r", %"x" => ret %"t" } }.
Definition sample_plan := lower_function (module_symbols [IFunc held_over]) held_over.
Definition sample_context := match sample_plan with
  | Some p => allocated_context (module_symbols [IFunc held_over]) held_over p | None => None end.

(** Each word that we store tells its slot apart from the others. The
    snapshot lies at address 16384, above the frame. *)
Definition fill cx ks first m := fst (fold_left (fun '(m,v) k =>
  (match slot cx k with Some o => write_at S64 m (9120 - o) v | None => m end, v + 1)) ks (m, first)).
Definition at_call cx p := mkMachine (fun r => match r with RBP => 9120 | _ => 0 end) (fun _ => false)
  (fill cx [snapshot_root (TAtom "r")] 16384 (fill cx (fr_roots (pl_frame p)) 2000 (fill cx (saved_keys p) 1000 (fun _ => 0))))
  (fun _ => true).
(** The program overwrites the saved words, and [longjmp] then returns 7. *)
Definition jumped_back cx p c := set_reg S64 RAX 7 (set_bytes (fill cx (saved_keys p) 5000 (bytes c)) c).
Definition quiet_runtime := mkLinkage (fun _ => Some 4096) (fun _ _ => None) no_stops.
Definition no_havoc : nat -> havoc := fun _ _ => false.
Definition after s ls := match run_flow quiet_runtime no_havoc ls s with Some (None,t,[]) => Some t | _ => None end.

(** The function saves its values and has the arguments for the runtime
    ready. *)
Definition asked cx p := after (at_call cx p) (save_lines cx (TAtom "r") (saved_keys p) ++ request_lines cx 0 (Const 0) 0).

(** This function reads a fact off the machine at that moment. *)
Definition observe {A} (g : plan -> ctx -> machine -> A) : option A :=
  match sample_plan, sample_context with
  | Some p, Some rc => option_map (g p (rc_cx rc)) (asked (rc_cx rc) p)
  | _, _ => None end.

(** We run the save, the changes and the restore, and then read the two
    halves of the pointer, the number and the result. The argument loss
    changes the machine before the jump, and back holds the lines that bring
    the values back, so that we can also try wrong ones. *)
Definition story (loss : machine -> machine) (back : ctx -> list key -> list line) :=
  observe (fun p cx c => option_map
    (fun out => map (held cx out) [KTmp (TAtom "p"); KLower (KTmp (TAtom "p")); KTmp (TAtom "x"); KTmp (TAtom "r")])
    (after (loss (jumped_back cx p c)) (back cx (saved_keys p)))).
Definition emitted_return cx ks := return_lines cx (TAtom "start") "0" (TAtom "r") ks.

(** The address 1001 comes back next to its lower 2001, the number 1004
    comes back too, and the result is the 7 from [longjmp]. *)
Example values_come_back : story (fun v => v) emitted_return = Some (Some [Some 1001; Some 2001; Some 1004; Some 7]).
Proof. vm_compute. reflexivity. Qed.
(** A copy in the wrong order gives the pointer another variable's word. A
    copy that forgets its first name does the same. Without any copy, the
    pointer keeps the address 5001 that the program stored later, and its
    lower is still the old one. *)
Example wrong_copies_show :
  story (fun v => v) (fun cx ks => emitted_return cx (rev ks)) = Some (Some [Some 1003; Some 2001; Some 1000; Some 7]) /\
  story (fun v => v) (fun cx ks => emitted_return cx (tl ks)) = Some (Some [Some 1000; Some 2001; Some 1003; Some 7]) /\
  story (fun v => v) (fun cx _ => slot_store cx "rax" (KTmp (TAtom "r"))) = Some (Some [Some 5001; Some 2001; Some 5004; Some 7]).
Proof. vm_compute. repeat split. Qed.
(** The theorem also needs the snapshot to survive. If another store changes
    its second word, the pointer returns with the address 77. *)
Example changed_snapshot :
  story (fun v => set_bytes (write_at S64 (bytes v) (16384 + 8) 77) v) emitted_return =
    Some (Some [Some 77; Some 2001; Some 1004; Some 7]).
Proof. vm_compute. reflexivity. Qed.

(** This machine meets every demand of the main theorem. *)
Example demands_can_be_met : Validate.valid [IFunc held_over] = Some true /\
  exists p rc c, sample_plan = Some p /\ sample_context = Some rc /\ In (TAtom "r") (pl_sites p) /\
    let cx := rc_cx rc in let s := at_call cx p in
    frame_encodable cx /\ call_origin quiet_runtime cx 4096 /\ frame_placed cx s /\
    held cx s (snapshot_root (TAtom "r")) = Some 16384 /\ room cx s 16384 (Zlength (pl_payload p)) /\
    asked cx p = Some c /\
    returned_again cx p (saved_keys p) 16384 c (jumped_back cx p c).
Proof.
  split; [vm_compute; reflexivity|].
  assert (Runs : observe (fun _ _ _ => true) = Some true) by (vm_compute; reflexivity).
  assert (See : exists p rc c, sample_plan = Some p /\ sample_context = Some rc /\ asked (rc_cx rc) p = Some c /\
    forall A (g : plan -> ctx -> machine -> A) a, observe g = Some a -> g p (rc_cx rc) c = a).
  { unfold observe in *. destruct sample_plan as [p|]; [|discriminate]. destruct sample_context as [rc|]; [|discriminate].
    destruct (asked (rc_cx rc) p) as [c|] eqn:Run; [|discriminate]. exists p, rc, c. repeat (split; [auto|]).
    intros A g a E. now injection E. }
  destruct See as (p & rc & c & P & C & Run & See). clear Runs.
  exists p, rc, c. set (cx := rc_cx rc) in *. cbv beta in See.
  assert (Sizes : (cx_size cx <=? 1024, Zlength (pl_payload p), Zlength (saved_keys p), pl_sites p) = (true, 5, 5, [TAtom "r"]))
    by (apply (See _ (fun p cx _ => (cx_size cx <=? 1024, Zlength (pl_payload p), Zlength (saved_keys p), pl_sites p))); vm_compute; reflexivity).
  injection Sizes as Size Count Short Sites. apply Z.leb_le in Size.
  assert (Base : regs c RBP = 9120) by (apply (See _ (fun _ _ c => regs c RBP)); vm_compute; reflexivity).
  assert (Map : mapped c = fun _ => true) by (apply (See _ (fun _ _ c => mapped c)); vm_compute; reflexivity).
  assert (Held : held cx (at_call cx p) (snapshot_root (TAtom "r")) = Some 16384)
    by (apply (See _ (fun p cx _ => held cx (at_call cx p) (snapshot_root (TAtom "r")))); vm_compute; reflexivity).
  assert (Roots : map (held cx (jumped_back cx p c)) (fr_roots (pl_frame p)) = map (held cx c) (fr_roots (pl_frame p))).
  { pose (seen := [Some 2000; Some 2001; Some 16384; Some 2003]). transitivity seen; [|symmetry].
    - apply (See _ (fun p cx c => map (held cx (jumped_back cx p c)) (fr_roots (pl_frame p)))); vm_compute; reflexivity.
    - apply (See _ (fun p cx c => map (held cx c) (fr_roots (pl_frame p)))); vm_compute; reflexivity. }
  assert (Words : map (fun i => rd (jumped_back cx p c) (16384 + 8 * i)) [0;1;2;3;4] = map (fun i => rd c (16384 + 8 * i)) [0;1;2;3;4]).
  { pose (seen := [1000;1001;1002;1003;1004]). transitivity seen; [|symmetry].
    - apply (See _ (fun p cx c => map (fun i => rd (jumped_back cx p c) (16384 + 8 * i)) [0;1;2;3;4])); vm_compute; reflexivity.
    - apply (See _ (fun _ _ c => map (fun i => rd c (16384 + 8 * i)) [0;1;2;3;4])); vm_compute; reflexivity. }
  assert (Placed : forall t, regs t RBP = 9120 -> mapped t = (fun _ => true) -> frame_placed cx t /\ room cx t 16384 (Zlength (pl_payload p))).
  { intros t B M. unfold frame_placed, room. rewrite B, M, Count. change (size_modulus S64) with 18446744073709551616. repeat split; lia. }
  split; [exact P|]. split; [exact C|]. split; [rewrite Sites; now left|]. cbv zeta.
  split; [unfold frame_encodable; lia|]. split; [split; [reflexivity|change (size_modulus S64) with 18446744073709551616; lia]|].
  split; [now apply Placed|]. split; [exact Held|]. split; [now apply Placed|]. split; [exact Run|].
  destruct (Placed (jumped_back cx p c) Base Map) as [F R]. constructor; [reflexivity|exact F| |rewrite Short; rewrite Count in R; exact R| |].
  - intros k [I _]. exact (proj1 map_ext_in_iff Roots k I).
  - intros i I. rewrite Short in I. apply (proj1 map_ext_in_iff Words i). cbn [In]. lia.
  - unfold jumped_back. rewrite get_set_reg_same by (cbn; lia). vm_compute. discriminate.
Qed.

(** The lines that store the buffer need the promise about %rbp. The user's
    object at 20480 has no space for lowers yet, so the lines call the
    runtime for it. If that function returns with another %rbp, then so do
    the lines. *)
Definition at_publish := mkMachine (fun r => match r with RBP => 9120 | RAX => 24576 | _ => 0 end) (fun _ => false)
  (fold_left (fun m '(a,x) => write_at S64 m a x) [(9112,20480);(9024,20480);(20464,20544)] (fun _ => 0)) (fun _ => true).
Definition publishes (callee : machine -> machine) := match sample_context with
  | Some rc => match run_flow (mkLinkage (fun _ => Some 4096) (fun _ v => Some (set_reg S64 RAX 20608 (callee v))) no_stops) no_havoc
      (publish_lines (rc_cx rc) (TAtom "start") "0" (TAtom "r") (Tmp (TAtom "a"))) at_publish with
    | Some (g,t,tr) => Some (g, map fst tr, regs t RBP, rd t 20480) | None => None end
  | None => None end.
Example publish_runs : publishes (fun v => v) = Some (None, ["filc_object_ensure_aux_ptr_outline"], 9120, 24576) /\
  option_map (fun '(_,_,base,_) => base) (publishes (set_reg S64 RBP 8000)) = Some 8000.
Proof. vm_compute. split; reflexivity. Qed.

(** In the function above both emitters save the same five words. A [[phi]]
    makes the difference. The plan of the next function has eight words, and
    the optimizing emitter saves seven of them. We map only the first n words
    of the snapshot and run the second copy. It needs all seven and does not
    touch the eighth. *)
Definition joined := ir_fn{ "export" "joined"(P %"a", P %"p", P %"q", W %"x") -> (RClass W) {
  @"start": => br %"x" ? "left" : "right";
  @"left": => goto "meet";
  @"right": => goto "meet";
  @"meet" [ %"m" : P = phi("left" => %"p", "right" => %"q") ]:
    %"r" : W = (Setjmp SjSetjmp) %"a", #0; %"t" = %"m" +p #0 => ret %"r" } }.
Definition returned_with cx n := mkMachine (fun r => match r with RBP => 9120 | RAX => 7 | _ => 0 end) (fun _ => false)
  (fill cx [snapshot_root (TAtom "r")] 16384 (fun _ => 0)) (fun a => a <? 16384 + 8 * n).
Example phi_boundary : Validate.valid [IFunc joined] = Some true /\
  match lower_function (module_symbols [IFunc joined]) joined with
  | Some p => match allocated_context (module_symbols [IFunc joined]) joined p with
    | Some rc => let cx := rc_cx rc in let ks := saved_keys p in
      (Zlength (pl_payload p), Zlength ks,
       map (fun n => match after (returned_with cx n) (emitted_return cx ks) with Some _ => true | None => false end) [8;7;6])
      = (8, 7, [true;true;false])
    | None => False end
  | None => False end.
Proof. vm_compute. split; reflexivity. Qed.
