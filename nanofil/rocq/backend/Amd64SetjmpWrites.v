(** A C function that calls [setjmp] keeps the runtime's jump buffer in a
    hidden word of its stack frame. When control reaches the same call again,
    the runtime reads that word to find the buffer it should reuse. The code
    between two such visits stores results, spills pointers and clears local
    arrays in the same frame. If any of those stores touched the hidden word,
    the runtime would treat an ordinary value as a jump buffer.

    We prove that the compiler never emits such a store at a constant
    offset from %rbp. The compiler has two emitters. The optimizing one can
    keep values in registers, but it keeps none in a function that calls
    [setjmp], because [longjmp] would not bring them back. The other one
    always uses the frame. We prove the result for both.

    Once the entry code has cleared the hidden word, only one kind of
    instruction names it as a destination: the store that saves the buffer
    that the runtime has just returned. We also run the moves, the
    arithmetic and the branches on the processor model and show that the
    word keeps its value.

    A store through a pointer needs a separate argument, because its address
    is not written in the instruction. The last theorem asks its user to
    show that such a store lands elsewhere. The theorem does not cover calls,
    pushes and long double stores, which the processor model runs by other
    rules. The runtime receives the address of the word when it creates a
    buffer, so its contract must say what it does there. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate IRNotation.
From Backend Require Import Text Asm Plan PlanTerm Fuse Abi Layout EmitInst EmitOps EmitObject Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Asm Amd64Layout Amd64SetjmpLayout.
From Backend Require RegsProof Amd64Lowering Amd64LocalAccessSeparate Amd64LocalAccessLayout
  Amd64AllocatedFrame Amd64AllocatedDefs LocatedAbi SelectRoots.
From Backend Require Import Amd64Survives Amd64StaticUsesLines Amd64EmitListing.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Stores that the text shows

    The emitter reaches a slot of the frame through %rbp and a constant. We
    can therefore read the destination of such a store off the assembly
    line, without running it. This section says what a line must look like
    to leave the hidden word alone. *)

(** AT&T syntax puts the destination last. We also count an instruction
    that only reads its last operand, which makes the check stricter. *)
Definition last_operand (args : list operand) : option operand :=
  match rev args with a :: _ => Some a | [] => None end.
Definition frame_target (l : line) : option Z :=
  match l with
  | Ins _ _ args => match last_operand args with
      | Some (OMem (LInt o) b) => if String.eqb b "rbp" then Some o else None
      | _ => None end
  | _ => None end.

(** A store that starts eight bytes below the hidden word is safe only if it
    writes at most eight bytes. A [mov] never writes more, but a long double
    store writes ten. Any other instruction must stay above the word. *)
Definition word_move (l : line) : bool :=
  match l with Ins m _ _ => String.eqb m "mov" | _ => false end.

(** The section fixes one [setjmp] and four facts about the frame of its
    function. No other slot overlaps the hidden word, and the temporaries,
    the local arrays and the frame record all keep clear of it. We prove the
    four facts for every compiled function further below. *)
Section Site.
Variables (cx : ctx) (d0 : name) (jb : Z).
Definition hidden_key := KLower (KTmp (setjmp_buf d0)).
Hypothesis Alone : forall k off, slot cx k = Some off -> k <> hidden_key ->
  8 <= off <= cx_size cx /\ (off + 8 <= jb \/ jb + 8 <= off).
Hypothesis Payload : forall n off, slot cx (KTmp n) = Some off -> 8 <= off /\ off + 8 <= jb.
Hypothesis Locals : forall y s, nm_find y (cx_locals cx) = Some s ->
  0 <= ls_padded s <= ls_payload s /\ ls_aux s = ls_payload s + ls_padded s + 8 /\ ls_aux s + 8 <= jb.
Hypothesis Header : 0 <= jb /\ jb + 16 <= cx_base cx <= cx_size cx.

(** A quiet line either has no constant frame destination, or stores inside
    the frame without overlapping the hidden word. *)
Definition quiet (l : line) : Prop :=
  match frame_target l with
  | Some o => - cx_size cx <= o < 0 /\ (- jb + 8 <= o \/ (word_move l = true /\ o + 8 <= - jb))
  | None => True end.
Definition calm := Forall quiet.
Local Lemma quiet_frame sf a o : - cx_size cx <= o < 0 -> - jb + 8 <= o \/ o + 8 <= - jb ->
  quiet (Ins "mov" sf [a; OMem (LInt o) "rbp"]).
Proof. intros In0 [H|H]; (split; [exact In0|]); [now left | right; now split]. Qed.
Local Lemma quiet_frame1 m sf o : - jb + 8 <= o < 0 -> quiet (Ins m sf [OMem (LInt o) "rbp"]).
Proof. intros H. split; [lia | left; lia]. Qed.

Local Lemma calm_app xs ys : calm xs -> calm ys -> calm (xs ++ ys).
Proof. intros; now apply Forall_app. Qed.
Local Lemma calm_nil : calm []. Proof. constructor. Qed.
Local Lemma calm_cons l ls : quiet l -> calm ls -> calm (l :: ls). Proof. now constructor. Qed.
Local Lemma calm_flat {A} (f : A -> list line) xs : (forall y, In y xs -> calm (f y)) -> calm (flat_map f xs).
Proof.
  induction xs as [|a xs IH]; intro H; [constructor|]. cbn [flat_map].
  apply calm_app; [apply H; now left | apply IH; intros; apply H; now right].
Qed.
Local Lemma calm_slot k f : (forall off, slot cx k = Some off -> calm (f off)) -> calm (with_slot cx k f).
Proof.
  intro H. unfold with_slot. destruct (slot cx k) eqn:S; [now apply H|].
  apply calm_cons; [exact I | constructor].
Qed.
Local Lemma calm_store r k : k <> hidden_key -> calm (slot_store cx r k).
Proof.
  intro Ne. unfold slot_store. apply calm_slot. intros off S. apply calm_cons; [|constructor].
  pose proof (Alone k off S Ne). apply quiet_frame; lia.
Qed.
Local Lemma tmp_visible n : KTmp n <> hidden_key. Proof. discriminate. Qed.

Ltac quieten := repeat first
  [ progress intros
  | assumption
  | apply calm_nil
  | apply calm_app
  | apply calm_cons; [solve [exact I | cbn; exact I] |]
  | apply calm_store; solve [discriminate | assumption]
  | match goal with
    | |- calm (match ?e with _ => _ end) => destruct e
    | |- calm (let '(_, _) := ?e in _) => destruct e
    end ].

Local Lemma calm_load v k r : calm (load cx v k r).
Proof.
  unfold load. destruct v, (class_half k) as [[]|]; try (apply calm_slot; intros); quieten.
Qed.
Local Lemma calm_slot_load k r : calm (slot_load cx k r).
Proof. unfold slot_load. apply calm_slot. quieten. Qed.
Local Lemma calm_lower_load v r : calm (lower_load cx v r).
Proof. destruct v; cbn [lower_load]; [apply calm_slot_load| |]; quieten. Qed.
Local Lemma calm_flight_load v : calm (flight_load cx v).
Proof. apply calm_app; [apply calm_load | apply calm_lower_load]. Qed.
Local Lemma calm_origin w : calm (origin_store cx w).
Proof.
  apply calm_cons; [exact I|]. apply calm_cons; [|constructor].
  apply quiet_frame; unfold eight; lia.
Qed.

Ltac hush := repeat first
  [ progress intros
  | assumption
  | apply calm_nil
  | apply calm_load | apply calm_slot_load | apply calm_lower_load | apply calm_flight_load | apply calm_origin
  | apply calm_app
  | apply calm_cons; [solve [exact I | cbn; exact I] |]
  | apply calm_store; solve [discriminate | assumption | intros E; injection E; assumption]
  | apply calm_flat
  | match goal with
    | |- calm (todo _) => apply calm_cons; [exact I|]
    | |- calm (match ?e with _ => _ end) => destruct e
    | |- calm (if ?e then _ else _) => destruct e
    | |- calm (let '(_, _) := ?e in _) => destruct e
    | |- calm (let _ := _ in _) => cbv zeta
    end ].

(** ## Arithmetic

    These instructions compute in registers. Their only frame stores put a
    result into the slot of a temporary, and a temporary never shares its
    slot with a hidden word. We check each kind of instruction in turn. *)
Local Lemma calm_float_load v k r : calm (float_load cx v k r).
Proof. unfold float_load, to_xmm. hush. Qed.
Local Lemma calm_float_integer site sg f k : calm (float_integer site cx sg f k).
Proof. unfold float_integer, truncate_float. hush; apply calm_float_load. Qed.
Local Lemma calm_integer_float site sg k f : calm (integer_float site sg k f).
Proof. unfold integer_float, convert_integer. hush. Qed.
Local Lemma calm_condition c : calm (float_condition c).
Proof. unfold float_condition. hush. Qed.
Local Lemma calm_float_op site o k args : calm (float_op site cx o k args).
Proof.
  unfold float_op, from_xmm.
  hush; first [apply calm_float_load | apply calm_float_integer | apply calm_integer_float | apply calm_condition].
Qed.
Local Lemma calm_alu i k args : calm (alu cx i k args).
Proof. unfold alu. hush. Qed.
Local Lemma calm_shift i k args : calm (shift cx i k args).
Proof. unfold shift. hush. Qed.
Local Lemma calm_division sg r k args : calm (division cx sg r k args).
Proof. unfold division, zero_divisor, minus_one_divisor, divide, division_result. hush. Qed.
Local Lemma calm_compute site o k args : calm (compute_at site cx o k args).
Proof.
  unfold compute_at. destruct (float_compute o k); [apply calm_float_op|].
  destruct o; first [apply calm_alu | apply calm_shift | apply calm_division
    | unfold integer_compare, ext_insn, stack_alloc; hush].
Qed.

Local Lemma calm_push v : calm (x87_push cx v).
Proof.
  unfold x87_push. destruct v; [|hush|hush]. apply calm_slot. intros off S. apply calm_cons; [|constructor].
  apply quiet_frame1. pose proof (Payload _ _ S). lia.
Qed.
Local Lemma calm_pop d : calm (x87_pop cx d).
Proof.
  apply calm_slot. intros off S. apply calm_cons; [|constructor].
  apply quiet_frame1. pose proof (Payload _ _ S). lia.
Qed.
Local Lemma calm_x87 site o k args d : calm (x87_at site cx o k args d).
Proof.
  unfold x87_at, x87_push_float, x87_fisttp, x87_int_source, x87_unsigned_fix.
  destruct o; hush; first [apply calm_push | apply calm_pop | apply calm_condition].
Qed.

(** ## Memory

    A checked access writes through the pointer that the program supplied,
    so its destination is a register and an offset. The frame writes
    around it save the runtime's scratch word and the loaded value. *)
Definition ordinary n := n <> setjmp_buf d0.
Local Lemma lower_visible n : ordinary n -> KLower (KTmp n) <> hidden_key.
Proof. intros Ne E. apply Ne. now injection E. Qed.
Local Lemma calm_flight_store n : ordinary n -> calm (flight_store cx n).
Proof. intro Ne. apply calm_app; apply calm_store; [discriminate | now apply lower_visible]. Qed.
Local Opaque flight_store.
Local Lemma calm_store_word w r : calm (store_insn w r).
Proof. unfold store_insn. hush. Qed.
Local Lemma calm_load_word t k : calm (load_insn t k).
Proof. unfold load_insn. hush. Qed.
Local Lemma calm_raw_store w v : calm (raw_store cx w v).
Proof. unfold raw_store. hush; first [apply calm_push | apply calm_store_word]. Qed.
Local Lemma calm_raw_load t k n : calm (raw_load cx t k n).
Proof. unfold raw_load. hush; first [apply calm_pop | apply calm_load_word]. Qed.
Local Lemma calm_load_effect b i e : calm (pointer_load_effect cx b i e).
Proof. unfold pointer_load_effect, aux_of_lower. hush. Qed.
Local Lemma calm_store_effect b i v a e : calm (pointer_store_effect cx b i v a e).
Proof. unfold pointer_store_effect, aux_of_lower. hush. Qed.
Local Lemma calm_cas t k n e v : (k = P -> ordinary n) -> calm (raw_cas cx t k n e v).
Proof. intro Ne. unfold raw_cas, ext_insn. hush; apply calm_flight_store; now apply Ne. Qed.

(** The names that a planned instruction may store a pointer into. *)
Definition access_ok a := forall n, In (n,P) (access_defs a) -> ordinary n.
Local Lemma calm_access b i a : access_ok a -> calm (raw_access cx b i a).
Proof.
  intro Ok. unfold raw_access. destruct a; hush;
    first [apply calm_raw_load | apply calm_raw_store | apply calm_load_effect | apply calm_store_effect
      | apply calm_cas; intros ->; apply Ok; now left | apply calm_flight_store; apply Ok; now left].
Qed.
Local Lemma calm_heap_check c k : calm (heap_check cx c k).
Proof. unfold heap_check, access_check, upper_check, write_check, align_check. hush. Qed.
Local Lemma calm_local_access b i a : access_ok a -> calm (local_raw_access cx b i a).
Proof.
  intro Ok. unfold local_raw_access. destruct a; try (now apply calm_access); hush.
  apply calm_flight_store; apply Ok; now left.
Qed.
Local Lemma calm_local_check b i y off k : calm (local_check cx b i y off k).
Proof. unfold local_check, local_address. hush. Qed.

(** ## Values and calls

    A call returns pointers in registers, and the emitted code spreads
    them over the slots that the plan names. The plan lists those slots
    explicitly, so we ask that none of them is the hidden word. *)
Local Lemma calm_let b i n k o args : (k = P -> ordinary n) -> calm (let_lines cx b i n k o args).
Proof.
  intro Ne. unfold let_lines, integer_inst, span_test_lines, span_end.
  hush; first [apply calm_x87 | apply calm_compute | apply calm_flight_store; now apply Ne].
Qed.
Local Lemma calm_flight n o args lower : ordinary n -> calm (flight_lines cx n o args lower).
Proof. intro Ne. unfold flight_lines, flight_address_load. hush; now apply calm_flight_store. Qed.

Definition key_ok k := k <> hidden_key.
Local Lemma calm_word s r : calm (word_reg_load cx s r).
Proof. unfold word_reg_load. hush. Qed.
Local Lemma calm_stack_args ws ls : calm (typed_stack_args cx ws ls).
Proof.
  revert ls. induction ws as [|[k s] ws IH]; intros [|l ls]; cbn [typed_stack_args]; try constructor.
  apply calm_app; [|apply IH]. destruct l; hush. apply calm_word.
Qed.
Local Lemma calm_register_args ws ls : calm (typed_register_args cx ws ls).
Proof.
  revert ls. induction ws as [|[k s] ws IH]; intros [|l ls]; cbn [typed_register_args]; try constructor.
  apply calm_app; [|apply IH]. unfold to_xmm. destruct l; hush; apply calm_word.
Qed.
Definition target_ok (c : option operand) := match c with Some (OMem _ _) => False | _ => True end.
Local Lemma quiet_call t : target_ok (Some t) -> quiet (ins0 "call" [t]).
Proof. destruct t; try contradiction; intros _; exact I. Qed.
Local Lemma calm_entry_call r c pop : target_ok c -> calm (entry_call cx r c pop).
Proof.
  intro Ok. unfold entry_call. destruct r, c; hush; apply calm_cons; try constructor; now apply quiet_call.
Qed.
Local Lemma calm_fast_call r ws c : target_ok c -> calm (fast_call cx r ws c).
Proof.
  intro Ok. unfold fast_call. destruct (typed_locations ws r) as [[ls ns] fs]. hush;
    first [apply calm_stack_args | apply calm_register_args | now apply calm_entry_call].
Qed.
Local Lemma calm_reg_stores ks rs : Forall key_ok ks -> calm (reg_slot_stores cx ks rs).
Proof.
  intro Ok. revert rs. induction Ok as [|k ks K Ok IH]; intros [|r rs]; cbn [reg_slot_stores]; hush; first [apply IH | now apply calm_store].
Qed.
Local Lemma calm_buffer_copies ks off : Forall key_ok ks -> calm (buffer_slot_copies cx ks off).
Proof.
  intro Ok. revert off. induction Ok as [|k ks K Ok IH]; intro off; cbn [buffer_slot_copies]; hush; first [apply IH | now apply calm_store].
Qed.
Local Lemma calm_gprs ks rs : Forall key_ok ks -> calm (typed_result_gprs cx ks rs).
Proof.
  intro Ok. revert rs. induction Ok as [|k ks K Ok IH]; intros [|r rs]; cbn [typed_result_gprs]; hush; first [apply IH | now apply calm_store].
Qed.
Local Lemma calm_xmms ks rs : Forall key_ok ks -> calm (typed_result_xmms cx ks rs).
Proof.
  intro Ok. revert rs. induction Ok as [|k ks K Ok IH]; intros [|r rs]; cbn [typed_result_xmms]; unfold from_xmm; hush;
    first [apply IH | now apply calm_store].
Qed.
Definition channel_keys c := match c with
  | ChSlots ks => ks | ChFloat _ n => [KTmp n] | ChTyped ks => map snd ks end.
Local Lemma calm_result r c : Forall key_ok (channel_keys c) -> calm (fast_result cx r c).
Proof.
  intro Ok. unfold fast_result, typed_result_stores, from_xmm. destruct r, c; cbn [channel_keys] in Ok; hush;
    first [now apply calm_reg_stores | now apply calm_buffer_copies | now apply calm_gprs | now apply calm_xmms].
Qed.

(** ## One planned instruction

    [inst_ok] collects the names an instruction may store into. Each
    condition holds of a lowered function, because the validator reserves
    the hidden names and the lowering uses them only for setjmp itself. *)
Definition cell_ok c := match c with
  | Cell _ _ (CellValue (Tmp _)) (Some (CellValue (Tmp l))) => ordinary l | _ => True end.
Local Lemma calm_cell c : cell_ok c -> calm (generic_slot_copy cx c).
Proof.
  intro Ok. unfold generic_slot_copy. destruct c as [i k [[n| |]|] [[[l| |]|]|]]; cbn [cell_ok] in Ok; hush.
Qed.
Local Lemma calm_arg c : calm (generic_call_arg cx c).
Proof. unfold generic_call_arg, cell_stores. hush. Qed.
Local Lemma calm_indirect b i sig r ws c size cells need results :
  Forall key_ok (channel_keys c) -> Forall cell_ok results ->
  calm (indirect_call cx b i sig r ws c size cells need results).
Proof.
  intros C R. assert (Copies : calm (flat_map (generic_slot_copy cx) results)).
  { apply calm_flat. intros c0 In0. apply calm_cell. rewrite Forall_forall in R. now apply R. }
  unfold indirect_call, outline_ensure, generic_results.
  hush; first [now apply calm_fast_call | now apply calm_result | apply calm_arg].
Qed.
Local Lemma calm_getter t n : target_ok (Some t) -> ordinary n -> calm (getter_call cx t n).
Proof.
  intros T Ne. unfold getter_call. hush; [|now apply calm_flight_store].
  apply calm_cons; [now apply quiet_call|]. hush.
Qed.
Local Lemma calm_va b i k n : (k = P -> ordinary n) -> calm (va_arg_load cx b i k n).
Proof. intro Ne. unfold va_arg_load. hush; first [apply calm_pop | apply calm_flight_store; now apply Ne]. Qed.
Local Lemma calm_zeros fuel off : - jb + 8 <= off -> off + 8 * Z.of_nat fuel <= 0 -> calm (zero_words fuel off).
Proof.
  revert off. induction fuel as [|fuel IH]; intros off Below End; [constructor|]. cbn [zero_words].
  apply calm_cons; [apply quiet_frame; lia | apply IH; unfold eight; lia].
Qed.

Local Lemma calm_payload save ks off : Forall key_ok ks -> calm (setjmp_payload_copy cx save ks off).
Proof.
  intro Ok. revert off. induction Ok as [|k ks K Ok IH]; intro off; [constructor|]. cbn [setjmp_payload_copy].
  apply calm_app; [|apply IH]. destruct save; hush.
Qed.
(** Another site of the same function writes its own hidden word, and
    restores ordinary slots on a second return. *)
Local Lemma calm_other_site b i n kind buf mask ks : n <> d0 -> Forall key_ok ks ->
  calm (setjmp_lines cx b i n kind buf mask ks).
Proof.
  intros Ne Ok. assert (Free : ordinary (setjmp_buf n)) by (intro E; apply Ne; now injection E).
  unfold setjmp_lines. apply calm_slot. intros off S.
  unfold checked_pointer_store.
  hush; first [now apply calm_payload | now apply calm_flight_store | apply (calm_heap_check (Touch 0))
    | apply calm_store_effect | idtac].
Qed.

(** The site that owns the word stores to it once, when the runtime has
    returned the buffer in %rax and the code has copied it to %rcx. *)
Definition owner_store := ins "mov" "q" [reg "rcx"; mem (- jb) "rbp"].
Local Lemma own_site_lines b i kind buf mask ks : slot cx hidden_key = Some jb -> Forall key_ok ks ->
  Forall (fun l => quiet l \/ l = owner_store) (setjmp_lines cx b i d0 kind buf mask ks).
Proof.
  intros S Ok. unfold setjmp_lines, with_slot, checked_pointer_store. unfold hidden_key in S. rewrite S.
  assert (Lift : forall ls, calm ls -> Forall (fun l => quiet l \/ l = owner_store) ls)
    by (intro ls; apply Forall_impl; now left).
  repeat match goal with |- Forall _ (_ ++ _) => apply Forall_app; split end.
  all: try (apply Lift; hush; first [now apply calm_payload | apply (calm_heap_check (Touch 0)) | apply calm_store_effect]; fail).
  Local Transparent flight_store. unfold flight_store. apply Forall_app; split; [apply Lift; hush|].
  unfold slot_store, with_slot. rewrite S. constructor; [now right|constructor].
Qed.
Local Opaque flight_store.

Local Opaque indirect_call getter_call va_arg_load raw_access local_raw_access heap_check local_check
  fast_call fast_result setjmp_lines let_lines flight_lines.
Definition action_ok a := match a with
  | AResult _ c => Forall key_ok (channel_keys c)
  | ADispatch _ _ _ _ c _ _ _ results => Forall key_ok (channel_keys c) /\ Forall cell_ok results
  | AGetter _ n | ASnapshotCursor _ n => ordinary n
  | AConsumeVa k _ _ n => k = P -> ordinary n
  | AReturnsTwice n _ _ _ ks => n <> d0 /\ Forall key_ok ks
  | _ => True end.
Local Lemma calm_action b i a : action_ok a -> calm (action_lines cx b i a).
Proof.
  intro Ok. unfold action_lines. destruct a; cbn [action_ok] in Ok; cbv zeta.
  - apply calm_origin.
  - destruct r; hush.
  - apply calm_fast_call. destruct t; exact I.
  - now apply calm_result.
  - destruct r; hush.
  - hush.
  - hush.
  - destruct Ok. unfold function_check. hush. now apply calm_indirect.
  - destruct g; hush; first [now apply calm_getter | now apply calm_flight_store].
  - hush. now apply calm_flight_store.
  - hush. now apply calm_va.
  - destruct (nm_find x (cx_locals cx)) as [s|] eqn:L; [|hush]. destruct (Locals _ _ L) as (P & A & Q).
    assert (Count : 8 * Z.of_nat (Z.to_nat (ls_padded s / eight)) <= ls_padded s).
    { rewrite Z2Nat.id by (apply Z.div_pos; unfold eight; lia). apply Z.mul_div_le. reflexivity. }
    apply calm_app; [apply calm_zeros; lia|]. apply calm_app; [apply calm_zeros; unfold eight in *; lia|].
    apply calm_app; [|hush]. apply calm_cons; [apply quiet_frame; lia|]. hush.
  - destruct Ok. now apply calm_other_site.
Qed.

Definition inst_ok pi := match pi with
  | PAbi acts => Forall action_ok acts
  | PInst (FPlain (Let n k _ _)) => k = P -> ordinary n
  | PInst (FPlain (Flight n _ _ _)) => ordinary n
  | PInst (FFused _ a) | PInst (FReused a) => access_ok a
  | _ => True end.
Local Lemma calm_inst b i pi : inst_ok pi -> calm (inst_lines cx b i pi).
Proof.
  intro Ok. unfold inst_lines. destruct pi as [[p|c a|a|r p args]|acts]; cbn [inst_ok] in Ok; cbv zeta.
  - destruct p; try (now apply calm_let); try (hush; fail).
    + exact (calm_flight _ _ _ _ Ok).
    + unfold fixed_inputs, fixed_outputs, fixed_line. hush. destruct m; hush.
  - destruct c; hush; first [apply calm_heap_check | now apply calm_access | apply calm_local_check
      | now apply calm_local_access].
  - hush; now apply calm_access.
  - hush.
  - apply calm_flat. intros a In0. apply calm_action. rewrite Forall_forall in Ok. now apply Ok.
Qed.
Local Lemma calm_insts b pis i : Forall inst_ok pis -> calm (insts_lines cx b i pis).
Proof.
  intro Ok. revert i. induction Ok as [|pi pis P Ok IH]; intro i; [constructor|]. cbn [insts_lines].
  apply calm_app; [now apply calm_inst | apply IH].
Qed.

(** ## Jumps between blocks

    An edge copies the values that the next block receives through shadow
    slots, then may ask the runtime for a safepoint. A return pops the
    frame, which reads the frame record and writes nothing below %rbp. *)
Definition phi_ok ph := snd (phi_dest ph) = P -> ordinary (fst (phi_dest ph)).
Hypothesis Phis : forall l phis, block_phis cx l = Some phis -> Forall phi_ok phis.
Local Lemma calm_edge from t tag : calm (edge cx from t tag).
Proof.
  unfold edge, edge_moves, pollcheck. apply calm_app; [|hush].
  destruct (block_phis cx (edge_label t)) as [phis|] eqn:B; [pose proof (Phis _ _ B) as Ok|assert (Ok : Forall phi_ok []) by constructor;
    set (phis := @nil phi) in *].
  all: apply calm_app; [apply calm_flat; intros [n k ps] _; unfold phi_read; hush|].
  all: apply calm_app; [apply calm_flat; intros [n k ps] In0; rewrite Forall_forall in Ok; specialize (Ok _ In0);
    unfold phi_ok in Ok; cbn [phi_dest fst snd] in Ok; unfold phi_write; hush; apply calm_store; apply lower_visible; now apply Ok|hush].
Qed.
Local Opaque edge.
Local Lemma calm_buffer_words ws off : calm (buffer_words cx ws off).
Proof.
  revert off. induction ws as [|[k s] ws IH]; intro off; [constructor|]. cbn [buffer_words].
  apply calm_app; [destruct s; hush | apply IH].
Qed.
Local Lemma calm_return_loads ws rs : calm (typed_return_loads cx ws rs).
Proof.
  revert rs. induction ws as [|w ws IH]; intros [|r rs]; cbn [typed_return_loads]; hush.
  all: first [apply IH | destruct w, r; unfold to_xmm; hush].
Qed.
Local Lemma calm_jump from j : calm (jump_lines cx from j).
Proof.
  unfold jump_lines, frame_pop, success, leave_ret, ret_value, return_data_tail, align_check, to_xmm.
  destruct j; hush; first [apply calm_edge | apply calm_buffer_words | apply calm_return_loads].
Qed.
Local Lemma calm_block b : Forall inst_ok (pb_insts b) -> calm (block_lines cx b).
Proof.
  intro Ok. unfold block_lines. apply calm_cons; [exact I|].
  apply calm_app; [now apply calm_insts | apply calm_jump].
Qed.

(** ## The rest of the body

    The entry code stores the parameters and allocates a snapshot for each
    site. The exits and the failure code only read the frame. *)
Definition word_ok w := match w with Wf _ (SrcSlot k) => key_ok k | _ => True end.
Local Lemma calm_incoming ws ls : Forall word_ok ws -> calm (typed_incoming cx ws ls).
Proof.
  intro Ok. revert ls. induction Ok as [|[k s] ws W Ok IH]; intros [|l ls]; cbn [typed_incoming]; try constructor.
  apply calm_app; [|apply IH]. unfold incoming_word, from_xmm. destruct s; cbn [word_ok] in W; hush; now apply calm_store.
Qed.
Local Lemma calm_snapshots bytes ds : calm (setjmp_snapshots cx bytes ds).
Proof. unfold setjmp_snapshots. hush. Qed.
Local Lemma calm_exit r : calm (exit_lines cx r).
Proof. unfold exit_lines, frame_pop, leave_ret. hush. Qed.
Local Lemma calm_failures ks bs :
  calm (flat_map (check_fail_block cx) ks ++ not_function_block cx bs ++ unreachable_block cx bs).
Proof. unfold check_fail_block, not_function_block, unreachable_block. hush. Qed.
(** ## The register emitter

    With optimization the compiler prints a function through a second set of
    line builders, which can keep a value in a register. A line that writes a
    register leaves the frame alone, so the argument above carries over
    whatever registers the function uses. The only new frame stores are the
    ones that save the caller's registers, and we ask that they miss the
    hidden word. *)
Section Registers.
Variable rc : rctx.
Hypothesis Same : rc_cx rc = cx.

Local Lemma calm_rev xs : calm xs -> calm (rev' xs).
Proof. intro C. unfold rev'. rewrite <- rev_alt. now apply Forall_rev. Qed.
Local Lemma calm_onto xs acc : calm xs -> calm acc -> calm (rev_append xs acc).
Proof. intros C A. rewrite rev_append_rev. apply calm_app; [now apply Forall_rev|exact A]. Qed.

Ltac hush_reg := repeat first
  [ progress intros
  | progress rewrite ?Same
  | assumption
  | apply calm_nil
  | apply calm_rev | apply calm_onto
  | apply calm_load | apply calm_slot_load | apply calm_lower_load | apply calm_flight_load | apply calm_origin
  | apply calm_app
  | apply calm_cons; [solve [exact I | cbn; exact I] |]
  | apply calm_store; solve [discriminate | assumption | intros E; injection E; assumption]
  | apply calm_flat
  | match goal with
    | |- calm (todo _) => apply calm_cons; [exact I|]
    | |- calm (with_slot _ _ _) => apply calm_slot
    | |- calm (match ?e with _ => _ end) => destruct e
    | |- calm (if ?e then _ else _) => destruct e
    | |- calm (let '(_, _) := ?e in _) => destruct e
    | |- calm (let _ := _ in _) => cbv zeta
    end ].

(** *** Reading and writing one value *)
Local Lemma calm_const n h d e : calm (load_const_reg n h d e).
Proof. unfold load_const_reg. hush_reg. Qed.
Local Lemma calm_rload v k r : calm (rload rc v k r).
Proof. unfold rload. hush_reg; apply calm_const. Qed.
Local Lemma calm_rload_into v h d e : calm (rload_into rc v h d e).
Proof. unfold rload_into. hush_reg; apply calm_const. Qed.
Local Lemma calm_rstore r k : key_ok k -> calm (rstore_key rc r k).
Proof. intro Ok. unfold rstore_key. hush_reg; now apply calm_store. Qed.
Local Lemma calm_rtemp r n : calm (rstore_key rc r (KTmp n)).
Proof. apply calm_rstore. discriminate. Qed.
Local Lemma calm_rlower v r : calm (rlower_load rc v r).
Proof. unfold rlower_load. rewrite Same. apply calm_lower_load. Qed.
Local Lemma calm_rflight v : calm (rflight_load rc v).
Proof. unfold rflight_load. apply calm_app; [apply calm_rload|apply calm_rlower]. Qed.
Local Lemma calm_rflight_store n : ordinary n -> calm (rflight_store rc n).
Proof.
  intro Ne. unfold rflight_store. rewrite Same. apply calm_app; [apply calm_rtemp|].
  apply calm_store. now apply lower_visible.
Qed.
Local Opaque rload rload_into rstore_key rlower_load rflight_load rflight_store.
Ltac read_reg := first [apply calm_rload | apply calm_rload_into | apply calm_rtemp | apply calm_rlower
  | apply calm_rflight].
Ltac still := hush_reg; try read_reg.

(** *** Arithmetic *)
Local Lemma calm_compare_with h r y : calm (rcompare_with_reg rc h r y).
Proof. unfold rcompare_with_reg. still. Qed.
Local Lemma calm_flags k x y : calm (rcompare_flags rc k x y).
Proof. unfold rcompare_flags. still; apply calm_compare_with. Qed.
Local Lemma calm_ext t k x d e : calm (rext_into rc t k x d e).
Proof. unfold rext_into. still. Qed.
Local Lemma calm_comm m h x y o d e : calm (ralu_comm_into rc m h x y o d e).
Proof. unfold ralu_comm_into. still. Qed.
Local Lemma calm_add h x y o d e : calm (radd_into rc h x y o d e).
Proof. unfold radd_into. still; apply calm_comm. Qed.
Local Lemma calm_sub h x y o d e : calm (rsub_into rc h x y o d e).
Proof. unfold rsub_into. still. Qed.
Local Lemma calm_mul h x y o d e : calm (rmul_into rc h x y o d e).
Proof. unfold rmul_into. still; apply calm_comm. Qed.
Local Lemma calm_rshift m h x y d e : calm (rshift_into rc m h x y d e).
Proof. unfold rshift_into. still. Qed.
Local Lemma calm_rdivision sg r k args : calm (rdivision rc sg r k args).
Proof. unfold rdivision, zero_divisor, minus_one_divisor, divide, division_result. still. Qed.
Local Lemma calm_rfloat_load v k x : calm (rfloat_load rc v k x).
Proof. unfold rfloat_load, to_xmm. still. Qed.
Local Lemma calm_rfloat site o k args : calm (rfloat_op site rc o k args).
Proof.
  unfold rfloat_op, from_xmm.
  still; first [apply calm_rfloat_load | apply calm_float_integer | apply calm_integer_float | apply calm_condition].
Qed.
Local Opaque rcompare_flags rext_into ralu_comm_into radd_into rsub_into rmul_into rshift_into rdivision rfloat_op.
Local Lemma calm_rint o k args h d e : calm (rint_op_into rc o k args h d e).
Proof.
  unfold rint_op_into.
  still; first [apply calm_flags | apply calm_ext | apply calm_comm | apply calm_add | apply calm_sub
    | apply calm_mul | apply calm_rshift | apply calm_rdivision | apply calm_rfloat].
Qed.
Local Lemma calm_rx87 site o k args d : calm (rx87_inst site rc o k args d).
Proof.
  unfold rx87_inst, rx87_push_float, rx87_fisttp, rx87_int_source, x87_unsigned_fix.
  destruct o; still; first [apply calm_push | apply calm_pop | apply calm_condition].
Qed.
Local Opaque rint_op_into rx87_inst.

(** *** Values and memory *)
Local Lemma calm_rlet b i n k o args : (k = P -> ordinary n) -> calm (rlet_lines rc b i n k o args).
Proof.
  intro Ne. unfold rlet_lines, rspan_test_lines, span_end.
  still; first [apply calm_rx87 | apply calm_rfloat | apply calm_rint | apply calm_rflight_store; now apply Ne].
Qed.
Local Lemma calm_raddress o args h d : calm (rflight_addr_into rc o args h d).
Proof. unfold rflight_addr_into. still; first [apply calm_add | apply calm_sub]. Qed.
Local Lemma calm_rflight_lines n o args lower : ordinary n -> calm (rflight_lines rc n o args lower).
Proof.
  intro Ne. unfold rflight_lines. still; first [apply calm_raddress | apply calm_store; now apply lower_visible].
Qed.
Local Lemma calm_rraw_load t k n : calm (rraw_load rc t k n).
Proof. unfold rraw_load. still; apply calm_pop. Qed.
Local Lemma calm_rraw_store w v : calm (rraw_store rc w v).
Proof. unfold rraw_store. still; first [apply calm_push | apply calm_store_word]. Qed.
Local Lemma calm_rstore_effect b i v a e : calm (rpointer_store_effect rc b i v a e).
Proof. unfold rpointer_store_effect, aux_of_lower. still. Qed.
Local Lemma calm_rcas t k n e v : (k = P -> ordinary n) -> calm (rraw_cas rc t k n e v).
Proof. intro Ne. unfold rraw_cas, ext_insn. still; apply calm_rflight_store; now apply Ne. Qed.
Local Lemma calm_raccess b i a : access_ok a -> calm (rraw_access rc b i a).
Proof.
  intro Ok. unfold rraw_access. destruct a; still;
    first [apply calm_rraw_load | apply calm_rraw_store | apply calm_load_effect | apply calm_rstore_effect
      | apply calm_rcas; intros ->; apply Ok; now left | apply calm_rflight_store; apply Ok; now left].
Qed.
Local Lemma calm_rlocal b i a : access_ok a -> calm (rlocal_raw_access rc b i a).
Proof.
  intro Ok. unfold rlocal_raw_access. destruct a; try (now apply calm_raccess);
    unfold local_load_eff_lines, local_store_eff_lines; still.
  apply calm_rflight_store; apply Ok; now left.
Qed.
Local Opaque rlet_lines rflight_lines rflight_addr_into rraw_access rlocal_raw_access heap_check local_check access_check.
Local Lemma calm_access_check k : calm (access_check cx k).
Proof. Local Transparent access_check. unfold access_check, upper_check, write_check, align_check. hush. Local Opaque access_check. Qed.

(** *** Calls

    These builders collect their lines in reverse, so each lemma starts from
    lines that are already known to be quiet. *)
Local Lemma calm_rword s r : calm (rword_reg_load rc s r).
Proof. unfold rword_reg_load. still. Qed.
Local Lemma calm_rstack ws ls acc : calm acc -> calm (rtyped_stack_args_acc rc ws ls acc).
Proof.
  revert ls acc. induction ws as [|[k s] ws IH]; intros [|l ls] acc A; cbn [rtyped_stack_args_acc]; try now apply calm_rev.
  apply IH. still. apply calm_rword.
Qed.
Local Lemma calm_rregs ws ls acc : calm acc -> calm (rtyped_register_args_acc rc ws ls acc).
Proof.
  revert ls acc. induction ws as [|[k s] ws IH]; intros [|l ls] acc A; cbn [rtyped_register_args_acc]; try now apply calm_rev.
  apply IH. unfold to_xmm. still; apply calm_rword.
Qed.
Local Lemma calm_pstack ws ls acc : calm acc -> calm (rprivate_stack_args_acc rc ws ls acc).
Proof.
  revert ls acc. induction ws as [|[k s] ws IH]; intros [|l ls] acc A; cbn [rprivate_stack_args_acc]; try now apply calm_rev.
  apply IH. still. apply calm_rword.
Qed.
Local Lemma calm_pregs ws ls acc : calm acc -> calm (rprivate_reg_args_acc rc ws ls acc).
Proof.
  revert ls acc. induction ws as [|[k s] ws IH]; intros [|l ls] acc A; cbn [rprivate_reg_args_acc]; try now apply calm_rev.
  apply IH. still. apply calm_rword.
Qed.
Local Lemma calm_rcall r ws c : target_ok c -> calm (rfast_call rc r ws c).
Proof.
  intro Ok. unfold rfast_call. rewrite Same. destruct (typed_locations ws r) as [[ls ns] fs]. hush;
    first [apply calm_rstack; constructor | apply calm_rregs; constructor | now apply calm_entry_call].
Qed.
Local Lemma calm_pcall ws t : calm (rprivate_call rc ws t).
Proof.
  unfold rprivate_call. rewrite Same. destruct (typed_locations ws _) as [[ls ns] fs]. hush;
    first [apply calm_pstack; constructor | apply calm_rregs; constructor | apply calm_pregs; constructor].
Qed.
Local Lemma calm_rslots ks rs acc : Forall key_ok ks -> calm acc -> calm (rreg_slot_stores_acc rc ks rs acc).
Proof.
  intro Ok. revert rs acc. induction Ok as [|k ks K Ok IH]; intros [|r rs] acc A; cbn [rreg_slot_stores_acc];
    first [now apply calm_rev | apply calm_onto; [exact A|hush] | apply IH; apply calm_onto; [now apply calm_rstore|exact A]].
Qed.
Local Lemma calm_rbuffer ks off acc : Forall key_ok ks -> calm acc -> calm (rbuffer_slot_copies_acc rc ks off acc).
Proof.
  intro Ok. revert off acc. induction Ok as [|k ks K Ok IH]; intros off acc A; cbn [rbuffer_slot_copies_acc]; [now apply calm_rev|].
  apply IH. apply calm_onto; [|exact A]. apply calm_cons; [exact I|now apply calm_rstore].
Qed.
Local Lemma calm_rgprs ks rs acc : Forall key_ok ks -> calm acc -> calm (rtyped_result_gprs_acc rc ks rs acc).
Proof.
  intro Ok. revert rs acc. induction Ok as [|k ks K Ok IH]; intros [|r rs] acc A; cbn [rtyped_result_gprs_acc];
    first [now apply calm_rev | apply calm_onto; [exact A|hush] | apply IH; apply calm_onto; [|exact A]].
  destruct r; [now apply calm_rstore|constructor].
Qed.
Local Lemma calm_rxmms ks rs acc : Forall key_ok ks -> calm acc -> calm (rtyped_result_xmms_acc rc ks rs acc).
Proof.
  intro Ok. revert rs acc. induction Ok as [|k ks K Ok IH]; intros [|r rs] acc A; cbn [rtyped_result_xmms_acc];
    first [now apply calm_rev | apply calm_onto; [exact A|hush] | apply IH; apply calm_onto; [|exact A]].
  destruct r; [constructor|]. unfold from_xmm. hush; now apply calm_rstore.
Qed.
Local Lemma calm_rresult r c : Forall key_ok (channel_keys c) -> calm (rfast_result rc r c).
Proof.
  intro Ok. unfold rfast_result, rtyped_result_stores, from_xmm. rewrite Same.
  destruct r, c; cbn [channel_keys] in Ok; hush;
    first [apply calm_rtemp | apply calm_rslots; [exact Ok|constructor] | apply calm_rbuffer; [exact Ok|constructor]
      | apply calm_rgprs; [exact Ok|constructor] | apply calm_rxmms; [exact Ok|constructor]].
Qed.
Local Lemma calm_rcell c : cell_ok c -> calm (rgeneric_slot_copy rc c).
Proof.
  intro Ok. unfold rgeneric_slot_copy. destruct c as [i k [[n| |]|] [[[l| |]|]|]]; cbn [cell_ok] in Ok; still.
Qed.
Local Lemma calm_rarg c : calm (rgeneric_call_arg rc c).
Proof. unfold rgeneric_call_arg, cell_stores. still. Qed.
Local Lemma calm_rindirect b i sig r ws c size cells need results :
  Forall key_ok (channel_keys c) -> Forall cell_ok results ->
  calm (rindirect_call rc b i sig r ws c size cells need results).
Proof.
  intros C R. assert (Copies : calm (flat_map (rgeneric_slot_copy rc) results)).
  { apply calm_flat. intros c0 In0. apply calm_rcell. rewrite Forall_forall in R. now apply R. }
  unfold rindirect_call, outline_ensure, rgeneric_results. rewrite ?Same.
  still; first [now apply calm_rcall | now apply calm_rresult | apply calm_rarg].
Qed.
Local Lemma calm_rgetter t n : target_ok (Some t) -> ordinary n -> calm (rgetter_call rc t n).
Proof.
  intros T Ne. unfold rgetter_call. rewrite Same. hush; [|now apply calm_rflight_store].
  apply calm_cons; [now apply quiet_call|]. hush.
Qed.
Local Lemma calm_rva b i k n : (k = P -> ordinary n) -> calm (rva_arg_load rc b i k n).
Proof. intro Ne. unfold rva_arg_load. still; first [apply calm_pop | apply calm_rflight_store; now apply Ne]. Qed.

Local Lemma filter_keys g ks : Forall key_ok ks -> Forall key_ok (filter g ks).
Proof. intro Ok. apply Forall_forall. intros k I. apply filter_In in I as [I _]. rewrite Forall_forall in Ok. now apply Ok. Qed.
Local Opaque rindirect_call rgetter_call rva_arg_load rfast_call rfast_result rprivate_call setjmp_lines.
Local Lemma calm_raction b i a : action_ok a -> calm (raction_lines rc b i a).
Proof.
  intro Ok. unfold raction_lines. rewrite ?Same. destruct a; cbn [action_ok] in Ok; cbv zeta.
  - constructor.
  - destruct r; hush.
  - destruct t; destruct r; hush; first [apply calm_pcall | apply calm_rcall; exact I].
  - now apply calm_rresult.
  - destruct r; hush.
  - hush.
  - hush.
  - destruct Ok. unfold function_check. still. now apply calm_rindirect.
  - destruct g; hush; first [now apply calm_rgetter | now apply calm_rflight_store].
  - still. now apply calm_rflight_store.
  - still. now apply calm_rva.
  - assert (Shared := calm_action b i (AInitializeLocal x) I).
    unfold action_lines in Shared. exact Shared.
  - destruct Ok. hush. apply calm_other_site; [assumption|now apply filter_keys].
Qed.
Local Lemma calm_rinst b i pi : inst_ok pi -> calm (rpinst_lines rc b i pi).
Proof.
  intro Ok. unfold rpinst_lines. rewrite ?Same. destruct pi as [[p|c a|a|r p args]|acts]; cbn [inst_ok] in Ok; cbv zeta.
  - destruct p; try (now apply calm_rlet); try (hush; fail).
    + exact (calm_rflight_lines _ _ _ _ Ok).
    + still. unfold fixed_line. destruct m; hush.
  - destruct c; still; first [apply calm_heap_check | now apply calm_raccess | apply calm_local_check
      | now apply calm_rlocal].
  - still; now apply calm_raccess.
  - hush.
  - apply calm_flat. intros a In0. apply calm_raction. rewrite Forall_forall in Ok. now apply Ok.
Qed.

(** The register emitter can merge an address calculation with the access
    that follows it. The merged instruction still stores only the result of
    the access. *)
Definition einst_ok ei := match ei with
  | EPlain _ pi => inst_ok pi
  | EFlightFused _ _ _ _ _ _ _ a => access_ok a end.
Local Lemma calm_einst b ei : einst_ok ei -> calm (reinst_lines rc b ei).
Proof.
  destruct ei as [i pi|i j n o args lw ck a]; cbn [einst_ok reinst_lines]; intro Ok; [now apply calm_rinst|].
  rewrite ?Same. still; first [apply calm_raddress | apply calm_access_check | now apply calm_raccess].
Qed.

(** *** Edges between blocks

    An edge copies the values of the next block's phis all at once. The
    emitter orders the copies and uses %rcx to break a cycle, but it never
    invents a destination. Every copy into the frame therefore goes to the
    slot of some phi. *)
Definition spot_ok l := match l with
  | PmSlot off => 8 <= off <= cx_size cx /\ (off + 8 <= jb \/ jb + 8 <= off)
  | _ => True end.
Definition move_ok m := spot_ok (pmv_dst m).
Local Lemma calm_move m : move_ok m -> calm (emit_one_pmove m).
Proof.
  unfold move_ok, emit_one_pmove. destruct (pmv_dst m) as [r|off|]; cbn [spot_ok]; intro Ok.
  2: assert (Put : forall a, quiet (Ins "mov" (Some "q") [a; OMem (LInt (- off)) "rbp"]))
       by (intro a; apply quiet_frame; lia).
  all: destruct (pmv_src m) as [[]| |]; cbv zeta;
    repeat first [apply calm_const | apply calm_nil | apply calm_app | apply calm_cons; [first [exact I | apply Put]|]
      | match goal with |- calm (match ?e with _ => _ end) => destruct e end].
Qed.
Local Lemma drop_moves ms acc : Forall move_ok ms -> Forall move_ok acc -> Forall move_ok (drop_nop_pmoves_acc ms acc).
Proof.
  intro Ok. revert acc. induction Ok as [|m ms M Ok IH]; intros acc A; cbn [drop_nop_pmoves_acc].
  - unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - destruct (pmove_is_nop m); apply IH; [exact A|now constructor].
Qed.
Local Lemma pick_moves ms pre m rest : Forall move_ok ms -> Forall move_ok pre ->
  pick_ready_pmove ms pre = Some (m,rest) -> move_ok m /\ Forall move_ok rest.
Proof.
  intro Ok. revert pre. induction Ok as [|m0 ms M Ok IH]; intros pre A; cbn [pick_ready_pmove]; [discriminate|].
  destruct (_ && _).
  - intro E. injection E as <- <-. split; [exact M|]. rewrite rev_append_rev. apply Forall_app. split; [now apply Forall_rev|exact Ok].
  - apply IH. now constructor.
Qed.
Local Lemma subst_moves old ms acc : Forall move_ok ms -> Forall move_ok acc -> Forall move_ok (subst_pmove_src old ms acc).
Proof.
  intro Ok. revert acc. induction Ok as [|m ms M Ok IH]; intros acc A; cbn [subst_pmove_src].
  - unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - cbv zeta. destruct (pmove_is_nop _); apply IH; [exact A|]. constructor; [exact M|exact A].
Qed.
Local Lemma calm_moves fuel ms acc : Forall move_ok ms -> calm acc -> calm (compile_pmoves_fuel fuel ms acc).
Proof.
  revert ms acc. induction fuel as [|fuel IH]; intros [|m ms] acc Ok A; cbn [compile_pmoves_fuel];
    try now apply calm_rev.
  - apply calm_onto; [exact A|hush].
  - destruct (pick_ready_pmove _ _) as [[m' rest]|] eqn:Pick.
    + destruct (pick_moves _ _ _ _ Ok (Forall_nil _) Pick) as [M R].
      apply IH; [exact R|]. apply calm_onto; [now apply calm_move|exact A].
    + cbv zeta. apply IH; [now apply subst_moves|]. apply calm_onto; [|exact A].
      unfold emit_save_cycle_tmp. destruct (pmv_dst m); hush.
Qed.
Local Lemma spot_of_key k l : key_ok k -> key_pm_loc rc k = Some l -> spot_ok l.
Proof.
  intros Ok E. assert (Slot : forall o, option_map PmSlot (slot cx k) = Some o -> spot_ok o).
  { intros o. destruct (slot cx k) eqn:S; [|discriminate]. cbn. intro F. injection F as <-. exact (Alone _ _ S Ok). }
  unfold key_pm_loc in E. rewrite Same in E. destruct k; try exact (Slot _ E).
  destruct (nm_find _ _); [injection E as <-; exact I|exact (Slot _ E)].
Qed.
Local Lemma phi_moves from phis acc ms : Forall phi_ok phis -> Forall move_ok acc ->
  build_phi_pmoves_acc rc from phis acc = Some ms -> Forall move_ok ms.
Proof.
  intro Ok. revert acc. induction Ok as [|[d k ps] phis P Ok IH]; intros acc A; cbn [build_phi_pmoves_acc].
  - intro E. injection E as <-. unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - unfold phi_ok in P. cbn [phi_dest fst snd] in P.
    assert (Tmp : forall l, key_pm_loc rc (KTmp d) = Some l -> spot_ok l) by (intros l; apply spot_of_key; discriminate).
    destruct (pair_value from ps) as [v|]; [|discriminate].
    destruct k; try discriminate;
      (destruct (key_pm_loc rc (KTmp d)) as [l|] eqn:L; [|discriminate]; specialize (Tmp _ eq_refl);
       destruct (val_pm_src rc v) as [vs|]; [|discriminate]);
    try match goal with |- context [KLower (KTmp d)] =>
       destruct (key_pm_loc rc (KLower (KTmp d))) as [l'|] eqn:L'; [|discriminate];
       destruct (lower_pm_src rc v) as [ls|]; [|discriminate];
       assert (Low : spot_ok l') by (apply (spot_of_key _ _ (lower_visible _ (P eq_refl)) L')) end.
    all: apply IH; repeat (constructor; [assumption|]); exact A.
Qed.
Local Lemma calm_redge from t tag : calm (redge_moves rc from t tag).
Proof.
  unfold redge_moves, rpollcheck. rewrite ?Same. cbv zeta. apply calm_app; [|destruct t; hush].
  destruct (block_phis cx (edge_label t)) as [phis|] eqn:B.
  - destruct (build_phi_pmoves_acc rc from phis []) as [ms|] eqn:M; [|hush].
    unfold compile_pmoves. cbv zeta. apply calm_moves; [|constructor]. apply drop_moves; [|constructor].
    exact (phi_moves _ _ _ _ (Phis _ _ B) (Forall_nil _) M).
  - cbn. constructor.
Qed.
Local Opaque redge_moves.
Local Lemma calm_restores saves : calm (callee_save_restores saves).
Proof. induction saves as [|[r o] saves IH]; [constructor|]. cbn [callee_save_restores map]. now apply calm_cons. Qed.
Local Lemma calm_branch c t f from next : calm (rselected_branch rc c t f from next).
Proof. unfold rselected_branch, jump_if. still; apply calm_redge. Qed.
Local Lemma calm_rloads ws rs acc : calm acc -> calm (rtyped_return_loads_acc rc ws rs acc).
Proof.
  revert rs acc. induction ws as [|w ws IH]; intros [|r rs] acc A; cbn [rtyped_return_loads_acc];
    first [now apply calm_rev | apply calm_onto; [exact A|hush] | apply IH; apply calm_onto; [|exact A]].
  unfold to_xmm. destruct w, r; still.
Qed.
Local Lemma calm_rwords ws off acc : calm acc -> calm (rbuffer_words_acc rc ws off acc).
Proof.
  revert off acc. induction ws as [|[k s] ws IH]; intros off acc A; cbn [rbuffer_words_acc]; [now apply calm_rev|].
  apply IH. apply calm_onto; [|exact A]. destruct s; still.
Qed.
Local Lemma calm_rjump from next j : calm (rejump_lines rc from next j).
Proof.
  unfold rejump_lines, rpjump_lines, rselected_edge, redge, rframe_pop, rsuccess, rleave_ret, rret_value,
    return_data_tail, align_check, to_xmm, frame_pop, leave_ret.
  destruct j as [j| |]; [destruct j|..];
    still; first [apply calm_redge | apply calm_branch | apply calm_flags | apply calm_rint | apply calm_compare_with
      | apply calm_restores | apply calm_rwords; constructor | apply calm_rloads; constructor].
Qed.
Local Lemma calm_einsts b eis acc : Forall einst_ok eis -> calm acc -> calm (reinsts_lines_acc rc b eis acc).
Proof.
  intro Ok. revert acc. induction Ok as [|ei eis E Ok IH]; intros acc A; cbn [reinsts_lines_acc]; [now apply calm_rev|].
  apply IH. apply calm_onto; [now apply calm_einst|exact A].
Qed.

(** *** Entry and exit *)
Local Lemma calm_rincoming_word l w : word_ok w -> calm (rincoming_word rc l w).
Proof.
  intro W. unfold rincoming_word, from_xmm. destruct w as [k s]. destruct s; cbn [word_ok] in W; still;
    first [now apply calm_rstore | now apply calm_store].
Qed.
Local Lemma calm_rincoming p ws ls acc : Forall word_ok ws -> calm acc -> calm (rtyped_incoming_acc rc p ws ls acc).
Proof.
  intro Ok. revert ls acc. induction Ok as [|w ws W Ok IH]; intros [|l ls] acc A; cbn [rtyped_incoming_acc]; try now apply calm_rev.
  apply IH. apply calm_onto; [|exact A]. destruct p; [|now apply calm_rincoming_word].
  destruct (private_reg w l); [|constructor]. unfold rprivate_incoming.
  destruct (word_class w); try now apply calm_rincoming_word.
  apply calm_cons; [exact I|now apply calm_rincoming_word].
Qed.
Local Lemma calm_rpublic ws ls acc : Forall word_ok ws -> calm acc -> calm (rpublic_incoming_acc rc ws ls acc).
Proof.
  intro Ok. revert ls acc. induction Ok as [|w ws W Ok IH]; intros [|l ls] acc A; cbn [rpublic_incoming_acc]; try now apply calm_rev.
  apply IH. apply calm_onto; [|exact A]. destruct (private_reg w l); [constructor|now apply calm_rincoming_word].
Qed.
Local Lemma calm_rexit r : calm (rexc_exit_lines rc r).
Proof. unfold rexc_exit_lines, rframe_pop, frame_pop, rleave_ret, leave_ret. still; apply calm_restores. Qed.
Local Lemma calm_link : calm (rpanic_link rc).
Proof.
  unfold rpanic_link. rewrite ?Same. destruct (rc_framed rc); [constructor|]. apply calm_app; [apply calm_slot_load|].
  repeat (apply calm_cons; [first [exact I | apply quiet_frame; unfold eight; lia]|]). constructor.
Qed.
Local Lemma calm_rfailures ks bs :
  calm (flat_map (rcheck_fail_block rc) ks ++ not_function_block cx bs ++ runreachable_block rc bs).
Proof. unfold rcheck_fail_block, not_function_block, runreachable_block. still; apply calm_link. Qed.
End Registers.
End Site.

(** ## What the processor does

    The lines so far are text. We now connect the constant in the text to
    the bytes that the processor model changes. *)
Local Lemma named_rbp b : register b = Some (S64,RBP) -> b = "rbp".
Proof.
  unfold register, register_rows, row_sizes. cbn [register_in name_size].
  repeat match goal with |- context [String.eqb ?x b] => destruct (String.eqb_spec x b); [subst|] end; (reflexivity || discriminate).
Qed.
Local Lemma frame_store l z r o : decode_line l = Some (IStore z r (mkAddress RBP o)) ->
  exists sf a, l = Ins "mov" sf [a; OMem (LInt o) "rbp"].
Proof.
  destruct l as [lab|fx|op [sf|] os|dr]; try discriminate; cbn [decode_line].
  2: { unfold decode_bare. intro E. repeat match type of E with context [match ?e with _ => _ end] => destruct e end; discriminate. }
  destruct (suffix_size sf) as [z0|]; [|discriminate]. destruct os as [|a [|d [|e [|]]]]; try discriminate.
  - unfold decode_one. intro E. repeat match type of E with context [match ?e with _ => _ end] => destruct e end; discriminate.
  - unfold decode_two. destruct (String.eqb_spec op "mov") as [->|_].
    + unfold decode_move. destruct (memory_operand a); [destruct (memory_operand d); [discriminate|destruct (sized_register _ _); discriminate]|].
      destruct (memory_operand d) as [m|] eqn:M; [|destruct (sized_source z0 a), (sized_register z0 d); discriminate].
      destruct (sized_register _ _); [|discriminate]. intro E. injection E as _ _ ->.
      exists (Some sf), a. unfold memory_operand in M.
      destruct d as [| |disp b| | | | | | | | |]; try discriminate; destruct disp as [n|]; try discriminate.
      destruct (register b) as [[[] r0]|] eqn:R; try discriminate. destruct (fits_signed _ _); [|discriminate].
      injection M as -> ->. now rewrite (named_rbp _ R).
    + unfold decode_wide_move, decode_shift, decode_factors, decode_lea32, decode_cmov. intro E.
      repeat match type of E with context [match ?e with _ => _ end] => destruct e end; discriminate.
  - unfold decode_product. intro E. repeat match type of E with context [match ?e with _ => _ end] => destruct e end; discriminate.
Qed.
Local Lemma step_bytes h i s t : step h i s = Next t -> (forall z r a, i <> IStore z r a) -> bytes t = bytes s.
Proof.
  intros E No. destruct i; try (contradiction (No _ _ _ eq_refl)); cbn [step] in E; cbv zeta in E;
  repeat match type of E with context [match ?e with _ => _ end] => destruct e; try discriminate end;
  injection E as <-; rewrite ?bytes_set_reg; try reflexivity.
  all: cbn [set_flags bytes]; rewrite ?bytes_set_reg; reflexivity.
Qed.

(** A store through another register has an address that the text does not
    show. The last premise asks its caller to keep it away from the word. *)
Theorem quiet_step cx jb h l s dst t :
  frame_placed cx s -> 8 <= jb <= cx_size cx -> quiet cx jb l -> check_step h l s = Some (dst,t) ->
  (forall z r a, decode_line l = Some (IStore z r a) -> address_base a <> RBP ->
    effective_address a s + Z.of_nat (size_bytes z) <= slot_address jb s \/
    slot_address jb s + 8 <= effective_address a s) ->
  read_at S64 (bytes t) (slot_address jb s) = read_at S64 (bytes s) (slot_address jb s).
Proof.
  intros [Rbp _] Range Q Run Away.
  assert (Same : bytes t = bytes s \/ exists z r a, decode_line l = Some (IStore z r a) /\ step h (IStore z r a) s = Next t).
  { assert (Plain : match decode_line l with Some i => match step h i s with Next u => Some (@None string,u) | Fault _ => None end
        | None => None end = Some (dst,t) ->
      bytes t = bytes s \/ exists z r a, decode_line l = Some (IStore z r a) /\ step h (IStore z r a) s = Next t).
    { destruct (decode_line l) as [i|]; [|discriminate]. destruct (step h i s) as [u|] eqn:St; [|discriminate].
      intro E. injection E as _ ->. destruct i; try (left; eapply step_bytes; [exact St|discriminate]). right. eauto. }
    unfold check_step in Run.
    repeat match type of Run with
    | match decode_line _ with _ => _ end = _ => exact (Plain Run)
    | context [match ?e with _ => _ end] => destruct e; try discriminate
    end; injection Run as _ <-; now left. }
  destruct Same as [->|(z & r & a & D & St)]; [reflexivity|].
  cbn [step] in St. cbv zeta in St. destruct (accessible _ _ _); [|discriminate]. injection St as <-.
  apply read_at_agree. intros i I. cbn [bytes set_bytes]. unfold write_at. apply write_bytes_outside.
  assert (Small : Z.of_nat (size_bytes z) <= 8) by (destruct z; cbn; lia). cbn in I.
  destruct a as [b o]. destruct (gpr_eqb b RBP) eqn:B.
  - apply gpr_eqb_eq in B. subst b. destruct (frame_store _ _ _ _ D) as (sf & a & ->).
    cbn in Q. unfold effective_address, slot_address, get_reg, wrap. cbn [address_base address_displacement].
    change (size_modulus S64) with 18446744073709551616 in *.
    rewrite (Z.mod_small (regs s RBP)) by lia. rewrite Z.mod_small by lia. lia.
  - assert (Ne : b <> RBP) by (intros ->; now rewrite (proj2 (gpr_eqb_eq RBP RBP) eq_refl) in B).
    specialize (Away _ _ _ D Ne). lia.
Qed.

(** ## Every compiled function meets the conditions

    The proofs above assumed facts about the frame and about the names that
    instructions define. The frame layout supplies the first kind. The
    second kind follows from the validator, which rejects a source program
    that uses one of the compiler's hidden names. *)
(** The call that owns the hidden word is the only planned instruction that
    fails [inst_ok]. *)
Definition own_site p d0 pi := exists kind buf mask, pi = PAbi [AOrigin; AReturnsTwice d0 kind buf mask (pl_payload p)].

Section Lowered.
Variables (md : module) (sy : symbols) (f : func) (p : plan) (kept : list key) (d0 : name) (jb : Z).
Hypothesis Valid : Validate.valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some p.
Hypothesis Site : In d0 (pl_sites p).
(** The two emitters differ in the payload of the frame, so we leave the
    payload open here. *)
Let fp := with_payload p kept.
Hypothesis Slot : slot (plan_ctx fp) (buffer_root d0) = Some jb.
Hypothesis Kept : incl kept (fr_plain (pl_frame p)).

Let sized : locals_sized fp.
Proof. intros x n I. exact (Amd64Lowering.validated_locals sy md f p Valid Fn Low x n (Kept _ I)). Qed.

Local Lemma site_alone k off : slot (plan_ctx fp) k = Some off -> k <> hidden_key d0 ->
  8 <= off <= cx_size (plan_ctx fp) /\ (off + 8 <= jb \/ jb + 8 <= off).
Proof.
  intros K Ne. destruct (plan_frame_layout fp sized) as [Laid _].
  destruct (Laid _ _ K) as [B M]. destruct (Laid _ _ Slot) as [B' M']. split; [exact B|].
  pose proof (root_alone _ _ _ _ _ _ _ _ Low Site sized Slot K Ne).
  pose proof (Z.div_mod off 8 ltac:(lia)). pose proof (Z.div_mod jb 8 ltac:(lia)). lia.
Qed.

Local Lemma roots_not_tmp n : ~ In (KTmp n) (fr_roots (pl_frame fp)).
Proof.
  change (fr_roots (pl_frame fp)) with (fr_roots (pl_frame p)).
  destruct (site_roots _ _ _ _ Low Site) as [_ [pre _]].
  pose proof Low as L. unfold lower_function,Abi.frame_of in L.
  destruct (fused_blocks _ _); [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (temp_storage _ _ _ _) as [[[keys roots] als]|] eqn:Store in L; [|discriminate].
  destruct (all_some _ _) in L; [|discriminate]. destruct (public_object _) in L; [|discriminate].
  assert (Eq : pl_sites p = setjmp_sites l) by (injection L as <-; reflexivity).
  injection L as <-. cbn [pl_frame fr_roots]. rewrite !in_app_iff, !in_flat_map, !in_map_iff.
  intros [I|[I|[I|[I|I]]]].
  - destruct (setjmp_sites l); [cbn in Site; contradiction|]. cbn [temp_storage] in Store.
    destruct (_ || _) in Store; [discriminate|]. injection Store as _ <- _.
    apply in_flat_map in I as ([m k] & _ & I). cbn [fst snd] in I. destruct k; try contradiction I; destruct I as [I|[]]; discriminate.
  - destruct I as ([m k] & _ & I). cbn [fst snd] in I. destruct k; try contradiction I; destruct I as [I|[]]; discriminate.
  - destruct I as (? & ? & _); discriminate.
  - destruct I as (? & ? & _); discriminate.
  - destruct I as (? & ? & _); discriminate.
Qed.

Local Lemma lower_miss base ks st k :
  ~ In k ks -> nm_find (key_term k) (fst (fold_left (lower_slot base) ks st)) = nm_find (key_term k) (fst st).
Proof.
  revert st. induction ks as [|a ks IH]; intros [m i] Miss; [reflexivity|]. cbn [fold_left].
  rewrite IH by (intro; apply Miss; now right). cbn [lower_slot fst]. rewrite nm_find_add.
  destruct (name_eqb _ _) eqn:E; [|reflexivity]. apply term_eqb_eq, RegsProof.key_term_inj in E.
  subst. exfalso. apply Miss. now left.
Qed.

Local Lemma below : exists plain,
  0 <= plain /\ cx_base (plan_ctx fp) = plain + 16 + 8 * Zlength (fr_roots (pl_frame fp)) /\
  (forall n off, slot (plan_ctx fp) (KTmp n) = Some off -> 8 <= off <= plain) /\
  (forall y s, nm_find y (cx_locals (plan_ctx fp)) = Some s ->
    0 <= ls_padded s <= ls_payload s /\ ls_aux s = ls_payload s + ls_padded s + 8 /\ ls_aux s <= plain).
Proof.
  destruct (site_roots _ _ _ _ Low Site) as [NoAls _].
  pose proof (Amd64LocalAccessSeparate.reserve_objects _ sized) as Objects.
  pose proof (plain_slots_bounded (fr_plain (pl_frame fp)) nm_empty nm_empty 0 sized ltac:(lia) eq_refl
    ltac:(intros n x F; rewrite nm_find_empty in F; discriminate)) as Plain.
  unfold slot, plan_ctx. change (fr_aliases (pl_frame fp)) with (fr_aliases (pl_frame p)). rewrite NoAls.
  destruct (fold_left plain_slot _ _) as [[tab locals] plain].
  pose proof (fun n => lower_miss (plain + sixteen + eight * Zlength (fr_roots (pl_frame fp)))
    (fr_roots (pl_frame fp)) (tab, 0) (KTmp n) (roots_not_tmp n)) as Miss.
  destruct (fold_left (lower_slot _) _ _) as [out j]. cbn [fst fold_left cx_slots cx_locals cx_base] in *.
  exists plain. split; [exact (proj1 Plain)|]. split; [reflexivity|]. split.
  - intros n off H. rewrite Miss in H. exact (proj1 (proj2 (proj2 Plain) _ _ H)).
  - intros y s H. destruct (Objects _ _ H) as [B _].
    unfold Amd64LocalAccessLayout.local_bounds, eight in B. lia.
Qed.

Local Lemma jb_below : jb + 16 <= cx_base (plan_ctx fp) /\
  cx_base (plan_ctx fp) - 16 - 8 * Zlength (fr_roots (pl_frame fp)) + 8 <= jb.
Proof.
  destruct (hidden_root_index _ _ _ kept _ Low Site) as (i & _ & _ & S & R). fold fp in S. change (fr_roots (pl_frame p)) with (fr_roots (pl_frame fp)) in R.
  rewrite Slot in S. apply (f_equal (fun o => match o with Some z => z | None => 0 end)) in S.
  cbv beta iota in S. lia.
Qed.

Local Lemma site_payload_slot n off : slot (plan_ctx fp) (KTmp n) = Some off -> 8 <= off /\ off + 8 <= jb.
Proof. destruct below as (pl0 & _ & B & T & _). intro H. pose proof (T _ _ H). pose proof jb_below. lia. Qed.
Local Lemma site_locals y s : nm_find y (cx_locals (plan_ctx fp)) = Some s ->
  0 <= ls_padded s <= ls_payload s /\ ls_aux s = ls_payload s + ls_padded s + 8 /\ ls_aux s + 8 <= jb.
Proof. destruct below as (pl0 & _ & B & _ & T). intro H. pose proof (T _ _ H). pose proof jb_below. lia. Qed.
Local Lemma site_header : 0 <= jb /\ jb + 16 <= cx_base (plan_ctx fp) <= cx_size (plan_ctx fp).
Proof.
  destruct (plan_frame_layout fp sized) as [Laid [B _]]. pose proof (Laid _ _ Slot). pose proof jb_below. lia.
Qed.

Local Lemma values_in n ds : In (n,P) (Amd64AllocatedDefs.values_of ds) <-> In (n,P) ds.
Proof. unfold Amd64AllocatedDefs.values_of. rewrite filter_In. split; [now intros [I _] | now intro I]. Qed.
Local Lemma temp_ordinary bs n : fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  In (n,P) (Amd64AllocatedFrame.frame_temps (body_params f) bs) -> ordinary d0 n.
Proof.
  intros F I. apply (SelectRoots.not_buffer md f n d0 Valid Fn).
  apply (proj2 (values_in _ _)) in I. rewrite <- (Amd64AllocatedDefs.fused_results_preserved _ (body_params f) _ _ F) in I.
  exact (proj1 (values_in _ _) I).
Qed.

Local Lemma result_keys r ret ch : Abi.fast_result r = Some (ret,ch) ->
  (forall n, In (n,P) (result_tos r) -> ordinary d0 n) -> Forall (key_ok d0) (channel_keys ch).
Proof.
  intros E Ok. assert (Tmp : forall n, key_ok d0 (KTmp n)) by (intros n; discriminate).
  assert (Low1 : forall n, ordinary d0 n -> key_ok d0 (KLower (KTmp n))) by (intros n; apply lower_visible).
  unfold Abi.fast_result in E. destruct (return_protocol _); [|discriminate].
  destruct r as [|d k|rs]; [injection E as _ <-; constructor| |].
  - cbn [result_tos] in Ok. destruct k; injection E as _ <-; cbn;
      repeat constructor; try apply Tmp; apply Low1, Ok; now left.
  - cbn [result_tos] in Ok. destruct (existsb _ _); injection E as _ <-; cbn [channel_keys];
      apply Forall_forall; intros x I; [apply in_map_iff in I as ([c y] & <- & I)|];
      apply in_flat_map in I as ([d k] & D & I); cbn [fst snd] in *;
      destruct k; cbn in I; repeat destruct I as [I|I]; try contradiction;
      try (injection I as _ <-); subst; try apply Tmp; apply Low1, Ok, D.
Qed.
Local Lemma result_cells r : (forall n, In (n,P) (result_tos r) -> ordinary d0 n) ->
  Forall (cell_ok d0) (snd (Abi.generic_result r)).
Proof.
  intro Ok. cbn [Abi.generic_result snd]. generalize 0. induction (result_tos r) as [|[d k] tos IH]; intro i; [constructor|].
  cbn [indexed map]. constructor; [|apply IH; intros n I; apply Ok; now right].
  destruct k; try exact I. apply Ok. now left.
Qed.

Local Lemma lowered_inst payload reads fi pi : lower_inst sy payload reads fi = Some pi ->
  payload = pl_payload p -> Forall (key_ok d0) payload ->
  (forall n, In (n,P) (finst_defs fi) -> ordinary d0 n) -> inst_ok d0 pi \/ own_site p d0 pi.
Proof.
  intros L -> Pay Ok. destruct fi as [i|c a|a|r q args].
  - destruct i as [d k o args|d o args lw| | |r callee args| | | | | | ];
      try (injection L as <-; left; exact I).
    + assert (Own : k = P -> ordinary d0 d) by (intros ->; apply Ok; now left).
      destruct k, o; try (injection L as <-; left; exact Own);
        cbn [lower_inst] in L;
        repeat match type of L with context [match ?e with _ => _ end] => destruct e end;
        try discriminate; injection L as <-;
        try (left; exact Own); try (left; repeat constructor; cbn; auto; fail).
      all: match goal with |- context [AReturnsTwice ?n _ _ _ _] =>
        destruct (name_eqb n d0) eqn:E; [apply term_eqb_eq in E; subst; right; unfold own_site; eauto|] end.
      all: left; repeat constructor; [|exact Pay].
      all: intros ->; unfold name_eqb in E; now rewrite term_eqb_refl in E.
    + injection L as <-. left. apply Ok. now left.
    + destruct callee; try (injection L as <-; left; exact I). cbn [lower_inst] in L.
      destruct (call_symbol_signature _ _); [|discriminate]. destruct (direct_target _ _ _); [|discriminate].
      destruct (Abi.fast_result r) as [[ret ch]|] eqn:R; [|discriminate].
      assert (Keys : Forall (key_ok d0) (channel_keys ch)) by (apply (result_keys _ _ _ R); destruct r; exact Ok).
      left. destruct (small_copy _ _ _ _) as [a|] eqn:C.
      * destruct (LocatedAbi.copy_filter _ _ _ _ _ C) as (? & ? & ? & ->).
        injection L as <-. repeat constructor; exact Keys.
      * injection L as <-. repeat constructor; exact Keys.
    + injection L as <-. left. repeat constructor.
  - injection L as <-. left. exact Ok.
  - injection L as <-. left. exact Ok.
  - cbn [lower_inst] in L. destruct (call_signature _ _); [|discriminate].
    destruct (Abi.fast_result r) as [[ret ch]|] eqn:R; [|discriminate]. injection L as <-. left.
    assert (Tos : forall n, In (n,P) (result_tos r) -> ordinary d0 n) by (destruct r; exact Ok).
    repeat constructor; [exact (result_keys _ _ _ R Tos) | exact (result_cells _ Tos)].
Qed.

(** ## The whole function body

    We now collect every line that can run in the frame of the function once
    its roots are clear. The rest of the assembly file holds the function
    object and its adapters, which run in frames of their own. *)

(** The body starts with the frame record and the parameters. The blocks of
    the function follow, and the shared exits and failure code end it. *)
Definition running_lines (p : plan) : list line :=
  let cx := plan_ctx p in
  let base := cx_base cx in
  [ins "mov" "q" [mem thread_top_frame "rdi"; reg "rax"];
   ins "mov" "q" [reg "rax"; mem (- base) "rbp"]]
  ++ origin_store cx "c"
  ++ [ins "lea" "q" [mem (- base) "rbp"; reg "rax"];
      ins "mov" "q" [reg "rax"; mem thread_top_frame "rdi"]]
  ++ (let '(ls, _, _) := typed_locations (pl_incoming p) (pl_return p) in
      typed_incoming cx (pl_incoming p) ls)
  ++ entry_snapshots cx p
  ++ blocks_lines false cx (pl_blocks p)
  ++ [label (special_label cx "exc")]
  ++ exit_lines cx (pl_return p)
  ++ flat_map (check_fail_block cx) (access_check_kinds (pl_blocks p))
  ++ not_function_block cx (pl_blocks p)
  ++ unreachable_block cx (pl_blocks p).
(** The emitted function contains exactly this body, directly after the
    instructions that clear the roots. *)
Lemma function_code_split : exists head tail,
  function_code false p = head ++ lowers_zeroing (Zlength (fr_roots (pl_frame p))) (cx_base (plan_ctx p)) ++
    running_lines p ++ tail.
Proof.
  set (cx := plan_ctx p). set (impl := impl_symbol (pl_sig p) (cx_name cx)).
  exists ([Dir (DSection SText); p2align 4] ++ linkage_globl (pl_linkage p) impl
    ++ [Dir (DType (LSym impl) (LSym "function")); label impl]
    ++ [ins "push" "q" [reg "rbp"]; ins "mov" "q" [reg "rsp"; reg "rbp"]; ins "sub" "q" [imm (cx_size cx); reg "rsp"]]
    ++ entry_regs_shift (pl_return p)
    ++ [ins "cmp" "q" [reg "rsp"; mem thread_stack_limit "rdi"]; ins0 "jae" [plt "filc_stack_overflow_failure"]]
    ++ slot_store cx "rdi" KThread
    ++ match pl_return p with Registers => [] | Buffer _ => slot_store cx "rax" KRetbuf end),
    ([Dir (DSize (LSym impl))] ++ function_object_lines cx p impl
      ++ origins cx p (access_check_kinds (pl_blocks p)) ++ unreachable_message cx (pl_blocks p)).
  unfold function_code, entry_lines, running_lines. cbv zeta. fold cx. fold impl.
  rewrite <- !app_assoc. reflexivity.
Qed.

Local Lemma lowered_body : exists bs payload, fused_blocks (fn_params f) (fn_blocks f) = Some bs /\
  payload = pl_payload p /\ Forall (key_ok d0) payload /\ pl_incoming p = fast_params (body_params f) /\
  forall pb, In pb (pl_blocks p) -> exists fb, In fb bs /\ pb_phis pb = fb_phis fb /\
    all_some (lower_inst sy payload (auxiliary_reads bs)) (fb_insts fb) = Some (pb_insts pb).
Proof.
  pose proof Low as L. unfold lower_function, Abi.frame_of in L.
  destruct (fused_blocks _ _) as [bs|]; [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (temp_storage _ _ _ _) as [[[keys roots] als]|]; [|discriminate].
  destruct (all_some _ _) as [blocks|] eqn:B in L; [|discriminate]. destruct (public_object _) in L; [|discriminate].
  injection L as <-. cbn [pl_payload pl_incoming pl_blocks]. eexists bs, _.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - cbn [snd fst]. apply Forall_app. split; apply Forall_forall; intros k I; apply in_map_iff in I as (? & <- & _); discriminate.
  - split; [reflexivity|]. intros pb I. destruct (Amd64Lowering.all_some_out _ _ _ _ B I) as (fb & Fb & E).
    exists fb. split; [exact Fb|]. unfold lower_block in E. cbn [fst snd] in *.
    destruct (all_some _ _) as [pis|] eqn:Pis in E; [|discriminate]. injection E as <-. now split.
Qed.

Local Lemma table_phis bs i m l n phis : nm_find l (block_table bs i m) = Some (n,phis) ->
  (exists b, In b bs /\ phis = pb_phis b) \/ nm_find l m = Some (n,phis).
Proof.
  revert i m. induction bs as [|b bs IH]; intros i m F; [now right|]. cbn [block_table] in F.
  destruct (IH _ _ F) as [(c & I & E)|Old]; [left; exists c; split; [now right|exact E]|].
  rewrite nm_find_add in Old. destruct (name_eqb _ _); [|now right].
  injection Old as _ <-. left. exists b. split; [now left|reflexivity].
Qed.
Local Lemma ctx_phis l phis : block_phis (plan_ctx fp) l = Some phis -> exists b, In b (pl_blocks p) /\ phis = pb_phis b.
Proof.
  unfold block_phis, plan_ctx. destruct (fold_left plain_slot _ _) as [[tab locals] plain].
  destruct (fold_left (lower_slot _) _ _) as [out j]. cbn [cx_blocks].
  destruct (nm_find l _) as [[n ph]|] eqn:F; [|discriminate]. intro E. injection E as <-.
  destruct (table_phis _ _ _ _ _ _ F) as [H|H]; [exact H|]. now rewrite nm_find_empty in H.
Qed.

(** We collect what the arguments above need to know about the frame and
    about the names that the body defines. Both emitters use this list, each
    with the context of its own frame. *)
Definition site_facts (p : plan) (cx : ctx) d0 jb :=
  (forall k off, slot cx k = Some off -> k <> hidden_key d0 ->
    8 <= off <= cx_size cx /\ (off + 8 <= jb \/ jb + 8 <= off)) /\
  (forall n off, slot cx (KTmp n) = Some off -> 8 <= off /\ off + 8 <= jb) /\
  (forall y s, nm_find y (cx_locals cx) = Some s ->
    0 <= ls_padded s <= ls_payload s /\ ls_aux s = ls_payload s + ls_padded s + 8 /\ ls_aux s + 8 <= jb) /\
  (0 <= jb /\ jb + 16 <= cx_base cx <= cx_size cx) /\
  Forall (key_ok d0) (pl_payload p) /\ Forall (word_ok d0) (pl_incoming p) /\
  (forall l phis, block_phis cx l = Some phis -> Forall (phi_ok d0) phis) /\
  (forall b pi, In b (pl_blocks p) -> In pi (pb_insts b) -> inst_ok d0 pi \/ own_site p d0 pi).
Local Lemma roots_fit : 16 + 8 * Zlength (fr_roots (pl_frame p)) <= cx_base (plan_ctx fp).
Proof.
  destruct below as (pl0 & Pos & B & _). change (fr_roots (pl_frame fp)) with (fr_roots (pl_frame p)) in B. lia.
Qed.
Local Lemma facts_hold : site_facts p (plan_ctx fp) d0 jb.
Proof.
  destruct lowered_body as (bs & payload & Fuse & Pay & Keys & Incoming & Blocks).
  assert (Names : forall fb n, In fb bs ->
    In (n,P) (map phi_dest (fb_phis fb) ++ flat_map finst_defs (fb_insts fb)) -> ordinary d0 n).
  { intros fb n Fb I. apply (temp_ordinary bs n Fuse). unfold Amd64AllocatedFrame.frame_temps.
    apply in_or_app. right. apply in_flat_map. now exists fb. }
  split; [exact site_alone|]. split; [exact site_payload_slot|]. split; [exact site_locals|]. split; [exact site_header|].
  split; [now rewrite <- Pay|]. split; [|split].
  - rewrite Incoming. apply Forall_forall. intros w I. unfold fast_params in I.
    apply in_flat_map in I as ([k n] & D & I). cbn [fst snd] in I.
    assert (Own : k = P -> ordinary d0 n).
    { intros ->. apply (temp_ordinary bs n Fuse). unfold Amd64AllocatedFrame.frame_temps.
      apply in_or_app. left. apply in_map_iff. now exists (P,n). }
    destruct k; cbn in I; repeat destruct I as [I|I]; try contradiction; subst w; cbn [word_ok];
      first [discriminate | apply lower_visible; now apply Own].
  - intros l0 phis F. destruct (ctx_phis _ _ F) as (b & B & ->). destruct (Blocks _ B) as (fb & Fb & -> & _).
    apply Forall_forall. intros ph I Cl. apply (Names fb _ Fb). apply in_or_app. left.
    apply in_map_iff. exists ph. split; [|exact I]. rewrite <- Cl. now destruct (phi_dest ph).
  - intros b pi B I. destruct (Blocks _ B) as (fb & Fb & _ & Insts).
    destruct (Amd64Lowering.all_some_out _ _ _ _ Insts I) as (fi & Fi & Lower).
    apply (lowered_inst _ _ _ _ Lower Pay Keys).
    intros n D. apply (Names fb n Fb). apply in_or_app. right. apply in_flat_map. now exists fi.
Qed.
End Lowered.

(** The next lemma splits the lines of the call that owns the word. *)
Local Lemma own_lines p cx d0 jb b i kind buf mask ks l :
  site_facts p cx d0 jb -> slot cx (buffer_root d0) = Some jb -> Forall (key_ok d0) ks ->
  In l (setjmp_lines cx b i d0 kind buf mask ks) -> quiet cx jb l \/ l = owner_store jb.
Proof.
  intros (Alone & Payload & Locals & Header & _) Slot Keys.
  revert l. apply Forall_forall. eapply own_site_lines; eauto.
Qed.

(** ** Without optimization

    The simpler of the two emitters keeps every value in the frame. *)
Section Reference.
Variables (md : module) (sy : symbols) (f : func) (p : plan) (d0 : name) (jb : Z).
Hypothesis Valid : Validate.valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some p.
Hypothesis Site : In d0 (pl_sites p).
Hypothesis Slot : slot (plan_ctx p) (buffer_root d0) = Some jb.

(** The line comes from the [setjmp] that owns the hidden word. *)
Definition from_own_site l := exists b i pi,
  In b (pl_blocks p) /\ nth_error (pb_insts b) i = Some pi /\ own_site p d0 pi /\
  In l (inst_lines (plan_ctx p) (pb_label b) (Z.of_nat i) pi).

(** After the entry code has cleared the hidden word, one instruction names
    it as a destination. That instruction belongs to the [setjmp] that owns
    the word. Every other store at a constant offset from %rbp stays inside
    the frame and does not overlap the word. *)
Theorem hidden_word_writers l : In l (running_lines p) ->
  quiet (plan_ctx p) jb l \/ l = owner_store jb /\ from_own_site l.
Proof.
  assert (Facts : site_facts p (plan_ctx p) d0 jb).
  { pose proof (facts_hold md sy f p (fr_plain (pl_frame p)) d0 jb Valid Fn Low Site) as H.
    rewrite own_payload in H. exact (H Slot (incl_refl _)). }
  pose proof Facts as (Alone & Payload & Locals & Header & Keys & Params & Phis & Insts).
  revert l. apply Forall_forall.
  assert (Lift : forall ls, calm (plan_ctx p) jb ls -> Forall (fun l => quiet (plan_ctx p) jb l \/ l = owner_store jb /\ from_own_site l) ls)
    by (intros ls; apply Forall_impl; intros l Q; left; exact Q).
  unfold running_lines. cbv zeta.
  apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split]]]]]]].
  - apply Lift. repeat (apply calm_cons; [first [exact I | apply quiet_frame; lia]|]). constructor.
  - apply Lift. solve [eapply calm_origin; eauto].
  - apply Lift. repeat (apply calm_cons; [exact I|]). constructor.
  - apply Lift. destruct (typed_locations _ _) as [[ls ?] ?]. solve [eapply calm_incoming; eauto].
  - apply Lift. solve [eapply calm_snapshots; eauto].
  - apply Forall_forall. intros l I. unfold blocks_lines in I. apply in_flat_map in I as (b & B & I). unfold block_lines in I.
    destruct I as [<-|I]; [left; exact Logic.I|]. apply in_app_or in I as [I|I].
    + assert (At : exists i pi, nth_error (pb_insts b) i = Some pi /\
        In l (inst_lines (plan_ctx p) (pb_label b) (Z.of_nat i) pi)).
      { assert (Gen : forall pis start, In l (insts_lines (plan_ctx p) (pb_label b) (Z.of_nat start) pis) ->
          exists i pi, nth_error pis i = Some pi /\ In l (inst_lines (plan_ctx p) (pb_label b) (Z.of_nat (start + i)) pi)).
        { clear I. induction pis as [|pi pis IH]; intros start I; [contradiction|]. cbn [insts_lines] in I.
          apply in_app_or in I as [I|I]; [exists 0%nat, pi; now rewrite Nat.add_0_r|].
          replace (Z.of_nat start + 1) with (Z.of_nat (S start)) in I by lia.
          destruct (IH _ I) as (i & q & N & H). exists (S i), q. split; [exact N|].
          now replace (start + S i)%nat with (S start + i)%nat by lia. }
        exact (Gen _ O I). }
      destruct At as (i & pi & N & L). destruct (Insts _ _ B (nth_error_In _ _ N)) as [Ok|Own].
      * left. revert l L I. intros l L _. revert l L. apply Forall_forall. solve [eapply calm_inst; eauto].
      * assert (Here : from_own_site l) by (exists b, i, pi; auto).
        destruct Own as (kind & buf & mask & ->). cbn [inst_lines flat_map] in L. rewrite app_nil_r in L.
        apply in_app_or in L as [L|L].
        -- left. revert l L I Here. intros l L _ _. revert l L. apply Forall_forall. solve [eapply calm_origin; eauto].
        -- cbn [action_lines] in L. destruct (own_lines _ _ _ _ _ _ _ _ _ _ _ Facts Slot Keys L); [now left|right; now split].
    + left. revert l I. apply Forall_forall. solve [eapply calm_jump; eauto].
  - apply Lift. repeat (apply calm_cons; [exact I|]). constructor.
  - apply Lift. solve [eapply calm_exit; eauto].
  - apply Lift. solve [eapply calm_failures; eauto].
Qed.

(** The two theorems combine for one step of the processor. The hidden word
    keeps its value when the function executes any line of its body that
    [check_step] models, except the store that belongs to the word. *)
Theorem ordinary_step_keeps_word h l s dst t : In l (running_lines p) -> l <> owner_store jb ->
  frame_placed (plan_ctx p) s -> check_step h l s = Some (dst,t) ->
  (forall z r a, decode_line l = Some (IStore z r a) -> address_base a <> RBP ->
    effective_address a s + Z.of_nat (size_bytes z) <= slot_address jb s \/
    slot_address jb s + 8 <= effective_address a s) ->
  read_at S64 (bytes t) (slot_address jb s) = read_at S64 (bytes s) (slot_address jb s).
Proof.
  intros I Other Placed Run Away. destruct (hidden_word_writers l I) as [Q|[Own _]]; [|contradiction].
  destruct (plan_frame_layout p (Amd64Lowering.validated_locals sy md f p Valid Fn Low)) as [Laid _].
  destruct (Laid _ _ Slot) as [Range _].
  exact (quiet_step _ _ _ _ _ _ _ Placed Range Q Run Away).
Qed.
End Reference.

(** ** With optimization

    A function that calls [setjmp] keeps no value in a register, because
    [longjmp] would not bring that value back. Its frame therefore looks
    like the frame above. It only leaves out the slots that the optimizing
    emitter never uses. *)
Local Lemma site_calls_setjmp sy f p d : lower_function sy f = Some p -> In d (pl_sites p) -> setjmp_func f = true.
Proof.
  intros Low I. destruct (setjmp_func f) eqn:E; [reflexivity|].
  now rewrite (Amd64Setjmp.no_setjmp_sites _ _ _ Low E) in I.
Qed.
Local Lemma same_plan sy f p d : lower_function sy f = Some p -> In d (pl_sites p) -> entry_plan f p = p.
Proof.
  intros Low I. unfold entry_plan, share_param_lowers, shared_flights. now rewrite (site_calls_setjmp _ _ _ _ Low I).
Qed.
Definition kept_payload p := rplain_keys nm_empty (pl_frame p).
Local Lemma kept_incl p : incl (kept_payload p) (fr_plain (pl_frame p)).
Proof. intros k I. now apply filter_In in I. Qed.
Local Lemma no_registers names i : build_name_reg_map names i (ZMap.empty hreg) nm_empty = nm_empty.
Proof.
  revert i. induction names as [|n names IH]; intro i; [reflexivity|]. cbn [build_name_reg_map].
  change (zmap_find_nat i (ZMap.empty hreg)) with (@None hreg). apply IH.
Qed.
Lemma setjmp_context sy f p rc d :
  lower_function sy f = Some p -> In d (pl_sites p) -> allocated_context sy f p = Some rc ->
  rc_cx rc = plan_ctx (with_payload p (kept_payload p)) /\ rc_reg rc = nm_empty /\ rc_saves rc = [].
Proof.
  intros Low I. unfold allocated_context, function_registers. rewrite (same_plan _ _ _ _ Low I), (site_calls_setjmp _ _ _ _ Low I).
  destruct (number_func_blocks _ _) as [[[tm cm] names] n]. cbv zeta beta iota. intro E. injection E as <-.
  cbn [rc_cx rc_reg rc_saves]. unfold build_rctx. rewrite no_registers.
  destruct (site_roots _ _ _ _ Low I) as [NoAls _].
  unfold plan_ctx, with_payload, kept_payload. cbn [pl_frame fr_plain fr_roots fr_aliases pl_blocks pl_name]. rewrite NoAls.
  destruct (fold_left plain_slot _ _) as [[slots locals] bytes].
  change (collect_used_cs_acc callee_saved_hregs (ZMap.elements (ZMap.empty hreg)) []) with (@nil hreg).
  cbn [place_callee_saves]. destruct (fold_left (lower_slot _) _ _) as [slots2 j].
  cbn [rc_cx rc_reg rc_saves add_alias_slots fold_left]. auto.
Qed.

(** The emitter numbers each instruction by its place in the block. It can
    merge two instructions or fold the last ones into the branch, but every
    instruction that remains is one of the block's own. *)
Local Definition from_block pis ei := match ei with
  | EPlain i pi => exists n, i = Z.of_nat n /\ nth_error pis n = Some pi
  | EFlightFused _ _ _ _ _ _ _ a => exists c, In (PInst (FFused c a)) pis end.
Local Lemma built_from_block reads pis : Forall (from_block pis) (build_einsts_rev reads 0 pis []).
Proof.
  assert (Gen : forall fuel rest pre acc, (length rest <= fuel)%nat -> pis = pre ++ rest -> Forall (from_block pis) acc ->
    Forall (from_block pis) (build_einsts_rev reads (Z.of_nat (length pre)) rest acc)).
  { induction fuel as [|fuel IH]; intros [|pi rest] pre acc Len Eq Acc; cbn [build_einsts_rev]; try exact Acc; [cbn in Len; lia|].
    cbn [length] in Len.
    assert (Here : from_block pis (EPlain (Z.of_nat (length pre)) pi)).
    { exists (length pre). split; [reflexivity|]. rewrite Eq, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    assert (Next : Forall (from_block pis) (build_einsts_rev reads (Z.of_nat (length pre) + 1) rest
      (EPlain (Z.of_nat (length pre)) pi :: acc))).
    { replace (Z.of_nat (length pre) + 1) with (Z.of_nat (length (pre ++ [pi]))) by (rewrite length_app; cbn; lia).
      apply IH; [lia|now rewrite <- app_assoc|now constructor]. }
    destruct rest as [|pi2 rest]; [now constructor|].
    destruct (try_fuse_flight _ _ _ _ _) as [ef|] eqn:Fuse; [|exact Next].
    replace (Z.of_nat (length pre) + 2) with (Z.of_nat (length (pre ++ [pi;pi2]))) by (rewrite length_app; cbn; lia).
    apply IH; [cbn in Len; lia|now rewrite <- app_assoc|]. constructor; [|exact Acc].
    unfold try_fuse_flight in Fuse.
    repeat match type of Fuse with context [match ?e with _ => _ end] => destruct e; try discriminate end.
    all: injection Fuse as <-; cbn [from_block]; eexists; rewrite Eq; apply in_or_app; right; right; left; reflexivity. }
  exact (Gen (length pis) pis [] [] (le_n _) eq_refl (Forall_nil _)).
Qed.
Local Lemma block_from reads b : eb_label (build_eblock reads b) = pb_label b /\
  Forall (from_block (pb_insts b)) (eb_insts (build_eblock reads b)).
Proof.
  pose proof (built_from_block reads (pb_insts b)) as All. unfold build_eblock.
  destruct (build_einsts_rev reads 0 (pb_insts b) []) as [|e1 [|e2 es]];
    repeat match goal with |- context [match ?e with _ => _ end] => destruct e end;
    (split; [reflexivity|]); cbn [eb_insts]; unfold rev'; rewrite <- rev_alt; apply Forall_rev;
    repeat match goal with H : Forall _ (_ :: _) |- _ => first [exact H | exact (Forall_inv_tail H) | exact (Forall_inv_tail (Forall_inv_tail H))] end;
    first [exact All | constructor].
Qed.
Local Lemma blocks_from p eb : In eb (allocated_blocks p) -> exists b, In b (pl_blocks p) /\
  eb_label eb = pb_label b /\ Forall (from_block (pb_insts b)) (eb_insts eb).
Proof.
  unfold allocated_blocks. set (reads := plan_read_counts_acc _ _).
  assert (Gen : forall bs acc, In eb (build_eblocks_acc reads bs acc) -> In eb acc \/ exists b, In b bs /\ eb = build_eblock reads b).
  { induction bs as [|b bs IH]; intros acc I; cbn [build_eblocks_acc] in I.
    - unfold rev' in I. rewrite <- rev_alt in I. left. now apply in_rev.
    - destruct (IH _ I) as [[<-|Old]|(c & C & E)]; [right; exists b; split; [now left|reflexivity]|now left|].
      right. exists c. split; [now right|exact E]. }
  intro I. destruct (Gen _ _ I) as [[]|(b & B & ->)]. exists b. split; [exact B|]. apply block_from.
Qed.
Local Lemma body_lines rc ebs acc l : In l (reblocks_lines_acc rc ebs acc) -> In l acc \/ exists eb next, In eb ebs /\
  (l = label (block_label (rc_cx rc) (eb_label eb)) \/ (exists ei, In ei (eb_insts eb) /\ In l (reinst_lines rc (eb_label eb) ei)) \/
   In l (rejump_lines rc (eb_label eb) next (eb_jump eb))).
Proof.
  revert acc. induction ebs as [|eb ebs IH]; intros acc I; cbn [reblocks_lines_acc] in I.
  - unfold rev' in I. rewrite <- rev_alt in I. left. now apply in_rev.
  - cbv zeta in I. destruct (IH _ I) as [Old|(c & next & C & H)].
    + rewrite rev_append_rev in Old. apply in_app_or in Old as [New|Old]; [|now left].
      right. exists eb. eexists. split; [now left|]. apply in_rev in New. destruct New as [<-|New]; [now left|]. right.
      apply in_app_or in New as [New|New]; [left|right; exact New].
      rewrite Amd64Survives.instruction_lines in New. cbn [rev app] in New.
      apply in_flat_map in New as (ei & Ei & L). now exists ei.
    + right. exists c, next. split; [now right|exact H].
Qed.

(** The lines of the body, after the instructions that clear the roots. The
    list has the same order as [running_lines]. *)
Definition register_lines (rc : rctx) (p : plan) : list line :=
  let cx := rc_cx rc in
  let base := cx_base cx in
  let bs := pl_blocks p in
  [ins "mov" "q" [mem thread_top_frame "rdi"; reg "rax"];
   ins "mov" "q" [reg "rax"; mem (- base) "rbp"]]
  ++ origin_store cx "c"
  ++ [ins "lea" "q" [mem (- base) "rbp"; reg "rax"];
      ins "mov" "q" [reg "rax"; mem thread_top_frame "rdi"]]
  ++ (let '(ls, _, _) := typed_locations (pl_incoming p) (pl_return p) in
      if has_private_entry p then rpublic_incoming_acc rc (pl_incoming p) ls []
      else rtyped_incoming_acc rc false (pl_incoming p) ls [])
  ++ entry_snapshots cx p
  ++ reblocks_lines_acc rc (allocated_blocks p) []
  ++ [label (special_label cx "exc")]
  ++ rexc_exit_lines rc (pl_return p)
  ++ flat_map (rcheck_fail_block rc) (access_check_kinds bs)
  ++ not_function_block cx bs
  ++ runreachable_block rc bs.

Section Optimized.
Variables (md : module) (sy : symbols) (f : func) (p : plan) (rc : rctx) (d0 : name).
Hypothesis Valid : Validate.valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some p.
Hypothesis Chosen : allocated_context sy f p = Some rc.
Hypothesis Site : In d0 (pl_sites p).

Local Lemma register_facts jb : slot (rc_cx rc) (buffer_root d0) = Some jb -> site_facts p (rc_cx rc) d0 jb.
Proof.
  destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (-> & _). intro Slot.
  exact (facts_hold md sy f p (kept_payload p) d0 jb Valid Fn Low Site Slot (kept_incl p)).
Qed.

(** A frame that calls [setjmp] is always linked, so the emitter never takes
    the branch that refuses the call. *)
Lemma setjmp_frame : frame_only rc = true /\ rc_framed rc = true.
Proof.
  enough (F : rc_framed rc = true).
  { split; [|exact F]. unfold frame_only. destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (_ & -> & ->). exact F. }
  destruct (site_is_emitted _ _ _ _ _ Valid Fn Low Site) as (pb & kind & buf & mask & B & I).
  destruct (kept_block_instruction (plan_read_counts_acc (pl_blocks p) nm_empty) pb
    (PAbi [AOrigin; AReturnsTwice d0 kind buf mask (pl_payload p)]) eq_refl I) as (i & Lab & Here).
  pose proof (selected_block_in _ _ B) as InB.
  destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (Cx & Reg & Saves).
  destruct (hidden_root_index _ _ _ (kept_payload p) _ Low Site) as (n & _ & _ & S & _).
  revert Cx Reg Saves. pose proof Chosen as C. unfold allocated_context in C.
  destruct (number_func_blocks _ _) as [[[tm cm] names] count]. destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate].
  injection C as <-. cbn [rc_cx rc_reg rc_saves rc_framed]. intros Cx Reg Saves.
  set (r := mkRCtx _ _ _ _ true sy).
  destruct (emitted_instruction r _ [] _ _ InB Here) as (pre & post & Eq). unfold allocated_blocks in Eq |- *. rewrite Eq.
  unfold lines_reach_safepoint. rewrite !existsb_app.
  enough (Call : existsb (fun l => match l with Ins op _ _ => String.eqb op "call" | _ => false end)
    (reinst_lines r (eb_label (build_eblock (plan_read_counts_acc (pl_blocks p) nm_empty) pb))
      (EPlain i (PAbi [AOrigin; AReturnsTwice d0 kind buf mask (pl_payload p)]))) = true)
    by (rewrite Call, orb_true_r; reflexivity).
  cbn [reinst_lines rpinst_lines flat_map raction_lines app].
  assert (Only : frame_only r = true) by (unfold frame_only, r; cbn [rc_reg rc_saves rc_framed]; now rewrite Reg, Saves).
  rewrite Only. unfold setjmp_lines, with_slot. unfold r. cbn [rc_cx]. rewrite Cx.
  change (KLower (KTmp (setjmp_buf d0))) with (buffer_root d0). rewrite S.
  rewrite !existsb_app. cbn [existsb ins ins0 String.eqb Ascii.eqb Bool.eqb]. now rewrite ?orb_true_r.
Qed.

(** The emitted function contains exactly this body, directly after the
    instructions that clear the roots. *)
Lemma register_code_split : exists head tail,
  function_code_allocated sy f p = Some (head ++
    rlowers_zeroing (Zlength (fr_roots (pl_frame p))) (cx_base (rc_cx rc)) (incoming_lower_offs (rc_cx rc) (pl_incoming p)) ++
    register_lines rc p ++ tail).
Proof.
  rewrite (listing_from_context _ _ _ _ Chosen). unfold allocated_listing, allocated_head, allocated_tail, rentry_lines.
  rewrite (same_plan _ _ _ _ Low Site), (proj2 setjmp_frame). cbv zeta.
  destruct (typed_locations _ _) as [[ls ns] fs] eqn:T.
  eexists (symbol_lines p (rc_cx rc) ++ (if has_private_entry p then private_shim_acc (pl_incoming p) ls [] ++ [label (private_label (cx_name (rc_cx rc)))] else [])
    ++ [ins "push" "q" [reg "rbp"]; ins "mov" "q" [reg "rsp"; reg "rbp"]; ins "sub" "q" [imm (cx_size (rc_cx rc)); reg "rsp"]]
    ++ entry_regs_shift (pl_return p)
    ++ [ins "cmp" "q" [reg "rsp"; mem thread_stack_limit "rdi"]; ins0 "jae" [plt "filc_stack_overflow_failure"]]
    ++ callee_save_stores (rc_saves rc)
    ++ slot_store (rc_cx rc) "rdi" KThread
    ++ match pl_return p with Registers => [] | Buffer _ => slot_store (rc_cx rc) "rax" KRetbuf end
    ++ (if has_private_entry p then rtyped_incoming_acc rc true (pl_incoming p) ls [] else [])), _.
  unfold register_lines. rewrite T. f_equal. rewrite <- !app_assoc. reflexivity.
Qed.

Variable jb : Z.
Hypothesis Slot : slot (rc_cx rc) (buffer_root d0) = Some jb.

(** The line comes from the [setjmp] that owns the hidden word. *)
Definition from_register_site l := exists b i pi,
  In b (pl_blocks p) /\ nth_error (pb_insts b) i = Some pi /\ own_site p d0 pi /\
  In l (rpinst_lines rc (pb_label b) (Z.of_nat i) pi).

(** The optimized body has the same single writer. *)
Theorem register_word_writers l : In l (register_lines rc p) ->
  quiet (rc_cx rc) jb l \/ l = owner_store jb /\ from_register_site l.
Proof.
  pose proof (register_facts _ Slot) as Facts. pose proof (proj1 setjmp_frame) as Only.
  pose proof Facts as (Alone & Payload & Locals & Header & Keys & Params & Phis & Insts).
  revert l. apply Forall_forall.
  assert (Lift : forall ls, calm (rc_cx rc) jb ls -> Forall (fun l => quiet (rc_cx rc) jb l \/ l = owner_store jb /\ from_register_site l) ls)
    by (intros ls; apply Forall_impl; intros l Q; left; exact Q).
  unfold register_lines. cbv zeta.
  apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split]]]]]]].
  - apply Lift. repeat (apply calm_cons; [first [exact I | apply quiet_frame; lia]|]). constructor.
  - apply Lift. solve [eapply calm_origin; eauto].
  - apply Lift. repeat (apply calm_cons; [exact I|]). constructor.
  - apply Lift. destruct (typed_locations _ _) as [[ls ?] ?].
    destruct (has_private_entry p); [eapply calm_rpublic|eapply calm_rincoming]; eauto; constructor.
  - apply Lift. solve [eapply calm_snapshots; eauto].
  - apply Forall_forall. intros l I. destruct (body_lines _ _ _ _ I) as [[]|(eb & next & E & [->|[(ei & Ei & L)|L]])]; [now left| |].
    + destruct (blocks_from _ _ E) as (b & B & Lab & All). rewrite Lab in L.
      pose proof (proj1 (Forall_forall _ _) All _ Ei) as From.
      destruct ei as [i pi|i j n o args lw ck a]; cbn [from_block] in From.
      * destruct From as (k & -> & N). cbn [reinst_lines] in L. destruct (Insts _ _ B (nth_error_In _ _ N)) as [Ok|Own].
        -- left. clear - Alone Payload Locals Header L Ok. revert l L. apply Forall_forall. eapply calm_rinst; eauto.
        -- assert (Here : from_register_site l) by (exists b, k, pi; auto).
           destruct Own as (kind & buf & mask & ->). cbn [rpinst_lines flat_map raction_lines app] in L.
           rewrite Only, app_nil_r in L. apply in_app_or in L as [L|L].
           ++ destruct (own_lines _ _ _ _ _ _ _ _ _ _ _ Facts Slot (filter_keys d0 _ _ Keys) L); [now left|right; now split].
           ++ left. clear - Alone Payload Locals Header L. revert l L. apply Forall_forall. eapply calm_origin; eauto.
      * destruct From as (c & InB). left. destruct (Insts _ _ B InB) as [Ok|(? & ? & ? & Bad)]; [|discriminate].
        clear - Alone Payload Locals Header L Ok. revert l L. apply Forall_forall. eapply calm_einst; eauto.
    + left. clear - Alone Payload Locals Header Phis L. revert l L. apply Forall_forall. eapply calm_rjump; eauto.
  - apply Lift. repeat (apply calm_cons; [exact I|]). constructor.
  - apply Lift. solve [eapply calm_rexit; eauto].
  - apply Lift. solve [eapply calm_rfailures; eauto].
Qed.

(** One step of the processor keeps the word here too, under the same
    condition on stores through a pointer. *)
Theorem register_step_keeps_word h l s dst t : In l (register_lines rc p) -> l <> owner_store jb ->
  frame_placed (rc_cx rc) s -> check_step h l s = Some (dst,t) ->
  (forall z r a, decode_line l = Some (IStore z r a) -> address_base a <> RBP ->
    effective_address a s + Z.of_nat (size_bytes z) <= slot_address jb s \/
    slot_address jb s + 8 <= effective_address a s) ->
  read_at S64 (bytes t) (slot_address jb s) = read_at S64 (bytes s) (slot_address jb s).
Proof.
  intros I Other Placed Run Away. destruct (register_word_writers l I) as [Q|[Own _]]; [|contradiction].
  destruct (register_facts _ Slot) as (_ & _ & _ & Header & _).
  assert (Range : 8 <= jb <= cx_size (rc_cx rc)).
  { pose proof Slot as S. destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (Cx & _). rewrite Cx in S |- *.
    apply (proj1 (plan_frame_layout (with_payload p (kept_payload p))
      (fun x n K => Amd64Lowering.validated_locals sy md f p Valid Fn Low x n (kept_incl p _ K))) _ _ S). }
  exact (quiet_step _ _ _ _ _ _ _ Placed Range Q Run Away).
Qed.
End Optimized.

(** The function enters its body with every hidden word equal to zero. The
    optimizing emitter clears only the roots that no parameter is about to
    fill, and a hidden word is never the home of a parameter. *)
Theorem hidden_words_start_clear rt hs md sy f p rc d0 s :
  Validate.valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some p ->
  allocated_context sy f p = Some rc -> In d0 (pl_sites p) ->
  frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  exists t, Amd64Flow.run_flow rt hs (rlowers_zeroing (Zlength (fr_roots (pl_frame p))) (cx_base (rc_cx rc))
      (incoming_lower_offs (rc_cx rc) (pl_incoming p))) s = Some (None,t,[]) /\
    regs t RBP = regs s RBP /\ mapped t = mapped s /\
    forall d jb, In d (pl_sites p) -> slot (rc_cx rc) (buffer_root d) = Some jb ->
      read_at S64 (bytes t) (slot_address jb t) = 0.
Proof.
  intros Valid Fn Low Chosen Site Enc Placed.
  assert (Facts : forall d jb, In d (pl_sites p) -> slot (rc_cx rc) (buffer_root d) = Some jb -> site_facts p (rc_cx rc) d jb)
    by (intros d jb I S; eapply register_facts; eauto).
  destruct (setjmp_context _ _ _ _ _ Low Site Chosen) as (Cx & _).
  destruct (hidden_root_index _ _ _ (kept_payload p) _ Low Site) as (n & _ & _ & S0 & _). rewrite <- Cx in S0.
  destruct (Facts _ _ Site S0) as (_ & _ & _ & Header & _).
  rewrite Cx in S0. pose proof (roots_fit md sy f p (kept_payload p) d0 _ Valid Fn Low Site S0 (kept_incl p)) as Fit.
  rewrite Cx in Facts, Enc, Placed, Header |- *.
  eapply (zeroing_clears_hidden_words rt hs sy f p (kept_payload p)); eauto; [|lia].
  intros d jb I S Skip. destruct (Facts _ _ I S) as (Alone & _ & _ & _ & _ & Params & _).
  unfold incoming_lower_offs in Skip. apply in_flat_map in Skip as (w & W & Skip).
  apply (proj1 (Forall_forall _ _) Params) in W.
  destruct w as [k src]. destruct src as [ky| | | | | |]; try contradiction Skip. destruct ky; try contradiction Skip.
  destruct (slot _ _) as [off|] eqn:O in Skip; [|contradiction]. destruct Skip as [->|[]].
  destruct (Alone _ _ O W). lia.
Qed.

(** ## Two calls in one function

    This function calls [setjmp] twice, so its frame holds two hidden words
    side by side. We compile it and search its body for lines that fail the
    check. The search finds one line for each word, which shows that the
    theorems describe a store that really occurs. The two emitters
    agree here, because the function has no [[phi]] and so the optimizing
    emitter has no slot to leave out. *)
Import IRNotation.
Definition two_calls := ir_fn{ "export" "two_calls"(P %"a", P %"b", W %"x") -> (RClass W) {
  @"start": %"r" : W = (Setjmp SjSetjmp) %"a", #0;
    %"s" : W = (Setjmp SjSetjmp) %"b", #0;
    %"t" : W = Add %"r", %"s";
    %"u" : W = Add %"t", %"x" => ret %"u" } }.
Definition loud cx jb l := match frame_target l with
  | Some o => negb ((- cx_size cx <=? o) && (o <? 0) &&
      ((- jb + 8 <=? o) || (word_move l && (o + 8 <=? - jb))))
  | None => false end.
Example two_words :
  Validate.valid [IFunc two_calls] = Some true /\
  option_map (fun p => map (fun d => (d, option_map (fun jb => (jb, filter (loud (plan_ctx p) jb) (running_lines p)))
      (slot (plan_ctx p) (buffer_root d)))) (pl_sites p))
    (lower_function (module_symbols [IFunc two_calls]) two_calls) =
  Some [(TAtom "r", Some (104, [owner_store 104])); (TAtom "s", Some (96, [owner_store 96]))].
Proof. vm_compute. split; reflexivity. Qed.
Example two_optimized_words :
  match lower_function (module_symbols [IFunc two_calls]) two_calls with
  | Some p => match allocated_context (module_symbols [IFunc two_calls]) two_calls p with
      | Some rc => Some (map (fun d => (d, option_map (fun jb => (jb, filter (loud (rc_cx rc) jb) (register_lines rc p)))
          (slot (rc_cx rc) (buffer_root d)))) (pl_sites p))
      | None => None end
  | None => None end =
  Some [(TAtom "r", Some (104, [owner_store 104])); (TAtom "s", Some (96, [owner_store 96]))].
Proof. vm_compute. reflexivity. Qed.

(** The emitter checks the empty register map again where it prints the
    call. If a later change put one value in a register, the function would
    contain a line that the assembler rejects instead of a call whose second
    return loses that value. *)
Example forced_register :
  match lower_function (module_symbols [IFunc two_calls]) two_calls with
  | Some p => match allocated_context (module_symbols [IFunc two_calls]) two_calls p with
      | Some rc =>
          let forced := mkRCtx (rc_cx rc) (nm_add (TAtom "x") HRbx nm_empty) (rc_class rc) (rc_saves rc) true (rc_sy rc) in
          Some (filter is_todo (register_lines rc p), filter is_todo (register_lines forced p))
      | None => None end
  | None => None end =
  Some ([], todo "setjmp with values in registers" ++ todo "setjmp with values in registers").
Proof. vm_compute. reflexivity. Qed.
