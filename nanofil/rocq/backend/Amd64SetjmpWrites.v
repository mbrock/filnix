(** A C function that calls [setjmp] keeps the runtime's jump buffer in a
    hidden word of its stack frame. When control reaches the same call again,
    the runtime reads that word to find the buffer it should reuse. The code
    between two such visits stores results, spills pointers and clears local
    arrays in the same frame. If any of those stores touched the hidden word,
    the runtime would treat an ordinary value as a jump buffer.

    We prove that the compiler never emits such a store at a constant
    offset from %rbp. Once the entry code has cleared the hidden word, only
    one kind of instruction names it as a destination: the store that saves
    the buffer that the runtime has just returned. We also run the moves,
    the arithmetic and the branches on the processor model and show that
    the word keeps its value.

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
Section Lowered.
Variables (md : module) (sy : symbols) (f : func) (p : plan) (d0 : name) (jb : Z).
Hypothesis Valid : Validate.valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some p.
Hypothesis Site : In d0 (pl_sites p).
Hypothesis Slot : slot (plan_ctx p) (buffer_root d0) = Some jb.

Let sized : locals_sized p := Amd64Lowering.validated_locals sy md f p Valid Fn Low.

Local Lemma site_alone k off : slot (plan_ctx p) k = Some off -> k <> hidden_key d0 ->
  8 <= off <= cx_size (plan_ctx p) /\ (off + 8 <= jb \/ jb + 8 <= off).
Proof.
  intros K Ne. destruct (plan_frame_layout p sized) as [Laid _].
  destruct (Laid _ _ K) as [B M]. destruct (Laid _ _ Slot) as [B' M']. split; [exact B|].
  pose proof (root_alone _ _ _ _ _ _ _ Low Site sized Slot K Ne).
  pose proof (Z.div_mod off 8 ltac:(lia)). pose proof (Z.div_mod jb 8 ltac:(lia)). lia.
Qed.

Local Lemma roots_not_tmp n : ~ In (KTmp n) (fr_roots (pl_frame p)).
Proof.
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
  cx_base (plan_ctx p) = plain + 16 + 8 * Zlength (fr_roots (pl_frame p)) /\
  (forall n off, slot (plan_ctx p) (KTmp n) = Some off -> 8 <= off <= plain) /\
  (forall y s, nm_find y (cx_locals (plan_ctx p)) = Some s ->
    0 <= ls_padded s <= ls_payload s /\ ls_aux s = ls_payload s + ls_padded s + 8 /\ ls_aux s <= plain).
Proof.
  destruct (site_roots _ _ _ _ Low Site) as [NoAls _].
  pose proof (Amd64LocalAccessSeparate.reserve_objects _ sized) as Objects.
  pose proof (plain_slots_bounded (fr_plain (pl_frame p)) nm_empty nm_empty 0 sized ltac:(lia) eq_refl
    ltac:(intros n x F; rewrite nm_find_empty in F; discriminate)) as Plain.
  unfold slot, plan_ctx. rewrite NoAls.
  destruct (fold_left plain_slot _ _) as [[tab locals] plain].
  pose proof (fun n => lower_miss (plain + sixteen + eight * Zlength (fr_roots (pl_frame p)))
    (fr_roots (pl_frame p)) (tab, 0) (KTmp n) (roots_not_tmp n)) as Miss.
  destruct (fold_left (lower_slot _) _ _) as [out j]. cbn [fst fold_left cx_slots cx_locals cx_base] in *.
  exists plain. split; [reflexivity|]. split.
  - intros n off H. rewrite Miss in H. exact (proj1 (proj2 (proj2 Plain) _ _ H)).
  - intros y s H. destruct (Objects _ _ H) as [B _].
    unfold Amd64LocalAccessLayout.local_bounds, eight in B. lia.
Qed.

Local Lemma jb_below : jb + 16 <= cx_base (plan_ctx p) /\
  cx_base (plan_ctx p) - 16 - 8 * Zlength (fr_roots (pl_frame p)) + 8 <= jb.
Proof.
  destruct (hidden_root_index _ _ _ _ Low Site) as (i & _ & _ & S & R).
  rewrite Slot in S. apply (f_equal (fun o => match o with Some z => z | None => 0 end)) in S.
  cbv beta iota in S. lia.
Qed.

Local Lemma site_payload_slot n off : slot (plan_ctx p) (KTmp n) = Some off -> 8 <= off /\ off + 8 <= jb.
Proof. destruct below as (pl0 & B & T & _). intro H. pose proof (T _ _ H). pose proof jb_below. lia. Qed.
Local Lemma site_locals y s : nm_find y (cx_locals (plan_ctx p)) = Some s ->
  0 <= ls_padded s <= ls_payload s /\ ls_aux s = ls_payload s + ls_padded s + 8 /\ ls_aux s + 8 <= jb.
Proof. destruct below as (pl0 & B & _ & T). intro H. pose proof (T _ _ H). pose proof jb_below. lia. Qed.
Local Lemma site_header : 0 <= jb /\ jb + 16 <= cx_base (plan_ctx p) <= cx_size (plan_ctx p).
Proof.
  destruct (plan_frame_layout p sized) as [Laid [B _]]. pose proof (Laid _ _ Slot). pose proof jb_below. lia.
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

(** The own site is the only planned instruction that fails [inst_ok]. *)
Definition own_site pi := exists kind buf mask, pi = PAbi [AOrigin; AReturnsTwice d0 kind buf mask (pl_payload p)].
Local Lemma lowered_inst payload reads fi pi : lower_inst sy payload reads fi = Some pi ->
  payload = pl_payload p -> Forall (key_ok d0) payload ->
  (forall n, In (n,P) (finst_defs fi) -> ordinary d0 n) -> inst_ok d0 pi \/ own_site pi.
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
Local Lemma ctx_phis l phis : block_phis (plan_ctx p) l = Some phis -> exists b, In b (pl_blocks p) /\ phis = pb_phis b.
Proof.
  unfold block_phis, plan_ctx. destruct (fold_left plain_slot _ _) as [[tab locals] plain].
  destruct (fold_left (lower_slot _) _ _) as [out j]. cbn [cx_blocks].
  destruct (nm_find l _) as [[n ph]|] eqn:F; [|discriminate]. intro E. injection E as <-.
  destruct (table_phis _ _ _ _ _ _ F) as [H|H]; [exact H|]. now rewrite nm_find_empty in H.
Qed.

(** The line comes from the [setjmp] that owns the hidden word. *)
Definition from_own_site l := exists b i pi,
  In b (pl_blocks p) /\ nth_error (pb_insts b) i = Some pi /\ own_site pi /\
  In l (inst_lines (plan_ctx p) (pb_label b) (Z.of_nat i) pi).

(** After the entry code has cleared the hidden word, one instruction names
    it as a destination. That instruction belongs to the [setjmp] that owns
    the word. Every other store at a constant offset from %rbp stays inside
    the frame and does not overlap the word. *)
Theorem hidden_word_writers l : In l (running_lines p) ->
  quiet (plan_ctx p) jb l \/ l = owner_store jb /\ from_own_site l.
Proof.
  destruct lowered_body as (bs & payload & Fuse & Pay & Keys & Incoming & Blocks).
  assert (Names : forall fb n, In fb bs ->
    In (n,P) (map phi_dest (fb_phis fb) ++ flat_map finst_defs (fb_insts fb)) -> ordinary d0 n).
  { intros fb n Fb I. apply (temp_ordinary bs n Fuse). unfold Amd64AllocatedFrame.frame_temps.
    apply in_or_app. right. apply in_flat_map. now exists fb. }
  assert (Phis : forall l phis, block_phis (plan_ctx p) l = Some phis -> Forall (phi_ok d0) phis).
  { intros l0 phis F. destruct (ctx_phis _ _ F) as (b & B & ->). destruct (Blocks _ B) as (fb & Fb & -> & _).
    apply Forall_forall. intros ph I Cl. apply (Names fb _ Fb). apply in_or_app. left.
    apply in_map_iff. exists ph. split; [|exact I]. rewrite <- Cl. now destruct (phi_dest ph). }
  pose proof site_alone as Alone. pose proof site_payload_slot as Payload.
  pose proof site_locals as Locals. pose proof site_header as Header.
  assert (Params : Forall (word_ok d0) (pl_incoming p)).
  { rewrite Incoming. apply Forall_forall. intros w I. unfold fast_params in I.
    apply in_flat_map in I as ([k n] & D & I). cbn [fst snd] in I.
    assert (Own : k = P -> ordinary d0 n).
    { intros ->. apply (temp_ordinary bs n Fuse). unfold Amd64AllocatedFrame.frame_temps.
      apply in_or_app. left. apply in_map_iff. now exists (P,n). }
    destruct k; cbn in I; repeat destruct I as [I|I]; try contradiction; subst w; cbn [word_ok];
      first [discriminate | apply lower_visible; now apply Own]. }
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
    + destruct (Blocks _ B) as (fb & Fb & _ & Insts).
      assert (At : exists i pi, nth_error (pb_insts b) i = Some pi /\
        In l (inst_lines (plan_ctx p) (pb_label b) (Z.of_nat i) pi)).
      { assert (Gen : forall pis start, In l (insts_lines (plan_ctx p) (pb_label b) (Z.of_nat start) pis) ->
          exists i pi, nth_error pis i = Some pi /\ In l (inst_lines (plan_ctx p) (pb_label b) (Z.of_nat (start + i)) pi)).
        { clear I. induction pis as [|pi pis IH]; intros start I; [contradiction|]. cbn [insts_lines] in I.
          apply in_app_or in I as [I|I]; [exists 0%nat, pi; now rewrite Nat.add_0_r|].
          replace (Z.of_nat start + 1) with (Z.of_nat (S start)) in I by lia.
          destruct (IH _ I) as (i & q & N & H). exists (S i), q. split; [exact N|].
          now replace (start + S i)%nat with (S start + i)%nat by lia. }
        exact (Gen _ O I). }
      destruct At as (i & pi & N & L).
      destruct (Amd64Lowering.all_some_out _ _ _ _ Insts (nth_error_In _ _ N)) as (fi & Fi & Lower).
      destruct (lowered_inst _ _ _ _ Lower Pay Keys) as [Ok|Own].
      * intros n D. apply (Names fb n Fb). apply in_or_app. right. apply in_flat_map. now exists fi.
      * left. revert l L I. intros l L _. revert l L. apply Forall_forall. solve [eapply calm_inst; eauto].
      * assert (Here : from_own_site l) by (exists b, i, pi; auto).
        destruct Own as (kind & buf & mask & ->). cbn [inst_lines flat_map] in L. rewrite app_nil_r in L.
        apply in_app_or in L as [L|L].
        -- left. revert l L I Here. intros l L _ _. revert l L. apply Forall_forall. solve [eapply calm_origin; eauto].
        -- cbn [action_lines] in L. rewrite Pay in Keys.
           assert (Own : Forall (fun l => quiet (plan_ctx p) jb l \/ l = owner_store jb)
             (setjmp_lines (plan_ctx p) (pb_label b) (decimal (Z.of_nat i)) d0 kind buf mask (pl_payload p)))
             by (eapply own_site_lines; eauto).
           destruct (proj1 (Forall_forall _ _) Own l L) as [Q|Q]; [now left | right; now split].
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
  destruct (plan_frame_layout p sized) as [Laid _]. destruct (Laid _ _ Slot) as [Range _].
  exact (quiet_step _ _ _ _ _ _ _ Placed Range Q Run Away).
Qed.
End Lowered.

(** ## Two calls in one function

    This function calls [setjmp] twice, so its frame holds two hidden words
    side by side. We compile it and search its body for lines that fail the
    check. The search finds one line for each word, which shows that the
    theorem describes a store that really occurs. *)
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
