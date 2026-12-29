(** The last argument of this procedure is a pointer. The
    body writes through the pointer and reads the word
    back. We vary the preceding parameters to put the
    pointer in registers, split it across the last register
    and the stack, or pass both words on the stack.

    When the earlier arguments are integers, the only
    possible [[capability]] comes from the lower word in
    the caller's stack. We identify the authority that
    covers each memory access. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile PizlonateEvidenceProof
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect Amd64AuditAccess Amd64AuditPermit
  Amd64AuditCheck Amd64AuditRun Amd64AuditInterface Amd64AuditCompiler
  Amd64AuditArguments Amd64AuditIncoming Amd64AuditIncomingCompiler
  Amd64AuditPointerArguments Amd64AuditPointerView Amd64AuditPointerRun
  Amd64AuditPointerCompiler.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input module

    The fast calling convention has four integer argument
    registers. We use up the first three or all four before
    passing the pointer. *)

Definition earlier := [(L,TAtom "a");(L,TAtom "b");(L,TAtom "c")].
Definition full_bank := earlier ++ [(L,TAtom "d")].
Definition two_pairs := [(P,TAtom "a");(P,TAtom "b")].
Definition three_pairs := two_pairs ++ [(P,TAtom "c")].
Definition four_pairs := three_pairs ++ [(P,TAtom "d")].

Definition pointer_source_module lk before :=
  let p := TAtom "p" in
  let v := TAtom "v" in
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "stack_word") (TAtom lk) (RClass L)
      (before ++ [(P,p)])
      [mkUBlock (TAtom "entry") []
        [UStore Wl (Const 305419896) (Tmp p); ULoad v L LdL (Tmp p)]
        (JRet (Tmp v))])].

Definition checked_pointer lk before :=
  compile_pointers 2 CMCombined (pointer_source_module lk before).

Definition checked_slots lk before :=
  match checked_pointer lk before with
  | Some ([IFunc f],_) => Some (pointer_offsets f)
  | _ => None
  end.

Definition full_pair := [(8,AddressWord);(16,LowerWord)].
Definition split_pair := [(8,LowerWord)].

Example argument_positions lk :
  lk = "export" \/ lk = "local" ->
  checked_slots lk [] = Some [] /\
  checked_slots lk earlier = Some split_pair /\
  checked_slots lk full_bank = Some full_pair /\
  checked_slots lk two_pairs = Some full_pair /\
  checked_slots lk three_pairs =
    Some [(8,AddressWord);(16,LowerWord);(24,AddressWord);(32,LowerWord)].
Proof. intros [->| ->]; vm_compute; repeat split. Qed.

Example capacity_limit :
  checked_pointer "export" four_pairs = None /\
  match compile_allocated_checks CMCombined (pointer_source_module "export" four_pairs) with
  | Pieces ps => match Amd64Compiled.force_pieces ps with Some ([code] :: _) => code <> [] | _ => False end
  | _ => False
  end.
Proof. vm_compute. split; [reflexivity|discriminate]. Qed.

(** ## The two access sites

    The procedure uses an immediate store followed by a
    plain load. The load reuses the bounds test that
    preceded the store. *)

Definition prefix_for (split : bool) := if split then earlier else full_bank.
Definition slots_for (split : bool) := if split then split_pair else full_pair.
Definition root_for (split : bool) := if split then RAX else RSI.
Definition lower_for (split : bool) := if split then 8 else 16.
Definition bounds_for (split : bool) := CallBounds (if split then 88 else 104) [].
Definition entry_for (split : bool) :=
  if split then "pizlonatedFIP1433875_stack_word" else "pizlonatedFIP15772738_stack_word".
Definition access_pc (split : bool) need :=
  match need with
  | Write => if split then 31%nat else 32%nat
  | Read => if split then 33%nat else 34%nat
  end.

Definition pointer_code split :=
  match compile_allocated_checks CMCombined (pointer_source_module "export" (prefix_for split)) with
  | Pieces ps => match Amd64Compiled.force_pieces ps with Some ([code] :: _) => code | _ => [] end
  | _ => []
  end.

Lemma pointer_shape split :
  match checked_pointer "export" (prefix_for split) with
  | Some ([IFunc f],outputs) =>
      match function_interface (module_symbols [IFunc f]) f with
      | Some spec =>
          nth_error outputs 0 = Some [pointer_code split] /\
          pointer_offsets f = slots_for split /\ argument_offsets f = [] /\
          symbol spec = entry_for split /\ bounds spec = bounds_for split
      | None => False
      end
  | _ => False
  end.
Proof. destruct split; vm_compute; repeat split. Qed.

Local Opaque pointer_code.

Theorem stack_word_checked split :
  procedure_pointers (slots_for split) [] (bounds_for split)
    (pointer_code split) (entry_for split).
Proof.
  pose proof (pointer_shape split) as Shape.
  destruct (checked_pointer "export" (prefix_for split)) as [[md outputs]|] eqn:Build;
    [|contradiction].
  destruct md as [|[f| | |] [|it tail]]; try contradiction.
  unfold checked_pointer in Build.
  destruct (compile_pointers_sound _ _ _ _ _ Build) as (_ & _ & _ & Program).
  destruct (pointer_entries _ _ Program O f eq_refl)
    as (spec & code & Spec & Piece & _ & _ & _ & Safe & _).
  rewrite Spec,Piece in Shape. destruct Shape as (Code & Slots & Scalar & Symbol & Bounds).
  injection Code as ->. now rewrite Slots,Scalar,Symbol,Bounds in Safe.
Qed.

Lemma pointer_attempt_payload ps args rt h a w l v op addr n need :
  pointer_attempt ps args rt h a w l v ->
  audit_decode l = Some op -> touches op = Operand addr n need ->
  area_of addr = Payload ->
  admitted_payload (pointer_bounds ps a) (pointer_view ps w)
    (effective_address addr v) n need (alignment_of op).
Proof.
  intros [(o & stack & Decode & _ & Each & _)|(z & ad & dst & Decode & [Area _] & _)]
    Known Touch PayloadAt.
  - rewrite Decode in Known. injection Known as <-.
    exact (proj1 (proj2 (proj2 (proj2 (proj2 (Each _ _ _ Touch))))) PayloadAt).
  - rewrite Decode in Known. injection Known as <-.
    cbn [touches ordinary_footprint] in Touch. injection Touch as -> _ _.
    congruence.
Qed.

Lemma access_location split need :
  exists name suffix os op,
    nth_error (pointer_code split) (access_pc split need) = Some (Ins name suffix os) /\
    audit_decode (Ins name suffix os) = Some op /\
    touches op = Operand (mkAddress RAX 0) 8 need /\ alignment_of op = 1.
Proof.
  destruct need.
  - exists "mov",(Some "q"),[mem 0 "rax"; reg "r10"],
      (Ordinary (ILoad S64 (mkAddress RAX 0) R10)).
    destruct split; vm_compute; repeat split.
  - exists "mov",(Some "q"),[imm 305419896; mem 0 "rax"],
      (Immediate S64 305419896 (mkAddress RAX 0)).
    destruct split; vm_compute; repeat split.
Qed.

(** The root in this theorem refers to the original stack
    word. It has no connection to the initial value of the
    scratch register whose name we used. *)

Theorem stack_word_authorized split need w rt hs tick v :
  pointer_layout (slots_for split) [] (bounds_for split) w ->
  pointer_contract (slots_for split) [] (bounds_for split) w rt ->
  arrives rt hs (entry_for split) (pointer_code split) (initial w)
    tick (access_pc split need) v ->
  exists obj,
    let base := read_at S64 (bytes (initial w)) (sp w + lower_for split) in
    let p := get_reg S64 RAX v in
    addr (root_id w (root_for split)) = base /\
    object_region (root_id w (root_for split)) (m_regions (objects w)) = Some obj /\
    base <= p /\ p + 8 <= r_end obj /\
    access_res (objects w) p (authority w (root_for split)) 8 need 1 = Some ok.
Proof.
  intros Layout Contract Seen.
  destruct (stack_word_checked split _ _ _ Layout Contract _ _ _ Seen) as (_ & _ & Every).
  destruct (access_location split need) as (name & suffix & os & op & At & Decode & Touch & Align).
  destruct (pointer_attempt_payload _ _ _ _ _ _ _ _ _ _ _ _
    (proj1 (Every _ _ _ At)) Decode Touch eq_refl)
    as (root & obj & Member & Region & Begin & End & Success).
  assert (Root : root = root_for split).
  { destruct split; cbn in Member; intuition. }
  subst root.
  assert (Slot : named_slot (slots_for split) (root_for split) = Some (lower_for split,LowerWord)).
  { now destruct split. }
  assert (Address : effective_address (mkAddress RAX 0) v = get_reg S64 RAX v).
  { unfold effective_address. cbn [address_base address_displacement].
    rewrite Z.add_0_r. apply wrap_small, get_reg_range. }
  pose proof (root_address _ _ _ (Amd64AuditIncoming.placed_call _ _ _ Layout) Member) as Lower.
  rewrite (scratch_word _ _ _ _ _ Slot) in Lower,Begin.
  rewrite Address in Begin,End,Success. rewrite Align in Success.
  exists obj. split; [exact Lower|]. exact (conj Region (conj Begin (conj End Success))).
Qed.

(** ## Rejected changes

    We replace one instruction at a time and rerun the
    checker. The replacement lines all decode. The checker
    must reject a false lower bound, a read across slots or
    reuse of a test that misses one byte of the new range. *)

Definition changed_pointer pc l :=
  match checked_pointer "export" full_bank with
  | Some ([IFunc f],_) =>
      match function_interface (module_symbols [IFunc f]) f with
      | Some spec =>
          let code := pointer_code false in
          let changed := firstn pc code ++ l :: skipn (S pc) code in
          audit_decode l <> None /\ check_pointer_procedure 2 f spec changed = false
      | _ => False
      end
  | _ => False
  end.

Example address_is_not_a_lower_bound :
  changed_pointer 16 (ins "mov" "q" [mem 16 "rbp";reg "rax"]).
Proof. vm_compute. split; [discriminate|reflexivity]. Qed.

Example scratch_register_has_no_input_authority :
  root_for false = RSI /\
  changed_pointer 16 (ins "mov" "q" [reg "rsi";reg "rax"]).
Proof. vm_compute. repeat split. discriminate. Qed.

Example truncated_lower_bound :
  changed_pointer 16 (ins "mov" "l" [mem 24 "rbp";reg "eax"]).
Proof. vm_compute. split; [discriminate|reflexivity]. Qed.

Example straddling_pointer_words :
  changed_pointer 15 (ins "mov" "q" [mem 17 "rbp";reg "r10"]).
Proof. vm_compute. split; [discriminate|reflexivity]. Qed.

Example reuse_past_the_end :
  changed_pointer 33 (ins "lea" "q" [mem 1 "r10";reg "rax"]).
Proof. vm_compute. split; [discriminate|reflexivity]. Qed.
