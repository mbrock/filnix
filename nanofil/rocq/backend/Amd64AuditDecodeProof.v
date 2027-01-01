(** The procedure runner tries several interpreters on the same
    line. We show that each line the audit accepts has the same
    result in both models. This includes failed memory operations
    and runtime calls with no return state. *)

From Stdlib Require Import String Ascii ZArith List Bool.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64AuditDecode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Definition agrees l decoded :=
  forall op, decoded = Some op -> forall rt h s,
    procedure_step rt h l s = audit_step rt h op s.

(** ## Ordinary instructions

    These lines pass directly to the integer interpreter.
    In particular, if it faults, the extra interpreter has
    no alternative reading of the line. *)

Local Definition spelling z :=
  match z with S8 => "b" | S16 => "w" | S32 => "l" | S64 => "q" end.

Local Lemma spelled suffix z :
  suffix_size suffix = Some z -> suffix = spelling z.
Proof.
  unfold suffix_size. intro Width.
  repeat match type of Width with
  | context [if String.eqb suffix ?n then _ else _] =>
      destruct (String.eqb suffix n) eqn:E;
      [apply String.eqb_eq in E; subst suffix|clear E]
  end; try discriminate; injection Width as <-; reflexivity.
Qed.

Local Definition ordinary_line l :=
  forall rt h s,
    procedure_step rt h l s =
      match flow_step rt h l s with
      | Some (dst,t,[]) => Some (Continue dst,t)
      | _ => None
      end /\
    check_step h l s =
      match decode_line l with
      | Some i => match step h i s with Next t => Some (None,t) | Fault _ => None end
      | None => None
      end /\
    extra_step rt h l s = None.

Local Lemma decoded_ordinary l :
  ordinary_line l -> agrees l (option_map Ordinary (decode_line l)).
Proof.
  intros Plain op. destruct (decode_line l) as [i|] eqn:Dec; [|discriminate].
  intro H. injection H as <-. intros rt h s.
  destruct (Plain rt h s) as (Procedure & Check & Extra).
  rewrite Procedure. unfold flow_step. rewrite Check, Dec, Extra.
  cbn [audit_step]. destruct (step h i s); reflexivity.
Qed.

Local Lemma ordinary_sound name suffix src dst :
  (forall z, ordinary_line (Ins name (Some (spelling z)) [src;dst])) ->
  agrees (Ins name (Some suffix) [src;dst]) (audit_plain name suffix src dst).
Proof.
  intros Plain op. unfold audit_plain.
  destruct (decode_line _) as [i|] eqn:Dec; [|discriminate].
  intro H. injection H as <-. intros rt h s.
  assert (Exists : exists z, suffix_size suffix = Some z).
  { cbn [decode_line] in Dec. destruct (suffix_size suffix); [eauto|discriminate]. }
  destruct Exists as [z Width]. apply spelled in Width as ->.
  destruct (Plain z rt h s) as (Procedure & Check & Extra).
  rewrite Procedure. unfold flow_step. rewrite Check, Dec, Extra.
  cbn [audit_step]. destruct (step h i s); reflexivity.
Qed.

Local Lemma arithmetic_sound name suffix src dst :
  audit_arithmetic name = true ->
  (match src with OReg _ | OImm _ => True | _ => False end) ->
  agrees (Ins name (Some suffix) [src;OReg dst]) (audit_plain name suffix src (OReg dst)).
Proof.
  intros Allowed Source. apply ordinary_sound.
  apply existsb_exists in Allowed as (op & Occurs & Same).
  apply String.eqb_eq in Same as ->.
  cbn [register_moves app In] in Occurs.
  repeat destruct Occurs as [<-|Occurs]; try contradiction.
  all: destruct src as [e|r| | | | | | | | | | ]; try contradiction;
    intros [] rt h s; try solve [repeat split].
  all: destruct e as [[n|sym]|x y]; repeat split.
Qed.

(** ## Addresses and registers

    A move names a real load or store. The address calculation
    in a [lea] uses the same base and displacement but never
    reads memory. Its symbolic form consults the linker. *)

(** A spilled operand contributes a real eight-byte
    read. Failure of its mapping check leaves no successor
    in either interpreter. *)
Local Lemma memory_binary_sound name suffix d b dst :
  ((String.eqb name "add" || String.eqb name "sub") && String.eqb suffix "q") = true ->
  agrees (Ins name (Some suffix) [OMem d b;OReg dst])
    (match memory_operand (OMem d b), sized_register S64 (OReg dst) with
     | Some a, Some r => Some (Ordinary (IReadArithmetic (String.eqb name "sub") a r))
     | _,_ => None
     end).
Proof.
  intros Names op. apply andb_true_iff in Names as [Names Width].
  apply String.eqb_eq in Width as ->.
  destruct (memory_operand _) as [addr|] eqn:Addr; [|discriminate].
  destruct (sized_register _ _) as [r|] eqn:Reg; [|discriminate].
  intro H. injection H as <-. intros rt h s.
  apply orb_true_iff in Names as [H|H]; apply String.eqb_eq in H as ->;
    cbn [procedure_step]; unfold flow_step; cbn [check_step];
    change (decode_line _) with (@None instr); cbn [extra_step audit_step step IReadArithmetic];
    unfold memory_add, memory_arithmetic, Layout.reg;
    rewrite Addr, Reg; destruct (accessible _ _ _); reflexivity.
Qed.

Local Lemma read_operator_sound name suffix d b dst :
  ((String.eqb name "add" || String.eqb name "sub") && String.eqb suffix "l"
    || existsb (String.eqb name) ["and";"or";"xor";"imul"]) = true ->
  agrees (Ins name (Some suffix) [OMem d b;OReg dst])
    (audit_plain name suffix (OMem d b) (OReg dst)).
Proof.
  intro Names. apply orb_true_iff in Names as [Narrow|Other].
  - apply andb_true_iff in Narrow as [Name Width].
    apply String.eqb_eq in Width as ->.
    apply orb_true_iff in Name as [Name|Name]; apply String.eqb_eq in Name as ->;
      apply decoded_ordinary; intros; repeat split.
  - apply existsb_exists in Other as (op & Occurs & Same).
    apply String.eqb_eq in Same as ->. apply ordinary_sound.
    cbn [In] in Occurs. repeat destruct Occurs as [<-|Occurs]; try contradiction.
    all: intros [] rt h s; repeat split.
Qed.

Local Lemma compare_operand_sound z d b dst :
  (z = S32 \/ z = S64) ->
  agrees (Ins "cmp" (Some (spelling z)) [OMem d b;OReg dst])
    (compare_operand z d b dst).
Proof.
  intros Size op. unfold compare_operand.
  destruct (memory_operand _) as [addr|] eqn:Addr; [|discriminate].
  destruct (sized_register _ _) as [r|] eqn:Reg; [|discriminate].
  intro H. injection H as <-. intros rt h s.
  destruct Size as [-> | ->]; cbn [spelling procedure_step]; unfold flow_step;
    cbn [check_step]; change (decode_line _) with (@None instr);
    cbn [extra_step audit_step compare_size compare_flags];
    unfold memory_compare, Layout.reg; rewrite Addr, Reg;
    destruct (accessible _ _ _); reflexivity.
Qed.

Local Lemma to_register_sound name suffix src dst :
  agrees (Ins name (Some suffix) [src;OReg dst]) (audit_to_register name suffix src dst).
Proof.
  destruct src as [e|r|d b|d b i| |[[n|sym]|x y]|[n|sym]| | | | | ]; cbn [audit_to_register];
    try solve [intros op H; discriminate H].
  1,2: destruct (audit_arithmetic name) eqn:Names;
    [apply arithmetic_sound; [exact Names|exact I]|intros op H; discriminate H].
  - destruct (existsb (String.eqb name) register_moves) eqn:Move.
    + apply existsb_exists in Move as (op & Occurs & Same).
      apply String.eqb_eq in Same as ->. apply ordinary_sound.
      cbn [register_moves In] in Occurs.
      repeat destruct Occurs as [<-|Occurs]; try contradiction.
      all: intros [] rt h s; repeat split.
    + destruct (String.eqb name "lea" && String.eqb suffix "q") eqn:Lea.
      2: { destruct (String.eqb name "lea" && String.eqb suffix "l") eqn:Narrow.
           - apply andb_true_iff in Narrow as [A B]. apply String.eqb_eq in A as ->.
             apply String.eqb_eq in B as ->. apply decoded_ordinary. intros. repeat split.
           - destruct ((String.eqb name "add" || String.eqb name "sub") &&
                       String.eqb suffix "q") eqn:Op; [now apply memory_binary_sound|].
             destruct ((String.eqb name "add" || String.eqb name "sub") && String.eqb suffix "l"
               || existsb (String.eqb name) ["and";"or";"xor";"imul"]) eqn:Read;
               [now apply read_operator_sound|].
             destruct (String.eqb name "cmp" && String.eqb suffix "l") eqn:C32.
             + apply andb_true_iff in C32 as [A B]. apply String.eqb_eq in A as ->.
               apply String.eqb_eq in B as ->. exact (compare_operand_sound S32 d b dst (or_introl eq_refl)).
             + destruct (String.eqb name "cmp" && String.eqb suffix "q") eqn:C64;
                 [|intros op H; discriminate H].
               apply andb_true_iff in C64 as [A B]. apply String.eqb_eq in A as ->.
               apply String.eqb_eq in B as ->. exact (compare_operand_sound S64 d b dst (or_intror eq_refl)). }
      apply andb_true_iff in Lea as [A B]. apply String.eqb_eq in A as ->.
      apply String.eqb_eq in B as ->. intro op.
      destruct (memory_operand _) as [a|] eqn:Addr; [|discriminate].
      destruct (sized_register _ _) as [g|] eqn:Reg; [|discriminate].
      intro H. injection H as <-. intros rt h s.
      cbn [procedure_step]. unfold flow_step. cbn [check_step].
      change (decode_line _) with (@None instr). cbn [extra_step].
      unfold Layout.reg. now rewrite Addr, Reg.
  - destruct (String.eqb name "lea" && String.eqb suffix "l") eqn:Narrow.
    1: { apply andb_true_iff in Narrow as [A B]. apply String.eqb_eq in A as ->.
         apply String.eqb_eq in B as ->. apply decoded_ordinary. intros. repeat split. }
    intro op.
    destruct (memory_operand _) as [addr|] eqn:Base; [|discriminate].
    destruct (sized_register _ (OReg i)) as [x|] eqn:Index; [|discriminate].
    destruct (sized_register _ (OReg dst)) as [r|] eqn:Dst; [|discriminate].
    destruct (gpr_eqb x RSP) eqn:Stack; [discriminate|].
    destruct (String.eqb suffix "q") eqn:Suffix; [|discriminate].
    apply String.eqb_eq in Suffix as ->.
    destruct (String.eqb name "mov") eqn:Move.
    + apply String.eqb_eq in Move as ->. intro H. injection H as <-. intros rt h s.
      cbn [procedure_step]. unfold flow_step. cbn [check_step].
      change (decode_line _) with (@None instr). cbn [extra_step audit_step].
      unfold indexed_move, indexed_address, Layout.reg, indexed_target.
      rewrite Base, Index, Stack, Dst. destruct (accessible _ _ _); reflexivity.
    + destruct (String.eqb name "lea") eqn:Lea; [|discriminate].
      apply String.eqb_eq in Lea as ->. intro H. injection H as <-. intros rt h s.
      cbn [procedure_step]. unfold flow_step. cbn [check_step].
      change (decode_line _) with (@None instr). cbn [extra_step audit_step].
      unfold indexed_address, Layout.reg, indexed_target. now rewrite Base, Index, Stack, Dst.
  - destruct (String.eqb name "lea" && String.eqb suffix "q") eqn:Lea;
      [|intros op H; discriminate H].
    apply andb_true_iff in Lea as [A B]. apply String.eqb_eq in A as ->.
    apply String.eqb_eq in B as ->. intro op.
    destruct (sized_register _ _) as [g|] eqn:Reg; [|discriminate].
    intro H. injection H as <-. intros rt h s.
    cbn [procedure_step]. unfold flow_step. cbn [check_step].
    change (decode_line _) with (@None instr). cbn [extra_step audit_step].
    unfold symbolic_address, Layout.reg. rewrite Reg.
    destruct (symbol_address _ _); reflexivity.
  - destruct (String.eqb name "mov" && String.eqb suffix "q") eqn:Move;
      [|intros op H; discriminate H].
    apply andb_true_iff in Move as [A B]. apply String.eqb_eq in A as ->.
    apply String.eqb_eq in B as ->. intro op.
    destruct (sized_register _ _) as [g|] eqn:Reg; [|discriminate].
    intro H. injection H as <-. intros rt h s.
    cbn [procedure_step]. unfold flow_step. cbn [check_step].
    change (decode_line _) with (@None instr). cbn [extra_step audit_step].
    unfold symbolic_address, Layout.reg. rewrite Reg.
    destruct (symbol_address _ _); reflexivity.
Qed.

Local Lemma indexed_store_sound name suffix src d b i :
  agrees (Ins name (Some suffix) [src;OMemIndex d b i])
    (audit_indexed_store name suffix src d b i).
Proof.
  unfold audit_indexed_store. destruct src; try solve [intros op H; discriminate H].
  intro op. destruct (memory_operand _) as [a|] eqn:Base; [|discriminate].
  destruct (sized_register _ (OReg i)) as [x|] eqn:Index; [|discriminate].
  destruct (sized_register _ (OReg r)) as [q|] eqn:Reg; [|discriminate].
  destruct (_ && _) eqn:Enabled; [|discriminate].
  rewrite !andb_true_iff, !String.eqb_eq, negb_true_iff in Enabled.
  destruct Enabled as [[-> ->] Stack]. intro H. injection H as <-. intros rt h s.
  cbn [procedure_step]. unfold flow_step. cbn [check_step].
  assert (No : decode_line (Ins "mov" (Some "q") [OReg r; OMemIndex d b i]) = None).
  { change (decode_move S64 (OReg r) (OMemIndex d b i) = None).
    unfold decode_move. cbn [memory_operand sized_source]. rewrite Reg. reflexivity. }
  rewrite No. cbn [extra_step audit_step].
  unfold indexed_move, indexed_address, Layout.reg, indexed_target.
  rewrite Base, Index, Stack, Reg. destruct (accessible _ _ _); reflexivity.
Qed.

Local Lemma immediate_sound suffix n d b z a :
  suffix_size suffix = Some z -> memory_operand (OMem d b) = Some a ->
  forall rt h s, procedure_step rt h (Ins "mov" (Some suffix) [OImm (ELit (LInt n));OMem d b]) s =
    audit_step rt h (Immediate z n a) s.
Proof.
  intros Width Addr rt h s. cbn [procedure_step]. unfold flow_step. cbn [check_step].
  assert (No : decode_line (Ins "mov" (Some suffix) [OImm (ELit (LInt n));OMem d b]) = None).
  { cbn [decode_line]. rewrite Width.
    change (decode_move z (OImm (ELit (LInt n))) (OMem d b) = None).
    unfold decode_move. rewrite Addr. reflexivity. }
  rewrite No. cbn [extra_step audit_step]. unfold immediate_store. rewrite Width, Addr.
  destruct (immediate_fits _ _ && accessible _ _ _); apply spelled in Width as ->; destruct z; reflexivity.
Qed.

Local Lemma exchange_sound suffix src d b z a r :
  suffix_size suffix = Some z -> memory_operand (OMem d b) = Some a ->
  sized_register z (OReg src) = Some r ->
  forall rt h s, procedure_step rt h
      (Ins "lock cmpxchg" (Some suffix) [OReg src;OMem d b]) s =
    audit_step rt h (Exchange z r a) s.
Proof.
  intros Width Addr Reg rt h s. cbn [procedure_step]. unfold flow_step. cbn [check_step].
  cbn [decode_line]. rewrite Width. change (decode_two _ _ _ _) with (@None instr).
  cbn [extra_step audit_step]. unfold locked_exchange, Layout.reg.
  rewrite Width, Addr, Reg. destruct (accessible _ _ _); reflexivity.
Qed.

Local Lemma to_memory_sound name suffix src d b :
  agrees (Ins name (Some suffix) [src;OMem d b]) (audit_to_memory name suffix src d b).
Proof.
  unfold audit_to_memory.
  destruct (suffix_size suffix) as [z|] eqn:Width; [|intros op H; discriminate H].
  destruct (memory_operand _) as [a|] eqn:Addr; [|intros op H; discriminate H].
  destruct src as [[[n|sym]|x y]|src| | | | | | | | | | ]; try solve [intros op H; discriminate H].
  - destruct (immediate_fits z n); [|intros op H; discriminate H].
    destruct (String.eqb name "mov") eqn:Move.
    + apply String.eqb_eq in Move as ->. intros op H. injection H as <-.
      exact (immediate_sound _ _ _ _ _ _ Width Addr).
    + destruct (String.eqb name "test" && String.eqb suffix "b") eqn:Test.
      2: { destruct (String.eqb name "cmp" && String.eqb suffix "l" && Z.eqb n 0)
             eqn:Compare; [|clear Compare; destruct (String.eqb name "cmp" && String.eqb suffix "b" && Z.eqb n 0)
               eqn:Compare; [|intros op H; discriminate H]];
           rewrite !andb_true_iff, !String.eqb_eq, Z.eqb_eq in Compare;
           destruct Compare as [[-> ->] ->]; intros op H; injection H as <-; intros rt h s;
           cbn [procedure_step]; unfold flow_step; cbn [check_step];
           change (decode_line _) with (@None instr); cbn [extra_step audit_step compare_size compare_flags];
           rewrite Addr; [destruct (accessible S32 _ _)|destruct (accessible S8 _ _)]; reflexivity. }
      apply andb_true_iff in Test as [A B]. apply String.eqb_eq in A as ->.
      apply String.eqb_eq in B as ->. intros op H. injection H as <-. intros rt h s.
      cbn [procedure_step]. unfold flow_step. cbn [check_step extra_step audit_step].
      rewrite Addr. destruct (immediate_fits _ _ && accessible _ _ _); reflexivity.
  - destruct (String.eqb name "mov") eqn:Move.
    + apply String.eqb_eq in Move as ->. apply ordinary_sound. intros [] rt h s; repeat split.
    + destruct (String.eqb name "cmp" && String.eqb suffix "q") eqn:Compare.
      * apply andb_true_iff in Compare as [A B]. apply String.eqb_eq in A as ->.
        apply String.eqb_eq in B as ->. intro op.
        destruct (sized_register _ _) as [r|] eqn:Reg; [|discriminate].
        intro H. injection H as <-. intros rt h s.
        cbn [procedure_step]. unfold Layout.reg. now rewrite Reg, Addr.
      * destruct (String.eqb name "lock cmpxchg") eqn:Lock; [|intros op H; discriminate H].
        apply String.eqb_eq in Lock as ->. intro op.
        destruct (sized_register _ _) as [r|] eqn:Reg; [|discriminate].
        intro H. injection H as <-. exact (exchange_sound _ _ _ _ _ _ _ Width Addr Reg).
Qed.

(** ## The stack and control transfers

    The procedure runner knows the stack and reporter
    conventions directly. Local branches come from the flag
    interpreter except for the unconditional jump. *)

Local Lemma extended_sound (write : bool) d b :
  agrees (Ins (if write then "fstp" else "fld") (Some "t") [OMem d b])
    (option_map (Extended write) (memory_operand (OMem d b))).
Proof.
  intro op. destruct (memory_operand _) as [a|] eqn:Addr; [|discriminate].
  intro H. injection H as <-. intros rt h s.
  destruct write; cbn [procedure_step]; unfold flow_step; cbn [check_step];
    change (decode_line _) with (@None instr); cbn [extra_step audit_step];
    unfold x87_move; rewrite Addr; destruct (x87_transfer _ _ _); reflexivity.
Qed.

Local Lemma one_sound name suffix arg :
  agrees (Ins name (Some suffix) [arg]) (audit_one name suffix arg).
Proof.
  destruct arg as [|r|d b| | | | | | | | | ]; cbn [audit_one]; try solve [intros op H; discriminate H].
  - destruct (String.eqb name "push" && String.eqb suffix "q" && String.eqb r "rbp") eqn:Push.
    2: { destruct (existsb _ _) eqn:Unary; [|intros op H; discriminate H].
         apply existsb_exists in Unary as (op & Occurs & Same).
         apply String.eqb_eq in Same as ->. apply decoded_ordinary.
         cbn [In] in Occurs. repeat destruct Occurs as [<-|Occurs]; try contradiction.
         all: intros; repeat split. }
    apply andb_true_iff in Push as [H C]. apply andb_true_iff in H as [A B].
    apply String.eqb_eq in A as ->. apply String.eqb_eq in B as ->.
    apply String.eqb_eq in C as ->. intros op H. injection H as <-. reflexivity.
  - destruct (String.eqb suffix "t") eqn:T; [|intros op H; discriminate H].
    apply String.eqb_eq in T as ->. destruct (String.eqb name "fld") eqn:Load.
    + apply String.eqb_eq in Load as ->. exact (extended_sound false d b).
    + destruct (String.eqb name "fstp") eqn:Store; [|intros op H; discriminate H].
      apply String.eqb_eq in Store as ->. exact (extended_sound true d b).
Qed.

(** Every conditional branch starts with [j]. Establishing
    that first lets the procedure runner skip its special
    cases for calls and stack operations. *)
Local Lemma conditional_name name cc :
  jump_condition name = Some cc -> exists tail, name = String "j"%char tail.
Proof.
  unfold jump_condition. intro H.
  repeat lazymatch type of H with
  | match ?x with _ => _ end = _ => destruct x; try discriminate H; try solve [eexists; reflexivity]
  end.
Qed.

Local Lemma branch_sound name target cc :
  jump_condition name = Some cc ->
  forall rt h s, procedure_step rt h (Ins name None [OSym (ELit (LSym target))]) s =
    audit_step rt h (Jump (Some cc) target) s.
Proof.
  intros Cond rt h s. destruct (conditional_name _ _ Cond) as [suffix ->].
  cbn [procedure_step]. unfold flow_step. cbn [check_step]. rewrite Cond.
  repeat lazymatch goal with
    | |- match ?x with _ => _ end = _ => destruct x; try discriminate Cond; try reflexivity
  end.
Qed.

(** A conditional byte move always begins with the letter
    [s]. Knowing that letter rules out the special forms of
    control transfer in the procedure runner. *)
Local Lemma set_name name c :
  set_condition name = Some c -> exists tail, name = String "s"%char tail.
Proof.
  unfold set_condition. destruct name as [|ch tail]; [discriminate|].
  cbn [String.prefix].
  destruct (ascii_dec "s"%char ch) as [<-|]; [|discriminate].
  intros _. now exists tail.
Qed.

Local Lemma set_sound name r :
  agrees (Ins name None [OReg r]) (option_map Ordinary (decode_bare name [OReg r])).
Proof.
  intros op. cbn [decode_bare].
  destruct (set_condition name) as [c|] eqn:Name; [|discriminate].
  destruct (sized_register S8 (OReg r)) as [reg|] eqn:Reg; [|discriminate].
  intro H. injection H as <-. intros rt h s.
  destruct (set_name _ _ Name) as [tail ->].
  cbn [procedure_step]. unfold flow_step. cbn [check_step decode_line decode_bare].
  now rewrite Name,Reg.
Qed.

Local Lemma target_sound name arg :
  agrees (Ins name None [arg]) (audit_target name arg).
Proof.
  destruct arg as [| | | | | | |[n|sym]| | |[[n|target]|x y]| ]; cbn [audit_target];
    try solve [intros op H; discriminate H].
  - apply set_sound.
  - destruct (String.eqb name "call") eqn:Call.
    + apply String.eqb_eq in Call as ->. intros op H. injection H as <-.
      intros rt h s. cbn [procedure_step].
      destruct (String.eqb sym "filc_optimized_access_check_fail"); reflexivity.
    + destruct (String.eqb name "jae" && String.eqb sym "filc_stack_overflow_failure") eqn:Stack;
        [|intros op H; discriminate H].
      apply andb_true_iff in Stack as [A B]. apply String.eqb_eq in A as ->.
      apply String.eqb_eq in B as ->. intros op H. injection H as <-. reflexivity.
  - destruct (String.eqb name "jmp") eqn:Jump.
    + apply String.eqb_eq in Jump as ->. intros op H. injection H as <-. reflexivity.
    + intro op. destruct (jump_condition name) as [cc|] eqn:C; [|discriminate].
      intro H. injection H as <-. exact (branch_sound _ _ _ C).
Qed.

(** The equality also covers attempts that fault before
    the instruction can produce a successor. *)
Theorem audit_decode_sound rt h l op s :
  audit_decode l = Some op -> procedure_step rt h l s = audit_step rt h op s.
Proof.
  destruct l as [| |name [suffix|] args|]; try discriminate.
  - destruct args as [|src [|dst rest]]; [discriminate| |].
    + intro H. exact (one_sound _ _ _ _ H rt h s).
    + destruct rest as [|third [|extra rest]]; try discriminate.
      * destruct dst; try discriminate.
        -- intro H. exact (to_register_sound _ _ _ _ _ H rt h s).
        -- intro H. exact (to_memory_sound _ _ _ _ _ _ H rt h s).
        -- intro H. exact (indexed_store_sound _ _ _ _ _ _ _ H rt h s).
      * cbn [audit_decode]. destruct (String.eqb name "imul") eqn:Name; [|discriminate].
        apply String.eqb_eq in Name as ->.
        destruct (decode_line _) as [i|] eqn:Dec; [|discriminate].
        intro H. injection H as <-. cbn [procedure_step]. unfold flow_step. cbn [check_step].
        rewrite Dec. cbn [audit_step extra_step]. destruct (step h i s); reflexivity.
  - destruct args as [|arg [|extra rest]]; [| |discriminate].
    + cbn [audit_decode]. destruct (String.eqb name "leave") eqn:Leave.
      * apply String.eqb_eq in Leave as ->. intro H. injection H as <-. reflexivity.
      * destruct (String.eqb name "ret") eqn:Ret.
        -- apply String.eqb_eq in Ret as ->. intro H. injection H as <-. reflexivity.
        -- destruct (String.eqb name "ud2") eqn:TrapOp.
           1: { apply String.eqb_eq in TrapOp as ->. intro H. injection H as <-. reflexivity. }
           cbn [decode_bare].
           destruct (String.eqb name "cwtd") eqn:W.
           1: { apply String.eqb_eq in W as ->. intro H. injection H as <-. reflexivity. }
           destruct (String.eqb name "cltd") eqn:L.
           1: { apply String.eqb_eq in L as ->. intro H. injection H as <-. reflexivity. }
           destruct (String.eqb name "cqto") eqn:Q; [|discriminate].
           apply String.eqb_eq in Q as ->. intro H. injection H as <-. reflexivity.
    + intro H. exact (target_sound _ _ _ H rt h s).
Qed.
