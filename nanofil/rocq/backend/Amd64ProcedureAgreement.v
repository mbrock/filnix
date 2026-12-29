(** We compare the final IR with the emitted AMD64 instructions
    of [read_back] for every argument address. Both executions
    use the same live object and a fixed [[lower]] bound. The
    machine has enough stack space for this call.

    Every payload read stays inside the object. If a check
    fails, the reporter receives the same address that fails
    in the IR. The only argument that returns normally gives
    the same result in both executions. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Emit Checks Compile Amd64Word Amd64Machine Amd64Flow
  Amd64Compiled Amd64CompiledExamples Amd64HalfReachExamples Amd64Procedure Amd64ProcedureExamples
  Amd64ProcedureBounds Amd64ProcedureIR.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Identifying every payload load

    The runner records the state after each instruction.
    The preceding state supplies the effective address of
    the next load. We check that the trace reader recognizes
    every memory operand through RAX in the emitted piece. *)

Local Fixpoint uses_accumulator (operand : Asm.operand) : bool :=
  match operand with
  | OMem _ b => String.eqb b "rax"
  | OMemIndex _ b i | OMemScale _ b i _ => String.eqb b "rax" || String.eqb i "rax"
  | OFs op | OInd op => uses_accumulator op
  | _ => false
  end.

Definition through_rax l :=
  match l with
  | Ins _ _ args => existsb uses_accumulator args
  | _ => false
  end.

Local Opaque read_back_code.

Lemma counted_load i l s t trace :
  nth_error read_back_code (Z.to_nat i) = Some l -> through_rax l = true ->
  read_back_loads s ((i,t) :: trace) = get_reg S64 RAX s :: read_back_loads t trace.
Proof.
  intros At Uses.
  assert (Listed : In l (filter through_rax read_back_code)).
  { exact (proj2 (filter_In through_rax l read_back_code)
      (conj (nth_error_In _ _ At) Uses)). }
  assert (Loads : filter through_rax read_back_code =
      [ins "mov" "q" [mem 0 "rax"; reg "r11"]; ins "mov" "q" [mem 0 "rax"; reg "r10"]])
    by (vm_compute; reflexivity).
  rewrite Loads in Listed. cbn [read_back_loads]. rewrite At.
  destruct Listed as [<-|[<-|[]]]; reflexivity.
Qed.

Definition permitted_word a :=
  8192 <= a /\ a + 8 <= 8208 /\ access_res half_memory a (Obj (global_id 8192)) 8 Read 1 = Some ok.

Fixpoint checked_reads_from_rax s (trace : procedure_trace) :=
  match trace with
  | [] => True
  | (i,t) :: rest =>
      (forall l, nth_error read_back_code (Z.to_nat i) = Some l -> through_rax l = true ->
        permitted_word (get_reg S64 RAX s)) /\
      checked_reads_from_rax t rest
  end.

Local Lemma every_read s trace :
  Forall permitted_word (read_back_loads s trace) -> checked_reads_from_rax s trace.
Proof.
  revert s. induction trace as [|[i t] rest IH]; intros s Allowed; [exact I|].
  split.
  - intros l At Uses. rewrite (counted_load _ _ _ _ _ At Uses) in Allowed.
    exact (Forall_inv Allowed).
  - apply IH. cbn [read_back_loads] in Allowed.
    repeat match type of Allowed with
    | Forall _ (match ?k with _ => _ end) => destruct k
    end; try exact Allowed; exact (Forall_inv_tail Allowed).
Qed.

Local Lemma inside_word a : 8192 <= a <= 8200 -> permitted_word a.
Proof.
  intro Range. split; [lia|]. split; [lia|].
  change (Some (if (8192 <=? a) && (a + 8 <=? 8208) then aligned_res a 1
                else RTrap OutOfBounds) = Some ok).
  assert (Bounds : (8192 <=? a) && (a + 8 <=? 8208) = true)
    by (rewrite andb_true_iff, !Z.leb_le; lia).
  rewrite Bounds. unfold aligned_res. now rewrite Z.mod_1_r.
Qed.

(** ## Relating the outcomes

    The reporter receives a pointer to a descriptor that
    requests an eight-byte read at byte alignment. We verify
    that the compiler emitted that descriptor. The linker's
    address for its label must agree with the third argument
    of the call. *)

Definition read_kind := mkKind 8 false 1.

Lemma read_back_descriptor :
  exists prefix, read_back_code = prefix ++ check_origin "read_back" read_kind.
Proof.
  exists (firstn (List.length read_back_code - List.length (check_origin "read_back" read_kind))
    read_back_code). vm_compute. reflexivity.
Qed.

Lemma read_back_ir_denied p :
  0 <= p < size_modulus S64 -> p <> 8192 ->
  read_back_ir p = Some (Trap OutOfBounds).
Proof.
  intros Word Different. destruct ((8184 <=? p) && (p <? 8192)) eqn:First.
  - rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in First. now apply ir_denies_second.
  - apply ir_denies_first. exact (first_address_invalid _ Word Different First).
Qed.

Definition read_back_agrees hs p :=
  match run_read_back hs p 2048 with
  | Some (exit,t,trace) =>
      let loads := read_back_loads (read_back_machine p 2048) trace in
      checked_reads_from_rax (read_back_machine p 2048) trace /\
      match exit with
      | Returned address =>
          p = 8192 /\ loads = [8200;8192] /\ address = 16384 /\
          get_reg S64 RAX t = 0 /\ read_back_ir p = Some (Ret (WInt (get_reg S64 RDX t)))
      | AccessFailure =>
          let a := get_reg S64 RDI t in
          let base := get_reg S64 RSI t in
          p <> 8192 /\ loads = denied_loads p /\ a = denied_pointer p /\ base = 8192 /\
          (exists prefix, read_back_code = prefix ++ check_origin "read_back" read_kind) /\
          symbol_address read_back_linkage (check_origin_label "read_back" read_kind) =
            Some (get_reg S64 RDX t) /\
          access_res half_memory a (Obj (global_id base)) 8 Read 1 = Some (RTrap OutOfBounds) /\
          read_back_ir p = Some (Trap OutOfBounds)
      | StackOverflow => False
      end
  | None => False
  end.

Local Opaque run_read_back read_back_ir.

Theorem read_back_agreement hs p :
  0 <= p < size_modulus S64 -> read_back_agrees hs p.
Proof.
  intro Word.
  destruct (read_back_native hs p Word) as (exit & t & trace & Run & Bounds & Result).
  unfold read_back_agrees. rewrite Run. split.
  - apply every_read. eapply Forall_impl; [|exact Bounds].
    intros a [Lower Upper]. apply inside_word. lia.
  - destruct (p =? 8192) eqn:At.
    + apply Z.eqb_eq in At. subst p. destruct Result as (-> & Loads & Flag & Value).
      cbn beta iota zeta. rewrite Loads, Flag, Value. repeat split; exact ir_returns_first_word.
    + apply Z.eqb_neq in At. destruct Result as (-> & Loads & Address & Base & Descriptor).
      cbn beta iota zeta. rewrite Loads, Address, Base, Descriptor.
      split; [exact At|]. do 3 (split; [reflexivity|]).
      split; [exact read_back_descriptor|]. split; [reflexivity|]. split.
      * exact (read_back_outside _ (read_back_invalid p Word At)).
      * exact (read_back_ir_denied _ Word At).
Qed.

(** ## The compiler result

    The procedure runner takes the lines of the first emitted
    function. Successful runs refer to that exact output piece
    even when the compiler emits additional pieces. *)

Local Lemma first_piece result ps outputs :
  result = Pieces ps -> force_pieces ps = Some outputs ->
  let code := match result with
              | Pieces chunks =>
                  match force_pieces chunks with Some ([body] :: _) => body | _ => [] end
              | _ => []
              end in
  code <> [] -> nth_error outputs O = Some [code].
Proof.
  intros -> All. rewrite All.
  destruct outputs as [|[|first [|another more]] rest]; cbn beta iota zeta;
    [contradiction|contradiction|reflexivity|contradiction].
Qed.

Local Transparent read_back_code.
Local Opaque compile_allocated_checks.

Theorem compiled_read_back :
  exists ps outputs,
    compile_allocated_checks CMCombined unchecked_reads = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [read_back_code] /\
    final_module CMCombined unchecked_reads = Some reads_module /\
    safe_runs reads_module outputs /\
    forall hs p, 0 <= p < size_modulus S64 -> read_back_agrees hs p.
Proof.
  destruct combined_reads as (ps & outputs & Build & Forced & Final & Valid & Safe).
  exists ps, outputs. split; [exact Build|]. split; [exact Forced|]. split.
  - assert (Used : read_back_code <> []).
    { destruct read_back_descriptor as [prefix ->]. destruct prefix; discriminate. }
    unfold read_back_code in Used |- *.
    exact (first_piece _ _ _ Build Forced Used).
  - exact (conj Final (conj Safe read_back_agreement)).
Qed.
