(** The caller supplies the initial count in a register.
    We prove that every visit to the body checks and writes
    the same object, then decrements the count. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Checks Compile PizlonateEvidenceProof
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ReuseAgreementPath
  Amd64Labels Amd64Compiled Amd64CompiledExamples Amd64HalfReachExamples Amd64Procedure Amd64ProcedureExamples
  Amd64ProcedureAgreement Amd64ProcedureLoop Amd64ProcedureLoopExamples.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition unchecked_repeat :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "count_down") (TAtom "export") (RClass L) [(P,TAtom "p");(L,TAtom "n")]
      [mkUBlock (TAtom "entry") [] [] (JGoto (To (TAtom "body")));
       mkUBlock (TAtom "body")
        [Phi (TAtom "i") L [(TAtom "entry",Tmp (TAtom "n"));(TAtom "body",Tmp (TAtom "next"))]]
        [UStore Wl (Tmp (TAtom "i")) (Tmp (TAtom "p"));
         UCore (Let (TAtom "next") L Sub [Tmp (TAtom "i");Const 1]);
         UCore (Let (TAtom "more") W (Cmp Ne L) [Tmp (TAtom "next");Const 0])]
        (JBranch (Tmp (TAtom "more")) (To (TAtom "body")) (To (TAtom "exit")));
       mkUBlock (TAtom "exit") [] [] (JRet (Tmp (TAtom "i")))])].

Definition repeat_code :=
  match compile_allocated_checks CMCombined unchecked_repeat with
  | Pieces ps =>
      match force_pieces ps with Some ([code] :: _) => code | _ => [] end
  | _ => []
  end.

Definition repeat_entry := "pizlonatedFIP2529_count_down".
Definition repeat_machine n := raw_reg R8 (wrap S64 n) (read_back_machine 8192 2048).

Local Opaque repeat_code.

(** ## The observable stores

    We collect every instruction with a memory operand through RAX.
    Each event gives the instruction, its address and source word
    before execution, and the word at that address after execution. *)

Definition write_event := (line * Z * Z * Z)%type.
Definition payload l s t : write_event :=
  let a := get_reg S64 RAX s in (l, a, get_reg S64 RBX s, read_at S64 (bytes t) a).

Fixpoint writes_from s (trace : procedure_trace) : list write_event :=
  match trace with
  | [] => []
  | (i,t) :: rest =>
      let tail := writes_from t rest in
      match nth_error repeat_code (Z.to_nat i) with
      | Some l => if through_rax l then payload l s t :: tail else tail
      | None => tail
      end
  end.

Definition returned_count s expected (result : procedure_result) :=
  match result with
  | Some (Returned address,t,trace) =>
      writes_from s trace = expected /\ address = 16384 /\
      get_reg S64 RDX t = 1 /\ get_reg S64 RAX t = 0 /\
      get_reg S64 RBX t = 17 /\ get_reg S64 R12 t = 18 /\
      get_reg S64 RBP t = 4608 /\ get_reg S64 RSP t = 4112 /\
      read_at S64 (bytes t) 6160 = 4624 /\ read_at S64 (bytes t) 8192 = 1
  | _ => False
  end.

Definition counted fuel hs tick pc s expected :=
  returned_count s expected (run_at fuel count_linkage hs repeat_code tick pc s).

Local Lemma advance fuel hs tick pc s expected l dst t next :
  nth_error repeat_code pc = Some l ->
  procedure_step count_linkage (hs tick pc) l s = Some (Continue dst,t) ->
  next_pc repeat_code pc dst = Some next ->
  counted fuel hs (next_tick tick l) next t
    (if through_rax l then tl expected else expected) ->
  (through_rax l = true -> expected = payload l s t :: tl expected) ->
  counted (S fuel) hs tick pc s expected.
Proof.
  intros At Step Jump Tail Event. unfold counted in *. cbn [run_at].
  rewrite At, Step, Jump.
  destruct (run_at fuel _ _ _ _ _ _) as [[[why u] tr]|]; [|contradiction].
  destruct why; try contradiction.
  destruct l as [[|sym]| |op sz args|]; try discriminate Step.
  - cbn [Amd64Procedure.record_instruction]. injection Step as _ ->. exact Tail.
  - destruct Tail as [Seen End]. split; [|exact End].
    cbn [writes_from Amd64Procedure.record_instruction]. rewrite Nat2Z.id, At, Seen.
    destruct (through_rax _); [now rewrite <- Event|reflexivity].
Qed.

(** ## The loop invariant

    The incoming [[capability]] and the saved caller registers
    live in the frame. The object's header and the thread's
    poll byte also stay fixed. A payload store can change its
    eight bytes freely without changing any of those locations. *)

Definition stable_memory (b : byte_map) :=
  read_at S64 b 4048 = 8192 /\ read_at S64 b 8176 = 8208 /\
  read_at S8 b 8190 = 0 /\ read_at S64 b 4080 = 6144 /\ read_at S8 b 6152 = 0 /\
  read_at S64 b 4032 = 4624 /\ read_at S64 b 4064 = 17 /\ read_at S64 b 4056 = 18 /\
  read_at S64 b 4096 = 4608 /\ read_at S64 b 4104 = 16384.

Definition repeat_frame s :=
  get_reg S64 RSP s = 4032 /\ get_reg S64 RBP s = 4096 /\
  get_reg S64 R12 s = 8192 /\ mapped s = read_back_mapped /\ stable_memory (bytes s).

Local Lemma stable_store b n :
  stable_memory b -> stable_memory (write_at S64 b 8192 n).
Proof.
  unfold stable_memory. rewrite !read_write_at_apart by (cbn [size_bytes];lia).
  exact (fun H => H).
Qed.

(** We fetch each instruction from the compiler output by
    index. The evaluator decodes its operands but keeps the
    symbolic register and memory operations intact so we can
    rewrite them using the invariant. *)

Local Ltac fetch dst :=
  match goal with
  | |- counted (S ?fuel) ?hs ?tick ?pc ?s ?expected =>
    let line := eval vm_compute in (nth_error repeat_code pc) in
    let at_pc := fresh "Code" in
    assert (at_pc : nth_error repeat_code pc = line) by (vm_compute; reflexivity);
    eapply (advance _ _ _ _ _ _ _ dst _ _ at_pc); clear at_pc
  end.

Local Ltac decode :=
  lazy -[set_reg get_reg read_at accessible set_flags binary_flags write_at
         set_bytes effective_address flags bytes raw_reg binary_value wrap].

Local Ltac clean :=
  match goal with
  | |- counted ?fuel ?hs (next_tick ?tick _) ?pc ?s (if _ then _ else ?tail) =>
    change (counted fuel hs (S tick) pc s tail)
  end.

Local Ltac plain :=
  fetch (@None string); [decode; reflexivity | reflexivity | clean | discriminate].

Local Ltac given fact :=
  fetch (@None string); [decode; rewrite fact; reflexivity | reflexivity | clean | discriminate].

Local Ltac memory_at s pos maps :=
  match goal with
  | |- context[accessible ?z (effective_address (mkAddress ?g ?off) ?t) ?t] =>
    let A := fresh "Addr" in
    let M := fresh "Maps" in
    assert (A : effective_address (mkAddress g off) t = pos)
      by (first [reflexivity
          | change (wrap S64 (get_reg S64 g s + off) = pos);
            match goal with
            | Known : get_reg S64 g s = _ |- _ => now rewrite Known
            end]);
    rewrite A; clear A;
    assert (M : accessible z pos t = true)
      by (change (all_mapped (size_bytes z) (mapped s) pos = true); now rewrite maps);
    rewrite M; clear M; cbn [bytes set_reg set_flags]
  end.

Local Ltac from_memory s pos maps fact :=
  fetch (@None string);
    [decode; memory_at s pos maps; cbn [bytes set_bytes];
      try rewrite read_write_at_apart by (cbn [size_bytes];lia);
      rewrite fact; reflexivity
    |reflexivity|clean|discriminate].

Local Lemma checked_body fuel hs tick s expected :
  repeat_frame s ->
  (forall t, repeat_frame t -> get_reg S64 RAX t = 8192 ->
    get_reg S64 RBX t = get_reg S64 RBX s -> counted fuel hs (13+tick) 37 t expected) ->
  counted (13+fuel) hs tick 24 s expected.
Proof.
  intros (SP & BP & Addr & Maps & Lower & Upper & Bits & Rest) K.
  cbn [Nat.add]. given Addr.
  from_memory s 4048 Maps Lower.
  do 4 plain.
  from_memory s 8176 Maps Upper.
  do 4 plain.
  from_memory s 8190 Maps Bits.
  plain.
  apply K; [|reflexivity|reflexivity]. exact (conj SP (conj BP (conj Addr (conj Maps
    (conj Lower (conj Upper (conj Bits Rest))))))).
Qed.

Definition put_count (n : Z) := (count_store,8192,n,n).

Local Lemma store_step fuel hs tick s expected n :
  repeat_frame s -> get_reg S64 RAX s = 8192 -> get_reg S64 RBX s = n ->
  (forall t, repeat_frame t -> get_reg S64 RBX t = n -> read_at S64 (bytes t) 8192 = n ->
    counted fuel hs (S tick) 38 t expected) ->
  counted (S fuel) hs tick 37 s (put_count n :: expected).
Proof.
  intros Frame A <- K. destruct Frame as (SP & BP & Addr & Maps & Data).
  assert (W : wrap S64 (get_reg S64 RBX s) = get_reg S64 RBX s)
    by (unfold get_reg; apply wrap_wrap).
  fetch (@None string).
  - decode. memory_at s 8192 Maps. reflexivity.
  - reflexivity.
  - apply K.
    + exact (conj SP (conj BP (conj Addr (conj Maps (stable_store _ _ Data))))).
    + reflexivity.
    + cbn [bytes set_bytes]. now rewrite read_write_at_same.
  - intros _. unfold payload, put_count. cbn [bytes set_bytes tl].
    now rewrite A, read_write_at_same, W.
Qed.

Local Lemma decrement fuel hs tick s expected n :
  repeat_frame s -> get_reg S64 RBX s = n ->
  (forall t, repeat_frame t -> get_reg S64 RBX t = n -> bytes t = bytes s ->
    get_reg S64 R10 t = wrap S64 (n-1) -> flags t ZF = (wrap S64 (n-1) =? 0) ->
    counted fuel hs (2+tick) 40 t expected) ->
  counted (2+fuel) hs tick 38 s expected.
Proof.
  intros (SP & BP & Addr & Maps & Data) <- K. cbn [Nat.add]. do 2 plain.
  apply K.
  - exact (conj SP (conj BP (conj Addr (conj Maps Data)))).
  - reflexivity.
  - reflexivity.
  - change (get_reg S64 R10 (set_reg S64 R10 (wrap S64 (get_reg S64 RBX s + (-1))) s)
      = wrap S64 (get_reg S64 RBX s - 1)).
    rewrite get_set_reg_same by lia. now rewrite wrap_wrap.
  - change ((wrap S64 (get_reg S64 R10
      (set_reg S64 R10 (wrap S64 (get_reg S64 RBX s + (-1))) s) - 0) =? 0) =
      (wrap S64 (get_reg S64 RBX s - 1) =? 0)).
    rewrite get_set_reg_same by lia. now rewrite Z.sub_0_r, !wrap_wrap.
Qed.

Local Ltac jump name pc :=
  fetch (Some name);
    [decode; reflexivity
    | match goal with |- _ = ?rhs => unify rhs (Some pc) end; vm_compute; reflexivity
    | clean
    | discriminate].

Local Lemma back_edge fuel hs tick s expected :
  repeat_frame s -> flags s ZF = false ->
  (forall t, repeat_frame t -> get_reg S64 RBX t = get_reg S64 R10 s ->
    counted fuel hs (6+tick) 24 t expected) ->
  counted (6+fuel) hs tick 40 s expected.
Proof.
  intros Frame More K. destruct Frame as (SP & BP & Addr & Maps & Data).
  destruct Data as (Lower & Upper & Bits & Thread & Poll & Rest). cbn [Nat.add].
  given More.
  plain.
  from_memory s 4080 Maps Thread.
  from_memory s 6152 Maps Poll.
  jump ".Lcount_down.body..t.poll" 50%nat.
  jump ".Lcount_down.body" 24%nat.
  apply K.
  - exact (conj SP (conj BP (conj Addr (conj Maps
      (conj Lower (conj Upper (conj Bits (conj Thread (conj Poll Rest))))))))).
  - change (get_reg S64 RBX (set_reg S64 RBX (get_reg S64 R10 s) s) = get_reg S64 R10 s).
    rewrite get_set_reg_same by lia. unfold get_reg. apply wrap_wrap.
Qed.

Local Lemma leave_count hs tick s :
  get_reg S64 RBP s = 4096 -> mapped s = read_back_mapped ->
  read_at S64 (bytes s) 4096 = 4608 -> read_at S64 (bytes s) 4104 = 16384 ->
  read_at S64 (bytes s) 6160 = 4624 -> read_at S64 (bytes s) 8192 = 1 ->
  get_reg S64 RDX s = 1 -> get_reg S64 RAX s = 0 ->
  get_reg S64 RBX s = 17 -> get_reg S64 R12 s = 18 ->
  counted 2 hs tick 59 s [].
Proof.
  intros BP Maps Base Ret Link Last D A B P.
  assert (Save : accessible S64 4096 s = true) by (unfold accessible; now rewrite Maps).
  fetch (@None string); [decode; rewrite BP, Save, Base; reflexivity|reflexivity|clean|discriminate].
  assert (Line : nth_error repeat_code 60 = Some (Ins "ret" None [])) by (vm_compute; reflexivity).
  unfold counted. cbn [run_at]. rewrite Line.
  set (t := set_reg S64 RSP 4104 (set_reg S64 RBP 4608 s)).
  assert (Step : procedure_step count_linkage (hs (S tick) 60%nat) (Ins "ret" None []) t =
        Some (Stop (Returned 16384), set_reg S64 RSP 4112 t)).
  { cbn [procedure_step].
    assert (SP : get_reg S64 RSP t = 4104) by reflexivity.
    assert (Map : accessible S64 4104 t = true)
      by (change (accessible S64 4104 s = true); unfold accessible; now rewrite Maps).
    rewrite SP, Map. change (read_at S64 (bytes t) 4104) with (read_at S64 (bytes s) 4104).
    now rewrite Ret. }
  rewrite Step. split.
  - cbn [writes_from]. change (Z.to_nat (Z.of_nat 60)) with 60%nat. now rewrite Line.
  - exact (conj eq_refl (conj D (conj A (conj B (conj P
      (conj eq_refl (conj eq_refl (conj Link Last)))))))).
Qed.

(** The exit path restores the previous link in the thread,
    reloads the callee's saved registers and returns the last
    count in RDX. *)

Local Lemma return_count hs tick s :
  repeat_frame s -> flags s ZF = true -> get_reg S64 RBX s = 1 ->
  read_at S64 (bytes s) 8192 = 1 -> counted 10 hs tick 40 s [].
Proof.
  intros (SP & BP & Addr & Maps & Data) Done One Last.
  destruct Data as (_ & _ & _ & Thread & _ & Link & B & P & Base & Ret).
  fetch (Some ".Lcount_down.exit");
    [decode; rewrite Done; reflexivity
    |match goal with |- _ = ?rhs => unify rhs (Some 52%nat) end; vm_compute; reflexivity
    |clean|discriminate].
  given One.
  from_memory s 4080 Maps Thread.
  from_memory s 4032 Maps Link.
  fetch (@None string);
    [decode; memory_at s 6160 Maps; reflexivity|reflexivity|clean|discriminate].
  plain.
  from_memory s 4064 Maps B.
  from_memory s 4056 Maps P.
  apply leave_count; try reflexivity.
  - exact BP.
  - exact Maps.
  - cbn [bytes set_bytes set_flags set_reg].
    rewrite read_write_at_apart by (cbn [size_bytes];lia). exact Base.
  - cbn [bytes set_bytes set_flags set_reg].
    rewrite read_write_at_apart by (cbn [size_bytes];lia). exact Ret.
  - cbn [bytes set_bytes set_flags set_reg].
    rewrite read_write_at_apart by (cbn [size_bytes];lia). exact Last.
  - change (wrap S64 (wrap S32 (Z.lxor (get_reg S32 RAX s) (get_reg S32 RAX s))) = 0).
    now rewrite Z.lxor_nilpotent.
Qed.

(** ## Establishing the invariant

    The prologue executes a fixed sequence before it moves the
    initial count into RBX. We can compute this part of the run
    directly since no instruction reads the count. *)

Local Fixpoint enter_count hs n tick pc s :=
  match n with
  | O => Some s
  | S k =>
      match nth_error repeat_code pc with
      | Some (Ins op sz args as i) =>
          match procedure_step count_linkage (hs tick pc) i s with
          | Some (Continue None,t) =>
              if through_rax i then None else enter_count hs k (S tick) (S pc) t
          | _ => None
          end
      | _ => None
      end
  end.

Local Lemma enter_ok fuel hs n tick pc s t expected :
  enter_count hs n tick pc s = Some t ->
  counted fuel hs (n+tick) (n+pc) t expected ->
  counted (n+fuel) hs tick pc s expected.
Proof.
  revert tick pc s. induction n as [|n IH]; intros tick pc s.
  - intro Entry. injection Entry as ->. exact (fun H => H).
  - cbn [enter_count].
    destruct (nth_error repeat_code pc) as [[| |op sz args|]|] eqn:At; try discriminate.
    destruct (procedure_step _ _ _ _) as [[[[dst|]|why] u]|] eqn:Step; try discriminate.
    destruct (through_rax _) eqn:Quiet; [discriminate|].
    intros Entry Tail. eapply (advance _ _ _ _ _ _ _ _ _ _ At Step); [reflexivity| |].
    + rewrite Quiet. apply (IH _ _ _ Entry). rewrite !Nat.add_succ_r. exact Tail.
    + rewrite Quiet. discriminate.
Qed.

Local Lemma prologue fuel hs n expected :
  (forall t, repeat_frame t -> get_reg S64 RBX t = wrap S64 n ->
    counted fuel hs 17 24 t expected) ->
  counted (19+fuel) hs O 5 (repeat_machine n) expected.
Proof.
  intro K.
  assert (Entry : exists s, enter_count hs 16 O 5 (repeat_machine n) = Some s /\
    repeat_frame s /\ regs s R8 = wrap S64 n).
  { unfold repeat_machine. generalize (wrap S64 n). intro seed.
    assert (Ready : match enter_count hs 16 O 5 (raw_reg R8 seed (read_back_machine 8192 2048)) with
      | Some s => repeat_frame s /\ regs s R8 = seed | None => False end)
      by (vm_compute; repeat split).
    destruct (enter_count _ _ _ _ _) as [s|]; [now exists s|contradiction]. }
  destruct Entry as (s & Enter & Frame & N).
  apply (enter_ok (3+fuel)%nat _ _ _ _ _ _ _ Enter). cbn [Nat.add]. plain.
  fetch (@None string); [reflexivity|reflexivity|cbn [next_tick through_rax]|discriminate].
  fetch (@None string); [reflexivity|reflexivity|cbn [next_tick through_rax]|discriminate].
  apply K.
  - destruct Frame as (SP & BP & Addr & Maps & Data).
    exact (conj SP (conj BP (conj Addr (conj Maps Data)))).
  - rewrite get_set_reg_same by lia. unfold get_reg. now rewrite N, !wrap_wrap.
Qed.

(** ## Counting visits

    The function is a do-while loop. A zero input writes
    zero, wraps to the largest machine word and visits the
    body until it writes one. We induct on the number of
    back edges, which is always one less than the number of
    visits. *)

Definition visit_word k := wrap S64 (Z.of_nat k + 1).

Fixpoint visit_stores k :=
  put_count (visit_word k) ::
    match k with O => [] | S j => visit_stores j end.

Definition body_cost k := (k * 22 + 26)%nat.

Lemma repeat_visits hs k tick s :
  Z.of_nat k < size_modulus S64 ->
  repeat_frame s -> get_reg S64 RBX s = visit_word k ->
  counted (body_cost k) hs tick 24 s (visit_stores k).
Proof.
  revert tick s. induction k as [|k IH]; intros tick s Fit Frame Counter.
  - apply (checked_body 13 _ _ _ _ Frame). intros u Ready Addr R.
    apply (store_step 12 _ _ _ _ 1 Ready Addr (eq_trans R Counter)).
    intros v Stored One Last. apply (decrement 10 _ _ _ _ _ Stored One).
    intros t Done Same Bytes _ Test. apply return_count; try assumption.
    now rewrite Bytes.
  - assert (Cost : body_cost (S k) = (22 + body_cost k)%nat)
      by (unfold body_cost; lia).
    rewrite Cost. change (visit_stores (S k)) with
      (put_count (visit_word (S k)) :: visit_stores k).
    apply (checked_body (9+body_cost k)%nat _ _ _ _ Frame). intros u Ready Addr R.
    apply (store_step (8+body_cost k)%nat _ _ _ _ _ Ready Addr (eq_trans R Counter)).
    intros v Stored Cur Last. apply (decrement (6+body_cost k)%nat _ _ _ _ _ Stored Cur).
    intros t Done Same Bytes Next Test.
    assert (Dec : wrap S64 (visit_word (S k) - 1) = visit_word k).
    { unfold visit_word. rewrite wrap_sub_l, Nat2Z.inj_succ.
      f_equal. lia. }
    rewrite Dec in Next, Test.
    assert (More : flags t ZF = false).
    { rewrite Test. apply Z.eqb_neq. unfold visit_word.
      rewrite Nat2Z.inj_succ in Fit. rewrite wrap_small by lia. lia. }
    apply (back_edge (body_cost k) _ _ _ _ Done More).
    intros w Again Copy. apply IH; [lia|exact Again|now rewrite Copy].
Qed.

(** ## The complete run

    The live object occupies sixteen bytes starting at 8192.
    Permissions depend on its header, so overwriting the first
    word preserves the right to store the next one. We compare
    each observed address against that same object in the IR. *)

Definition permitted_write (e : write_event) :=
  let '(l,a,n,after) := e in
  l = count_store /\ 8192 <= a /\ a + 8 <= 8208 /\
  access_res half_memory a (Obj (global_id 8192)) 8 Write 1 = Some ok /\
  0 <= n < size_modulus S64 /\ after = n.

Lemma visits_permitted k : Forall permitted_write (visit_stores k).
Proof.
  induction k as [|k IH]; constructor; try exact IH; try constructor.
  all: unfold permitted_write, put_count; repeat split; try lia; try reflexivity;
    apply wrap_range.
Qed.

Definition back_edges n := Z.to_nat (wrap S64 (n-1)).
Definition repeat_run hs n :=
  run_loop (19+body_cost (back_edges n)) count_linkage hs repeat_entry
    repeat_code (repeat_machine n).

Lemma back_edge_count n :
  Z.of_nat (back_edges n) < size_modulus S64 /\ visit_word (back_edges n) = wrap S64 n.
Proof.
  pose proof (wrap_range S64 (n-1)) as Fit. unfold visit_word, back_edges.
  rewrite Z2Nat.id by lia. rewrite wrap_add_l, Z.sub_simpl_r. tauto.
Qed.

Lemma store_count n :
  Z.of_nat (List.length (visit_stores (back_edges n))) =
    if wrap S64 n =? 0 then size_modulus S64 else wrap S64 n.
Proof.
  assert (Len : forall k, List.length (visit_stores k) = S k).
  { induction k as [|k IH]; [reflexivity|]. cbn [visit_stores List.length].
    now rewrite IH. }
  destruct (back_edge_count n) as [Fit First]. unfold visit_word in First.
  rewrite Len, Nat2Z.inj_succ.
  destruct (Z_lt_ge_dec (Z.of_nat (back_edges n) + 1) (size_modulus S64)) as [Small|Large].
  - rewrite wrap_small in First by lia.
    destruct (wrap S64 n =? 0) eqn:E; [apply Z.eqb_eq in E|]; lia.
  - replace (Z.of_nat (back_edges n) + 1) with (size_modulus S64) in First by lia.
    change (0 = wrap S64 n) in First. rewrite <- First. cbn [Z.eqb]. lia.
Qed.

Theorem count_down_all hs n :
  exists t trace, repeat_run hs n = Some (Returned 16384,t,trace) /\
    writes_from (repeat_machine n) trace = visit_stores (back_edges n) /\
    Z.of_nat (List.length (writes_from (repeat_machine n) trace)) =
      (if wrap S64 n =? 0 then size_modulus S64 else wrap S64 n) /\
    Forall permitted_write (writes_from (repeat_machine n) trace) /\
    get_reg S64 RDX t = 1 /\ get_reg S64 RAX t = 0 /\
    get_reg S64 RBX t = 17 /\ get_reg S64 R12 t = 18 /\
    get_reg S64 RBP t = 4608 /\ get_reg S64 RSP t = 4112 /\
    read_at S64 (bytes t) 6160 = 4624 /\ read_at S64 (bytes t) 8192 = 1.
Proof.
  assert (Run : returned_count (repeat_machine n) (visit_stores (back_edges n)) (repeat_run hs n)).
  { assert (Unique : unique_labels repeat_code = true) by (vm_compute; reflexivity).
    assert (Entry : label_pc repeat_code repeat_entry = Some 5%nat) by (vm_compute; reflexivity).
    unfold repeat_run, run_loop. rewrite Unique, Entry.
    refine (prologue (body_cost (back_edges n)) hs n (visit_stores (back_edges n)) _).
    intros s Frame Counter. destruct (back_edge_count n) as [Fit First].
    apply repeat_visits; [exact Fit|exact Frame|now rewrite First]. }
  destruct (repeat_run _ _) as [[[why t] trace]|]; [|contradiction].
  destruct why; try contradiction. destruct Run as [Seen [-> Post]].
  exists t, trace. split; [reflexivity|]. split; [exact Seen|].
  rewrite Seen. split; [apply store_count|]. split; [apply visits_permitted|exact Post].
Qed.

Local Transparent repeat_code.

Local Opaque compile_allocated_checks.

Theorem compiled_repeat :
  exists ps outputs md,
    compile_allocated_checks CMCombined unchecked_repeat = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [repeat_code] /\
    final_module CMCombined unchecked_repeat = Some md /\ safe_runs md outputs /\
    forall hs n, exists t trace, repeat_run hs n = Some (Returned 16384,t,trace) /\
      writes_from (repeat_machine n) trace = visit_stores (back_edges n) /\
      Forall permitted_write (writes_from (repeat_machine n) trace) /\
      get_reg S64 RDX t = 1 /\ read_at S64 (bytes t) 8192 = 1.
Proof.
  assert (Build : Amd64CompiledExamples.complete
    (compile_allocated_checks CMCombined unchecked_repeat)) by (vm_compute; exact I).
  destruct (Amd64CompiledExamples.complete_pieces _ Build) as (ps & outputs & Entry & All).
  destruct (compiled_guards _ _ _ _ (or_introl Entry) All) as (md & Final & _ & _ & Safe).
  exists ps,outputs,md. split; [exact Entry|]. split; [exact All|]. split.
  - assert (Used : repeat_code <> []).
    { intro H. assert (Start : label_pc repeat_code repeat_entry = Some 5%nat)
        by (vm_compute; reflexivity).
      rewrite H in Start. discriminate Start. }
    unfold repeat_code in Used |- *.
    exact (Amd64ProcedureAgreement.first_piece _ _ _ Entry All Used).
  - split; [exact Final|]. split; [exact Safe|]. intros hs n.
    destruct (count_down_all hs n) as
      (t & trace & Run & Seen & _ & Allowed & Ret & _ & _ & _ & _ & _ & _ & Last).
    exists t, trace. exact (conj Run (conj Seen (conj Allowed (conj Ret Last)))).
Qed.
