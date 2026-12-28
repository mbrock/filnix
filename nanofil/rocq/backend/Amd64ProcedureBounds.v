(** We run the emitted [read_back] procedure from its entry
    label for every 64-bit argument and every choice of
    undefined flags. The [[lower]] bound stays fixed while
    the argument ranges over the whole address space.

    The first load reads at the argument plus eight. Some
    unaligned arguments let that load succeed. The second
    load can succeed only when the argument names the first
    byte of the object. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address to report

    The first comparison uses the address after adding eight.
    A carry produces an address below the object. If this
    check succeeds but the second one fails, the reporter
    sees the original argument instead. *)

Definition denied_pointer p :=
  if (8184 <=? p) && (p <? 8192) then p else wrap S64 (p + 8).

Definition denied_loads p :=
  if (8184 <=? p) && (p <? 8192) then [p + 8] else [].

Lemma first_address_invalid p :
  0 <= p < size_modulus S64 -> p <> 8192 ->
  (8184 <=? p) && (p <? 8192) = false ->
  wrap S64 (p + 8) < 8192 \/ 8200 < wrap S64 (p + 8).
Proof.
  intros Word Different Outside.
  assert (Large : 8208 < size_modulus S64) by reflexivity.
  destruct (Z_lt_ge_dec (p + 8) (size_modulus S64)) as [Below|Carry].
  - unfold wrap. rewrite Z.mod_small by lia.
    rewrite andb_false_iff, Z.leb_gt, Z.ltb_ge in Outside. lia.
  - left. unfold wrap.
    rewrite <- (Z.mod_unique (p + 8) _ 1 (p + 8 - size_modulus S64))
      by (try left; lia).
    lia.
Qed.

Lemma read_back_invalid p :
  0 <= p < size_modulus S64 -> p <> 8192 ->
  denied_pointer p < 8192 \/ 8200 < denied_pointer p.
Proof.
  intros Word Different. unfold denied_pointer.
  destruct ((8184 <=? p) && (p <? 8192)) eqn:First.
  - apply andb_true_iff in First. left. apply Z.ltb_lt. exact (proj2 First).
  - exact (first_address_invalid _ Word Different First).
Qed.

(** ## Following the first check

    We split the execution at the instructions that compute
    with the argument. Each intervening segment must complete
    without reading through RAX. The destination of a branch
    determines which instructions the next segment skips. *)

Local Definition report_with (arg : machine -> Z) s bad (result : procedure_result) :=
  match result with
  | Some (AccessFailure,t,trace) =>
      read_back_loads s trace = [] /\
      arg t = bad /\ get_reg S64 RSI t = 8192 /\ get_reg S64 RDX t = 12352 /\
      get_reg S64 RBP t = 4096 /\ get_reg S64 RSP t = 4032 /\
      read_at S64 (bytes t) 6160 = 4040 /\ read_at S64 (bytes t) 4040 = 4624 /\
      read_at S64 (bytes t) 4048 = 12288 /\ read_at S64 (bytes t) 4056 = 8192
  | _ => False
  end.

Local Definition report := report_with (get_reg S64 RDI).

Local Lemma raw_report s q result :
  0 <= q < size_modulus S64 ->
  report_with (fun t => regs t RDI) s q result -> report s q result.
Proof.
  intro Range. destruct result as [[[why t] trace]|]; [|exact (fun H => H)].
  destruct why; try exact (fun H => H).
  intros [Loads [Arg Rest]]. split; [exact Loads|]. split; [|exact Rest].
  unfold get_reg. rewrite Arg. exact (wrap_small _ _ Range).
Qed.

Local Definition no_load l :=
  match l with
  | Ins "mov" (Some "q") [OMem (LInt 0) "rax"; OReg _] => false
  | _ => true
  end.

Local Fixpoint from_line (hs : nat -> havoc) (i : nat) : nat -> havoc :=
  match i with O => hs | S j => fun k => from_line hs j (S k) end.

Local Lemma tail_line (ls : list line) i l :
  nth_error ls i = Some l -> skipn i ls = l :: skipn (S i) ls.
Proof.
  revert ls. induction i as [|i IH]; intros [|a ls]; try discriminate.
  - intro E. injection E as ->. reflexivity.
  - apply IH.
Qed.

Local Definition tail_run (hs : nat -> havoc) (i : nat) target s :=
  run_from read_back_linkage (from_line hs i)
    (skipn i read_back_code) (Z.of_nat i) target s.

Local Definition advance_one hs (i : nat) target s :=
  match nth_error read_back_code i with
  | None => None
  | Some l =>
      match target with
      | Some label => Some (seek label l, s)
      | None =>
          match procedure_step read_back_linkage (from_line hs i O) l s with
          | Some (Continue dst,t) =>
              if no_load l then Some (dst,t) else None
          | _ => None
          end
      end
  end.

Local Opaque read_back_code.
Local Lemma advance_one_ok hs i target s dst t bad :
  advance_one hs i target s = Some (dst,t) ->
  report t bad (tail_run hs (S i) dst t) ->
  report s bad (tail_run hs i target s).
Proof.
  unfold advance_one, tail_run.
  destruct (nth_error read_back_code i) as [l|] eqn:At; [|intro H; discriminate H].
  rewrite (tail_line _ _ _ At), Nat2Z.inj_succ.
  cbn [run_from]. destruct target as [label|].
  - intro Step. injection Step as <- <-. exact (fun H => H).
  - destruct l as [[|label]|m|op suffix args|d]; try (intro H; discriminate H).
    + intro Step. injection Step as <- <-. exact (fun H => H).
    + destruct (procedure_step _ _ _ _) as [[[next|exit] u]|]; try (intro H; discriminate H).
      destruct (no_load (Ins op suffix args)) eqn:No; [|intro H; discriminate H].
      intro Step. injection Step as -> ->.
      cbn [from_line]. unfold Z.succ. cbn [Amd64Procedure.record_instruction].
      destruct (run_from _ _ _ _ _ _) as [[[why final] trace]|]; [|exact (fun H => H)].
      destruct why; try exact (fun H => H). cbn [report report_with read_back_loads].
      rewrite Nat2Z.id, At.
      unfold no_load in No. repeat match type of No with
      | context [match ?x with _ => _ end] => destruct x; try discriminate No
      end; exact (fun H => H).
Qed.

(** A segment counts lines in the emitted piece, including
    skipped lines. Each step uses the flag choices for its
    own line. The proof transfers the reporter's postcondition
    from the end of the segment to its beginning. *)
Local Fixpoint segment hs n i target s :=
  match n with
  | O => Some (target,s)
  | S k =>
      match advance_one hs i target s with
      | Some (dst,t) => segment hs k (S i) dst t
      | None => None
      end
  end.

Local Lemma through hs n i target s dst t bad :
  segment hs n i target s = Some (dst,t) ->
  report t bad (tail_run hs (n+i)%nat dst t) ->
  report s bad (tail_run hs i target s).
Proof.
  revert i target s. induction n as [|n IH]; intros i target s H.
  - injection H as -> ->. exact (fun G => G).
  - cbn [segment] in H.
    destruct (advance_one hs i target s) as [[d u]|] eqn:Step; [|discriminate H].
    rewrite Nat.add_succ_l, <- Nat.add_succ_r.
    intro Rest. exact (advance_one_ok _ _ _ _ _ _ _ Step (IH _ _ _ H Rest)).
Qed.

Local Definition after hs n i target s :=
  match segment hs n i target s with Some (_,t) => t | None => s end.

Local Definition arrives hs n i target s dst :=
  match segment hs n i target s with Some (d,_) => d = dst | None => False end.

Local Lemma arrive hs n i target s dst bad :
  arrives hs n i target s dst ->
  report (after hs n i target s) bad (tail_run hs (n+i)%nat dst (after hs n i target s)) ->
  report s bad (tail_run hs i target s).
Proof.
  unfold arrives, after. destruct (segment hs n i target s) as [[d u]|] eqn:Step.
  - intros <-. exact (through _ _ _ _ _ _ _ _ Step).
  - intro H. contradiction.
Qed.

(** ## Computing with the argument

    The machine wraps every register read and write. Once we
    know that a value fits in the register, we can keep that
    value unchanged across moves. The addition in the [lea]
    instruction still wraps. *)

Local Definition raw_reg r v s :=
  mkMachineState (fun x => if gpr_eqb x r then v else regs s x)
    (flags s) (bytes s) (mapped s) (x87 s) (xmm_bits s).

Local Lemma write_raw r v s :
  0 <= v < size_modulus S64 -> set_reg S64 r v s = raw_reg r v s.
Proof. intro H. unfold set_reg, raw_reg. cbn [merge_reg]. now rewrite wrap_small. Qed.

Local Definition failure := Some ".Lread_back..fail.8.0.1".
Local Definition start := Some read_back_entry.

Local Lemma move_arg hs s p :
  regs s RDX = p -> 0 <= p < size_modulus S64 ->
  advance_one hs 11 None s = Some (None,raw_reg R10 p s).
Proof.
  intros Reg Word. unfold advance_one.
  assert (Line : nth_error read_back_code 11 =
    Some (ins "mov" "q" [reg "rdx";reg "r10"])) by (vm_compute; reflexivity).
  rewrite Line.
  change (Some ((None : option string),set_reg S64 R10 (get_reg S64 RDX s) s)
    = Some (None,raw_reg R10 p s)).
  unfold get_reg. now rewrite Reg, wrap_small, write_raw.
Qed.

Local Lemma address_arg hs s p q :
  regs s R10 = p -> 0 <= p < size_modulus S64 -> q = wrap S64 (p+8) ->
  advance_one hs 14 None s = Some (None,raw_reg RAX q s).
Proof.
  intros Reg Word ->. unfold advance_one.
  assert (Line : nth_error read_back_code 14 =
    Some (ins "lea" "q" [mem 8 "r10";reg "rax"])) by (vm_compute; reflexivity).
  rewrite Line.
  change (Some ((None : option string),set_reg S64 RAX (wrap S64 (get_reg S64 R10 s + 8)) s)
    = Some (None,raw_reg RAX (wrap S64 (p+8)) s)).
  unfold get_reg. rewrite Reg, (wrap_small _ _ Word), write_raw by apply wrap_range.
  reflexivity.
Qed.

Local Lemma move_bad hs s q :
  regs s RAX = q -> 0 <= q < size_modulus S64 ->
  advance_one hs 49 None s = Some (None,raw_reg RDI q s).
Proof.
  intros Reg Word. unfold advance_one.
  assert (Line : nth_error read_back_code 49 =
    Some (ins "mov" "q" [reg "rax";reg "rdi"])) by (vm_compute; reflexivity).
  rewrite Line.
  change (Some ((None : option string),set_reg S64 RDI (get_reg S64 RAX s) s)
    = Some (None,raw_reg RDI q s)).
  unfold get_reg. now rewrite Reg, wrap_small, write_raw.
Qed.

Local Definition compared hs i q n s :=
  set_flags (from_line hs i O) (binary_flags BCmp S64 q n) s.

Local Lemma compare_low hs s q :
  regs s RAX = q -> regs s RCX = 8192 -> 0 <= q < size_modulus S64 ->
  segment hs 2 18 None s =
    Some ((if q <? 8192 then failure else None), compared hs 18 q 8192 s).
Proof.
  intros Reg Base Word. cbn [segment]. unfold advance_one.
  assert (Cmp : nth_error read_back_code 18 =
    Some (ins "cmp" "q" [reg "rcx";reg "rax"])) by (vm_compute; reflexivity).
  assert (Jump : nth_error read_back_code 19 =
    Some (ins0 "jb" [sym ".Lread_back..fail.8.0.1"])) by (vm_compute; reflexivity).
  rewrite Cmp, Jump.
  change (Some ((if get_reg S64 RAX s <? get_reg S64 RCX s then failure else None),
    compared hs 18 (get_reg S64 RAX s) (get_reg S64 RCX s) s) =
    Some ((if q <? 8192 then failure else None), compared hs 18 q 8192 s)).
  unfold get_reg. rewrite Reg, Base, (wrap_small _ _ Word). reflexivity.
Qed.

Local Lemma compare_high hs s q :
  regs s RAX = q -> regs s RDX = 8200 -> 0 <= q < size_modulus S64 ->
  segment hs 2 23 None s =
    Some ((if negb (q <=? 8200) then failure else None), compared hs 23 q 8200 s).
Proof.
  intros Reg Top Word. cbn [segment]. unfold advance_one.
  assert (Cmp : nth_error read_back_code 23 =
    Some (ins "cmp" "q" [reg "rdx";reg "rax"])) by (vm_compute; reflexivity).
  assert (Jump : nth_error read_back_code 24 =
    Some (ins0 "ja" [sym ".Lread_back..fail.8.0.1"])) by (vm_compute; reflexivity).
  rewrite Cmp, Jump.
  set (x := get_reg S64 RAX s). set (y := get_reg S64 RDX s).
  change (Some ((if negb ((x <? y) || (wrap S64 (x - y) =? 0)) then failure else None),
    compared hs 23 x y s) =
    Some ((if negb (q <=? 8200) then failure else None), compared hs 23 q 8200 s)).
  rewrite Amd64Checks.unsigned_above by apply wrap_range.
  unfold x, y, get_reg. rewrite Reg, Top, (wrap_small _ _ Word). reflexivity.
Qed.

(** ## The two ways to reject the first address

    Below the lower bound the processor jumps directly to
    the failure block. Above the last possible start address
    it jumps after reading the upper bound. Both jumps leave
    the address intact for the reporter. *)

Local Definition incoming hs p :=
  after hs 11 0 start (read_back_machine p 2048).
Local Definition before_add hs p :=
  after hs 2 12 None (raw_reg R10 p (incoming hs p)).
Local Definition before_low hs p q :=
  after hs 3 15 None (raw_reg RAX q (before_add hs p)).
Local Definition after_low hs p q :=
  compared hs 18 q 8192 (before_low hs p q).
Local Definition before_high hs p q :=
  after hs 3 20 None (after_low hs p q).
Local Definition after_high hs p q :=
  compared hs 23 q 8200 (before_high hs p q).

Local Lemma entry_check hs p q :
  0 <= p < size_modulus S64 -> q = wrap S64 (p+8) ->
  report (after_low hs p q) q
    (tail_run hs 20 (if q <? 8192 then failure else None) (after_low hs p q)) ->
  reports_address hs p q [].
Proof.
  intros Word Address Rest.
  change (report (read_back_machine p 2048) q
    (tail_run hs 0 start (read_back_machine p 2048))).
  apply (arrive hs 11 0 start _ None); [vm_compute; reflexivity|].
  fold (incoming hs p).
  eapply advance_one_ok; [apply (move_arg hs _ p); [vm_compute; reflexivity|exact Word]|].
  apply (arrive hs 2 12 None _ None); [vm_compute; reflexivity|].
  fold (before_add hs p).
  eapply advance_one_ok.
  { apply (address_arg hs _ p q); [vm_compute; reflexivity|exact Word|exact Address]. }
  apply (arrive hs 3 15 None _ None); [vm_compute; reflexivity|].
  fold (before_low hs p q).
  assert (Range : 0 <= q < size_modulus S64) by (rewrite Address; apply wrap_range).
  eapply (through hs 2 18).
  { apply (compare_low hs _ q); [vm_compute; reflexivity|vm_compute; reflexivity|exact Range]. }
  exact Rest.
Qed.

Local Lemma lower_failure hs p q :
  0 <= q < size_modulus S64 ->
  report (after_low hs p q) q (tail_run hs 20 failure (after_low hs p q)).
Proof.
  intro Range.
  apply (arrive hs 29 20 failure _ None); [vm_compute; reflexivity|].
  eapply advance_one_ok; [apply (move_bad hs _ q); [vm_compute; reflexivity|exact Range]|].
  apply raw_report; [exact Range|]. vm_compute. repeat split.
Qed.

Local Lemma upper_failure hs p q :
  0 <= q < size_modulus S64 -> 8200 < q ->
  report (after_low hs p q) q (tail_run hs 20 None (after_low hs p q)).
Proof.
  intros Range Above.
  apply (arrive hs 3 20 None _ None); [vm_compute; reflexivity|].
  fold (before_high hs p q).
  eapply (through hs 2 23).
  { apply (compare_high hs _ q); [vm_compute; reflexivity|vm_compute; reflexivity|exact Range]. }
  rewrite (proj2 (Z.leb_gt _ _) Above). fold (after_high hs p q).
  apply (arrive hs 24 25 failure _ None); [vm_compute; reflexivity|].
  eapply advance_one_ok; [apply (move_bad hs _ q); [vm_compute; reflexivity|exact Range]|].
  apply raw_report; [exact Range|]. vm_compute. repeat split.
Qed.

Lemma first_read_denied hs p :
  0 <= p < size_modulus S64 ->
  wrap S64 (p+8) < 8192 \/ 8200 < wrap S64 (p+8) ->
  reports_address hs p (wrap S64 (p+8)) [].
Proof.
  intros Word Outside. apply entry_check; [exact Word|reflexivity|].
  destruct (wrap S64 (p+8) <? 8192) eqn:Low.
  - apply lower_failure, wrap_range.
  - apply upper_failure; [apply wrap_range|]. apply Z.ltb_ge in Low. lia.
Qed.

(** The argument can lie in the last eight bytes of the
    header. Each such address permits one machine load,
    even if it straddles the two payload words. *)
Lemma second_read_denied hs p :
  8184 <= p < 8192 -> reports_address hs p p [p+8].
Proof.
  intro Range.
  assert (Cases : p = 8184 \/ p = 8185 \/ p = 8186 \/ p = 8187 \/
                  p = 8188 \/ p = 8189 \/ p = 8190 \/ p = 8191) by lia.
  destruct Cases as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; repeat split.
Qed.

Theorem read_back_denied hs p :
  0 <= p < size_modulus S64 -> p <> 8192 ->
  reports_address hs p (denied_pointer p) (denied_loads p).
Proof.
  intros Word Different. unfold denied_pointer, denied_loads.
  destruct ((8184 <=? p) && (p <? 8192)) eqn:First.
  - apply second_read_denied. now rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in First.
  - exact (first_read_denied _ _ Word (first_address_invalid _ Word Different First)).
Qed.

(** ## Every caller address

    The trace records each payload load that actually ran.
    Each load reads eight bytes inside the object. Only the
    first address of the object permits both loads. *)

Local Lemma denied_trace p :
  Forall (fun a => 8192 <= a /\ a + 8 <= 8208) (denied_loads p).
Proof.
  unfold denied_loads. destruct ((8184 <=? p) && (p <? 8192)) eqn:First.
  - rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in First.
    constructor; [lia|constructor].
  - constructor.
Qed.

Theorem read_back_native hs p :
  0 <= p < size_modulus S64 ->
  exists why t trace,
    let loads := read_back_loads (read_back_machine p 2048) trace in
    run_read_back hs p 2048 = Some (why,t,trace) /\
    Forall (fun a => 8192 <= a /\ a + 8 <= 8208) loads /\
    if p =? 8192 then
      why = Returned 16384 /\ loads = [8200;8192] /\
      get_reg S64 RAX t = 0 /\ get_reg S64 RDX t = 37
    else
      why = AccessFailure /\ loads = denied_loads p /\
      get_reg S64 RDI t = denied_pointer p /\
      get_reg S64 RSI t = 8192 /\ get_reg S64 RDX t = 12352.
Proof.
  intro Word. destruct (p =? 8192) eqn:At.
  - apply Z.eqb_eq in At. subst p. pose proof (read_back_returns hs) as ReturnedWord.
    destruct (run_read_back hs 8192 2048) as [[[why t] trace]|] eqn:Run; [|contradiction].
    destruct why as [addr| |]; try contradiction.
    destruct ReturnedWord as (Loads & -> & _ & _ & _ & Value & Zero & _).
    exists (Returned 16384), t, trace. split; [reflexivity|].
    rewrite Loads. split; [repeat constructor; lia|]. now repeat split.
  - apply Z.eqb_neq in At. pose proof (read_back_denied hs p Word At) as Denied.
    unfold reports_address in Denied.
    destruct (run_read_back hs p 2048) as [[[why t] trace]|] eqn:Run; [|contradiction].
    destruct why; try contradiction.
    destruct Denied as (Loads & Bad & Base & Origin & _).
    exists AccessFailure, t, trace. split; [reflexivity|].
    rewrite Loads. split; [apply denied_trace|]. now repeat split.
Qed.

Corollary read_back_bounds hs p exit t trace :
  0 <= p < size_modulus S64 ->
  run_read_back hs p 2048 = Some (exit,t,trace) ->
  Forall (fun a => 8192 <= a /\ a + 8 <= 8208)
    (read_back_loads (read_back_machine p 2048) trace).
Proof.
  intros Word Run.
  destruct (read_back_native hs p Word) as (why & u & events & Done & Safe & _).
  rewrite Run in Done. injection Done as _ _ ->. exact Safe.
Qed.
