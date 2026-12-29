(** The adapter stores the parts of the hidden pointer that do not
    fit in registers. Its address and [[lower]] coincide, so each
    store copies R12 through RAX. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64AuditTransfer Amd64File Located Gimso SelectRep SelectFile
  SelectMoves SelectSpill SelectOutgoing SelectStubReload SelectRootedReload SelectSnapshotLayout SelectSnapshotLoad.
From Backend Require SelectRuntime SelectTrace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Fixpoint copies count d := match count with
  | O => []
  | S n => ins "mov" "q" [reg "r12";reg "rax"] :: ins "mov" "q" [reg "rax";mem d "rsp"] :: copies n (d+8)
  end.

Fixpoint written count d u := match count with
  | O => bare u
  | S n => let b := get_reg S64 R12 u in
      written n (d+8) (set_bytes (write_at S64 (bytes u) (stack u+d) b) (set_reg S64 RAX b (bare u)))
  end.

Definition reserved k u := if pop k >? 0 then set_reg S64 RSP (wrap S64 (stack u - pop k)) (bare u) else bare u.
Definition stacked k u := written (spills k) 0 (reserved k u).

Lemma written_bare count d u : written count d (bare u) = written count d u.
Proof. destruct count; reflexivity. Qed.

Section Stack.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Context (w : SelectRuntime.world) (md : Syntax.module).
Hypothesis Ready : SelectRuntime.ready w md c.
Let s := call_machine c.

Lemma write count d u : backed c u -> 0 <= d -> d + 8*Z.of_nat count <= 16 ->
  limit s - stack_slack <= stack u -> stack u + d + 8*Z.of_nat count <= stack s ->
  trace a c lo l (copies count d) u (fun t => bare t = written count d u /\ mapped t = mapped u /\ kept_regs u t [RAX] /\
    (forall p, p < stack u+d \/ stack u+d+8*Z.of_nat count <= p -> bytes t p = bytes u p) /\
    stack_values t (stack u+d) (repeat (get_reg S64 R12 u) count)).
Proof.
  revert d u. induction count as [|count IH]; intros d u Map Low End Floor Top.
  - cbn [trace copies stack_values repeat]. repeat split; auto.
  - set (b := get_reg S64 R12 u). set (p := stack u+d). set (v := set_reg S64 RAX b u).
    set (t := set_bytes (write_at S64 (bytes u) p b) v).
    assert (Move : moves a c lo l u [ins "mov" "q" [reg "r12";reg "rax"]] v).
    { eapply decoded_move with (i:=IMov S64 (SReg R12) RAX); [auto|reflexivity|intros; discriminate|reflexivity]. }
    assert (SP : stack v = stack u) by reflexivity. pose proof (get_reg_range S64 RSP u) as Range. fold (stack u) in Range.
    pose proof (write_argument a c lo l v d ltac:(unfold stack_slack; lia) ltac:(lia) ltac:(fold s; lia) ltac:(fold s; lia)
      (SelectTrace.stack_word w md c v (stack v+d) Ready Map ltac:(fold s; lia) ltac:(fold s; lia))) as Store.
    assert (Word : get_reg S64 RAX v = b) by (unfold v; rewrite get_set_reg_same,wrap_small by (try reflexivity; apply get_reg_range); reflexivity).
    rewrite Word in Store. cbn [copies]. refine (trace_prefix a c lo l _ _ _ _ _ Move (trace_prefix a c lo l _ _ t (copies count (d+8)) _ Store _)).
    assert (At : stack t = stack u) by reflexivity.
    pose proof (IH (d+8) t Map ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Rest.
    rewrite <- (app_nil_r (copies count (d+8))). eapply trace_app; [exact Rest|].
    intros out (Image & Mapped & Reg & Bytes & Words). cbn [trace]. split.
    { rewrite Image. change (written count (d+8) t = written count (d+8) (bare t)). now rewrite written_bare. }
    split; [exact Mapped|]. split.
    + intros r Away. rewrite Reg by exact Away. change (get_reg S64 r v = get_reg S64 r u).
      apply get_set_reg_other. intro Eq. apply Away. now left.
    + rewrite At in Bytes,Words. split.
      * intros q Away. rewrite Bytes by lia. unfold t,p. cbn [set_bytes bytes write_at]. apply write_bytes_outside. cbn; lia.
      * split.
        -- transitivity (read_at S64 (bytes t) p).
           ++ apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Bytes. lia.
           ++ unfold t. cbn [set_bytes bytes]. rewrite read_write_at_same. apply wrap_small. apply get_reg_range.
        -- rewrite Z.add_assoc in Words. exact Words.
Qed.

Lemma stack_pair k u : (k <= 4)%nat -> backed c u -> 16 <= stack u <= stack s ->
  limit s - stack_slack <= stack u - 16 ->
  trace a c lo l (reserve_stack (pop k) ++ stores k) u (fun t =>
    bare t = stacked k u /\ stack t = stack u - pop k /\ mapped t = mapped u /\ kept_regs u t [RSP;RAX] /\
    (forall p, p < stack t \/ stack u <= p -> bytes t p = bytes u p) /\
    stack_values t (stack t) (repeat (get_reg S64 R12 u) (spills k))).
Proof.
  intros Fit Map Range Floor.
  assert (Shape : stores k = copies (spills k) 0 /\ 8*Z.of_nat (spills k) <= pop k <= 16).
  { destruct k as [|[|[|[|[|k]]]]]; try lia; split; try reflexivity; cbn; lia. }
  destruct Shape as [-> Size]. rewrite <- (app_nil_r (copies _ _)).
  assert (Reserve : trace a c lo l (reserve_stack (pop k)) u (fun v => bare v = reserved k u /\
    stack v = stack u - pop k /\ bytes v = bytes u /\ mapped v = mapped u /\ xmm_bits v = xmm_bits u /\ kept_regs u v [RSP])).
  { pose proof (reserve_packet a c lo l u (pop k) ltac:(unfold stack_slack; lia) ltac:(lia)) as Run.
    unfold reserved,pop in *. destruct (Nat.eqb (spills k) 0); [split; [reflexivity|exact Run]|].
    destruct Run as [Permit Step]. split; [exact Permit|]. intros h pc. destruct (Step h pc) as (v & Go & Rest).
    exists v. split; [exact Go|]. split; [|exact Rest]. injection Go as <-. reflexivity. }
  eapply trace_app; [exact Reserve|]. intros v (Exact & SP & B & M & _ & Reg).
  eapply trace_app; [apply write; [unfold backed; now rewrite M|lia|lia|lia|lia]|].
  intros t (Image & Pages & Keep & Same & Words). cbn [trace]. split.
  { unfold stacked. now rewrite <- Exact,written_bare. }
  assert (Pos : stack t = stack v) by (apply Keep; cbn; intuition discriminate).
  split; [lia|]. split; [congruence|]. split.
  - intros r Away. rewrite Keep,Reg by (cbn in *; tauto). reflexivity.
  - split; [intros p Away; rewrite Same,B by lia; reflexivity|]. rewrite Pos. rewrite Z.add_0_r,Reg in Words by (cbn; intuition discriminate). exact Words.
Qed.
End Stack.
