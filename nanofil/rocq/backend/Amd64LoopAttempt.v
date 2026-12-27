(** A [[raw-access|raw access]] may fault on its first instruction.
    The trace records only instructions that succeeded. We follow
    the machine up to the instruction it is about to execute and
    recover the preceding [[check]] even if the trace ends there.

    An arrival records the number of instructions already executed,
    the program counter and the current machine. It requires no
    step at the destination. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Machine Amd64Checks
  Amd64Flow Amd64Guarded Amd64Gimso Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopTrace Amd64LoopPredecessor Amd64LoopGuard Amd64NativePolicy.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Reaching a program counter

    Execution starts at the entry label and can cross other
    labels without consuming an instruction. Only a step that
    continues to a known successor can reach another line. *)

Inductive arrives rt (hs : nat -> nat -> havoc) entry (code : list line) s :
    nat -> nat -> machine -> Prop :=
| ArriveEntry pc :
    label_pc code entry = Some pc ->
    arrives rt hs entry code s 0 pc s
| ArriveLabel n pc u name :
    arrives rt hs entry code s n pc u ->
    nth_error code pc = Some (Label (LSym name)) ->
    arrives rt hs entry code s n (S pc) u
| ArriveNext n pc u op suffix args dst v next :
    arrives rt hs entry code s n pc u ->
    nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs n pc) (Ins op suffix args) u = Some (Continue dst,v) ->
    next_pc code pc dst = Some next ->
    arrives rt hs entry code s (S n) next v.

Lemma arrives_predecessor rt hs entry code s n pc v op suffix args :
  arrives rt hs entry code s n (S pc) v ->
  nth_error code pc = Some (Ins op suffix args) ->
  exists k u, n = S k /\ arrives rt hs entry code s k pc u /\
    procedure_step rt (hs k pc) (Ins op suffix args) u = Some (Continue None,v).
Proof.
  intros Here Line.
  inversion Here as [j Entry|k j u name Prev LabelAt|k j u f z operands dst t next Prev At Go Next]; subst.
  - exfalso. exact (no_label_inside _ entry _ _ _ _ Line Entry).
  - congruence.
  - destruct dst as [target|].
    + exfalso. exact (no_label_inside _ target _ _ _ _ Line Next).
    + injection Next as ->. rewrite At in Line. injection Line as <- <- <-.
      exists k,u. auto.
Qed.

(** We can append any observation starting at this counter
    to the execution that brought us here. In particular the
    empty observation gives a trace ending just before a fault. *)
Lemma arrival_trace rt hs entry code s n pc v :
  arrives rt hs entry code s n pc v ->
  exists tr, List.length tr = n /\ state_after s tr = v /\
    forall rest, observes rt hs code n pc v rest ->
      loop_trace rt hs entry code s (tr ++ rest).
Proof.
  intro Here. induction Here as [pc Entry|n pc u name Prev IH LabelAt
    |n pc u op suffix args dst v next Prev IH Line Step Next].
  - exists []. split; [reflexivity|]. split; [reflexivity|].
    intros rest Path. exists pc. auto.
  - destruct IH as (tr & Len & State & More).
    exists tr. split; [exact Len|]. split; [exact State|].
    intros rest Path. apply More. eapply ObserveLabel; eassumption.
  - destruct IH as (tr & Len & State & More).
    exists (tr ++ [(Z.of_nat pc,v)]). split.
    + rewrite length_app, Len. cbn. lia.
    + split.
      * clear More Len State Prev. revert s. induction tr as [|[i w] tr IH]; intro s;
          [reflexivity|apply IH].
      * intros rest Path. rewrite <- app_assoc. apply More.
        eapply ObserveNext; eassumption.
Qed.

(** Conversely every successful step in a trace starts with
    an arrival at the corresponding instruction. *)
Local Lemma observations_arrive rt hs entry code s tick pc u tr :
  observes rt hs code tick pc u tr ->
  arrives rt hs entry code s tick pc u ->
  forall n j out, nth_error tr n = Some (Z.of_nat j,out) ->
    arrives rt hs entry code s (tick+n) j (at_event u tr n).
Proof.
  intro Path. induction Path as [|tick pc u name tr Line Path IH
    |tick pc u op suffix args action v Line Step
    |tick pc u op suffix args dst v next tr Line Step Next Path IH];
    intros Here n j out Event.
  - destruct n; discriminate.
  - eapply IH; [eapply ArriveLabel; eassumption|exact Event].
  - destruct n as [|[|n]]; try discriminate.
    injection Event as Index _. apply Nat2Z.inj in Index.
    subst j. rewrite Nat.add_0_r. exact Here.
  - destruct n as [|n].
    + injection Event as Index _. apply Nat2Z.inj in Index.
      subst j. rewrite Nat.add_0_r. exact Here.
    + rewrite Nat.add_succ_r, <- Nat.add_succ_l.
      refine (IH _ n j out Event). eapply ArriveNext; eassumption.
Qed.

Theorem visit_arrives rt hs entry code s tr n pc out :
  loop_trace rt hs entry code s tr ->
  nth_error tr n = Some (Z.of_nat pc,out) ->
  arrives rt hs entry code s n pc (at_event s tr n).
Proof.
  intros (start & Entry & Path) Event.
  exact (observations_arrive _ _ _ _ _ _ _ _ _ Path (ArriveEntry _ _ _ _ _ _ Entry)
    n pc out Event).
Qed.

(** ## Recovering the guard

    Each line of a guard is an instruction. No jump can
    enter between two such lines because a jump lands after
    a label. We follow the actual predecessors in reverse,
    keeping the flag choices for this visit to the guard. *)

Lemma placed_tail code pc l body :
  placed_at code pc (l :: body) ->
  nth_error code pc = Some l /\ placed_at code (S pc) body.
Proof.
  intro Here. split.
  - specialize (Here O l eq_refl). now rewrite Nat.add_0_r in Here.
  - intros j m Line. rewrite Nat.add_succ_l, <- Nat.add_succ_r.
    exact (Here (S j) _ Line).
Qed.

Lemma arrival_instructions rt hs entry code s pc body n v :
  placed_at code pc body ->
  Forall instruction_only body -> Forall shared_line body ->
  arrives rt hs entry code s n (pc + List.length body) v ->
  exists k u, n = k + List.length body /\ arrives rt hs entry code s k pc u /\
    run_flow rt (flags_from hs k pc) body u = Some (None,v,[]).
Proof.
  intros Here Inst. revert pc Here.
  induction Inst as [|l body Insn Rest IH]; intros pc Here Shared Seen.
  - rewrite Nat.add_0_r in Seen. exists n,v.
    split; [now rewrite Nat.add_0_r|]. exact (conj Seen eq_refl).
  - apply Forall_cons_iff in Shared as [Shared More].
    destruct (placed_tail _ _ _ _ Here) as [Line Suffix].
    cbn [List.length] in Seen. rewrite Nat.add_succ_r, <- Nat.add_succ_l in Seen.
    destruct (IH _ Suffix More Seen) as (k & w & Count & At & Flow).
    destruct l as [| |op suffix args|]; try contradiction.
    destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ At Line)
      as (j & u & -> & Prior & Step).
    exists j,u. split; [cbn; lia|]. split; [exact Prior|].
    rewrite Shared in Step. unfold run_flow. cbn [forward flags_from].
    destruct (flow_step rt (hs j pc) (Ins op suffix args) u) as [[[dst t] [|c calls]]|];
      try discriminate.
    injection Step as -> ->. now rewrite record_empty.
Qed.

Theorem arrival_guard rt hs entry code s pc cx side size rights al n v :
  let prefix := guard_lines cx side size rights al in
  let k := guard_start n prefix in
  placed_at code pc prefix ->
  arrives rt hs entry code s n (pc + List.length prefix) v ->
  List.length prefix <= n /\ exists u,
    arrives rt hs entry code s k pc u /\
    run_flow rt (flags_from hs k pc) prefix u = Some (None,v,[]).
Proof.
  intros prefix k Here Seen.
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Here
    (guard_instructions _ _ _ _ _) (shared_guard _ _ _ _ _) Seen)
    as (j & u & Count & At & Flow).
  assert (Index : k = j) by (unfold k, guard_start; lia).
  rewrite Index. split; [lia|]. now exists u.
Qed.

(** No correspondence with the IR is needed to recover the
    native tests. Their success requires the bytes of the
    header that they read to be mapped. It imposes no such
    condition on the payload. *)
Theorem arrival_native rt hs entry code s pc cx side size rights al n v :
  let prefix := guard_lines cx side size rights al in
  supported_check size al ->
  placed_at code pc prefix ->
  arrives rt hs entry code s n (pc + List.length prefix) v ->
  native_policy v side size rights al.
Proof.
  intros prefix Span Here Seen.
  destruct (arrival_guard _ _ _ _ _ _ _ _ _ _ _ _ _ Here Seen)
    as (_ & u & At & Flow).
  destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Span Flow)
    as (_ & _ & _ & Policy). exact Policy.
Qed.

(** The correspondence at the start of this check relates its
    result to the IR. It gives the permission for the operand
    even if no instruction of the raw sequence succeeds. *)
Theorem arrival_authorized rt hs entry code s pc cx side size rights al n v
    raw failure m a base c x need :
  let prefix := guard_lines cx side size rights al in
  let k := guard_start n prefix in
  placed_at code pc prefix ->
  arrives rt hs entry code s n (pc + List.length prefix) v ->
  (forall u, arrives rt hs entry code s k pc u ->
    guarded rt (flags_from hs k pc) u prefix raw failure m a base c size rights al x need) ->
  get_reg S64 RAX v = a /\ get_reg S64 RCX v = base /\
  access_res m a c size rights al = Some ok /\ authorized m c x need v.
Proof.
  intros prefix k Here Seen Guard.
  destruct (arrival_guard _ _ _ _ _ _ _ _ _ _ _ _ _ Here Seen)
    as (_ & u & At & Flow).
  exact (proj2 (fallthrough_authorized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Guard u At) Flow)).
Qed.
