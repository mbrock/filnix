(** A completed procedure run records its final machine in
    the trace. To apply a check at the return instruction,
    we also need the machine just before that instruction.

    We recover the last arrival and the actual step that
    stopped the runner. The length of the preceding trace
    tells us which choices of undefined flags it used. *)

From Stdlib Require Import List ZArith Lia.
From Backend Require Import Asm Amd64Labels Amd64Word Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The last instruction

    We start from an arbitrary arrival so we can follow
    a back edge. Crossing a label leaves the instruction
    count unchanged. *)

Local Lemma run_at_last fuel rt hs entry code s tick pc u why t trace :
  arrives rt hs entry code s tick pc u ->
  run_at fuel rt hs code tick pc u = Some (why,t,trace) ->
  exists prefix last v op suffix args,
    trace = prefix ++ [(Z.of_nat last,t)] /\
    arrives rt hs entry code s (tick + List.length prefix) last v /\
    nth_error code last = Some (Ins op suffix args) /\
    procedure_step rt (hs (tick + List.length prefix) last) (Ins op suffix args) v =
      Some (Stop why,t).
Proof.
  revert tick pc u trace. induction fuel as [|fuel IH]; [intros; discriminate|].
  intros tick pc u trace Seen. cbn [run_at].
  destruct (nth_error code pc) as [l|] eqn:At; [|discriminate].
  destruct l as [[|name]|fixed|op suffix args|dir]; try discriminate.
  - exact (IH _ _ _ _ (ArriveLabel _ _ _ _ _ _ _ _ _ Seen At)).
  - destruct (procedure_step rt _ _ _) as [[[dst|exit] v]|] eqn:Step; [| |discriminate].
    + destruct (next_pc code pc dst) as [next|] eqn:Next; [|discriminate].
      destruct (run_at _ _ _ _ _ _ _) as [[[reason final] tail]|] eqn:More; [|discriminate].
      intro Run. injection Run as -> -> <-.
      pose proof (ArriveNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seen At Step Next) as After.
      destruct (IH _ _ _ _ After More) as (prefix & last & w & op' & z & os & -> & End & Line & StopAt).
      exists ((Z.of_nat pc,v) :: prefix),last,w,op',z,os.
      cbn [List.length]. rewrite Nat.add_succ_r. exact (conj eq_refl (conj End (conj Line StopAt))).
    + intro Run. injection Run as -> -> <-.
      exists [],pc,u,op,suffix,args. cbn [List.length]. rewrite Nat.add_0_r.
      exact (conj eq_refl (conj Seen (conj At Step))).
Qed.

Theorem run_loop_last fuel rt hs entry code s why t trace :
  run_loop fuel rt hs entry code s = Some (why,t,trace) ->
  exists prefix pc v op suffix args,
    trace = prefix ++ [(Z.of_nat pc,t)] /\
    arrives rt hs entry code s (List.length prefix) pc v /\
    nth_error code pc = Some (Ins op suffix args) /\
    procedure_step rt (hs (List.length prefix) pc) (Ins op suffix args) v =
      Some (Stop why,t).
Proof.
  unfold run_loop. destruct (unique_labels code); [|discriminate].
  destruct (label_pc code entry) as [start|] eqn:Entry; [|discriminate].
  exact (run_at_last _ _ _ _ _ _ _ _ _ _ _ _ (ArriveEntry _ _ _ _ _ _ Entry)).
Qed.

(** In the forward runner the flag choices depend only on
    the line number. Its simulation by the loop runner
    gives the same last arrival when labels are unique. *)

Corollary run_procedure_last rt hs entry code s why t trace :
  unique_labels code = true ->
  run_procedure rt hs entry code s = Some (why,t,trace) ->
  exists prefix pc v op suffix args,
    trace = prefix ++ [(Z.of_nat pc,t)] /\
    arrives rt (fun _ => hs) entry code s (List.length prefix) pc v /\
    nth_error code pc = Some (Ins op suffix args) /\
    procedure_step rt (hs pc) (Ins op suffix args) v = Some (Stop why,t).
Proof.
  intros Unique Run.
  exact (run_loop_last _ _ _ _ _ _ _ _ _
    (forward_loop _ _ _ _ _ _ _ _ _ Unique (Nat.le_refl _) Run)).
Qed.
