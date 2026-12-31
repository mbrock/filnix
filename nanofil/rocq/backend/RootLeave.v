(** A private return restores the adapter's [[frame]] before the public
    caller can resume. The driver must run the result loads and the
    epilogue without stopping at an intermediate cut. *)
From Stdlib Require Import String List.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Plan Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler
  Amd64Compiled Amd64LoopGuard Located Gimso SelectTerms SelectInv SelectDriver SelectRouting SelectCopy.
From Backend Require PacketRoot RootKind RootCut RootPosition RootReturn ProviderDelivery Ledger
  BufferEntry OpenLocated SelectFamilies.
Import ListNotations.
Local Open Scope list_scope.

(** No instruction in this return sequence calls a function. The
    machine therefore has no return address inside the sequence. *)
Lemma uninterrupted md os x j : let rc := context x in
  RootReturn.checked x j -> emitted x = RootReturn.loads rc (fn_ret (fn x)) j ++
    rframe_pop rc ++ rsuccess rc Registers -> resumes os md x = [] /\ emitted x <> [].
Proof.
  intros rc Input Code. unfold resumes. rewrite Code. unfold RootReturn.checked in Input.
  destruct (fn_ret (fn x)) as [k| | |]; try contradiction;
    [destruct k|]; destruct j; try contradiction.
  all: lazymatch goal with
  | |- context [RootReturn.loads _ RVoid JRetVoid] =>
      cbn [RootReturn.loads app]; split; [apply SelectFamilies.exit_lines|intro Bad; apply app_eq_nil in Bad as [_ Bad]; discriminate]
  | |- context [RootReturn.loads _ (RClass P) (JRet ?src)] =>
      exact (SelectFamilies.pointer_lines md os rc src _ (SelectFamilies.exit_lines md os rc) (start os x))
  | |- context [RootReturn.loads _ (RClass ?k) (JRet ?src)] =>
      destruct (SelectFamilies.return_move md os rc src k "d"%string _ eq_refl) as (op & Move & Local);
      cbn [RootReturn.loads rret_value]; rewrite Move; cbn [app numbered]; rewrite Local;
      split; [apply (SelectFamilies.exit_lines md os rc (S (start os x)))|discriminate]
  end.
Qed.

(** The same private call that supplies the stack words at the cut
    supplies the return address for the adapter. *)
Theorem leave E w md os rt (a : addresses rt (output_lines os)) (mode : routing a) ge rep c x st b j m fuel u allow_locals sites
    (test : PacketRoot.adapter c = true) :
  let l := at_inst (fn x) st [] [] b [] j m fuel in let pc := start os x in let rc := context x in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) -> fn x = call_function c ->
  RootReturn.checked x j -> emitted x = RootReturn.loads rc (fn_ret (fn x)) j ++ rframe_pop rc ++ rsuccess rc Registers ->
  placed_at (output_lines os) pc (emitted x) -> stays_on mode (emitted x) ->
  RootCut.adapter_cut E w md os a ge c test allow_locals sites [] l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md) (cuts os md) rep c false l pc u.
Proof.
  intros l pc rc Pieces X Fn Input Code Here Local (inner & State & Actual & Account).
  destruct (uninterrupted md os x j Input Code) as [Empty Nonempty].
  refine (RootPosition.leave E md os a mode ge c _ rep _ pc l u Nonempty Here Local
    (SelectFamilies.straight md os Pieces x _ X eq_refl Empty) _).
  rewrite Code. exact (RootReturn.boundary E w md os rt a mode ge rep c inner x st b j m fuel u
    allow_locals sites test Pieces X Fn Input State Actual Account).
Qed.
