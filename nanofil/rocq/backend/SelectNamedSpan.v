(** A local variadic call skips the fast branch of the thunk. We
    check the instructions up to the branch, the generic packet
    transfer and the two stretches of code that return to the caller. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Machine Amd64File
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Gimso SelectRep SelectReturn SelectDriver
  SelectAdapterFrame SelectOutsideForm SelectImportSegment SelectImportPacket SelectSnapshotLines.
From Backend Require SelectNamedSend SelectStubPrefix SelectResult SelectThunkExit EmitThunk SelectRoutes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition prefix n sig args := let p := prefix_name n sig in
  SelectStubPrefix.prefix (Abi.fast_args args) (import_alloc args) n (p ++ ".fail") sig (p ++ ".generic").

Definition returning_at (p : string) r res srcs :=
  [ins "test" "b" [imm 1; reg "al"]] ++ EmitThunk.thunk_generic_return Registers (ar_channel res)
    (fst (Abi.generic_result r)) srcs (p ++ ".out") (p ++ ".retok") (p ++ ".exc").

Definition returning n sig := returning_at (prefix_name n sig).

Definition spans_for os md symbol (p : string) start (where_send : nat -> option nat) args rc d res :=
  let code := output_lines os in
  match label_pc code symbol with
  | Some entry => match where_send entry,label_pc code (p ++ ".out"),channel_offsets (ar_copies res) with
  | Some send,Some exit,Some srcs =>
    let lines := SelectNamedSend.lines args in
    let tail := returning_at p (SelectResult.result_binding rc d) res srcs in
    span os md entry start && span os md send (lines ++ tail) &&
    span os md exit SelectThunkExit.epilogue
  | _,_,_ => false end
  | None => false end.

Definition spans os md n sig args := spans_for os md (target n sig) (prefix_name n sig) (prefix n sig args)
  (fun _ => label_pc (output_lines os) (prefix_name n sig ++ ".generic")) args.

Local Open Scope nat_scope.
Lemma spans_spec os md {rt} (a : addresses rt (output_lines os)) n sig args rc d g need ws res :
  let code := output_lines os in let lines := SelectNamedSend.lines args in
  let name := impl_symbol 0 (name_text n) in
  Abi.public_object g = Some (GenericOnly need ws res) ->
  In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] -> spans os md n sig args rc d res = true ->
  exists entry send, let last := send + List.length lines in
    label_pc code (target n sig) = Some entry /\ straight md os entry (prefix n sig args) /\
    label_pc code (prefix_name n sig ++ ".generic") = Some send /\ straight md os send lines /\
    last < List.length code /\
    forall mid t drop resume, caller_pc mid = address_of a last -> line_at a (caller_pc t) = Some resume ->
      straight md os resume (finish name res drop) ->
      thunk_window md os a rc d g mid t drop.
Proof.
  intros code lines name Obj Result. unfold spans,spans_for. fold code. fold (out n sig).
  destruct (label_pc code (target n sig)) as [entry|]; [|discriminate].
  destruct (label_pc code (prefix_name n sig ++ ".generic")) as [send|]; [|discriminate].
  destruct (label_pc code (out n sig)) as [exit|] eqn:End; [|discriminate].
  destruct (channel_offsets _) as [srcs|] eqn:Copies; [|discriminate].
  rewrite !andb_true_iff. intros [[Start Both] Out]. apply span_spec in Start,Both,Out.
  destruct (split_span _ _ _ _ _ Both) as [Send Tail].
  assert (Bound : send + List.length lines < List.length code).
  { pose proof (proj1 Tail 0%nat _ eq_refl) as At. rewrite Nat.add_0_r in At. fold code lines in At.
    apply nth_error_Some. rewrite At. discriminate. }
  exists entry,send. split; [reflexivity|]. split; [exact Start|]. split; [reflexivity|].
  split; [exact Send|]. split; [exact Bound|]. intros mid t drop resume Mid T Body.
  assert (Back : line_at a (caller_pc mid) = Some (send + List.length lines)).
  { rewrite Mid. apply (SelectRoutes.placed_return a send lines (proj1 Send) Bound). do 3 eexists. reflexivity. }
  assert (Return : Abi.adapter_return (fn_ret g) = Some res).
  { unfold Abi.public_object in Obj. cbn zeta in Obj. destruct (Abi.adapter_return _) as [r|]; [|discriminate].
    destruct (variadic_func g); [congruence|]. destruct (Abi.signature _ _) as [sg|]; [|discriminate].
    destruct (Z.eqb sg Abi.never_signature); congruence. }
  assert (Reg : ar_return res = Registers).
  { destruct Result as [E|[E|[E|[E|[]]]]]; rewrite <- E in Return; injection Return as <-; reflexivity. }
  exists res,srcs,(name ++ ".done")%string,(out n sig),(prefix_name n sig ++ ".retok")%string,
    (prefix_name n sig ++ ".exc")%string,resume,(send + List.length lines),exit.
  destruct Body,Tail,Out. repeat split; assumption.
Qed.
