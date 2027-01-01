(** The callee reports one output memory. The caller restores its frame
    in that memory and uses it to resume the named IR call. Services
    inside the callee need no additional agreement between file views. *)
From Stdlib Require Import List.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Procedure SelectTerms SelectRep SelectRuntime SelectRetained
  SelectContext SelectFramedSafety SelectImport SelectCrossProtect SelectFileExit ImageViews.
From Backend Require SelectCrossRestore ViewTransport ServiceBoundary LinkedIR LinkedRows History Ledger ExitHistory.

Section Named.
Variable extra : list Values.ptr.
Variable svc : OpaqueService.service.
Variable L : LinkedIR.links.
Local Abbreviation run := (ServiceBoundary.runs extra svc L).
Local Abbreviation E := (ServiceBoundary.effect extra svc L).

(** The proof uses the callee's view for cleanup and the caller's view
    for restoration. The ledger and the restored frame refer to the same
    call and the same memory after the pop. *)
Theorem named {count} (V : @views count) i j D d origin child F thread src dst s tag k v o last ls :
  let w := active_world V i D in let a := call_machine origin in
  LinkedRows.environments L -> L src (site_name s) = Some (dst,call_function child) ->
  fn_name (call_function child) = site_name s -> find_fn dst (site_name s) = Some (Defined (call_function child)) ->
  fn_ret (call_function child) = Abi.result_ret (site_result s) ->
  map fst (fn_params (call_function child)) = map SelectPacket.arg_class (site_args s) ->
  Abi.call_signature (site_result s) (site_args s) = Some tag ->
  (exists K, caller_roots w K a (call_memory origin)) -> stack_space w origin -> slots_at origin v ->
  outer F = a -> loan F = lent origin -> valid_context w F child -> entered F w child ->
  surviving a (call_machine child) -> registered_at w thread child F d ->
  Ledger.account w (call_memory child) last ->
  cleanup_by run (active_world V j d) dst ls child (Returned k) v o last ->
  exists t, delivered_by run F (rebind w d) dst child k v o t /\
    LinkedIR.accepted E src s (call_arguments child) (call_memory child) o t /\ History.paid w (call_memory child) t.
Proof.
  intros w a Env Link Name Found Sig Params Code Roots Room Slots Base Loan Valid Enter Survive Reg Account [_ Finish].
  destruct (Finish k eq_refl) as (t & Given & Fit & Typed & Pop).
  pose proof (ViewTransport.transport_by V d j i run _ _ _ _ _ _ Given) as Moved.
  pose proof (SelectCrossRestore.restore_run run w origin child F thread d dst k v o t
    Roots Room (fun _ => Slots) Base Loan Valid Enter Survive Reg Moved) as Restored.
  exists t. split; [exact Restored|].
  exact (ServiceBoundary.receipt extra svc L src dst s child tag F w
    (fun K => returned_slots (rebind w d) F child v K t) F (rebind w d) k v o t last ls
    Env Link Name Found Sig Params Code Enter Restored Fit Typed Account Pop).
Qed.

(** The caller needs an actual site, evaluated arguments and a successful
    result binding. The named return carries the nested path, while the
    exit history separately consumes the payment. *)
Lemma resume w start ge c s xs o t e :
  OpenIR.open_site ge c s -> map_option (arg_x ge (fr_env (c_frame c))) (site_args s) = Some xs ->
  returned_env (site_result s) o (fr_env (c_frame c)) = Some e ->
  LinkedIR.accepted E ge s xs (c_mem c) o t -> History.paid w (c_mem c) t ->
  ExitHistory.trace w E start (c_mem c) ->
  run ge c (resume_external c s e t) /\ ExitHistory.trace w E start t.
Proof.
  intros Site Args Bind Accepted Paid Before. split.
  - destruct Accepted as [[log Eff] _]. exists log. apply ServiceLink.single.
    exact (ServiceLink.call _ _ _ _ _ _ _ _ _ _ _ Site Args Eff Bind).
  - exact (ServiceBoundary.returned extra svc L w start _ _ _ _ _ _ Before Accepted Paid).
Qed.
End Named.
