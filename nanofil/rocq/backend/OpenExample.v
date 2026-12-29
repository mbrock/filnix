(** A caller hands a pointer to an [[external-call]] and gets it back.
    The pointer still names the same object, but the callee may have
    freed it. The caller checks the pointer again before reading it. *)

From Stdlib Require Import List String Relations ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Validate Walk Identity
  ExternalCalls ExternalMachine IRNotation.
From Backend Require Import Amd64Machine Gimso SelectOutside OpenIR.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition reader := ir_fn{ "export" "reader"(P %"p") -> (RClass L) {
  @"entry": call %"r" : P = $"borrow"(P %"p") => goto poll "read";
  @"read": %"q" : A = (Check 0 8 Read 8) %"r";
    %"v" : L = (RawLoad LdL 0) %"q" => ret %"v"
} }.
Definition ge := mkGenv [IFunc reader] [] InterpRuntime.free.
Definition p := mkPtr 64 (Obj 64).
Definition heap life := mkMem (fun x => if x =? 64 then 37 else 0)
  [mkRegion 64 (match life with Live => 72 | Freed => 64 end) Heap life] (fun _ => CNone).
Definition entry := mkFunctionCall "reader" reader [WPtr p] (heap Live)
  (mkMachine (fun _ => 0) (fun _ => false) (fun _ => 0) (fun _ => false)).
Definition site := mkCallSite (TAtom "entry") (CResult (TAtom "r") P) (TAtom "borrow")
  [Arg P (Tmp (TAtom "p"))] [] ir{ goto poll "read" }.

Example accepted : checked_module (ge_module ge).
Proof. vm_compute. split; reflexivity. Qed.

(** A release changes only the upper bound and the lifetime. The
    argument supplies the [[capability]] for both the release and the
    result, even when the result points into freed storage. *)
Lemma borrow life : E_safe ge site [WPtr p] (heap Live) (Ret (WPtr p)) (heap life).
Proof.
  exists [], (heap Live), [mkSpan p 8], [], [64], [WPtr p].
  assert (Offer : supplied [WPtr p] [] (heap Live) (Obj 64)) by (apply (argument_cap _ _ _ p); now left).
  split; [constructor|]. split; [intros s [<-|[]]; exact Offer|]. split.
  - intros b [<-|[]]. split; [exact Offer|]. eexists. repeat split; cbn; lia.
  - split.
    + destruct life; [apply local_effect_refl|]. unfold local_effect, ids.
      cbn [heap m_regions object_region r_base]. split.
      * intros b r. destruct (64 =? b); [eauto|discriminate].
      * split; [|split; auto]. intros b r. destruct (64 =? b) eqn:B; [|discriminate].
        apply Z.eqb_eq in B. subst b. intros [= <-]. eexists. split; [reflexivity|].
        right. repeat split. now left.
    + split; [intro a; cbn; destruct (a =? 64); lia|]. split.
      * repeat split; cbn; lia.
      * constructor; [right; left; exists (mkSpan p 8); split; [now left|reflexivity]|constructor].
Qed.

Example read_or_trap life : open_ir_finishes E_safe ge entry
  (match life with Live => Ret (WInt 37) | Freed => Trap OutOfBounds end) (heap life).
Proof.
  pose proof (borrow life) as Effect. destruct life.
  all: eexists _, (-1), _; split; [reflexivity|]; split; [lia|]; split.
  1,3: unfold open_reachable; eapply rt_trans; [apply rt_step,open_core,step_next; vm_compute; reflexivity|];
    eapply rt_trans; [apply rt_step; eapply open_return with (site := site);
      [repeat split|reflexivity|exact Effect|vm_compute; reflexivity]|];
    do 2 (eapply rt_trans; [apply rt_step,open_core,step_next; vm_compute; reflexivity|]).
  do 2 (eapply rt_trans; [apply rt_step,open_core,step_next; vm_compute; reflexivity|]).
  apply rt_refl. apply rt_refl.
  all: split; vm_compute; reflexivity.
Qed.

(** Moving the check before the call leaves the load without evidence.
    The [[validator]] rejects this version even though the caller still
    has the address that it checked. *)
Definition stale := ir_fn{ "export" "stale"(P %"p") -> (RClass L) {
  @"entry": %"q" : A = (Check 0 8 Read 8) %"p";
    %"u" : L = (RawLoad LdL 0) %"q";
    call %"r" : P = $"borrow"(P %"p");
    %"v" : L = (RawLoad LdL 0) %"q" => ret %"v"
} }.
Example stale_rejected : valid [IFunc stale] <> Some true.
Proof. vm_compute. discriminate. Qed.
