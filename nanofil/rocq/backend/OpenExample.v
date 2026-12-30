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
Definition p := mkPtr 64 (Obj (Oid 64 O)).
Definition heap life := mkMem (fun x => if x =? 64 then 37 else 0)
  [mkRegion (Oid 64 O) (match life with Live => 72 | Freed => 64 end) Heap life] (fun _ => CNone) (fun _ => None).
Definition entry := mkFunctionCall "reader" reader [WPtr p] (heap Live)
  (mkMachine (fun _ => 0) (fun _ => false) (fun _ => 0) (fun _ => false)).
Definition site := mkCallSite (TAtom "entry") (CResult (TAtom "r") P) (TAtom "borrow")
  [Arg P (Tmp (TAtom "p"))] [] ir{ goto poll "read" }.

Example accepted : checked_module (ge_module ge).
Proof. vm_compute. split; reflexivity. Qed.

(** An outside call can return a new [[capability]] for the last
    sixteen bytes below the address range we reserve for locals. *)
Example last_grant :
  let b := 2^47 - 16 in let m := heap Live in
  let y := WPtr (mkPtr b (Obj (new_id m b))) in
  E_safe ge site [WPtr p] m (Ret y) (allocated m (heap_req 16 16) b).
Proof.
  intros b m y. exists [new_id m b], (allocated m (heap_req 16 16) b), [], [], [], [y].
  split.
  - apply grow_heap with (align:=16) (size:=16); [vm_compute; easy| |vm_compute; easy|constructor].
    unfold fresh. split; [vm_compute; easy|]. split; [reflexivity|]. split; [vm_compute; easy|].
    intros i r. cbn [m heap m_regions object_region r_id].
    destruct (oid_eqb (Oid 64 O) i); [intros [= <-] _; discriminate|discriminate].
  - split; [intros s []|]. split; [intros i []|]. split; [apply local_effect_refl|].
    split; [intro a; cbn [allocated m heap m_bytes]; repeat match goal with |- context [if ?e then _ else _] => destruct e end; lia|].
    split; [repeat split; vm_compute; easy|]. constructor; [|constructor].
    right. right. right. exists (new_id m b). split; now left.
Qed.

(** A release changes only the upper bound and the lifetime. The
    argument supplies the [[capability]] for both the release and the
    result, even when the result points into freed storage. *)
Lemma borrow life : E_safe ge site [WPtr p] (heap Live) (Ret (WPtr p)) (heap life).
Proof.
  exists [], (heap Live), [mkSpan p 8], [], [Oid 64 O], [WPtr p].
  assert (Offer : supplied [WPtr p] [] (heap Live) (Obj (Oid 64 O))) by (apply (argument_cap _ _ _ p); now left).
  split; [constructor|]. split; [intros s [<-|[]]; exact Offer|]. split.
  - intros b [<-|[]]. split; [exact Offer|]. eexists. repeat split; cbn; lia.
  - split.
    + destruct life; [apply local_effect_refl|]. unfold local_effect, ids.
      cbn [heap m_regions object_region r_id]. split.
      * intros b r. destruct (oid_eqb (Oid 64 O) b); [eauto|discriminate].
      * split; [|split; auto]. intros b r. destruct (oid_eqb (Oid 64 O) b) eqn:B; [|discriminate].
        apply oid_eqb_eq in B. subst b. intros [= <-]. eexists. split; [reflexivity|].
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
      [left; repeat split|reflexivity|exact Effect|vm_compute; reflexivity]|];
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

(** A caller can also receive a function pointer as an argument.
    The global table places the function at address 16. Changing just
    the argument's address makes the check trap before the call. *)
Definition send := ir_fn{ "export" "send"(P %"p") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"r" : W = %"q" () => ret %"r"
} }.
Definition target b := mkPtr b (Fn (TAtom "outside")).

(** The same file takes the import's address and calls it by name.
    Both callers use the same global table and the same contract. *)
Definition direct := ir_fn{ "export" "direct"() -> (RClass W) {
  @"entry": %"p" : P = Copy $"outside";
    call %"r" : W = $"outside"() => ret %"r"
} }.
Definition env := mkGenv [IFunc send; IFunc direct] [(TAtom "outside",target 16)] InterpRuntime.free.
Definition invoke b := mkFunctionCall "send" send [WPtr (target b)] (heap Live) (call_machine entry).
Definition indirect := mkCallSite (TAtom "entry") (CResult (TAtom "r") W) (TAtom "outside")
  [] [] ir{ ret %"r" }.

Example indirect_accepted : valid (ge_module env) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example both_return : open_ir_finishes E_safe env (invoke 16) (Ret (WInt 42)) (heap Live) /\
  open_ir_finishes E_safe env (mkFunctionCall "direct" direct [] (heap Live) (call_machine entry))
    (Ret (WInt 42)) (heap Live).
Proof.
  assert (Effect : E_safe env indirect [] (heap Live) (Ret (WInt 42)) (heap Live)).
  { exists [], (heap Live), [], [], [], [WInt 42]. split; [constructor|].
    split; [intros s []|]. split; [intros b []|]. split; [apply local_effect_refl|].
    split; [intro a; cbn; destruct (a =? 64); lia|]. split.
    - repeat split; cbn; lia.
    - constructor; [exact I|constructor]. }
  split.
  all: eexists _, (-1), _; split; [reflexivity|]; split; [lia|]; split.
  1,3: unfold open_reachable; do 2 (eapply rt_trans; [apply rt_step,open_core,step_next; vm_compute; reflexivity|]);
    apply rt_step; (eapply open_return with (site := indirect); [|reflexivity|exact Effect|vm_compute; reflexivity]).
  { right. split; [reflexivity|]. exists (TAtom "q"),16. repeat split. }
  { left. repeat split. }
  all: split; vm_compute; reflexivity.
Qed.

Example bad_address : open_ir_finishes E_safe env (invoke 17) (Trap NotAFunction) (heap Live).
Proof.
  eexists _, (-1), _; split; [reflexivity|]; split; [lia|]; split.
  - apply rt_step,open_core,step_next. vm_compute. reflexivity.
  - split; vm_compute; reflexivity.
Qed.
