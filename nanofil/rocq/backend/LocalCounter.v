(** A callee can return the address of a global that the caller never
    mentions. Checking only the caller's global table would let the
    return introduce a pointer with no corresponding object. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Validate ExternalMachine IRNotation.
From Backend Require Import OpenIR LinkedIR InitialCaps InitialStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
(** The callee reads a global address without reading the object itself. *)
Definition get := ir_fn{ "export" "get"() -> (RClass P) {
  @"entry": %"p" : P = Copy $"g" => ret %"p"
} }.
(** The callee alone knows the address, and the memory has no region for it. *)
Definition foreign := mkPtr 4096 (Obj (Oid 4096 O)).
(** The destination binds the global name to the unregistered pointer. *)
Definition dst := mkGenv [IFunc get] [(TAtom "g",foreign)] free_res.
(** The caller has no such binding to check at entry. *)
Definition src := mkGenv [] [] free_res.
(** An empty region table makes the missing object explicit. *)
Definition m := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None).
(** The call requests a pointer but supplies no arguments. *)
Definition site := mkCallSite (TAtom "entry") (CResult (TAtom "p") P) (TAtom "get") [] [] JRetVoid.
(** The only call in the example resolves to the getter. *)
Definition link : links := fun _ _ => Some (dst,get).
(** The validator accepts the body without inspecting the loader's global table. *)
Example valid_get : valid [IFunc get] = Some true.
Proof. vm_compute. reflexivity. Qed.
(** The linked execution returns the unregistered address to the caller. *)
Lemma run : E_link link src site [] m (Ret (WPtr foreign)) m.
Proof.
  eapply compiled_return with (dst:=dst) (f:=get); [reflexivity|reflexivity|reflexivity|].
  exists [],None. eexists. exists (-1). eexists. exists (Ret (WPtr foreign)).
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split.
  - eapply rt_trans; apply rt_step,open_core; eapply step_next; reflexivity.
  - repeat split; reflexivity.
Qed.
(** The caller's input facts alone therefore cannot justify the returned pointer. *)
Theorem missing_global : ~ keeps_sources (E_link link).
Proof.
  intro All. destruct (All _ _ _ _ _ _ run ltac:(split; [intros p []|split; [intro; exact I|intros p []]])) as (_ & ys & [-> _] & _ & _ & Args).
  destruct (Args foreign (or_introl eq_refl)) as (r & F & _). discriminate.
Qed.
