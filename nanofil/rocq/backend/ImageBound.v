(** A strong definition from a support archive can replace the caller's
    weak [[thunk]]. The caller sends the arguments straight to the fast
    entry. The library must answer at the call itself, before any getter
    or thunk has changed the registers or the stack.

    The instance must check that the outside code enters no listing of
    the image. [FunctionImage.bound_outside] explains why the answer
    to atexit does not cover a later call to the registered function. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage Amd64File
  Amd64AuditCompiler Amd64Compiled SelectRouting SelectDriver SelectFamilies.
From Backend Require ImageViews ImagePolicy ImageRedirect SelectOutsideForm
  SelectRuntime Regs LinkedIR.

Section Caller.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let A := files i.
Let md := program A.
Let w := ImageViews.active_world V i D.

(** The caller needs the signature before it can register its frame.
    The link contract supplies the answer only after registration. *)
Definition resolution x := exists n sig r args dest,
  ImageRedirect.request x = Some (n,sig,r,args) /\
  bound_outside files locate units relocate i (SelectOutsideForm.target n sig) dest /\
  SelectRuntime.fast_object w n = Some (sig,dest).

Theorem caller_row : built A -> image_linked files locate units relocate ->
  links_at files locate units relocate V L i -> entry files locate relocate w i c ->
  SelectRuntime.ready w md c ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a (env A) (table A) ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    forall pick : plan_item -> bool,
      (forall x, In x (items md) -> pick x = true -> resolution x) ->
      row (OutsideStep:=LinkedIR.E_link L) w md os a (env A) false mode (fun d => d = c)
        (fun x => fam_outside md x && pick x).
Proof.
  intros Good Linked Links Entry Ready os a mode Built Listing Policy pick Resolve.
  refine (ImageRedirect.straight_row files locate units relocate V L i D c Good Linked Links
    Entry Ready os a mode Built Listing Policy pick _).
  intros x X Chosen. destruct (Resolve x X Chosen) as (n & sig & r & args & dest & Req & Bound & Obj).
  exists n,sig,r,args,dest. split; [exact Req|]. split; [exact Obj|now right].
Qed.
End Caller.
