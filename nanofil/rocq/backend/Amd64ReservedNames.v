(** The NFB binary format can carry a [[temporary]] with the
    same name as a hidden frame slot. Both [[validator]]s must
    reject that definition before the compiler assigns slots.
    We also check that nearby names remain available. *)

From Stdlib Require Import String ZArith List.
From Nanofil Require Import Term Syntax IRNotation.
From Nanofil Require Validate ValidFast.
From Backend Require Plan FrameSlots Nfb.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** We check both readers because the compiler can skip the
    canonical encoding check when it reads an input module. *)
Local Definition verdict (f : func) (expected : bool) : Prop :=
  let md := [IFunc f] in
  match Nfb.encode md with
  | None => False
  | Some ws =>
      Nfb.decode ws = Some md /\ Nfb.decode_input ws = Some md /\
      Validate.valid md = Some expected /\ ValidFast.valid_fast md = Some expected
  end.

(** The backend adds a pointer to the argument packet after
    the user parameters. A parameter or a copy with the same
    name could replace that pointer with an integer. *)
Local Definition va_parameter n :=
  mkFunc (TAtom "f") (TAtom "export") (RClass W) [(W,n)]
    [ir_blk{ @"entry": %"cursor" : P = VaArgs #0 => ret val(Tmp n) }].

Local Definition va_copy n :=
  ir_fn{ "export" "f"() -> (RClass W) {
    @"entry":
      (Let n W Copy [Const 123]);
      %"cursor" : P = VaArgs #0
      => ret val(Tmp n)
  } }.

Example variadic_names :
  verdict (va_parameter FrameSlots.va_snapshot) false /\
  verdict (va_copy FrameSlots.va_snapshot) false /\
  verdict (va_parameter (TAtom "va_snapshot")) true /\
  verdict (va_copy (TApp "hidden" [TAtom "other"])) true.
Proof. vm_compute. repeat split. Qed.

(** A call to setjmp saves its buffer under a name derived from
    the result of the call. A parameter occupying that slot would
    lose its value on the first return. *)
Local Definition saved_buffer n :=
  mkFunc (TAtom "f") (TAtom "export") (RClass W) [(P,TAtom "p");(W,n)]
    [ir_blk{ @"entry":
       %"d" : W = (Setjmp SjSetjmp) %"p", #0
       => ret val(Tmp n) }].

Example buffer_names :
  verdict (saved_buffer (Plan.setjmp_buf (TAtom "d"))) false /\
  verdict (saved_buffer (Plan.setjmp_buf (TInt 17))) false /\
  verdict (saved_buffer (TApp "hidden" [TAtom "setjmp_buf"])) true /\
  verdict (saved_buffer (TApp "hidden" [TApp "setjmp_buf" [TAtom "d"; TInt 0]])) true.
Proof. vm_compute. repeat split. Qed.

(** The Prolog interpreter uses a hidden name for a pending
    trap. A [[phi]] could otherwise make an ordinary return
    look like a [[doomed]] execution. *)
Local Definition pending_trap n :=
  ir_fn{ "export" "f"() -> (RClass W) {
    @"entry": => goto "exit";
    @"exit" [(Phi n W [(TAtom "entry", Const 1)])]: => ret #0
  } }.

Example trap_names :
  verdict (pending_trap (TApp "hidden" [TAtom "doomed"])) false /\
  verdict (pending_trap (TApp "hidden" [TAtom "doomed"; TAtom "x"])) true /\
  verdict (pending_trap (TAtom "doomed")) true.
Proof. vm_compute. repeat split. Qed.
