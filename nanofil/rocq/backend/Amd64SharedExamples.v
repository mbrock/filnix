(** The [[validator]] rejects a pointer load that reuses the name
    of an earlier [[flight]] or parameter. We also test the backend
    directly on those inputs. It must keep the [[lower]] that the
    runtime returns separate from the original parameter's lower. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan PlanTerm Layout Abi Regs Amd64Survives
  Amd64Word Amd64Machine Amd64Atomic Amd64FlightStoreExamples Amd64SharedLowers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Import IRNotation.

(** Each function offsets p by eight bytes, checks that address
    and performs an atomic pointer load. We vary the destination
    of the load and which pointer the function returns. *)
Local Definition pointer_read dest result :=
  ir_fn{ "export" "read_pointer"(P %"p") -> (RClass P) {
    @"entry":
      %"d" = %"p" +p #8;
      %"q" : A = (Check 0 8 Read 8) %"d";
      %dest : P = (RawLoadPointer 0 Validate.atomic_load_effects) %"q"
      => ret %result
  } }.

Local Definition observed f :=
  match run_second f true 8192 with
  | Some (None,t,[(symbol,st)]) =>
      Some (symbol, get_reg S64 RDI st, get_reg S64 RSI st,
            get_reg S64 RDX t, get_reg S64 RCX t)
  | _ => None
  end.

(** The helper returns a pointer whose lower is 28672.
    Reassigning the flight result must preserve the parameter's
    lower of 8192. Reassigning the parameter must preserve that
    same lower for the flight result. *)
Example repeated_flight_result :
  let f := pointer_read "d" "p" in
  Validate.valid [IFunc f] = Some false /\ shared_flights f = [] /\
  observed f = Some (atomic_load_symbol,8200,8192,8192,8192).
Proof. vm_compute. repeat split. Qed.

Example repeated_parameter :
  let f := pointer_read "p" "d" in
  Validate.valid [IFunc f] = Some false /\ shared_flights f = [] /\
  observed f = Some (atomic_load_symbol,8200,8192,8200,8192).
Proof. vm_compute. repeat split. Qed.

(** When the load writes a third temporary, both original
    pointers keep their common lower. Check the aliases in
    the plan as well as the result of the emitted code. *)
Example shared_parameter :
  let f := pointer_read "x" "p" in
  let md := [IFunc f] in
  Validate.valid md = Some true /\
  shared_flights f = [(TAtom "d",TAtom "p")] /\
  observed f = Some (atomic_load_symbol,8200,8192,8192,8192) /\
  match lower_function (module_symbols md) f with
  | Some plan =>
      let entries := fr_aliases (pl_frame (entry_plan f plan)) in
      let root n := alias_of entries (KLower (KTmp (TAtom n))) in
      root "d" = Some (KLower (KStorage PoolPointer 0)) /\ root "d" = root "p"
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

(** The destination of a flight cannot also be a parameter.
    A phi or a call result that overwrites the donor also rules
    out sharing, even when it appears in a later block. *)
Example other_definitions :
  let both := ir_fn{ "export" "both"(P %"p", P %"d") -> (RClass P) {
    @"entry": %"d" = %"p" +p #8 => ret %"d"
  } } in
  let joined := ir_fn{ "export" "joined"(P %"p") -> (RClass P) {
    @"entry": %"d" = %"p" +p #8 => goto "next";
    @"next" [%"p" : P = phi("entry" => %"d")]: => ret %"d"
  } } in
  let called := ir_fn{ "export" "called"(P %"p") -> (RClass P) {
    @"entry": %"d" = %"p" +p #8 => goto "next";
    @"next": call %"p" : P = $"g"() => ret %"d"
  } } in
  map (fun f => (Validate.valid [IFunc f], shared_flights f)) [both; joined; called] =
    [(Some false,[]); (Some false,[]); (Some false,[])].
Proof. vm_compute. reflexivity. Qed.
