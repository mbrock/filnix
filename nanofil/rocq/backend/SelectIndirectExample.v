(** The same function pointer can select a local body or a function
    in another file. Four callers place a pointer at different points
    in the packet. The local body polls before it reads that pointer. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import Asm Plan Regs Amd64Compiled Amd64AuditCompiler Gimso SelectRep SelectDriver SelectFamilies.
From Backend Require SelectLibrary SelectRuntime SelectReservation SelectFastForm SelectFastWindow SelectIndirectSetup
  SelectResult SelectDynamicForm SelectMemoryALU.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition four := ir_fn{ "export" "four"(P %"fn", P %"p") -> (RClass L) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : L = %"q"(W #11, L #13, P %"p") => ret %"r"
} }.
Definition five := ir_fn{ "export" "five"(P %"fn", P %"p") -> (RClass L) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : L = %"q"(W #11, L #13, W #17, P %"p") => ret %"r"
} }.
Definition six := ir_fn{ "export" "six"(P %"fn", P %"p") -> (RClass L) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : L = %"q"(W #11, L #13, W #17, L #23, P %"p") => ret %"r"
} }.
Definition seven := ir_fn{ "export" "seven"(P %"fn", P %"p") -> (RClass L) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : L = %"q"(W #11, L #13, W #17, L #23, P %"p", W #29) => ret %"r"
} }.
Definition read := ir_fn{ "local" "read"(W %"a", L %"b", W %"c", L %"d", P %"p") -> (RClass L) {
  @"entry": => goto poll "load";
  @"load": %"addr" : A = (Check 0 8 Read 1) %"p";
    %"x" : L = (RawLoad LdL 0) %"addr" => ret %"x"
} }.
Definition md := [IFunc four; IFunc five; IFunc six; IFunc seven; IFunc read].

(** Compare the actual instructions with two candidate return windows.
    The second releases sixteen bytes too many. *)
Definition measure x := match action x with
  | Instruction _ eb _ op => match SelectFastForm.decode op with
    | Some (idx,d,p,sig,args,_,_,_,_) =>
      let rc := context x in let ws := Abi.fast_args args in let pop := SelectReservation.reservation ws in
      let check := fun bytes => if SelectMemoryALU.same_lines (emitted x)
        (SelectFastWindow.prefix rc (eb_label eb) idx p sig ++ SelectIndirectSetup.fast_send rc ws ++
         SelectReservation.release bytes ++ rfast_result rc Registers (SelectResult.result_slots d) ++
         SelectDynamicForm.slow_lines rc (eb_label eb) idx args (SelectImportLane.General d)) then true else false in
      [(List.length ws,pop,fam_dynamic md x,check pop,check (pop+16))]
    | None => [] end
  | _ => [] end.

Example reservations : flat_map measure (items md) =
  [(4%nat,0,true,true,false);(5%nat,16,true,true,false);(6%nat,16,true,true,false);(7%nat,32,true,true,false)].
Proof. vm_compute. reflexivity. Qed.

Example release_safe : validated md /\ exists lines, compiles_to_amd64 md lines /\
  forall w imports, (forall b, ~ SelectRuntime.outside_function w b) ->
  memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (SelectLibrary.links OpenIR.E_safe w imports) (SelectFamilies.sites w) md lines.
Proof.
  assert (V : validated md) by (vm_compute; reflexivity).
  assert (Covered : covered family md).
  { split.
    - intros g [E|[E|[E|[E|[E|[]]]]]]; injection E as <-; reflexivity.
    - split; [|vm_compute; reflexivity]. intros g pl rc bs b i [E|[E|[E|[E|[E|[]]]]]]; injection E as <-;
        intros _ _ _ B I; cbn [fn_blocks four five six seven read b_insts In] in B;
        repeat destruct B as [<-|B]; try contradiction; cbn [b_insts In] in I; repeat destruct I as [<-|I]; contradiction || exact Logic.I. }
  split; [exact V|].
  assert (Labels : match force_pieces (module_code_allocated md) with
    | Some os => Amd64Labels.unique_labels (output_lines os) | None => false end = true) by (vm_compute; reflexivity).
  destruct (force_pieces (module_code_allocated md)) as [os|] eqn:Code; [|discriminate].
  set (lines := output_lines os).
  assert (Built : compiles_to_amd64 md lines) by (exists os; auto).
  exists lines. split; [exact Built|]. intros w imports Empty. exact (SelectFamilies.safe OpenIR.E_safe w imports md lines (fun _ => Empty) V Covered Built).
Qed.

(** The caller keeps seven pointers live across the call. It saves both
    halves of the returned pointer on the stack before calling count. *)
Definition pressure := [IFunc ir_fn{ "export" "pressure"(P %"p", P %"a", P %"b", P %"c", P %"d", P %"e", P %"f") -> (RClass L) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"x" : P = %"q"(W #11, L #13, W #17, L #23, P %"p");
    call %"i" : W = $"count"();
    call %"j" : W = $"measure"(P %"p", P %"a", P %"b", P %"c", P %"d", P %"e", P %"f");
    call %"z" : L = $"send"(P %"p", P %"a", P %"b", P %"c", P %"d", P %"e", P %"f", P %"x", W %"i") => ret %"z"
} }].

Example spilled_pointer : validated pressure /\
  existsb (fun x => fam_dynamic pressure x && spilled x (TAtom "x")) (items pressure) = true.
Proof. vm_compute. now split. Qed.

(** The caller copies the address of [read] and passes its pointer on
    the stack. Changing the first argument to a long preserves the six
    words and the return window, but changes the signature. *)
Definition copied k := [IFunc ir_fn{ "export" "copied"(P %"p") -> (RClass L) {
  @"entry": %"fn" : P = Copy $"read"; %"q" : F = CheckFunction %"fn";
    rawcall %"r" : L = %"q"(k #11, L #13, W #17, L #23, P %"p") => ret %"r"
} }; IFunc read].

Example copied_stack : validated (copied W) /\ SelectImport.needs_dynamic (copied W) = false /\
  existsb (fam_fast (copied W)) (items (copied W)) = false /\
  existsb (fam_dynamic (copied W)) (items (copied W)) = true /\
  forallb (family (copied W)) (items (copied W)) = true.
Proof. vm_compute. repeat split. Qed.

Example copied_mismatch : validated (copied L) /\
  existsb (fam_dynamic (copied L)) (items (copied L)) = false /\
  forallb (family (copied L)) (items (copied L)) = false.
Proof. vm_compute. repeat split. Qed.
