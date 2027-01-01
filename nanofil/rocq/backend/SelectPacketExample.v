(** Three functions pass a pointer down the call chain. The first
    caller sends it in registers. The second has used up those
    registers, so it puts both words on the stack. The last function
    polls before it reads through the pointer. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics IRNotation.
From Backend Require Import Asm Plan Layout Regs Amd64AuditCompiler Amd64Compiled SelectDriver SelectFamilies SelectInvoke Gimso.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition wide := [
  IFunc ir_fn{ "export" "outer"(P %"ptr") -> (RClass L) {
    @"entry": call %"r" : L = $"middle"(W #17, L #39, L #42, W #9, P %"ptr") => ret %"r"
  } };
  IFunc ir_fn{ "local" "middle"(W %"a", L %"b", L %"c", W %"d", P %"p") -> (RClass L) {
    @"entry": call %"r" : L = $"inner"(W %"a", L %"b", L %"c", W %"d", W #11, L #12, W #13, P %"p") => ret %"r"
  } };
  IFunc ir_fn{ "local" "inner"(W %"a", L %"b", L %"c", W %"d", W %"e", L %"f", W %"g", P %"arg") -> (RClass L) {
    @"entry": => goto poll "read";
    @"read": %"q" : A = (Check 0 8 Read 8) %"arg";
      %"x" : L = (RawLoad LdL 0) %"q" => ret %"x"
  } }].

Definition output := Eval vm_compute in
  match force_pieces (module_code_allocated wide) with Some os => os | None => [] end.

Example compiled : validated wide /\ covered family wide /\ compiles_to_amd64 wide (output_lines output).
Proof.
  split; [vm_compute; reflexivity|]. split; [|exists output; vm_compute; now repeat split]. split.
  - intros g [E|[E|[E|[]]]]; injection E as <-; reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[E|[E|[]]]]; injection E as <-; intros _ _ _.
    1,2: intros [<-|[]] [<-|[]]; exact I.
    intros [<-|[<-|[]]]; [intros []|intros [<-|[<-|[]]]; exact I].
Qed.

Definition widths md := flat_map (fun x => match action x with
  | Instruction _ _ _ op => match decode_scalar op with
    | Some (_,_,_,_,args) => [(List.length (Abi.fast_args args),fam_call md x)]
    | None => [] end
  | _ => [] end) (items md).

Example accepts : widths wide = [(6%nat,true);(9%nat,true)].
Proof. vm_compute. reflexivity. Qed.

(** The private call fits five words in registers because the two
    floating arguments use separate registers. The next call passes
    its fifth integer on the stack for the public entry and in RSI
    for the private entry. *)
Definition mixed_calls linkage := [
  IFunc ir_fn{ "export" "outer"(Single %"s", Double %"d") -> (RClass L) {
    @"entry": call %"r" : L = $"middle"(L #1, Single %"s", L #2, Double %"d", L #3) => ret %"r"
  } };
  IFunc ir_fn{ "local" "middle"(L %"a", Single %"s", L %"b", Double %"d", L %"c") -> (RClass L) {
    @"entry": call %"r" : L = $"inner"(L %"a", Single %"s", L %"b", Double %"d", L %"c", L #4, L #5) => ret %"r"
  } };
  IFunc ir_fn{ linkage "inner"(L %"a", Single %"s", L %"b", Double %"d", L %"c", L %"e", L %"f") -> (RClass L) {
    @"entry": => ret %"f"
  } }].

Example mixed_widths : validated (mixed_calls "export") /\
  widths (mixed_calls "export") = [(5%nat,true);(7%nat,true)] /\
  widths (mixed_calls "local") = [(5%nat,true);(7%nat,true)] /\ covered family (mixed_calls "export").
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [intros g [E|[E|[E|[]]]]; injection E as <-; reflexivity|].
  split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[E|[E|[]]]]; injection E as <-; intros _ _ _ [<-|[]].
  1,2: intros [<-|[]]; exact I. intros [].
Qed.

(** The first eight arguments fill the XMM bank. The next three
    travel in RSI, RAX and stack slot two, respectively. *)
Definition overflow := [
  IFunc ir_fn{ "export" "outer"(Single %"s", Double %"d", Single %"t") -> (RClass Single) {
    @"entry": call %"r" : Single = $"inner"(Single %"s", Single %"s", Single %"s", Single %"s",
      Single %"s", Single %"s", Single %"s", Single %"s", Single %"s", Double %"d", Single %"t") => ret %"r"
  } };
  IFunc ir_fn{ "local" "inner"(Single %"a", Single %"b", Single %"c", Single %"d",
    Single %"e", Single %"f", Single %"g", Single %"h", Single %"i", Double %"j", Single %"k") -> (RClass Single) {
    @"entry": => ret %"i"
  } }].

Example private_float : validated overflow /\ widths overflow = [(11%nat,true)].
Proof. vm_compute. now split. Qed.

(** The first answer must survive the next call. The second call
    passes its last integer on the stack, so the caller releases the
    argument area before it can save the double from XMM0. *)
Definition lane_calls := [
  IFunc ir_fn{ "export" "outer"(Single %"s", Double %"d") -> (RClass Double) {
    @"entry": call %"x" : Single = $"first"(Single %"s");
      call %"y" : Double = $"second"(Double %"d", L #1, L #2, L #3, L #4, L #5);
      %"a" : Double = (ExtF Single) %"x";
      %"r" : Double = Add %"a", %"y" => ret %"r"
  } };
  IFunc ir_fn{ "local" "first"(Single %"s") -> (RClass Single) {
    @"entry": => ret %"s"
  } };
  IFunc ir_fn{ "export" "second"(Double %"d", L %"a", L %"b", L %"c", L %"e", L %"f") -> (RClass Double) {
    @"entry": => ret %"d"
  } }].

Example lane_results : validated lane_calls /\ widths lane_calls = [(1%nat,true);(6%nat,true)] /\
  covered family lane_calls.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [intros g [E|[E|[E|[]]]]; injection E as <-; reflexivity|].
  split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[E|[E|[]]]]; injection E as <-; intros _ _ _ [<-|[]].
  - intros [<-|[<-|[<-|[<-|[]]]]]; exact I.
  - intros [].
  - intros [].
Qed.

(** A large local array can push the callee's stack check beyond
    the reserve. The call must fail the guard even though the
    argument list is the same as the first one above. *)
Definition with_array bytes := firstn 1 wide ++ [
  IFunc ir_fn{ "local" "middle"(W %"a", L %"b", L %"c", W %"d", P %"p") -> (RClass L) {
    @"entry": alloca "array" bytes => ret %"b"
  } }].

Definition deep := with_array 32768.

(** Both calls pass the same arguments. We check the stack reserve
    separately to show why the selector accepts the small array and
    rejects the large one. *)
Definition packet_fits md := existsb (fun x => match action x with
  | Instruction _ _ _ op => match decode_scalar op with
    | Some (_,_,name,_,args) => match find_direct name md with
      | Some (Semantics.Defined g) =>
        let sy := Abi.module_symbols md in
        match Abi.lower_function sy g with
        | Some pl => match Amd64StaticUsesLines.allocated_context sy g pl with
          | Some rc => packet_target md (private_callee (context x) name) g pl rc (Abi.fast_args args)
          | None => false end
        | None => false end
      | _ => false end
    | None => false end
  | _ => false end) (items md).

Example reserve : packet_fits (with_array 8) = true /\ packet_fits deep = false.
Proof. vm_compute. now split. Qed.

Example refused : validated deep /\ (exists os, force_pieces (module_code_allocated deep) = Some os) /\
  widths (with_array 8) = [(6%nat,true)] /\ widths deep = [(6%nat,false)].
Proof.
  split; [vm_compute; reflexivity|]. split; [|vm_compute; now split].
  assert (Built : match force_pieces (module_code_allocated deep) with Some _ => true | None => false end = true)
    by (vm_compute; reflexivity).
  destruct (force_pieces _) eqn:Build; [eauto|discriminate].
Qed.
