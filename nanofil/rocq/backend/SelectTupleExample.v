(** The caller keeps both results of each call until the last call
    returns. The allocator runs out of saved registers and spills
    some of the pairs to the stack. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics IRNotation.
From Backend Require Import Asm Plan Layout Regs Amd64AuditCompiler Amd64Compiled SelectDriver SelectFamilies SelectInvoke Gimso.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition take k i j := Call (CTuple [(TAtom i,k);(TAtom j,k)]) (Global (TAtom "two")) [].
Definition program k code0 := [
  IFunc ir_fn{ "export" "outer"() -> (RClass k) {
    @"entry": code(code0) => ret %"sum"
  } };
  IFunc ir_fn{ "local" "two"() -> (RTuple [k;k]) {
    @"entry": => (JRets [Const 17; Const 31])
  } }].
Definition pressure := program L ir[
  (take L "a" "b"); (take L "c" "d"); (take L "e" "f"); (take L "g" "h"); (take L "i" "j");
  %"ab" : L = Add %"a", %"b"; %"cd" : L = Add %"c", %"d";
  %"ef" : L = Add %"e", %"f"; %"gh" : L = Add %"g", %"h";
  %"ij" : L = Add %"i", %"j"; %"left" : L = Add %"ab", %"cd";
  %"right" : L = Add %"ef", %"gh"; %"eight" : L = Add %"left", %"right";
  %"sum" : L = Add %"eight", %"ij"].

Definition homes md := flat_map (fun x => match action x with
  | Instruction _ _ _ op => match decode_scalar op with
    | Some (_,SelectImportLane.Longs i j,_,_,_) =>
      let rs := rc_reg (context x) in [(nm_find i rs,nm_find j rs,fam_call md x)]
    | _ => [] end
  | _ => [] end) (items md).

Example placements : homes pressure =
    [(Some HRbx,Some HR12,true);(Some HR13,Some HR14,true);(Some HR15,None,true);
     (None,None,true);(Some HR10,Some HR11,true)].
Proof. vm_compute. reflexivity. Qed.

Definition listing := Eval vm_compute in
  match force_pieces (module_code_allocated pressure) with Some os => os | None => [] end.

Example compiled : validated pressure /\ covered family pressure /\ compiles_to_amd64 pressure (output_lines listing).
Proof.
  split; [vm_compute; reflexivity|]. split; [|exists listing; vm_compute; now repeat split].
  split; [intros g [E|[E|[]]]; injection E as <-; reflexivity|].
  split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[E|[]]]; injection E as <-; intros _ _ _ [<-|[]] H.
  all: repeat destruct H as [<-|H]; contradiction || exact I.
Qed.

(** The validator rejects narrow tuple elements. We check the selector
    separately on the emitted call and on two malformed bindings. *)
Definition narrow := program W ir[(take W "x" "y"); %"sum" : W = Add %"x", %"y"].
Definition repeated := program L ir[(take L "sum" "sum")].
Definition dropped := program L ir[(Call (CTuple [(TAtom "sum",L)]) (Global (TAtom "two")) [])].

Example refused : ~ validated narrow /\ homes narrow = [(Some HR10,Some HR11,false)] /\
  (forall md, In md [repeated;dropped] ->
    existsb (fun x => match action x with Instruction _ _ _ (EPlain _ (PAbi _)) => true | _ => false end) (items md) = true /\
    existsb (fam_call md) (items md) = false).
Proof.
  split; [vm_compute; discriminate|]. split; [vm_compute; reflexivity|].
  intros md [<-|[<-|[]]]; vm_compute; split; reflexivity.
Qed.
