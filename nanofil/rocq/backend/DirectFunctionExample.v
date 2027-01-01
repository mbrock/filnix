(** The caller takes a function's address and calls it by name. Both
    uses must select the same export. We run the compiled [[getter]]
    and check the two registers that carry the function pointer back. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64File Amd64Compiled Amd64AuditCompiler SelectRuntime SelectCrossEdge ImageViews FunctionImage.
From Backend Require Regs DirectGetter DirectProvider SharedLayout ImageLines ViewCold ViewFiles SelectDriver.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Module Source.
Import IRNotation.
Definition caller := [IFunc ir_fn{ "export" "take"() -> (RClass P) {
  @"start": %"p":P = Copy $"target" => ret %"p" } };
  IFunc ir_fn{ "export" "use"() -> (RClass W) {
  @"start": call %"v":W = $"target"() => ret %"v" } }].
Definition provider lk := [IFunc ir_fn{ lk "target"() -> (RClass W) { @"start": => ret #11 } }].
End Source.
Import Source.
Definition key := TAtom "target".
Definition getter := DirectProvider.sym_of key.
Definition listing md := match force_pieces (Regs.module_code_allocated md) with
  | Some os => output_lines os | None => [] end.
Definition client := Eval vm_compute in listing caller.
Definition server := Eval vm_compute in listing (provider "export").
Definition hidden := Eval vm_compute in listing (provider "local").
Definition rows base ls := SharedLayout.sample_rows (fun p => base + 16 * Z.of_nat p) ls 0 None.
Definition local_symbol base ls s := option_map (ImageLines.offset (rows base ls)) (label_pc ls s).
Definition object ls := match local_symbol 20000 ls (function_object_symbol (name_text key)) with
  | Some h => h+16 | None => 0 end.
Definition link base ls other := mkLinkage (fun s => match local_symbol base ls s with
  | Some x => Some x | None => local_symbol 20000 other s end) (fun _ _ => None) (fun _ _ => None).
Definition unit_file (md : Syntax.module) base ls (other : list line) (ptr : Z)
    (ok : ImageLines.checked ls (rows base ls) = true) : file.
Proof.
  refine (File md ls (link base ls other) (ImageLines.build _ _ ok 0 ltac:(lia) _ (fun _ => None) _ _)
    (mkGenv md [(key,mkPtr ptr (Fn key))] free_res) (fun _ => None)).
  - discriminate.
  - intros name pc At. cbn [link symbol_address]. unfold local_symbol. rewrite At. reflexivity.
Defined.
Definition pair (pub : bool) ptr i := if ViewFiles.consumer i then
  unit_file caller 4096 client (if pub then server else hidden) ptr ltac:(vm_compute; reflexivity)
  else if pub then unit_file (provider "export") 20000 server [] ptr ltac:(vm_compute; reflexivity)
  else unit_file (provider "local") 20000 hidden [] ptr ltac:(vm_compute; reflexivity).
Definition locate pub ptr x := match line_at (addr (pair pub ptr ViewFiles.src)) x with
  | Some p => Some (ViewFiles.src,p)
  | None => option_map (fun p => (ViewFiles.dst,p)) (line_at (addr (pair pub ptr ViewFiles.dst)) x) end.
Definition reloc pub ptr i := symbol_address (rt (pair pub ptr i)).
Definition model b := let w := arena_world in @constant 2 (World (valid_call w) (borrows w)
  (represents_memory w) (lock_state w) (getter_pair w) (data_cache w) (origin_table w) (singleton w)
  (fun n => if name_eqb n key then Some b else None) (outside_function w) (issued w) (fast_object w) (name_eqb key) [] empty_frame (0,0)).
Definition test pub ptr b := DirectProvider.check (pair pub ptr) (locate pub ptr) (reloc pub ptr) (model b) ViewFiles.src key.
Definition base := object server.
Definition supply := DirectGetter.provided (pair true base) (locate true base) (reloc true base) (model base) ViewFiles.src.
Example selected : Validate.valid caller = Some true /\ Validate.valid (provider "export") = Some true /\
  existsb (fun it => Validate.calls_global it key) caller = true /\ supply key = true /\
  match force_pieces (Regs.module_code_allocated caller) with
  | Some os => existsb (DirectGetter.accepts supply os caller) (SelectDriver.items caller)
  | None => false end = true.
Proof. vm_compute. repeat split. Qed.

(** The private definition has its own getter. The second refusal changes
    only the pointer held by the caller. The third moves both views of
    the pointer but leaves the function object at its original address. *)
Example refused : label_pc hidden getter = Some 23%nat /\
  test false (object hidden) (object hidden) = false /\
  test true (base+16) base = false /\ test true (base+16) (base+16) = false.
Proof. vm_compute. repeat split. Qed.

Example returned : match ViewCold.replay (pair true base) (locate true base) (reloc true base)
  4 [] ViewFiles.src 22 (set_reg S64 RSP 131392 ArenaEntry.s) with
  | Some ([back j i p _; into a r _ b q],k,t,v) =>
    a = ViewFiles.src /\ r = 22%nat /\ b = ViewFiles.dst /\ q = 27%nat /\
    j = ViewFiles.dst /\ i = ViewFiles.src /\ p = 23%nat /\ k = i /\ t = p /\
    reg64_at v RAX = base /\ reg64_at v RDX = base /\ reg64_at v RSP = 131392
  | _ => False end.
Proof. vm_compute. repeat split. Qed.
