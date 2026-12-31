(** Two local functions return different numbers. The first file passes
    its function pointer to the second, where the same spelling would
    otherwise select the wrong function object. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Asm Layout Amd64Compiled Amd64AuditCompiler Located
  SelectRep SelectRuntime ImageEnvironment ImagePrivate.
From Backend Require Regs ImageBuild ImageLinks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Source.
Import IRNotation.
Definition first := ir_fn{ "local" "writer"() -> (RClass W) { @"start": => ret #3 } }.
Definition second := ir_fn{ "local" "writer"() -> (RClass W) { @"start": => ret #7 } }.
Definition send := ir_fn{ "export" "send"() -> (RClass P) {
  @"start": %"fn" : P = Copy $"writer";
    call %"p" : P = $"echo"(P %"fn") => ret %"p"
} }.
Definition echo := ir_fn{ "export" "echo"(P %"p") -> (RClass P) { @"start": => ret %"p" } }.
Definition forged := ir_fn{ "export" "image_private(0,writer)"() -> RVoid { @"start": => ret void } }.
Definition write := ir_fn{ "local" "writer"(P %"p") -> RVoid {
  @"start": %"args" : P = VaArgs #8 => ret void
} }.
Definition flush := ir_fn{ "local" "flush"(P %"p") -> RVoid {
  @"start": %"args" : P = VaArgs #8 => ret void
} }.
Definition log := ir_fn{ "export" "log"(P %"p") -> RVoid {
  @"start": call void $"writer"(P %"p", P %"p");
    call void $"flush"(P %"p", P %"p");
    call void $"keep"(P %"p") => ret void
} }.
End Source.
Import Source.
Definition left := [IFunc first; IFunc send].
Definition right := [IFunc second; IFunc echo].
Definition a := plan 0 left.
Definition b := plan 1 right.
Definition writer := TAtom "writer".
Definition x := rename a writer.
Definition y := rename b writer.
Definition image := Table (fun _ => [])
  [Row x (Some 0%nat) [] (Function 4096); Row y (Some 1%nat) [] (Function 8192)]
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 16.

Definition replay r md := match force_pieces (Regs.module_code_allocated md) with
  | Some os => match relabel r md (output_lines os) with
    | Some ls => ImageBuild.replay (qualify r md) ls && existsb (fun l => match l with
        | Dir (DAsciz (LSym "writer")) => true | _ => false end) ls
    | None => false end
  | None => false end.
Example original_bytes : prepare [left;right] = Some [a;b] /\
  replay a left = true /\ replay b right = true.
Proof. vm_compute. repeat split. Qed.

(** The external [[thunk]] for keep lies between flush and writer.
    Giving both local names the same prefix must not move writer past keep. *)
Example thunk_order :
  let md := [IFunc write; IFunc flush; IFunc log] in
  replay (plan 0 md) md = true.
Proof. vm_compute. reflexivity. Qed.

(** The second file has no global binding for the first writer. It
    can still receive that writer's [[capability]] in a pointer argument. *)
Example passing : coherent image = true /\
  find_direct x (qualify a left) = Some (Semantics.Defined (mkFunc x (fn_linkage first)
    (fn_ret first) [] (fn_blocks first))) /\
  find_direct y (qualify b right) = Some (Semantics.Defined (mkFunc y (fn_linkage second)
    (fn_ret second) [] (fn_blocks second))) /\
  globals image 0 = [(x,mkPtr 4096 (Fn x))] /\ globals image 1 = [(y,mkPtr 8192 (Fn y))] /\
  entry_encoding (function_lower (view_of image 1 arena_world)) (CCap (Fn x)) 4096 /\
  entry_encoding (function_lower (view_of image 1 arena_world)) (CCap (Fn y)) 8192.
Proof. vm_compute. repeat split. Qed.

Example library_homonym : prepare [left] = Some [a] /\
  providers_ok [a] [Row writer None [] (Function 8192); Row writer (Some 0%nat) [] (Function 4096)] = true /\
  ImageEnvironment.unique [name_text writer; name_text x] = true /\
  providers_ok [a] [Row x None [] (Function 8192)] = false /\
  Emit.decode_private "image_private(02,writer)" = None /\
  Emit.decode_private "image_private(12,writer)" = Some (12,"writer").
Proof. vm_compute. repeat split. Qed.

(** The second file receives the first writer without importing it.
    The link must reach the first body even with no direct calls or
    fast entries. Removing that body or its file fails the check. *)
Definition source i := if Nat.eqb i 0 then qualify a left else qualify b right.
Definition receiver := image_env image 1 (source 1%nat).
Example callback : lookup x (ge_globals receiver) = None /\
  function_check_res receiver (mkPtr 4096 (Fn x)) = Some ok /\
  function_check_res receiver (mkPtr 8192 (Fn x)) = Some (RTrap NotAFunction) /\
  ImageLinks.checked image source 2 = true /\
  ImageLinks.checked image source 1 = false /\
  ImageLinks.checked image (fun _ => source 1%nat) 2 = false /\
  ImageLinks.links image source (fun _ _ => None) receiver x =
    Some (image_env image 0 (source 0%nat),mkFunc x (fn_linkage first) (fn_ret first) [] (fn_blocks first)).
Proof. vm_compute. repeat split. Qed.

(** An unqualified name could enter the wrong body after the check.
    We reject the collision even when the second definition is weak
    or the interpreter reaches it through an alias. *)
Definition unqualified := Table (fun _ => []) [Row writer (Some 0%nat) [] (Function 4096)]
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 16.
Definition weak_writer := mkFunc writer (TAtom "weak") (fn_ret second) [] (fn_blocks second).
Example collision H : candidate unqualified H 1 [IFunc echo] =
    Some (image_env unqualified 1 [IFunc echo],runtime unqualified H 1) /\
  candidate unqualified H 1 right = None /\
  candidate unqualified H 1 [IFunc weak_writer] = None /\
  candidate unqualified H 1 [IAlias writer (TAtom "export") (fn_name echo); IFunc echo] = None.
Proof. repeat split; reflexivity. Qed.

Example refusals : prepare [left; left] = None /\ prepare [left; [IFunc forged]] = None /\
  prepare [[IData (TAtom "slot") LLocal 8 [Sym x 0]]] = None /\
  prepare [[IData (TAtom "slot") LLocal 8 [Sym (TInt 7) 0]]] = None /\
  instruction (Call CVoid (Global x) []) = false /\
  providers_ok [a;b] [Row writer (Some 0%nat) [1%nat] (Function 4096)] = false /\
  providers_ok [a;b] [Row writer (Some 0%nat) [] (Function 4096)] = true.
Proof. vm_compute. repeat split. Qed.
