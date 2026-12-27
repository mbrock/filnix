(** The C fixture [tests/c/locations.c] contains a recursive
    Fibonacci function and a loop that calls it. We use both
    function clauses from the optimized IR. The frontend's
    source location clauses are omitted.

    Each entry needs eighty-eight bytes of stack, counting
    its saved base pointer and scratch space. The caller
    chooses room for as many simultaneous entries as it needs. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout IrText Checks Compile Amd64AuditCompiler
  Amd64FipStack Amd64FipCheck Amd64FipCatalogue Amd64FipCompiler.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## A recursive call and a loop

    The branch that calls [fib] twice saves the first result
    across the second call. The loop in [sum] also polls the
    runtime before visiting its header again. *)

Definition locations_text :=
  "func(fib, export, l, [param(w, tmp(v0))], [
    block(start, [], [
        let(tmp(v6), w, cmp(slt, w), [tmp(v0), const(2)])
    ], branch(tmp(v6), 'L2', 'L3')),
    block('L2', [], [
        let(tmp(v8), l, ext(sw), [tmp(v0)])
    ], goto('L4')),
    block('L3', [], [
        let(tmp(v10), w, sub, [tmp(v0), const(1)]),
        call(result(tmp(v11), l), global(fib), [arg(w, tmp(v10))]),
        let(tmp(v13), w, sub, [tmp(v0), const(2)]),
        call(result(tmp(v14), l), global(fib), [arg(w, tmp(v13))]),
        let(tmp(v15), l, add, [tmp(v11), tmp(v14)])
    ], goto('L4')),
    block('L4', [
        phi(tmp(v16), l, ['L2'-tmp(v8), 'L3'-tmp(v15)])
    ], [], ret(tmp(v16)))
]).
func(sum, export, l, [param(w, tmp(v0))], [
    block(start, [], [], goto('L4')),
    block('L4', [
        phi(tmp('pr.2'), w, ['L5'-tmp(v16), start-const(0)]),
        phi(tmp('pr.1'), l, ['L5'-tmp(v14), start-const(0)])
    ], [
        let(tmp(v10), w, cmp(slt, w), [tmp('pr.2'), tmp(v0)])
    ], branch(tmp(v10), 'L5', 'L7')),
    block('L5', [], [
        call(result(tmp(v13), l), global(fib), [arg(w, tmp('pr.2'))]),
        let(tmp(v14), l, add, [tmp('pr.1'), tmp(v13)]),
        let(tmp(v16), w, add, [tmp('pr.2'), const(1)])
    ], goto('L4')),
    block('L7', [], [], ret(tmp('pr.1')))
]).
".

Definition locations_build :=
  match read_module (list_ascii_of_string locations_text) with
  | Some source => direct_compile true 8 88 CMCombined source
  | None => None
  end.

Definition locations_file :=
  match locations_build with
  | Some (_,_,file) => file
  | None => Assembly [] []
  end.

Definition fib := Routine "pizlonatedFIP135_fib" 88.
Definition sum := Routine "pizlonatedFIP135_sum" 88.

Example two_entries : catalogue locations_file = [fib;sum].
Proof. vm_compute. reflexivity. Qed.

Example three_calls :
  map (call_site locations_file) [31;39;173] =
    [Some (entry fib); Some (entry fib); Some (entry fib)].
Proof. vm_compute. reflexivity. Qed.

Local Opaque read_module direct_compile.

Theorem locations_program :
  exists source md outputs,
    read_module (list_ascii_of_string locations_text) = Some source /\
    direct_compile true 8 88 CMCombined source = Some (md,outputs,locations_file) /\
    direct_program 88 md outputs locations_file.
Proof.
  pose proof two_entries as Entries.
  unfold locations_file, locations_build in *.
  destruct (read_module _) as [source|]; [|discriminate].
  destruct (direct_compile _ _ _ _ _) as [[[md outputs] file]|] eqn:Compiled;
    [|discriminate].
  exists source,md,outputs. split; [reflexivity|]. split; [exact Compiled|].
  exact (proj2 (proj2 (proj2 (direct_compile_sound _ _ _ _ _ _ _ _ Compiled)))).
Qed.

(** ## Refusing unsafe changes

    We change one instruction at a time in the actual file.
    We also move a saved register into the word that the
    recursive call uses for its return address. The caller
    cannot reload its old value from that word. *)

Local Definition replace_at pc (l : line) lines :=
  firstn pc lines ++ l :: skipn (S pc) lines.

Local Definition recheck edit :=
  checked_file 8 88 (Assembly (edit (code locations_file)) [fib;sum]).

Example missing_function :
  recheck (replace_at 31 (ins0 "call" [sym "pizlonatedFIP135_missing"])) = false.
Proof. vm_compute. reflexivity. Qed.

Example wrong_thread :
  recheck (replace_at 29 (ins "mov" "q" [reg "rbx"; reg "rdi"])) = false.
Proof. vm_compute. reflexivity. Qed.

Example wrong_frame :
  recheck (replace_at 30 (ins "sub" "q" [imm 16; reg "rsp"])) = false.
Proof. vm_compute. reflexivity. Qed.

Example overwrite_return :
  recheck (replace_at 30 (ins "mov" "q" [reg "rax"; mem 8 "rbp"])) = false.
Proof. vm_compute. reflexivity. Qed.

Local Definition move_save d lines :=
  let store := ins "mov" "q" [reg "rbx"; mem d "rbp"] in
  let load := ins "mov" "q" [mem d "rbp"; reg "rbx"] in
  replace_at 10 store (replace_at 50 load (replace_at 59 load lines)).

Example call_overwrites_scratch :
  recheck (move_save (-32)) = true /\
  recheck (move_save (-72)) = false /\
  checked_file 8 80 locations_file = false.
Proof. vm_compute. repeat split. Qed.
