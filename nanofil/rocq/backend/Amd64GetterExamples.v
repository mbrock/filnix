(** We compile the declarations and runs in
    [tests/filc/check-range.ir]. Both functions
    call the same local [[getter]]. They spill its
    lower bound, add a caller-supplied offset to the
    address and reload the lower bound for a check.

    The wide function requests more bytes than the
    object contains. The narrow function requests
    exactly its size. We check the complete file
    from each entry separately. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout IrText Checks Compile Amd64Word
  Amd64Machine Amd64AuditInterface Amd64FipStack Amd64FipCheck Amd64GetterLayout
  Amd64GetterCheck Amd64GetterCompiler.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The range fixture

    Both entries take offsets as arbitrary words.
    The assembly must ensure that an impossible
    check cannot authorize a load after unsigned
    subtraction wraps. *)

Definition range_text :=
  "data(g, local, 8, [item(l, const(123))]).
func(wide, export, l, [param(l, tmp(off))], [
    block(start, [], [
        let(tmp(base), p, copy, [global(g)]),
        flight(tmp(p), add, [address(tmp(base)), tmp(off)], lower(tmp(base))),
        let(tmp(q), a, check(0, 2147483647, read, 1), [tmp(p)]),
        let(tmp(r), l, raw_load(l, 0), [tmp(q)])
    ], ret(tmp(r)))
]).
func(narrow, export, l, [param(l, tmp(off))], [
    block(start, [], [
        let(tmp(base), p, copy, [global(g)]),
        flight(tmp(p), add, [address(tmp(base)), tmp(off)], lower(tmp(base))),
        let(tmp(q), a, check(0, 8, read, 1), [tmp(p)]),
        let(tmp(r), l, raw_load(l, 0), [tmp(q)])
    ], ret(tmp(r)))
]).
run(wide, [0]).
run(wide, [16]).
run(narrow, [0]).
run(narrow, [1]).
run(narrow, [16]).
run(narrow, [18446744073709551615]).
".

Definition check_source text data_index caller_index :=
  match read_module (list_ascii_of_string text) with
  | Some source => getter_compile false 5 CMCombined source data_index caller_index
  | None => None
  end.

Definition range_build := check_source range_text 0.
Definition range_global := LocalData "g" false 8 [Item Wl 123].
Definition wide := Routine "pizlonatedFIP135_wide" 88.
Definition narrow := Routine "pizlonatedFIP135_narrow" 88.

Definition compiled_entry candidate :=
  match candidate with
  | Some program => Some (getter_proc program, getter_data program)
  | None => None
  end.

Example range_checked :
  compiled_entry (range_build 1) = Some (wide,range_global) /\
  compiled_entry (range_build 2) = Some (narrow,range_global).
Proof. vm_compute. now split. Qed.

Definition compiled_file candidate :=
  match candidate with
  | Some program => getter_file program
  | None => Assembly [] []
  end.

Definition range_file i := compiled_file (range_build i).

Lemma same_code :
  code (range_file 1) = code (range_file 2).
Proof. vm_compute. reflexivity. Qed.

Definition direct_calls file :=
  filter (fun i => match call_site file i with Some _ => true | _ => false end)
    (seq 0 (List.length (code file))).

Example both_calls :
  let file := range_file 1 in
  direct_calls file = [63;213] /\
  map (call_site file) [63;213] = [Some "pizlonated_g";Some "pizlonated_g"].
Proof. vm_compute. now split. Qed.

Local Opaque read_module getter_compile.

Theorem checked_entry_safe text data_index caller_index proc d :
  let built := check_source text data_index caller_index in
  compiled_entry built = Some (proc,d) ->
  getter_guarantee (compiled_file built) proc d.
Proof.
  unfold check_source. destruct (read_module _) as [src|]; [|discriminate].
  destruct (getter_compile _ _ _ _ _ _) as [program|] eqn:Compiled; [|discriminate].
  intro Entry. injection Entry as <- <-.
  exact (getter_compiled_entry _ _ _ _ _ _ _ Compiled).
Qed.

Theorem range_safe :
  getter_guarantee (range_file 1) wide range_global /\
  getter_guarantee (range_file 2) narrow range_global.
Proof.
  destruct range_checked as [Wide Narrow]. split.
  - exact (checked_entry_safe range_text 0 1 _ _ Wide).
  - exact (checked_entry_safe range_text 0 2 _ _ Narrow).
Qed.

(** ## Editing one instruction

    We recheck the narrow entry after changing the
    target, the cache read, the saved lower bound or
    the guard. The original code passes the same
    test. An incoming RAX cannot take the getter's
    place. *)

Local Definition narrow_context :=
  mkCtx "narrow" Maps.nm_empty Maps.nm_empty 64 64 Maps.nm_empty.

Local Definition narrower ls :=
  getter_check 5 (Assembly ls [narrow]) narrow narrow_context range_global.

Local Definition edit pc l :=
  let ls := code (range_file 2) in
  narrower (firstn pc ls ++ l :: skipn (S pc) ls).

Example narrow_again : narrower (code (range_file 2)) = true.
Proof. vm_compute. reflexivity. Qed.

Example refused_edits :
  [edit 213 (ins0 "call" [sym "pizlonated_other"]);
   edit 17 (ins "mov" "q" [rip (local_cache range_global);reg "rdx"]);
   edit 213 (ins "mov" "q" [reg "rax";reg "rdx"]);
   edit 216 (ins "mov" "q" [reg "rbx";mem (-48) "rbp"]);
   edit 225 (ins0 "ja" [sym ".Lnarrow..fail.8.0.1"])] =
  [false;false;false;false;false].
Proof. vm_compute. reflexivity. Qed.
