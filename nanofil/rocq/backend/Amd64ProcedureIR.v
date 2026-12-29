(** We run the final IR that the combined compiler produced
    for [read_back]. The argument points into a two-word
    object or outside it. We supply the same object that the
    native examples use, so that a successful load reads the
    same data in both executions. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Runtime Run.
From Nanofil Require Transport.
From Backend Require Import Checks Amd64Word Amd64Access Amd64IR Amd64FlightAdd
  Amd64Compiled Amd64CompiledExamples Amd64HalfReachExamples.
Import CompiledIR ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Running the checked function

    The reference driver takes the initial frame and heap as
    inputs. A budget of eight steps covers entry, the pointer
    calculation, both checks, both loads and the return. *)

Definition read_back_ir p : option outcome :=
  match final_module CMCombined unchecked_reads with
  | Some md =>
      let ge := mkGenv md [] InterpRuntime.free in
      match find_fn ge (TAtom "read_back") with
      | Some (Defined f) =>
          match call_frame f [half_pointer p] with
          | Some fr =>
              match Transport.Model.run_steps ge 8%positive
                (mkConfig fr [] half_memory 1,16384) with
              | inr (Finished result) => Some result
              | _ => None
              end
          | None => None
          end
      | _ => None
      end
  | None => None
  end.

Example ir_returns_first_word : read_back_ir 8192 = Some (Ret (WInt 37)).
Proof. vm_compute. reflexivity. Qed.

(** The first address can still lie inside the object when
    the argument lies less than a word below it. All eight
    byte positions below the base fail the second check. *)
Lemma ir_denies_second p :
  8184 <= p < 8192 -> read_back_ir p = Some (Trap OutOfBounds).
Proof.
  intro Range.
  assert (Cases : p = 8184 \/ p = 8185 \/ p = 8186 \/ p = 8187 \/
                  p = 8188 \/ p = 8189 \/ p = 8190 \/ p = 8191) by lia.
  destruct Cases as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; reflexivity.
Qed.

(** ## Arbitrary addresses

    Most arguments fail at the first access. The IR wraps
    the addition at the word boundary before testing the
    resulting address against the object bounds. *)

Lemma read_back_outside a :
  a < 8192 \/ 8200 < a ->
  access_res half_memory a (Obj (global_id 8192)) 8 Read 1 = Some (RTrap OutOfBounds).
Proof.
  intro Outside.
  assert (Bounds : (8192 <=? a) && (a + 8 <=? 8208) = false).
  { apply andb_false_iff. rewrite !Z.leb_gt. lia. }
  change (Some (if (8192 <=? a) && (a + 8 <=? 8208) then aligned_res a 1
                else RTrap OutOfBounds) = Some (RTrap OutOfBounds)).
  now rewrite Bounds.
Qed.

Lemma ir_denies_first p :
  wrap S64 (p+8) < 8192 \/ 8200 < wrap S64 (p+8) ->
  read_back_ir p = Some (Trap OutOfBounds).
Proof.
  intro Outside.
  set (e := [(TAtom "p",half_pointer p)]).
  set (fr := mkFrame checked_reads e [] None (Enter (TAtom "entry") None)).
  set (start := mkConfig fr [] half_memory 1).
  set (cfg := mkConfig fr [] half_memory 0).
  set (l := TAtom "entry").
  set (j := JRet (Tmp (TAtom "y"))).
  set (rest := [Let (TAtom "v") L (RawLoad LdL 0) [Tmp (TAtom "chk0")];
                reads_test; reads_raw]).
  set (test := aligned_test (TAtom "x") (TAtom "chk0") (TAtom "x") None 8 Read 1).
  set (flight := flight_add (TAtom "p") (TAtom "x") 8).
  set (a := raw_address p 8).
  set (out := put (TAtom "x") (half_pointer a) e).
  assert (Entry : step reads_ge start =
    Next (at_code cfg l (flight :: test :: rest) j e half_memory)) by reflexivity.
  pose proof (flight_add_step reads_ge cfg l (test :: rest) j e half_memory
    (TAtom "p") (TAtom "x") 8 p (Obj (global_id 8192)) eq_refl) as Add.
  fold flight a in Add. change (WPtr (mkPtr a (Obj (global_id 8192)))) with (half_pointer a) in Add.
  fold out in Add.
  pose proof (test_step reads_ge cfg l rest j out half_memory
    (TAtom "x") (TAtom "chk0") (TAtom "x") None a (Obj (global_id 8192)) 8 Read 1 _
    (conj eq_refl I) (flight_add_exact p 8) eq_refl I (read_back_outside _ Outside)) as Denied.
  fold test in Denied.
  destruct combined_reads as (ps & outputs & Build & Forced & Final & _).
  unfold read_back_ir. rewrite Final.
  change (match Transport.Model.run_steps reads_ge 8%positive (start,16384) with
    | inr (Finished result) => Some result | _ => None end = Some (Trap OutOfBounds)).
  cbn [Transport.Model.run_steps Transport.Model.run_step].
  rewrite Entry. cbn [Transport.Model.run_step].
  rewrite Add. cbn [Transport.Model.run_steps Transport.Model.run_step]. now rewrite Denied.
Qed.
