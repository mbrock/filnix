(** The compiler can reuse its first validation result when the
    combined passes start from the checks that [[pizlonate|pizlonation]]
    normally supplies. Each [[raw-access|raw access]] still has its own
    [[check]], and no pass has replaced that check with a cheaper one.

    These tests inspect instructions without reconstructing the facts
    that authorize each access. The [[validator]] has already checked
    those facts. The proofs in [ChecksProof](ChecksProof.v) explain why
    the combined passes preserve validity under these conditions. *)

From Stdlib Require Import List.
From Nanofil Require Import Syntax Validate.
Import ListNotations.

(** A check and the following instruction form a pair. The walk
    skips each pair and rejects any [[raw-access|raw access]] it finds
    on its own. It also rejects a [[check_ahead|scheduled check]]. *)
Fixpoint fresh_checks_insts (ins : list inst) : bool :=
  match ins with
  | [] => true
  | Let _ A (Check _ _ _ _ | CheckLocal _ _ _ _ _ | Renew _ _ _ _ | RenewHull _ _ _ _
             | HalfCheck _ _ _ _ _ | RenewIf _ _ _ _ | CheckLimit _ _ _ _) _ :: _ :: rest =>
      fresh_checks_insts rest
  | Let _ F CheckFunction _ :: _ :: rest => fresh_checks_insts rest
  | Let _ A (CheckAhead _ _ _ _ _) _ :: _ => false
  | i :: rest =>
      match raw_access i with
      | Some _ => false
      | None => fresh_checks_insts rest
      end
  end.

(** The pairing rule applies separately to each block of the function.
    A check at the end of one block cannot cover an access in the next. *)
Definition fresh_checks_func (f : func) : bool :=
  forallb (fun b => fresh_checks_insts (b_insts b)) (fn_blocks f).

(** Every function in the module must satisfy the pairing rule for
    the compiler to rely on the proof of check reuse. *)
Definition fresh_checks_module (md : module) : bool :=
  forallb (fun it => match it with IFunc f => fresh_checks_func f | _ => true end) md.

(** The second test excludes instructions introduced by earlier
    optimizations. For example, [[renew|renewal]] expects that the input
    contains no instruction that already reads a renewed proof. *)
Definition unstaged_checks_inst (i : inst) : bool :=
  match i with
  | Let _ _ (CheckAhead _ _ _ _ _ | Renew _ _ _ _ | RenewHull _ _ _ _
             | HalfCheck _ _ _ _ _ | SpanTest _ _ | RenewIf _ _ _ _
             | Limit _ | CheckLimit _ _ _ _) _ => false
  | _ => true
  end.

(** This test visits every instruction, including the second
    instruction of each pair skipped by [fresh_checks_insts]. *)
Definition unstaged_checks_func (f : func) : bool :=
  forallb (fun b => forallb unstaged_checks_inst (b_insts b)) (fn_blocks f).

(** All functions must pass this test before the compiler can apply
    the proof of renewal to the whole module. *)
Definition unstaged_checks_module (md : module) : bool :=
  forallb (fun it => match it with IFunc f => unstaged_checks_func f | _ => true end) md.
