(** A coverage proof can spend more time looking up [[temporary]] homes
    than checking instructions. We share those lookups across a function
    and postpone a search through its predecessors until a load needs it.
    Each calculation gives the original answer even on invalid input. *)

From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Located LocatedAllocation SelectForwardWindow SelectHomes.
From Backend Require SelectMoveLine SelectDriver Abi.
Import ListNotations.

(** A [[check]] in the current block can settle the question by itself.
    The evaluator calls the function that inspects predecessors only if
    the search reaches the start of the block. *)
Fixpoint checked_since_fast pm p q (incoming : unit -> bool) revpre :=
  match revpre with
  | [] => incoming tt
  | i::rest => if starts_check p q i then true else
      if passes pm p q i then checked_since_fast pm p q incoming rest else false
  end.

Lemma checked_since_fast_eq pm p q incoming revpre :
  checked_since_fast pm p q incoming revpre = checked_since pm p q (incoming tt) revpre.
Proof.
  induction revpre as [|i rest IH]; [reflexivity|].
  cbn [checked_since_fast checked_since]. rewrite IH. reflexivity.
Qed.

(** Fusion can remove a temporary even when the source still names it.
    One table records the names that survive. The other keeps the first
    class for each name, just as a search from the head of the list does. *)
Definition has_home_fast (temps : list (name * class)) (kept : list name) :=
  let classes := index_first temps in
  let names := fold_right (fun n m => nm_add n tt m) nm_empty kept in
  fun n => if nm_mem n names then
    match nm_find n classes with Some (A | F) => false | _ => true end
  else false.

Lemma has_home_fast_eq temps kept n : has_home_fast temps kept n = has_home temps kept n.
Proof.
  unfold has_home_fast,has_home. rewrite index_first_eq.
  enough (nm_mem n (fold_right (fun k m => nm_add k tt m) nm_empty kept) = existsb (name_eqb n) kept)
    as E by now rewrite E.
  induction kept as [|k ks IH]; [reflexivity|].
  cbn [fold_right existsb]. now rewrite nm_mem_add,IH.
Qed.

(** A move can write the [[lower]] slot of a pointer as well as its
    address. We collect both homes once before checking the moves on
    the edges into each [[phi]]. *)
Definition homes pm := flat_map (fun nk => pm_home pm (fst nk) ::
  match snd nk with P => [pm_lower pm (fst nk)] | _ => [] end) (pm_temps pm).

Definition present_fast (cells : list home) h := match h with
  | HGhost _ _ => false
  | _ => existsb (fun g => same_home g h) cells
  end.

Lemma present_fast_eq pm h : present_fast (homes pm) h = SelectMoveLine.present pm h.
Proof.
  unfold present_fast,homes,SelectMoveLine.present.
  destruct h; [| |reflexivity]; induction (pm_temps pm) as [|[n k] rest IH]; try reflexivity.
  all: destruct k; cbn [flat_map fst snd class_eqb app existsb andb]; rewrite IH;
    now rewrite ?orb_false_r,?orb_assoc.
Qed.

(** Each call to a local variadic function needs a return address in
    its caller. We collect the module's calls once and let the driver's
    original test search that list for each candidate instruction. *)
Definition variadic_thunk_fast (md : Syntax.module) :=
  let calls := Abi.module_thunk_calls (Abi.module_symbols md) md in
  ltac:(let body := eval unfold SelectDriver.variadic_thunk in (SelectDriver.variadic_thunk md) in
        let test := eval pattern (Abi.module_thunk_calls (Abi.module_symbols md) md) in body in
        lazymatch test with ?k _ => exact (k calls) end).

Lemma variadic_thunk_fast_eq md l : variadic_thunk_fast md l = SelectDriver.variadic_thunk md l.
Proof. reflexivity. Qed.
