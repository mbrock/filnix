(** A function can write a word and then change parts of it
    through two pointers. The second pointer is an offset
    from the first. The input contains ordinary stores. It
    leaves the compiler to introduce a [[check]] at each
    store and to find out which checks it can remove.

    The first change uses the second pointer. Each later
    store chooses either pointer and any integer width.
    An offset that puts a store outside the word still gives
    a well-formed input. That store needs its own check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64Patch.
From Backend Require PizlonateProof Text.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive destination := Base | Derived.

Definition operand to :=
  match to with
  | Base => Tmp (TAtom "p")
  | Derived => Tmp (TAtom "a")
  end.

Definition delta d to : Z :=
  match to with Base => 0 | Derived => d end.

Record change_at := ChangeAt {
  place : destination;
  size : field_size;
  literal : Z
}.

Definition changes w y more := ChangeAt Derived w y :: more.

Definition written_field d e :=
  Field (size e) (delta d (place e)) (literal e).

Definition contained d e := inside 8 (written_field d e).

Definition ordinary_store e :=
  UStore (field_width (size e)) (Const (literal e)) (operand (place e)).

Definition derive d := ir{ %"a" : P = Add %"p", #d }.

Definition ordinary_stores x d es :=
  UStore Wl (Const x) (operand Base) :: UCore (derive d) :: map ordinary_store es.

Definition ordinary_function x d es :=
  mkUFunc (TAtom "patch") (TAtom "export") RVoid [(P,TAtom "p")]
    [mkUBlock (TAtom "entry") [] (ordinary_stores x d es) ir{ ret void }].

Definition ordinary_module x d es := [UIFunc (ordinary_function x d es)].

Definition ordinary_source x d es :=
  PizlonateProof.enc_umodule (ordinary_module x d es).

(** ## How insertion numbers the checks

    The store of the whole word gets the first name.
    Each additional store consumes one new name. The
    pointer addition takes its lower bound from the argument
    and consumes no name. *)

Definition flight d := ir{ %"a" = %"p" +p #d }.

Definition numbered i := TAtom (String.append "chk" (Text.decimal i)).

Definition store_check i e :=
  Let (numbered i) A (Check 0 (width_bytes (field_width (size e))) Write 1)
    [operand (place e)].

Definition store_use i e :=
  RawStore (field_width (size e)) 0 (Const (literal e)) (Tmp (numbered i)).

Fixpoint inserted i es :=
  match es with
  | [] => []
  | e :: tail => store_check i e :: store_use i e :: inserted (i + 1) tail
  end.

Definition checked_stores x d es :=
  ir[ %"chk0" : A = (Check 0 8 Write 1) %"p";
      store Wl [%"chk0" + 0] <- #x ] ++ flight d :: inserted 1 es.

Definition inserted_function x d es :=
  ir_fn{ "export" "patch"(P %"p") -> RVoid {
    @"entry": code (checked_stores x d es) => ret void
  } }.

Definition inserted_module x d es := [IFunc (inserted_function x d es)].

(** ## What remains after reuse

    The stores address the checked word directly. The
    pointer addition survives this pass even when the stores
    no longer use its result. The allocator still has to put
    that result somewhere. *)

Definition over_store f :=
  ir{ store (field_width (field_kind f)) [%"chk0" + (field_off f)] <- #(field_value f) }.

Definition over_insts x d fs :=
  ir[ %"chk0" : A = (Check 0 8 Write 1) %"p";
      store Wl [%"chk0" + 0] <- #x ] ++ flight d :: map over_store fs.

Definition over_function x d fs :=
  ir_fn{ "export" "patch"(P %"p") -> RVoid {
    @"entry": code (over_insts x d fs) => ret void
  } }.

Definition over_module x d fs := [IFunc (over_function x d fs)].

Definition overlay x d es := over_module x d (map (written_field d) es).

Definition sample_changes := changes ByteField 6
  [ChangeAt Base LongField (2^53); ChangeAt Derived HalfField 11].

Example one_or_two :
  final_module CMReuse (ordinary_source 0 6 sample_changes) = Some (overlay 0 6 sample_changes) /\
  final_module CMReuse (ordinary_source 0 7 sample_changes) <> Some (overlay 0 7 sample_changes).
Proof. vm_compute. split; [reflexivity|discriminate]. Qed.


Lemma store_counts i es :
  List.length (inserted i es) = (2 * List.length es)%nat.
Proof.
  revert i. induction es as [|e es IH]; intro i; cbn [inserted List.length].
  - reflexivity.
  - rewrite IH. lia.
Qed.

Lemma overlay_counts x d es :
  List.length (checked_stores x d es) =
    (List.length (over_insts x d (map (written_field d) es)) + List.length es)%nat.
Proof.
  cbn [checked_stores over_insts app List.length].
  rewrite store_counts, !map_length. lia.
Qed.
