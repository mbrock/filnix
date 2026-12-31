(** The runtime passes a function object in RSI. Its second word must
    point at the [[fast-generic-convention|adapter]] that receives the
    argument packet. We check it once at entry. The runtime's [linked_fast]
    contract keeps that word fixed in every state that represents IR memory. *)
From Stdlib Require Import List ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64ProcedureLoop Amd64File
  Amd64StaticUsesLines SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require FixedActivation Sites SelectHomes DirectManifest NextChoice.
Local Open Scope Z_scope.

Section Entry.
Context {count : nat} (raw : Fin.t count -> file) (V : @views count)
  (providers : list (name * Fin.t count)) (i : Fin.t count) (c : function_call).
Let A := NextChoice.image raw (DirectManifest.owner providers) V i.
Let w := at_file V i.
Let f := call_function c.
Let v := call_machine c.
Let sy := Abi.module_symbols (program A).

(** The fast body needs room for its stack arguments and its own frame.
    [Sites.implementation] checks the fast label and signature against
    the same listing that supplies the adapter address. *)
Definition check :=
  match function_lower w (fn_name f), label_pc (code A) (call_label c), Abi.lower_function sy f with
  | Some b, Some q, Some pl =>
      (b =? get_reg S64 RSI v) && (word_at v (b+8) =? address_of (addr A) q) &&
      Sites.implementation raw V providers i i f &&
      match allocated_context sy f pl with
      | Some rc => 16 + stack_bytes (SelectHomes.stack_words f) + Z.max 0 (SelectRep.depth rc) <=? stack_slack
      | None => false end
  | _,_,_ => false end.

(** For a fixed function, the test accepts exactly the targets allowed
    by [FixedActivation.target]. The caller checks the packet separately. *)
Theorem checked : honest w (rt A) -> represents_memory w v (call_memory c) ->
  variadic_func f = false -> (check = true <-> FixedActivation.target w A c).
Proof.
  intros Honest Rep Fixed. unfold check,FixedActivation.target. fold f v sy.
  split.
  - destruct (function_lower _ _) as [b|] eqn:Lower; [|discriminate].
    destruct (label_pc _ _) as [q|] eqn:Label; [|discriminate].
    destruct (Abi.lower_function _ _) as [pl|] eqn:Plan; [|discriminate].
    destruct (allocated_context _ _ _) as [rc|] eqn:Ctx; [|rewrite andb_false_r; discriminate].
    rewrite !andb_true_iff,!Z.eqb_eq,Z.leb_le. intros [[[Base Word] Impl] Fits].
    rewrite <- Base. split; [reflexivity|]. exists q. split; [reflexivity|]. split.
    + apply (Sites.headers raw V providers i i f b q Impl).
      unfold Sites.implementation in Impl. fold w A in Impl.
      destruct (Abi.public_object _) as [[t need ws res|]|]; try discriminate.
      destruct (fast_object _ _) as [[tag pc]|] eqn:Fast; [|discriminate].
      destruct (linked_fast _ _ Honest _ _ _ Fast) as (obj & g & Pin & _ & _ & Read).
      rewrite Lower in Pin. injection Pin as <-.
      destruct (Read _ _ Rep) as (_ & _ & _ & _ & _ & Initial).
      intros u m R. destruct (Read _ _ R) as (_ & _ & _ & _ & Accessible & Value).
      split; [exact Accessible|]. rewrite Value, <- Initial. exact Word.
    + exists pl. split; [reflexivity|]. exists rc. auto.
  - intros [Lower (q & Label & [Generic Body] & pl & Plan & rc & Ctx & Fits)].
    destruct (Body Fixed) as (tag & need & ws & res & p & Obj & At & Fast & Line).
    rewrite Lower,Label,Plan,Ctx. rewrite !andb_true_iff,!Z.eqb_eq,Z.leb_le.
    split; [split; [split; [reflexivity|exact (proj2 (Generic _ _ Rep))]|]|exact Fits].
    unfold Sites.implementation. fold w A. rewrite Obj,Fast,At,Line.
    now rewrite !Z.eqb_refl,Nat.eqb_refl.
Qed.
End Entry.
