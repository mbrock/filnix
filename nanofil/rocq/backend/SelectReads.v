(** Instruction selection can fold a temporary into the instruction that
    uses it. The allocation proof needs to know that this step preserves
    the reads on which the IR relies. The compiler and the coverage tests
    use the same decision procedure here. *)

From Stdlib Require Import List Bool.
From Nanofil Require Import Syntax Maps.
From Backend Require Import LocatedAllocation.

(** The instruction determines which implication remains to be checked. *)
Definition retains (reads : nmap unit) (i : inst) :
  {retained_reads reads i} + {~ retained_reads reads i}.
Proof.
  unfold retained_reads.
  repeat match goal with
  | |- sumbool True _ => left; exact I
  | |- sumbool False _ => right; exact (fun p => p)
  | |- sumbool (match ?x with _ => _ end) _ => destruct x
  | |- sumbool (?a = false -> ?b = nil) _ => destruct a, b; intuition discriminate
  end.
Defined.

(** We collect auxiliary reads from the fused blocks but check the
    instructions in the original blocks. *)
Definition plain_reads md := forallb (fun it => match it with
  | IFunc f => plain_function f && match Fuse.fused_blocks (fn_params f) (fn_blocks f) with
    | Some bs => let reads := Abi.auxiliary_reads bs in forallb (fun b =>
        forallb (fun i => if retains reads i then true else false) (b_insts b)) (fn_blocks f)
    | None => false end
  | _ => true end) md.

Lemma plain_ok md : plain_reads md = true -> plain_module md /\ no_dropped_reads md.
Proof.
  unfold plain_reads. rewrite forallb_forall. intro Ok. split.
  - intros f Here. specialize (Ok _ Here). now apply andb_true_iff in Ok as [Ok _].
  - intros f p r bs b i Here _ _ F B I. specialize (Ok _ Here). cbn beta iota in Ok.
    apply andb_true_iff in Ok as [_ Ok]. rewrite F in Ok.
    apply forallb_forall with (x:=b) in Ok; [|exact B]. apply forallb_forall with (x:=i) in Ok; [|exact I].
    now destruct (retains _ _).
Qed.
