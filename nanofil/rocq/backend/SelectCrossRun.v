(** When a function calls into another file, the processor must resume
    in the right file. We run the second file at the address the caller
    reads from the function object. The caller gets back the entire
    machine state, including the words the callee left on the stack. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64ProcedureLoop
  Gimso SelectRuntime SelectRep SelectStubExample SelectNine SelectLinkExample.
From Backend Require SelectGetterExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition dst := [IFunc SelectNine.Body.nine].
Definition listing := Eval vm_compute in match force_pieces (module_code_allocated dst) with
  | Some out => output_lines out | None => [] end.
Definition addr (i : nat) := match i with
  | 5%nat => 8193 | 59%nat => 4080 | 71%nat => 1024 | 82%nat => 896 | 86%nat => 1280 | 97%nat => 960
  | _ => 70000 + 8 * Z.of_nat i end.
Definition labels name := match label_pc listing name with
  | Some i => Some (addr i) | None => symbol_address (runtime SelectStubExample.fallback) name end.
Definition callee_rt := mkLinkage labels (call_helper (runtime SelectStubExample.fallback)) (fun _ _ => None).
Definition index x := find (fun i => addr i =? x) (seq 0 (List.length listing)).
Definition target : addresses callee_rt listing.
Proof.
  refine (exact_addresses _ listing addr index _ _ (fun _ => None) _ _).
  - intros i Bound. assert (All : forallb (fun j => (0 <=? addr j) && (addr j <? size_modulus S64))
      (seq 0 (List.length listing)) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=i) in All; [now rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in All|rewrite in_seq; lia].
  - intros x i. split.
    + intro E. apply find_some in E. rewrite in_seq,Z.eqb_eq in E. intuition lia.
    + intros [Bound <-]. assert (All : forallb (fun j => match index (addr j) with
        | Some k => Nat.eqb k j | None => false end) (seq 0 (List.length listing)) = true) by (vm_compute; reflexivity).
      apply forallb_forall with (x:=i) in All; [|rewrite in_seq; lia].
      destruct (index _) as [k|]; [apply Nat.eqb_eq in All; now subst|discriminate].
  - discriminate.
  - intros name i At. cbn [callee_rt symbol_address]. unfold labels. now rewrite At.
Defined.

Definition quiet (_ _ : nat) : havoc := fun _ => false.
Section Execute.
Context {rt code} (a : addresses rt code).
Fixpoint execute (n i : nat) (s : machine) : option (action * machine) := match n with
  | O => Some (Go i,s)
  | S k => match nth_error code i with
    | Some (Label (LSym _)) => execute k (S i) s
    | Some (Ins op suf args) => match file_step a (quiet 0 i) i (Ins op suf args) s with
      | Some (Go j,t) => execute k j t
      | other => other end
    | _ => None end end.

Lemma executed c n i s tick act t : arrives a quiet (call_label c) (call_machine c) tick i s ->
  execute n i s = Some (act,t) -> match act with
  | Go j => exists k, arrives a quiet (call_label c) (call_machine c) k j t
  | Halt why => amd64_stops a c why t end.
Proof.
  revert i s tick. induction n as [|n IH]; intros i s tick Reach; cbn [execute].
  - intros [= <- <-]. now exists tick.
  - destruct (nth_error code i) as [[name|fixed|op suf args|dir]|] eqn:Here; try discriminate.
    + destruct name; try discriminate. eapply IH. eapply at_label; eassumption.
    + destruct (file_step _ _ _ _ _) as [[[j|why] u]|] eqn:Step; try discriminate.
      * eapply IH. eapply at_next; eassumption.
      * intros [= <- <-]. exists quiet,tick,i,s,op,suf,args. exact (conj Reach (conj Here Step)).
Qed.
End Execute.

Definition resume := sample_address 167.
Definition dispatch name u := if String.eqb name impl then
  match execute target 12 5 (push_address u resume) with
  | Some (Halt (Procedure (Returned x)),t) => if x =? resume then Some t else None | _ => None end else None.
Definition caller_rt := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (sample_address pc) | None => labels name end)
  (call_helper (runtime dispatch)) (fun name _ => if String.eqb name impl then Some CallbackExit else None).
Definition caller : addresses caller_rt code.
Proof.
  refine (Build_addresses _ code sample_address (line_at (link dispatch)) (address_word _ _ (link dispatch))
    (located _ _ (link dispatch)) (covers _ _ (link dispatch))
    (Amd64File.returns_to _ _ (link dispatch)) (enters_at _ _ (link dispatch)) (external_at (link dispatch)) _ _).
  - intros x n. cbn [link exact_addresses external_at]. destruct (Z.eqb_spec x 8193); [subst x|discriminate]. intros [= <-]. now split.
  - intros name i At. cbn [caller_rt symbol_address]. now rewrite At.
Defined.

Definition at_call := match execute caller 50 5 input with Some (_,s) => s | _ => input end.
Definition start := push_address at_call resume.
Definition child := mkFunctionCall impl SelectNine.Body.nine [WInt 0] ArenaEntry.m start.
Definition result := match dispatch impl at_call with Some t => t | None => start end.

(** The caller supplies a single frame. The callee never reaches a
    helper, even when the processor chooses different undefined flags. *)
Lemma leaf_path : SelectGetterExample.follows target (fun p => (p <= 16)%nat) 16 20 resume 12 5 start.
Proof. vm_compute. repeat constructor. Qed.

Lemma leaf_sites w : sites_for w dst child target.
Proof.
  intros pc l name v m _ _ Outside Reach Here Actual.
  assert (Inside : (pc <= 16)%nat).
  { exact (SelectGetterExample.getter_only target (fun p => (p <= 16)%nat) 16 20 child 12 pc v
      eq_refl eq_refl eq_refl leaf_path Outside Reach). }
  destruct Actual as [[Local Form]|(p & _ & _ & _ & Bad)]; [|discriminate].
  assert (NoneHere : forallb (fun i => match nth_error listing i with
    | Some line => match helper_form line with Ins "call" None [OPlt _] => false | _ => true end
    | None => false end) (seq 0 17) = true) by (vm_compute; reflexivity).
  apply forallb_forall with (x:=pc) in NoneHere; [rewrite Here,Form in NoneHere; discriminate|rewrite in_seq; lia].
Qed.
