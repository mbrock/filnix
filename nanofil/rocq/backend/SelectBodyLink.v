(** The caller passes a pointer, an integer and another pointer to
    consume. We give the generic adapter and the private body distinct
    addresses and check both relocations in the compiled file. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Plan Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler
  Gimso SelectRep SelectRuntime SelectImport SelectFamilies SelectBodyClosed.
From Backend Require SelectLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition code := Eval vm_compute in output_lines assembly.
Definition target := TAtom "consume".
Definition ge := mkGenv used [(target,mkPtr 128 (Fn target))] (fun _ _ => None).
Definition rt := mkLinkage (fun name => option_map sample_address (label_pc code name))
  (fun _ _ => None) (fun _ _ => None).
Definition index_of x := Z.to_nat ((x-4096)/256).
Definition a : addresses rt code.
Proof.
  refine (Build_addresses rt code sample_address (fun x => if (Nat.ltb (index_of x) (List.length code) &&
    (sample_address (index_of x) =? x)) then Some (index_of x) else None) _ _ (fun _ => None) _ _).
  - intros pc Bound. change (pc < 477)%nat in Bound. change (0 <= sample_address pc < 18446744073709551616).
    unfold sample_address. lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold index_of. rewrite sample_inverse,Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - discriminate.
  - intros name pc At. cbn [rt symbol_address]. now rewrite At.
Defined.

Definition model := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  (fun v m => accessible S64 144 v = true /\ word_at v 144 = 0 /\
    accessible S64 136 v = true /\ word_at v 136 = sample_address 283 /\
    accessible S64 91136 v = true /\ word_at v 91136 = sample_address 149) (fun _ _ => released)
  (fun _ => (0,0)) (fun _ => None) [] 2064
  (fun n => if name_eqb n target then Some 128 else None)
  (fun _ => None) (fun _ => false) [] empty_frame (0,0).

(** The signature word is zero. The adapter address occupies the
    preceding word, and a separate slot holds the private entry. *)
Example image : exists v m, represents_memory model v m.
Proof.
  exists (mkMachine (fun _ => 0) (fun _ => false)
    (fun x => match x with 137 => 43 | 138 => 1 | 91137 => 165 | _ => 0 end) (fun _ => true)),
    (mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None)). now repeat split.
Qed.

Lemma named n f b d args : In (IFunc f) used -> In b (fn_blocks f) ->
  In (Call d (Global n) args) (b_insts b) -> n = target.
Proof.
  intros [E|[E|[]]]; injection E as <-; intros [<-|[]] At;
    repeat destruct At as [Eq|At]; try contradiction; try discriminate. now injection Eq as _ <- _.
Qed.

Example linked : variadic_site used target consume /\ SelectLibrary.links OpenIR.E_safe model (fun _ => None) rt code a used ge /\
  memory_safe OpenIR.E_safe (honest model) (ready model) FileCall.owned
    (SelectLibrary.links OpenIR.E_safe model (fun _ => None)) (sites model) used code.
Proof.
  split.
  { split; [reflexivity|]. split; [reflexivity|]. do 4 eexists. split; [now left|].
    split; [now left|]. now left. }
  split; [|exact (pass_safe model (fun _ => None))].
  apply SelectLibrary.fast_links; [|apply SelectLibrary.ordinary_links; [reflexivity|closed_values]].
  split; [split; [discriminate|]|].
  - intros n f b d args [_ [Missing _]] F B At. rewrite (named _ _ _ _ _ F B At) in Missing. discriminate.
  - split; [apply unresolved; reflexivity|]. split; [split; intro Bad; discriminate|]. split.
    + intros (_ & _ & _ & _ & f & b & src & F & B & At & _). pose proof (named _ _ _ _ _ F B At). discriminate.
    + intros n g (Find & _ & f & b & d & args & F & B & At).
      rewrite (named _ _ _ _ _ F B At) in Find |- *. change (Some (Semantics.Defined consume) = Some (Semantics.Defined g)) in Find.
      injection Find as <-. exists 128,91136,(sample_address 283). split; [reflexivity|]. split.
      * split; [vm_compute; discriminate|]. intros v m (A & B' & C & D & _). now repeat split.
      * split.
        { intros pc Label. vm_compute in Label. now injection Label as <-. }
        split; [vm_compute; reflexivity|]. intros v m (_ & _ & _ & _ & Map & Word). split; [exact Map|].
        intros pl pc Lower Label. vm_compute in Lower. injection Lower as <-. vm_compute in Label. injection Label as <-. exact Word.
Qed.
