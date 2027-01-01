(** The caller passes a pointer, an integer and another pointer to
    consume. We give the generic adapter and the private body distinct
    addresses and check both relocations in the compiled file. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Plan Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler
  Gimso SelectRep SelectRuntime SelectImport SelectFamilies SelectBodyClosed.
From Backend Require SelectLibrary SharedLayout.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition code := Eval vm_compute in output_lines assembly.
Definition target := TAtom "consume".
Definition ge := mkGenv used [(target,mkPtr 128 (Fn target))] (fun _ _ => None).
Definition rows := Eval vm_compute in SharedLayout.sample_rows sample_address code O None.
Definition rt := SharedLayout.runtime code rows.
Definition a := SharedLayout.layout code rows ltac:(vm_compute; reflexivity).

(** The fast entry and the private branch name the same instruction.
    Two branches in the variadic body also reach one instruction. *)
Example entries : assembled a /\
  symbol_address rt "pizlonatedFIP1073_consume" = Some (sample_address 149) /\
  symbol_address rt ".Lconsume..direct" = Some (sample_address 149) /\
  symbol_address rt ".Lconsume.entry..3.va_have" = Some (sample_address 245) /\
  symbol_address rt ".Lconsume.entry..3.va_none" = Some (sample_address 245).
Proof. split; [apply SharedLayout.zero_width|vm_compute; repeat split]. Qed.

(** The call pushes the address of the next instruction. The machine
    resumes at the intervening label and skips it. *)
Example resume : (exists suf args, nth_error code 209 = Some (Ins "call" suf args)) /\
  (exists name, nth_error code 210 = Some (Label (LSym name))) /\
  line_at a (address_of a 211) = Some 210%nat.
Proof. vm_compute. split; [do 2 eexists; reflexivity|]. split; [eexists|]; reflexivity. Qed.

Definition model := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  (fun v m => accessible S64 144 v = true /\ word_at v 144 = 0 /\
    accessible S64 136 v = true /\ word_at v 136 = sample_address 283 /\
    accessible S64 91136 v = true /\ word_at v 91136 = sample_address 149) (fun _ _ => released)
  (fun _ => (0,0)) (fun _ => None) [] 2064
  (fun n => if name_eqb n target then Some 128 else None)
  (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0).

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
