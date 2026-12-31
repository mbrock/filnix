(** The caller reaches line 33 with RSI zero and a registered stack.
    Its call returns to line 34 without entering the local thunk.
    No top theorem uses this route yet. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Flow Amd64Step Amd64ProcedureLoop Amd64File Gimso
  Amd64Machine Amd64Word SelectRep SelectRuntime SelectTerms SelectStubExample SelectNine
  SelectLinkExample SelectContext SelectCrossRun SelectCrossImage SelectCrossMap SelectCrossCut
  SelectImport LibraryPolarity.
From Backend Require SelectCrossExample FunctionImage OverrideExample LibraryMixed.
From Backend Require Import DeliveryDesign DeliveryProof DeliveryControl Returning DirectFrameWitness.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition here := FunctionImage.reaches files local_pc rel single call [] single.
Fixpoint prefix (fuel p : nat) v : Prop := match fuel with
  | O => True
  | S n => match nth_error code p with
    | Some (Label (LSym _)) => prefix n (S p) v
    | Some (Ins op suf args) => let l := Ins op suf args in
      FunctionImage.foreign files local_pc rel single l v = None /\
      FunctionImage.routed_line files local_pc rel single l = l /\
      match file_step places (quiet 0 p) p l v with
      | Some (Go q,t) => prefix n q t
      | _ => False end
    | _ => False end end.
Lemma reached : here 33 u.
Proof.
  assert (Path : forall t fuel p v, here p v -> prefix fuel p v ->
    SelectCrossRun.execute places fuel p v = Some (Go 33,t) -> here 33 t).
  { intro dst. induction fuel as [|n IH]; intros p v Reach; cbn [prefix SelectCrossRun.execute].
    - intros _ [= -> ->]. exact Reach.
    - destruct (nth_error code p) as [[name|fixed|op suf args|dir]|] eqn:At; try contradiction.
      + destruct name; try contradiction. apply IH. eapply FunctionImage.skip; eassumption.
      + intros (Miss & Plain & Rest).
        destruct (file_step _ _ _ _ _) as [[[q|why] t]|] eqn:Step; try contradiction.
        apply (IH q t); [|exact Rest].
        eapply FunctionImage.execute with (change:=None) (h:=quiet 0 p); [exact Reach|exact At|].
        unfold FunctionImage.step. rewrite Miss,Plain.
        change (file_step (SelectCrossEdge.addr (files single)) (quiet 0 p) p (Ins op suf args) v = Some (Go q,t)) in Step.
        now rewrite Step. }
  apply (Path u 19%nat 5%nat input); [apply FunctionImage.begin_at; reflexivity|vm_compute; repeat split|].
  assert (Pc : option_map fst (SelectCrossRun.execute places 19 5 input) = Some (Go 33)) by (vm_compute; reflexivity).
  unfold u. destruct (SelectCrossRun.execute places 19 5 input) as [[act t]|]; [injection Pc as E; now subst|discriminate].
Qed.

Definition packet rel' := admitted files local_pc (fun _ => O) rel' single shared (fun _ _ => None)
  call BufferedOrigin.ordinary 33 u SelectCrossExample.edge row [WInt 0] ArenaEntry.m F input saved
  (manifest 8193) (spec_at 8193).
Lemma singleton (j : Fin.t 1) : j = single.
Proof. refine (Fin.caseS' j (fun i => i = single) eq_refl _). intros z. inversion z. Qed.
Lemma admitted_here : packet rel.
Proof.
  unfold packet, admitted. cbn zeta. do 3 (split; [reflexivity|]). split.
  - exists 136%nat,impl. split.
    + split; [|split; [|reflexivity]]; vm_compute; repeat first [left; reflexivity|right].
    + split; [intros j q [Ne _]; apply Ne; symmetry; apply singleton|].
      split; [reflexivity|]. split; [vm_compute; discriminate|]. split; [reflexivity|].
      split; [intro j; reflexivity|split; [reflexivity|discriminate]].
  - split; [reflexivity|]. split; [vm_compute; lia|]. split; [reflexivity|].
    split; [|exact DirectFrameWitness.registered_stack]. split.
    + exists (spec_at 8193). do 7 (split; [reflexivity|]). split.
      * split; [reflexivity|]. exists impl. repeat split; discriminate.
      * left. reflexivity.
    + do 8 (split; [reflexivity|]). split; [vm_compute; discriminate|]. split; [reflexivity|]. split.
      * split; [exact caller_link|]. split; [intros p cap Bad; contradiction|].
        split; [intros x X; exact X|exact scan].
      * split; [exact DirectFrameWitness.pushed|]. apply BufferedOrigin.fast_fixed; [reflexivity|].
        split; [exact (proj1 imported_return)|]. split; [exact caller_ready|].
        split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|].
        split; [exact (outer_links direct_start)|]. split; [exact DirectFrameWitness.one_row|].
        split; [exact (proj1 DirectFrameWitness.slots)|].
        change (argument_sources shared F direct_child).
        split; [intros n p b|intros n p h i];
          cbn [direct_child invoke row callee call_function call_arguments bindings SelectNine.Body.nine fn_params combine fold_left put lookup];
          destruct (name_eqb _ _); discriminate.
Qed.
Lemma wrong_relocation : ~ packet (fun _ => symbols).
Proof. intros (_ & _ & _ & (p & name & _ & _ & Rel & _) & _). vm_compute in Rel. discriminate. Qed.

Definition line33 := ins0 "call" [sym OverrideExample.symbol].
Lemma normal_return (accept : machine -> Prop) (step : option (action * machine)) p v s name :
  step = Some (Go p,v) ->
  ((exists t, step = Some (Go p,t) /\ accept t) \/
   exists why, step = Some (Halt (RuntimeStop name why),s) /\
     SelectFile.runtime_exception (RuntimeStop name why) s) -> accept v.
Proof. intros -> [(t & [= <-] & Ans)|(why & Bad & _)]; [exact Ans|discriminate]. Qed.

Theorem returned : here 33 u /\ get_reg S64 RSI u = 0 /\ packet rel /\
  file_step places (quiet 0 33) 33 (FunctionImage.routed_line files local_pc rel single line33) u = Some (Go 34,nine u) /\
  receive (extra:=nil) shared env SelectCrossExample.edge [WInt 0] ArenaEntry.m F saved direct_child k (nine u) /\
  here 34 (nine u) /\ get_reg S64 RDX (nine u) = 9.
Proof.
  split; [exact reached|]. split; [reflexivity|]. split; [exact admitted_here|].
  destruct (DeliveryProof.direct_delivery files local_pc (fun _ => O) rel single shared (fun _ _ => None)
    call BufferedOrigin.ordinary 33%nat u SelectCrossExample.edge row [WInt 0] ArenaEntry.m F input saved
    (manifest 8193) (spec_at 8193) admitted_here (returning _)) as (Miss & Out & Run).
  specialize (Run (quiet 0 33)).
  assert (Step : file_step places (quiet 0 33) 33 (FunctionImage.routed_line files local_pc rel single line33) u = Some (Go 34,nine u)) by reflexivity.
  split; [exact Step|]. split.
  { exact (normal_return (receive (extra:=nil) shared env SelectCrossExample.edge [WInt 0] ArenaEntry.m F saved direct_child k)
      _ _ _ u impl Step Run). }
  split; [|reflexivity].
  eapply FunctionImage.execute with (change:=None) (op:="call") (suf:=None) (args:=[sym OverrideExample.symbol]) (h:=quiet 0 33);
    [exact reached|reflexivity|reflexivity].
Qed.
