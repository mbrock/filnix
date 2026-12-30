(** The same compiled caller can use its own [[thunk]] or a strong
    definition in another file. We keep the caller's code fixed and
    change the provider and the relocation that the linker supplies. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop Amd64File Amd64Compiled
  SelectCrossEdge SelectCrossPair SelectCrossRun SelectStubExample FunctionImage.
From Backend Require Regs ImageViews DirectManifest SelectCrossImage OverrideExample SelectFamilies SelectDriver.
From Backend Require LibraryChoice LibraryMixed.
Import ListNotations.
Local Open Scope Z_scope.

Definition os := Eval vm_compute in match force_pieces (Regs.module_code_allocated md) with
  | Some out => out | None => [] end.
Definition everything (_ : func) := true.
Definition providers := [(inner,leaf_id)].
Definition spec_at dst := LibraryMixed.Spec 135 8194 dst (RClass W) [W].
Definition manifest dst n := if term_eqb n inner then Some (spec_at dst) else None.
Definition two := @ImageViews.constant 2 SelectCrossImage.shared.
Definition overridden owners := LibraryChoice.checks pair OverrideExample.locate OverrideExample.units
  OverrideExample.relocate two owners (fun _ => manifest 8193) source_id everything os.

Example strong : List.length (filter (SelectFamilies.fam_outside md) (SelectDriver.items md)) = 1%nat /\
  OverrideExample.relocate source_id OverrideExample.symbol = Some (address_of target 5) /\
  overridden providers = true /\ overridden [] = false.
Proof. vm_compute. repeat split. Qed.

Example strong_link : image_linked (DirectManifest.image pair two providers)
  OverrideExample.locate OverrideExample.units OverrideExample.relocate.
Proof. exact OverrideExample.linked_pair. Qed.

Example no_library_grant D c : LibraryChoice.grants pair OverrideExample.locate OverrideExample.relocate
  two providers (fun _ => manifest 8193) source_id D c everything.
Proof.
  intros x X Scope. split; [|discriminate].
  intros Outside n sig d args Req Miss. unfold LibraryMixed.runtime,LibraryGeneric.check,manifest. rewrite Miss.
  destruct (term_eqb n inner) eqn:Eq; [|discriminate]. apply term_eqb_eq in Eq. subst n. discriminate.
Qed.

Definition single : Fin.t 1 := Fin.F1.
Definition one := @ImageViews.constant 1 SelectCrossImage.shared.
Definition symbols n := if String.eqb n (getter_symbol "inner") then Some 8194 else symbol_address caller_rt n.
Definition runtime1 := mkLinkage symbols (call_helper caller_rt) (helper_stop caller_rt).
Definition addresses1 : addresses runtime1 SelectStubExample.code.
Proof.
  refine (Build_addresses _ _ (address_of caller) (line_at caller) (address_word _ _ caller)
    (located _ _ caller) (covers _ _ caller) (returns_to _ _ caller) (enters_at _ _ caller) (external_at caller) _ _).
  - intros x n At. cbn [caller link exact_addresses external_at] in At.
    destruct (Z.eqb_spec x 8193); [subst x|discriminate]. injection At as <-. now split.
  - intros n p At. change (symbols n = Some (address_of caller p)). unfold symbols.
    destruct (String.eqb_spec n (getter_symbol "inner")); [subst; discriminate|].
    cbn [caller_rt symbol_address]. now rewrite At.
Defined.
Definition reader (_ : Fin.t 1) := File md SelectStubExample.code runtime1 addresses1 SelectStubExample.env (fun _ => None).
Definition local_pc x := option_map (fun p => (single,p)) (line_at addresses1 x).
Definition local_check owners lib rel := LibraryChoice.checks reader local_pc (fun _ => O) (fun _ => rel)
  one owners (fun _ => lib) single everything os.

Example local_link : image_linked (DirectManifest.image reader one []) local_pc (fun _ => O) (fun _ => symbols).
Proof.
  assert (One : forall i : Fin.t 1, i = single).
  { intro i. refine (Fin.caseS' i (fun j => j = single) eq_refl _). apply Fin.case0. }
  split.
  - intros i n. right. left. split; [intros j q [Ne _]; apply Ne; now rewrite (One i),(One j)|reflexivity].
  - split.
    + intros i j n p q _ (_ & _ & P) (_ & _ & Q) _ _ _ _.
      rewrite (One i) in P |- *. rewrite (One j) in Q |- *. congruence.
    + intros i j n z q _ Bound _. now rewrite (One i),<-(One j) in Bound.
Qed.

Example thunk : symbols OverrideExample.symbol = Some (address_of addresses1 136) /\
  local_check [] (manifest 8193) symbols = true /\
  local_check [(inner,single)] (manifest 8193) symbols = false /\
  local_check [] (fun _ => None) symbols = false.
Proof. vm_compute. repeat split. Qed.

Example mismatch : local_check [] (manifest 8194) symbols = false /\
  local_check [] (manifest 8193) (fun n => if String.eqb n OverrideExample.symbol then Some 8193 else symbols n) = false.
Proof. vm_compute. split; reflexivity. Qed.
