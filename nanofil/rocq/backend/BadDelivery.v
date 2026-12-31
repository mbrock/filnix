(** A registered helper can return the right value but corrupt the
    caller's frame pointer. We reject it on the packet from [Returning.reached_packet].
    No top theorem uses this route yet. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64ProcedureLoop Amd64File Gimso SelectRep SelectRuntime SelectStack SelectRetained
  SelectContext SelectFramed SelectFramedSafety SelectImport SelectMap SelectMapKeep
  SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossCut LibraryPolarity.
From Backend Require SelectNine LibraryMixed SelectCrossExample SelectMapStack LibraryOffer BufferedOrigin.
From Backend Require Import DeliveryDesign Returning.
Import ListNotations.
Local Open Scope Z_scope.

Definition bad u := set_reg S64 RBP (if get_reg S64 RBP u =? 1 then 2 else 1) (nine u).
Definition bad_run := mkLinkage symbols (call_helper (runtime (fun name u =>
  if String.eqb name impl then Some (bad u) else None))) (fun _ _ => None).
Definition bad_places : addresses bad_run code := Build_addresses bad_run code (address_of addresses1) (line_at addresses1)
  (address_word _ _ addresses1) (located _ _ addresses1) (covers _ _ addresses1)
  (returns_to _ _ addresses1) (enters_at _ _ addresses1) (external_at addresses1)
  (external_linked _ _ addresses1) (Amd64File.linked _ _ addresses1).

Lemma refuted : ~ per_entry (extra:=nil) shared bad_places env (manifest 8193) md call BufferedOrigin.ordinary.
Proof.
  intro P.
  assert (E : entry shared bad_places env (manifest 8193) md call BufferedOrigin.ordinary SelectCrossExample.edge row
    [WInt 0] ArenaEntry.m resume at_call frame).
  { destruct reached_packet as [[(r & Found & Tag & Key & Params & Res & Fast & Ext & [Miss (name & Seen & Plain & Other & _)] & Obj) Rest] _].
    split; [|exact Rest]. exists r. do 7 (split; [assumption|]). split; [|exact Obj].
    split; [exact Miss|]. exists (LibraryMixed.key inner r). rewrite Ext in Seen. injection Seen as <-.
    split; [exact Ext|]. auto. }
  specialize (P _ _ _ _ _ _ _ input saved_bytes E registered_stack).
  unfold answer in P.
  assert (H : call_helper bad_run (symbol_name row) at_call = Some (bad at_call)) by reflexivity.
  rewrite H in P.
  destruct P as (o & t & (K & ro & arrays & _ & (_ & _ & BP & _) & _) & _).
  vm_compute in BP. discriminate BP.
Qed.
