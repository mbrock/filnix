(** A leaf can call a runtime helper but cannot transfer control to
    another file. The empty request relation rules out that transfer
    during both [[snapshot]] promotion and the private body. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Syntax Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectImport SelectCrossEdge FunctionImage FileCuts ImageViews SelectFile Located OpenLocated SelectTrack SelectDriver SelectRouting.
From Backend Require LinkedIR ImagePolicy SelectRun ImageRoutes ImageOpcode PacketRoot Ledger NextChoice.
From Backend Require ProviderCursor BufferEntry.
From Backend Require PacketManifest PacketAccess.
Import ListNotations.
Local Open Scope string_scope.

Section Driver.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Let E := LinkedIR.E_link L.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Let pol := SelectRun.Policy (ImagePolicy.prefix files locate relocate i) (ImagePolicy.leaves files locate relocate i)
  (fun _ _ _ _ _ => False) (fun _ _ => True).
Hypothesis Linked : image_linked files locate units relocate.
Variable services : services_at files locate V i.
Definition mode := ImageRun (addr A) pol (fun x => locate x = None)
  (ImagePolicy.extend files locate units relocate w L i)
  (ImageOpcode.ordinary files locate relocate i)
  (ImageRoutes.runtime files locate units relocate V i Linked services).
From Backend Require ReturnCut SelectReturn ProviderDelivery.
Variable c : function_call.
(** The adapter returns its result through the packet. *)
Definition result := ProviderDelivery.result E w (env A).
From Backend Require ProviderDriver.
Local Abbreviation ask := (SelectRun.request pol).
Let extend := ImagePolicy.extend files locate units relocate w L i.
Definition cursor := ProviderDriver.cursor (extra:=nil) files locate units relocate V L i ask extend Linked services c result.
Definition enter := ProviderDriver.enter (extra:=nil) files locate units relocate V L i ask extend Linked services c result.
Definition label := ProviderDriver.label (extra:=nil) files locate units relocate V L i ask extend Linked services c result.
Definition inside := ProviderDriver.inside (extra:=nil) files locate units relocate V L i ask extend Linked services c result
  (fun _ _ _ _ bad => False_rect _ bad).
Definition audit := ProviderDriver.audit (extra:=nil) files locate units relocate V L i ask extend Linked services c result
  (fun _ _ _ _ bad => False_rect _ bad).
Lemma stays_here p u x : cursor p u -> nth_error (code A) p = Some x -> foreign files locate relocate i x u = None.
Proof.
  intros H At. assert (Local : stays mode x u).
  { inversion H as [p0 u0 Body|p0 u0 op suf args y Here Stay]; subst.
    2: { fold A in Here. rewrite Here in At. injection At as <-. exact Stay. }
    destruct Body as (_ & cut & rep & l & _ & _ & Tree).
    change (SelectRun.tree (addr A) E pol BufferEntry.owned result (env A) (layout_of (program A)) c cut rep false l p u) in Tree.
    inversion Tree as [|l0 m p0 u0 name Here Move Tail|l0 p0 u0 op suf args y Here Access Stay Next Halted Progress|
      l0 p0 u0 op suf args accept y Here Access Leave Ask Resume]; subst; fold A in Here; rewrite Here in At; injection At as <-.
    - reflexivity.
    - exact Stay.
    - contradiction. }
  change (ImagePolicy.leaves files locate relocate i x u = false) in Local. unfold ImagePolicy.leaves in Local.
  destruct (foreign _ _ _ _ _ _); [discriminate|reflexivity].
Qed.
End Driver.
