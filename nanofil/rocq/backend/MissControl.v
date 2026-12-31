(** A compiled sender passes 4294967303 to a variadic function with a
    32-bit first parameter. The [[fast-generic-convention|adapter]] binds seven and retains the
    original word for the snapshot. The provider also imports a sink,
    so the loader must find that function in its inventory.
    No top-level theorem uses this example. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectContext
  SelectCrossEdge FunctionImage ImageViews.
From Backend Require BufferedOrigin DirectInventory MachineReplay.
From Backend Require Import RelayFirst Eligible MissEntry BackingStep FromMiss.
Import ListNotations RelayFirst.Pair.
Local Open Scope Z_scope.

(** The destination environment describes the actual compiler output. *)
Lemma destination : built (files j).
Proof.
  change (built B). split; [vm_compute;reflexivity|]. split.
  - split.
    + intros f [E|[]]. injection E as <-. vm_compute; reflexivity.
    + intros f pl rc bs block op [E|[]] _ _ _. injection E as <-. intros [<-|[]].
      intros [<-|[<-|[]]]; exact I.
  - split.
    + assert (Code : b = MachineReplay.listing dst) by (vm_compute;reflexivity).
      change (compiles_to_amd64 dst b). rewrite Code. refine (MachineReplay.compiled dst _ _).
      * rewrite <- Code. discriminate.
      * rewrite <- Code. vm_compute; reflexivity.
    + apply function_environment.
      * intros n (f & block & d & [E|[]] & H & Op). injection E as <-.
        destruct H as [<-|[]]. destruct Op as [Bad|[Bad|[]]]; discriminate.
      * split; [reflexivity|]. split.
        -- intros s ptr [Eq|[]]. injection Eq as <- <-. vm_compute; easy.
        -- intros x m r m' _ Bad. discriminate.
Qed.

(** The miss supplies the private entry and the anchor for a nested call. *)
Example converted : DirectInventory.anchor mw first child /\
  exists s K ro words rc, entry mw dst child K ro s [WInt 7] words rc.
Proof.
  assert (Check : DirectInventory.check (at_file V j) dst (call_machine first) = true) by (vm_compute;reflexivity).
  assert (Anchor : DirectInventory.anchor (active_world V i empty_frame) first first).
  { split; [reflexivity|]. intros x _. split; reflexivity. }
  assert (Test : eligible dst narrow = true) by (vm_compute;reflexivity).
  destruct (from_miss files locate no_reloc V link i p u j 60 empty_frame first BufferedOrigin.ordinary
    saved_bytes child mode receipt first destination Check Anchor (initial _ _ _ caller_ready) RelayFirst.space Test instance)
    as (Next & _ & s & F & ys & words & pl & rc & Bound & _ & _ & Entry & _).
  split; [exact Next|]. unfold mode in Bound. injection Bound as <-. do 5 eexists. exact Entry.
Qed.
