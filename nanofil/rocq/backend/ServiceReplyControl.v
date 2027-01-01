(** The IR permits either status for the same call and store. The
    helper writes 42 into the actual result cell. A caller that chose
    43 independently would pass the IR check but fail delivery. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalCalls ExternalMachine.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Flow SelectTerms
  SelectRep SelectImport OpenIR ReplayWitness ServiceRequest.
From Backend Require LocatedMemory SelectInline SelectIndirectLink SelectLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ask := Ask 4096 (TAtom "q") (TAtom "entry") (CResult (TAtom "r") W)
  [Arg W (Tmp (TAtom "x"))] [] (JRet (Tmp (TAtom "r"))) [WInt 13].
Definition choice : OpaqueService.service := fun g b d a xs m o t =>
  save g b d a xs m (Ret (WInt 42)) t /\ (o = Ret (WInt 42) \/ o = Ret (WInt 43)).

Lemma allowed n : n = 42 \/ n = 43 ->
  exists e, OpaqueService.returns [root] choice ge cfg (reply ask (Ret (WInt n)) written) e.
Proof.
  intro Either. exists (put (TAtom "r") (WInt n) (fr_env (c_frame cfg))).
  split; [vm_compute; repeat split|]. split; [reflexivity|]. split.
  - split.
    + split; [reflexivity|]. split; [eexists; reflexivity|]. split; [eexists; reflexivity|].
      exists 13. repeat split.
    + destruct Either as [Eq|Eq]; subst n; auto.
  - split.
    + intros s Result. exists [],heap,[],[mkSpan root 4],[],[WInt n]. split; [constructor|].
      split; [intros a [<-|[]]; apply global_cap; now left|]. split; [intros b []|]. split.
      * apply local_store_bytes. intros a Inside. left. exists (mkSpan root 4).
        split; [now left|]. split; [|exact Inside]. split; [cbn; lia|].
        exists (Oid 64 O),(mkRegion (Oid 64 O) 68 Heap Live). repeat split.
      * split; [apply LocatedMemory.store_bound; intro; cbn; lia|].
        split; [rewrite Result; destruct Either as [Eq|Eq]; subst n; repeat split; cbn; lia|constructor; [exact I|constructor]].
    + destruct Either as [Eq|Eq]; subst n; reflexivity.
Qed.

Definition input := mkMachine (fun _ => 0) (fun _ => false) (fun _ => 0) (fun _ => true).
Definition output := set_reg S64 RDX 8 (set_bytes (write_at S64 (bytes input) (SelectInline.offset false 0) 42) input).
Definition runtime := mkLinkage (fun _ => None)
  (fun key _ => if String.eqb key "adapter" then Some output else None) no_stops.
Definition child := invoke (Binding "adapter" send ge) (actual ask) heap input 128.

Example one_reply w K ro :
  (exists e, OpaqueService.returns [root] choice ge cfg (reply ask (Ret (WInt 42)) written) e) /\
  (exists e, OpaqueService.returns [root] choice ge cfg (reply ask (Ret (WInt 43)) written) e) /\
  call_helper runtime "adapter" input = Some output /\
  SelectIndirectLink.library_payload w K written ro child output (dest ask) (Ret (WInt 42)) (Ret (WInt 42)) /\
  forall F k v, call_helper runtime "adapter" input = Some v ->
    ~ SelectLibrary.library_delivery F w child k v (continuation here ask) (Ret (WInt 43)) written.
Proof.
  split; [apply allowed; now left|]. split; [apply allowed; now right|]. split; [reflexivity|]. split.
  - split; [change (8 <= 8 < 2^64); lia|]. exists 42,0,CNone. split; [split; reflexivity|].
    split; [left; left; split; [constructor|now left]|]. repeat split.
  - intros F k v Call (K' & ro' & arrays & _ & _ & _ & _ & (body & _ & x & lw & cap & [Cell _] & _ & _ & Result) & _).
    change (Some output = Some v) in Call. injection Call as Eq. subst v.
    change (42 = x) in Cell. subst x. discriminate Result.
Qed.
