(** The first function pointer calls back into the caller. The second
    names a function outside the file. The callback stores zero in its
    own local. The caller must still read 349 after both calls. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics IRNotation Validate ExternalCalls ExternalMachine.
From Backend Require Import SelectTerms OpenIR Gimso SelectDriver SelectFamilies.
From Backend Require Flavours.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

Definition remember := ir_fn{ "export" "remember"(P %"p", P %"first", P %"second", W %"again") -> (RClass L) {
  @"entry": alloca "cell" 8;
    %"write" : A = (CheckLocal (TAtom "cell") 0 8 Write 8);
    (RawStorePointer 0 (Tmp (TAtom "p")) (Tmp (TAtom "write")) local_store_effects)
    => br %"again" ? "call" : "read";
  @"call": %"one" : F = CheckFunction %"first"; rawcall void %"one"();
    %"two" : F = CheckFunction %"second"; rawcall void %"two"() => goto "read";
  @"read": %"addr" : A = (CheckLocal (TAtom "cell") 0 8 Read 8);
    %"saved" : P = (RawLoadPointer 0 local_load_effects) %"addr";
    %"result" : L = Ptoi %"saved" => ret %"result"
} }.

Definition callback := ir_fn{ "export" "callback"() -> RVoid {
  @"entry": call %"n" : L = $"remember"(P #0, P #0, P #0, W #0) => ret void
} }.

Definition program := [IFunc remember; IFunc callback].
Example accepted : validated program /\ all_in_family (family_with true false) program = true /\
  all_in_family family program = false /\ all_in_family plain_caller_family program = false.
Proof. vm_compute. easy. Qed.

Definition first := mkPtr 256 (Fn (TAtom "callback")).
Definition second := mkPtr 512 (Fn (TAtom "outside")).
Definition env := mkGenv program [(TAtom "callback",first); (TAtom "outside",second)] (fun _ _ => None).
Definition site := mkCallSite (TAtom "call") CVoid (TAtom "outside") [] [] ir{ goto "read"}.
Definition empty := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None).

Lemma answer m : LocatedMemory.canonical_memory m -> Flavours.flagged env site [] m RetVoid m.
Proof.
  intro Bytes. split.
  - exists [],m,[],[],[],[]. split; [constructor|]. split; [intros; contradiction|].
    split; [intros; contradiction|]. split; [apply local_effect_refl|].
    split; [exact Bytes|]. split; [reflexivity|constructor].
  - intros flag H. exists flag,[]. split; [reflexivity|]. split; [exact H|intros; reflexivity].
Qed.

Definition finishes c := exists last, open_reachable Flavours.flagged env c last /\ final env last (Ret (WInt 349)).

Lemma advance c :
  match step env c with
  | Next d => finishes d
  | Fresh q k => exists b, fresh (c_mem c) q b /\ finishes (k b)
  | Done o => o = Ret (WInt 349)
  | Stuck _ => exists d, open_step Flavours.flagged env c d /\ finishes d
  end -> finishes c.
Proof.
  destruct (step env c) eqn:Step; unfold finishes.
  - intros (last & Run & End). exists last. split; [|exact End].
    eapply rt_trans; [apply rt_step; apply open_core; exact (step_next _ _ _ Step)|exact Run].
  - intro E. exists c. split; [apply rt_refl|unfold final; now rewrite Step,E].
  - intros (b & Fresh & last & Run & End). exists last. split; [|exact End].
    eapply rt_trans; [apply rt_step; apply open_core; exact (step_fresh _ _ _ _ _ Step Fresh)|exact Run].
  - intros (d & One & last & Run & End). exists last. split; [|exact End].
    eapply rt_trans; [apply rt_step; exact One|exact Run].
Qed.

Example returned : exists fr,
  call_frame remember [WPtr (mkPtr 349 CNone); WPtr first; WPtr second; WInt 1] = Some fr /\
  finishes (mkConfig fr [] empty (-1)).
Proof.
  eexists. split; [reflexivity|].
  do 2 (apply advance; lazy -[finishes fresh Flavours.flagged]).
  exists 16. split; [repeat split; vm_compute; easy|].
  do 10 (apply advance; lazy -[finishes fresh Flavours.flagged]).
  exists 32. split.
  { repeat split; try (vm_compute; easy). intros b r Found.
    change (object_region b [mkRegion (Oid 16 O) 24 Stack Live] = Some r) in Found.
    cbn [object_region] in Found. destruct (oid_eqb _ _) in Found; [injection Found as <-; intros _ Bad; discriminate|discriminate]. }
  do 11 (apply advance; lazy -[finishes fresh Flavours.flagged]).
  eexists. split; [eapply open_return with (site:=site) (xs:=[]) (o:=RetVoid)|].
  - right. split; [reflexivity|]. exists (TAtom "two"),512. repeat split.
  - reflexivity.
  - apply answer. intro x.
    change (0 <= m_bytes (store_bytes (allocated (store_bytes (allocated empty (local_req 8) 16) 16 8 349) (local_req 8) 32) 32 8 0) x < 256).
    refine (LocatedMemory.store_bound _ _ _ _ (LocatedMemory.allocated_memory _ _ _
      (LocatedMemory.store_bound _ _ _ _ (LocatedMemory.allocated_memory empty _ _ _))) x).
    intros a. change (0 <= 0 < 256). lia.
  - reflexivity.
  - do 6 (apply advance; lazy -[finishes fresh Flavours.flagged]). reflexivity.
Qed.
