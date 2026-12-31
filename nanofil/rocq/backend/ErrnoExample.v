(** A library can return the same thread's errno cell twice. Neither
    getter receives a pointer, and a later failing call writes the cell
    without receiving it. If the program frees the cell first, the same
    checked store traps before changing any bytes.

    This example runs the open IR and checks a hand-built service. It
    does not construct a linked image that meets the private-root premises. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Ops Semantics Validate Walk Identity
  ExternalCalls ExternalMachine IRNotation.
From Backend Require Import Amd64Machine Gimso OpenIR.
From Backend Require PrivateHeap LocatedMemory Provider Amd64Flow Amd64File Amd64Word.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition twice := ir_fn{ "export" "twice"() -> (RClass P) {
  @"first": call %"p":P = $"__errno_location"() => goto poll "second";
  @"second": call %"q":P = $"__errno_location"() => goto poll "fail";
  @"fail": call %"r":W = $"fail"() => ret %"q"
} }.
Definition release := ir_fn{ "export" "release"() -> (RClass W) {
  @"first": call %"p":P = $"__errno_location"() => goto poll "drop";
  @"drop": call void $"free"(P %"p") => goto poll "fail";
  @"fail": call %"r":W = $"fail"() => ret %"r"
} }.
Definition md := [IFunc twice; IFunc release].
Definition ge := mkGenv md [] free_res.
Definition cell := mkPtr 64 (Obj (Oid 64 O)).
Definition heap life := mkMem (fun _ => 0)
  [mkRegion (Oid 64 O) (match life with Live => 80 | Freed => 64 end) Heap life]
  (fun _ => Obj (Oid 64 O)) (fun _ => None).
Definition entry f := mkFunctionCall "entry" f [] (heap Live)
  (mkMachine (fun _ => 0) (fun _ => false) (fun _ => 0) (fun _ => false)).
Definition getter label result next := mkCallSite (TAtom label) (CResult (TAtom result) P)
  (TAtom "__errno_location") [] [] (JGoto (Poll (TAtom next))).
Definition failure x := mkCallSite (TAtom "fail") (CResult (TAtom "r") W) (TAtom "fail") [] [] (JRet (Tmp (TAtom x))).
Definition written := store_bytes (heap Live) 64 4 13.
Local Abbreviation effect := (E_roots [cell]).

Example registered : PrivateHeap.registered [cell] (heap Live).
Proof.
  intros p [<-|[]]. exists (Oid 64 O),(mkRegion (Oid 64 O) 80 Heap Live). split; [reflexivity|left;now split].
Qed.

Example compiled : validated md /\ exists code, compiles_to_amd64 md code.
Proof. split; [vm_compute; reflexivity|]. eexists _,_. split; [vm_compute; reflexivity|]. split; [reflexivity|vm_compute; reflexivity]. Qed.

Lemma get label result next : effect ge (getter label result next) [] (heap Live) (Ret (WPtr cell)) (heap Live).
Proof.
  exists [],(heap Live),[mkSpan cell 4],[],[],[WPtr cell]. split; [constructor|].
  split; [intros s [<-|[]]; apply global_cap; now left|]. split; [intros b []|].
  split; [apply local_effect_refl|]. split; [intro a; cbn; lia|]. split; [repeat split; cbn; lia|].
  constructor; [right; left; exists (mkSpan cell 4); split; [now left|reflexivity]|constructor].
Qed.

Lemma fail : effect ge (failure "q") [] (heap Live) (Ret (WInt (2^32-1))) written.
Proof.
  exists [],(heap Live),[],[mkSpan cell 4],[],[WInt (2^32-1)]. split; [constructor|].
  split; [intros s [<-|[]]; apply global_cap; now left|]. split; [intros b []|]. split.
  - split; [intros b r H; now exists r|]. split; [intros b r H; exists r; auto|].
    split; [|intro; now left]. intros a Outside. split; [|reflexivity].
    cbn [written store_bytes m_bytes]. destruct ((64 <=? a) && (a <? 64+4))%bool eqn:B; [|reflexivity].
    exfalso. apply Outside. left. exists (mkSpan cell 4). split; [now left|]. split.
    + split; [cbn; lia|]. exists (Oid 64 O),(mkRegion (Oid 64 O) 80 Heap Live). repeat split.
    + apply andb_true_iff in B as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi. exact (conj Lo Hi).
  - split; [apply LocatedMemory.store_bound; intro; cbn; lia|]. split; [repeat split; cbn; lia|].
    constructor; [exact I|constructor].
Qed.

Local Ltac core := eapply rt_trans; [apply rt_step,open_core,step_next; vm_compute; reflexivity|].
Local Ltac receive s h := eapply rt_trans; [apply rt_step; eapply open_return with (site:=s);
  [left; repeat split|reflexivity|exact h|vm_compute; reflexivity]|].

Example returned : open_ir_finishes effect ge (entry twice) (Ret (WPtr cell)) written /\
  store_res Ww (heap Live) 64 (ptr_cap cell) (WInt 13) = Some (ok,written) /\
  load_bytes written 64 4 = 13 /\ m_aux written 64 = m_aux (heap Live) 64.
Proof.
  split; [|repeat split]. eexists _, (-1), _. split; [reflexivity|]. split; [lia|]. split.
  - unfold open_reachable. core. receive (getter "first" "p" "second") (get "first" "p" "second").
    do 2 core. receive (getter "second" "q" "fail") (get "second" "q" "fail").
    do 2 core. receive (failure "q") fail. apply rt_refl.
  - split; vm_compute; reflexivity.
Qed.

Definition attempt m := store_res Ww m (ptr_addr cell) (ptr_cap cell) (WInt 13).
Definition rejection m (_ : string) (_ : machine) why :=
  why = Provider.CapabilityCheck /\ attempt m = Some (RTrap OutOfBounds,m).
Definition service m (reply : Memory.mem -> machine -> machine) := Amd64Flow.mkLinkage (fun _ => None)
  (fun _ u => match attempt m with Some (RVal _,t) => Some (reply t u) | _ => None end)
  (fun _ _ => match attempt m with Some (RTrap _,_) => Some Amd64Flow.LibraryAbort | _ => None end).

Example after_free : exists c, open_ir_reaches effect ge (entry release) c /\
  external_site ge c (failure "r") /\ c_mem c = heap Freed /\
  attempt (c_mem c) = Some (RTrap OutOfBounds,c_mem c) /\
  forall u, Provider.stopped (rejection (c_mem c)) "fail" u 0 Amd64Flow.LibraryAbort /\
    forall reply pc, Amd64File.helper_result (service (c_mem c) reply) pc "fail" u =
      Some (Amd64File.Halt (Amd64File.RuntimeStop "fail" Amd64Flow.LibraryAbort),u).
Proof.
  eexists. split.
  - eexists _,(-1). split; [reflexivity|]. unfold open_reachable.
    core. receive (getter "first" "p" "drop") (get "first" "p" "drop"). do 5 core. apply rt_refl.
  - split; [repeat split|]. split; [reflexivity|]. split; [reflexivity|].
    intro u. split; [|intros; reflexivity]. unfold Provider.stopped,get_reg. cbn zeta.
    rewrite (proj2 (Z.ltb_ge _ _) (proj1 (Amd64Word.wrap_range Amd64Word.S64 (regs u RDX)))).
    split; reflexivity.
Qed.
(** With no private root the getter cannot return this existing object.
    A fresh allocation would carry a different identity. *)
Example no_root : ~ E_safe ge (getter "first" "p" "second") [] (heap Live) (Ret (WPtr cell)) (heap Live).
Proof.
  intros (born & u & src & wr & rel & ys & Grow & Offer & _ & _ & _ & [-> _] & Results).
  assert (Empty : forall c, ~ supplied [] [] (heap Live) c).
  { intros c H. induction H; contradiction. }
  assert (No : forall s, In s src -> False).
  { intros s H. apply (Empty (ptr_cap (span_ptr s))). apply Offer,in_or_app. now left. }
  inversion Results as [|x xs A _]; subst. destruct A as [Bad|[(s & I & _)|[(s & a & I & _)|(b & I & Eq)]]].
  - discriminate.
  - exact (No s I).
  - exact (No s I).
  - destruct Eq as [Eq|Eq]; [injection Eq as <-|discriminate].
    assert (Ok : regions_ok (heap Live)).
    { split; intros b r; cbn [heap m_regions object_region r_id]; destruct (oid_eqb (Oid 64 O) b) eqn:B;
        try discriminate; apply oid_eqb_eq in B; subst b; intros [= <-]; cbn; try discriminate; lia. }
    destruct (grows_memory _ _ _ Grow Ok) as (_ & _ & _ & Old & _).
    exact (proj1 (Old (Oid 64 O) (mkRegion (Oid 64 O) 80 Heap Live) eq_refl) I).
Qed.
