(** A caller can save a pointer, free the object and then pass the
    pointer to a function in another file. That function must accept
    the marker the collector put in place of the old [[lower]]. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Machine Amd64Flow Amd64File Amd64Procedure Gimso SelectRep
  SelectStack SelectRuntime SelectContext.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Step Amd64Compiled
  Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64NativeHeap SelectFootprint.
From Backend Require SelectFramedCall SelectFramedExample SelectGetterExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma private_inside F w c v t : entered F w c -> private_change (call_machine c) v t ->
  private_change (outer F) v t.
Proof.
  intros (_ & _ & _ & _ & _ & Limit & TLS & Below & _) Change x Out.
  apply Change. unfold cc,cc_at in *. rewrite Limit,TLS. lia.
Qed.

Theorem private_rebased F w c o image floor : outermost w o image floor -> outer F = call_machine o ->
  entered F w c -> forall v t m, represents_memory w v m -> private_change (call_machine c) v t ->
  represents_memory w t m /\
  lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).
Proof.
  intros Outer Base Entry v t m Hist Change. pose proof (private_inside _ _ _ _ _ Entry Change) as Inside.
  destruct Entry as (_ & _ & _ & _ & _ & _ & TLS & _). rewrite TLS,Base. rewrite Base in Inside.
  exact (private_writes _ _ _ _ Outer v t m Hist Inside).
Qed.

Import SelectFramedCall.Redirect.
Definition origins := (None,1536,1792) :: sample_origins "inner" 109.
Definition model := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  (fun v mem => mem = m /\ accessible S32 32 v = true)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) origins 2064 (fun _ => None)
  (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0).

(** The caller saved 2064 at address 131464. Neither an object nor
    a function has that address. We check the frame separately from
    the arguments so the test depends only on the saved word. *)
Example singleton_slot return_address :
  let v := push_address before return_address in
  traced_slot model v (saved_origin v) 2064 /\
  object_region (Oid 2064 O) (m_regions m) = None /\
  (forall n, function_lower model n <> Some 2064) /\
  caller_roots model (plain (fun _ => False)) v m.
Proof.
  intro v. split.
  { exists 131448,1536. split; [apply current; discriminate|]. split; [discriminate|].
    split; [exists None; now left|]. exists 0. repeat split; reflexivity. }
  split; [reflexivity|]. split; [intros; discriminate|].
  assert (Only : forall p o, linked_frame v (saved_origin v) p o -> p = 131448 /\ o = 1536).
  { intros p o Link. induction Link as [Top|p o Link [-> _] NZ]; [split; reflexivity|].
    exfalso. apply NZ. reflexivity. }
  split; [exists [131448]; split; [reflexivity|split; [discriminate|reflexivity]]|]. split.
  - intros p o Link. destruct (Only _ _ Link) as [-> ->].
    split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. split; [reflexivity|].
    split; [exists None; now left|]. split; [change (131432+8 <= 131448); lia|].
    split; [apply sample_frame; [reflexivity|lia]|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [change (0+0 <= 1); lia|reflexivity].
  - split; [split; [intros k i Bad; contradiction|split; intros; contradiction]|].
    split.
    { intros p o Link. destruct (Only _ _ Link) as [-> ->]. split; [intros; change (1 < 2^32-1); lia|].
      intros i (_ & _ & Range). change (1 <= i < 1) in Range. lia. }
    intros b (p & o & Link & _ & _ & i & Range & _ & Word) Nonzero.
    destruct (Only _ _ Link) as [-> ->]. change (0 <= i < 1) in Range.
    assert (i = 0) by lia. subst i. change (2064 = b) in Word. subst b.
    right. right. left. repeat split; try reflexivity; discriminate.
Qed.

(** The runtime may restrict a helper to the original caller. A new
    return address alone then prevents the callee from borrowing the
    same storage under its own name. *)
Example original_loan c name v : c <> SelectFramedExample.c ->
  borrows SelectFramedExample.model SelectFramedExample.c name v /\
  ~ borrows SelectFramedExample.model c name v.
Proof. intro Different. split; [reflexivity|exact Different]. Qed.

(** ## The callee reads a redirected argument

    The pointer still holds address 64, but the collector has marked
    the object as freed. We compile the callee separately and check
    that it accepts the pointer with the caller's return address on the stack. *)

Definition runtime := mkLinkage (sample_symbol origins) (fun _ _ => None) (fun _ _ => None).

Example accepted : honest model runtime.
Proof.
  constructor; try reflexivity; try (unfold contract; intros; contradiction);
    try (try unfold contract; try unfold atomic_update; intros; match goal with H : checked_input _ _ _ |- _ => apply checked_valid in H; contradiction end).
  - intros n g flag Bad. discriminate.
  - intros n which o info [E|[E|[E|[]]]]; [discriminate| |]; inversion E; subst; split; reflexivity.
  - intros n b Bad. discriminate.
  - intros n sig entry Bad. discriminate.
  - intros n b v mem Bad. discriminate.
  - intros v mem [_ M]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|exact M].
Qed.

Definition md := [IFunc inner].
Definition output := Eval vm_compute in
  match force_pieces (module_code_allocated md) with Some os => os | None => [] end.
Definition listing := output_lines output.

Section Callee.
Let s := push_address before (sample_address 25).
Let c := mkFunctionCall (symbol spec) inner xs m s.

Lemma fast {rt'} (link : addresses rt' listing) pc v :
  returns_outside link c -> amd64_reaches link c pc v -> (pc <= 16)%nat.
Proof.
  eapply (SelectGetterExample.getter_only link (fun p => (p <= 16)%nat) 16 16 c 12);
    try reflexivity; [vm_compute; repeat constructor].
Qed.

Example redirected_ready : SelectRuntime.ready_all model md c.
Proof.
  assert (Only : forall b obj, object_region b (m_regions m) = Some obj -> b = Oid 64 O /\ obj = mkRegion (Oid 64 O) 64 Heap Freed).
  { intros b obj Found. cbn [m m_regions object_region r_id] in Found.
    destruct (oid_eqb (Oid 64 O) b) eqn:E; [apply oid_eqb_eq in E; injection Found as D; auto|discriminate]. }
  split; [constructor; try solve [intro Bad; exfalso; now apply Bad]|].
  - split; [|split; [constructor; [reflexivity|constructor]|]].
    2: { intros g i [E|[]] Found. injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec, (Amd64AuditWorld.World s m (fun _ => false) (fun _ => CNone)).
    do 4 (split; [reflexivity|]). split; [|reflexivity]. split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|].
      intro Fits. constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [intros i [Bad|[Bad|[]]]; discriminate|].
      split; [exact (proj2 (proj2 (proj2 (singleton_slot (sample_address 25)))))|]. split.
      { unfold public_packet. cbn zeta. apply paired_one. split; [reflexivity|].
        exists 2064. split; [reflexivity|]. left. right. exists (Oid 64 O),(mkRegion (Oid 64 O) 64 Heap Freed).
        repeat split; try reflexivity; discriminate. }
      split; [intros; discriminate|]. split.
      * split.
        -- intros fn [E|[]] which Kind. injection E as Eq. subst fn.
           destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
             [right; left; reflexivity| |right; right; left; reflexivity|];
             intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split.
        -- split; [intros o info (key & [E|[E|[E|[]]]]); injection E as A B C; subst; vm_compute; easy|].
           intros x Meta. split; [reflexivity|].
           change (~ (131072-stack_slack <= x < 131432+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). unfold stack_slack.
           destruct Meta as [Range|[(o & info & (key & Entry) & Range)|[(n & b & Bad & _)|(b & Bad & _)]]];
             [change (2064-16 <= x < 2064) in Range; lia| |discriminate|contradiction].
           change (In (key,o,info) origins) in Entry.
           destruct Entry as [E|[E|[E|[]]]]; injection E as A B C; subst; unfold sample_address in *; lia.
      * split.
        { split; [intros lw b flag (d & r & addr & Bad & _); contradiction|].
          split; [intros lw n (d & r & addr & Bad & _); contradiction|].
          split; [intros lw n (d & r & addr & Bad & _); contradiction|].
          split; [intros k i Bad|intros x (k & i & Bad & _)]; contradiction. }
        split; [intros x Meta b obj Bad; contradiction|apply empty_registration].
  - split; reflexivity.
  - intros n b x Bad. discriminate.
  - intro x. change (0 <= 0 < 256). lia.
  - split; intros b obj Found; destruct (Only _ _ Found) as [-> ->]; vm_compute; easy.
  - reflexivity.
  - split; [intros n lk addr items link flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n g sig (((h & b & d & [E|[]] & B & I) & _) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n ((g & b & d & args & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros v t mem [-> M] Change. split; [split; [reflexivity|]|reflexivity].
    apply all_mapped_spec. intros i I. destruct (Change (32+i)) as [_ Map].
    + change (0 <= i < 4) in I. change (~ (131072-stack_slack <= 32+i < 131432 \/ 128+16 <= 32+i < 128+24 \/ 256 <= 32+i < 768)).
      unfold stack_slack. lia.
    + rewrite Map. exact (proj1 (all_mapped_spec _ _ _) M i I).
  - intros v t mem K ro arrays b obj addr z value [-> _] _ _ Found. destruct (Only _ _ Found) as [_ ->]. discriminate.
  - intros v t mem K ro arrays b obj addr p lw [-> _] _ _ _ Found. destruct (Only _ _ Found) as [_ ->]. discriminate.
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
  - intros rt' code' link pc l name v mem _ (out & Build & Eq & _) Outside Reach Here Actual _ _ _.
    assert (Compiled : force_pieces (module_code_allocated md) = Some output) by (vm_compute; reflexivity).
    rewrite Compiled in Build. injection Build as E. subst out code'.
    pose proof (fast link pc v Outside Reach) as Bound.
    assert (NoCalls : forallb (fun j => match nth_error listing j with
      | Some line => andb (match helper_form line with Ins "call" None _ => false | _ => true end)
          (match file_decode listing line with Some (Extra (Indirect _)) => false | _ => true end)
      | None => false end) (seq 0 17) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in NoCalls; [|apply in_seq; lia]. fold listing in Here. rewrite Here in NoCalls.
    apply Bool.andb_true_iff in NoCalls as [NoCalls NoIndirect].
    destruct Actual as [[_ Form]|[addr [Decode _]]].
    + rewrite Form in NoCalls. discriminate.
    + fold listing in Decode. rewrite Decode in NoIndirect. discriminate.
Qed.
End Callee.
