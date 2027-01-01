(** This caller fills memory with nonzero bytes. The compiled function
    can still initialize a local variable in its stack [[frame]]. The
    interpreter requests [[fresh]] storage for the same variable. It
    can proceed because the allocator clears the bytes it hands out. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64File Amd64Compiled
  Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Gimso SelectDriver
  SelectRuntime Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectFootprint
  SelectFunctionArgument Amd64ProcedureLoop Amd64Checks Amd64Step Amd64Published SelectLocalSpace.
From Backend Require SelectGetterExample PlainHandles.
Import ListNotations Argument.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Body.
Import IRNotation.
Definition f := ir_fn{ "export" "is_null"() -> (RClass L) { @"start": alloca "cell" 8 => ret #2 } }.
End Body.
Import Body.
Definition md := [IFunc f].
Definition listing := Eval vm_compute in match force_pieces (module_code_allocated md) with
  | Some out => output_lines out | None => [] end.
Definition dirty := mkMem (fun _ => 1) [] (fun _ => CNone) (fun _ => None).
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) f) in
  lazymatch value with Some ?x => exact x end.
Defined.
(** Both origin records count one local object. *)
Definition s := mkMachine (regs Argument.s) (flags Argument.s)
  (fun x => if x =? 1064 then 1 else if x =? 1320 then 1 else image x) (mapped Argument.s).
Definition request := mkFunctionCall (symbol spec) f [] dirty s.

(** We keep the original entry conditions here so that tightening the
    contract cannot silently remove the counterexample. The original
    arena also required every registered object to occupy a heap slot. *)
Module Prior.
Import SelectRuntime.
Record ready (w : world) md c : Prop := {
  initial_call : FileCall.admitted_for (function_lower w) (fun K ro =>
    caller_roots w K (call_machine c) (call_memory c) /\ public_packet w c K ro /\
    cache_state w K (call_memory c) ro (call_machine c) /\
    origin_tables w md (call_machine c) /\
    shadow_rules w (call_machine c) K (call_memory c) (arrays_of (call_machine c)) (call_machine c) /\
    protected_apart w (call_machine c) K (call_memory c) (arrays_of (call_machine c)) (call_machine c) /\
    registration (registered_frame w) w c K ro) md c;
  initial_history : represents_memory w (call_machine c) (call_memory c);
  function_space : forall n b x, function_lower w n = Some b -> function_bytes w n b x -> ~ lent c x;
  (** A load needs a byte bound even at addresses outside the objects
      that the runtime currently represents. *)
  initial_bytes : LocatedMemory.canonical_memory (call_memory c);
  (** A [[renew]] compares addresses within the 48-bit address space.
      Every object must fit there, and a freed object must have empty
      bounds so that even a one-sided check detects the free. *)
  initial_regions : Runtime.objects_fit (m_regions (call_memory c)) /\
    Runtime.freed_empty (m_regions (call_memory c));
  (** This theorem excludes a call made from inside a global initializer. *)
  initial_generation : lock_state w (bytes (call_machine c)) (tls (call_machine c)) = released;
  initial_data : data_tables w md c;
  initial_functions : forall n, local_value md n -> exists b, function_lower w n = Some b;
  initial_fast : forall n g sig, local_fast md n g sig -> exists entry, fast_object w n = Some (sig,entry);
  initial_import : forall n, outside_name md n -> imported w n = true /\ exists b, function_lower w n = Some b;
  private_stable : forall v t m, represents_memory w v m -> private_change (call_machine c) v t ->
    represents_memory w t m /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c));
  (** A scalar store changes the payload on both machines. *)
  payload_stable : forall v t m (K : SelectFootprint.tracked) ro arrays b obj a z value,
    represents_memory w v m -> heap_on K m ro arrays v -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
    (forall x, bytes t x = write_at z (bytes v) a value x) ->
    represents_memory w t (store_bytes m a (Z.of_nat (size_bytes z)) value) /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c));
  (** GIMSO requires the world's memory relation to survive a pointer
      store as well. The processor writes the [[lower]] first and then
      the address. The relation must hold again after both writes. *)
  pointer_stable : forall v t m (K : SelectFootprint.tracked) ro arrays b obj a p lw,
    represents_memory w v m -> heap_on K m ro arrays v -> authorized w K -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> pointer_position (addr b) obj a -> arrays b <> 0 -> ro b = false ->
    access_res m a (Obj b) 8 Write 8 = Some ok -> home_lower w K m ro v lw (ptr_cap p) ->
    0 <= ptr_addr p < 2^64 -> mapped t = mapped v ->
    (forall x, bytes t x = write_at S64 (write_at S64 (bytes v) (arrays b + (a-addr b)) lw) a (ptr_addr p) x) ->
    represents_memory w t (store_aux (store_bytes m a 8 (ptr_addr p)) a (ptr_cap p)) /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c));
  accepts_site : forall rt code (addrs : line_addresses rt code), sites_for w md c addrs
}.
Record arena_history v m : Prop := {
  arena_storage : forall x, 32 <= x < 112 -> bytes v x = arena_byte x + m_bytes m x /\ mapped v x = true;
  arena_bytes : forall x, 0 <= m_bytes m x < 256 /\ m_aux m x = CNone /\
    (m_bytes m x = 0 \/ exists b, slot_base b /\ b < cursor v /\ b <= x < b+16);
  arena_used : forall b obj, object_region b (m_regions m) = Some obj ->
    slot_base (addr b) /\ addr b < cursor v /\ obj = slot_object (addr b)
}.
End Prior.

(** The caller gives the function no pointers. Its state therefore
    needs no heap objects, and no object constrains the unused bytes. *)
Example admitted_call : Prior.ready model md request.
Proof.
  pose proof (proj1 ready_function_argument) as Old. constructor.
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros x i [E|[]] Found. injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|].
    exists spec, (Amd64AuditWorld.World s dirty (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i []|repeat split]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r []].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split.
      { apply PlainHandles.empty_callers. reflexivity. }
      split; [intros n; exact I|].
      split; [intros n g flag; discriminate|]. split; [|split; [apply PlainHandles.empty_shadows|split; [intros x Meta b r Bad; contradiction|apply empty_registration]]].
      split.
      2: { split; [|exact (proj2 (proj2 (initial_origins _ _ _ Old)))].
           intros o info (key & [E|[E|[]]]); injection E as A B C; subst; vm_compute; easy. }
      intros x [E|[]] which Kind. injection E as Eq. subst x.
      destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
        [left; reflexivity| |right; left; reflexivity|];
        intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split.
  - split; [intros b r Bad; discriminate|]. intros x Fix. split; [|reflexivity].
    change ((if x =? 1064 then 1 else if x =? 1320 then 1 else image x) = image x).
    destruct (Z.eqb_spec x 1064), (Z.eqb_spec x 1320); unfold fixed in Fix; try lia; reflexivity.
  - exact (function_space _ _ _ Old).
  - intro x. change (0 <= 1 < 256). lia.
  - split; intros b r Bad; discriminate.
  - reflexivity.
  - split; [intros n lk a items link flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[]]. destruct I as [Bad|[]]. discriminate.
  - intros n g sig (((f & b & d & [E|[]] & B & I) & _) & _). injection E as <-.
    destruct B as [<-|[]]. destruct I as [Bad|[]]. discriminate.
  - intros n ((g & b & d & args & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[]]. destruct I as [Bad|[]]. discriminate.
  - exact (private_stable _ _ _ Old).
  - exact (payload_stable _ _ _ Old).
  - exact (pointer_stable _ _ _ Old).
  - intros rt code a pc l name v mem _ (outputs & Build & Eq & _) Outside Reach Here Actual _ _ _.
    assert (Code : code = listing) by (rewrite Eq; vm_compute in Build; injection Build as <-; reflexivity).
    clear Eq. subst code.
    assert (Bound : (pc <= 22)%nat).
    { eapply (SelectGetterExample.getter_only a (fun p => (p <= 22)%nat) 22 22 request 18);
        try reflexivity; [vm_compute; repeat constructor|exact Outside|exact Reach]. }
    do 23 (destruct pc as [|pc]; [injection Here as E; subst l;
      destruct Actual as [[_ Form]|[addr [Decode _]]]; discriminate|]). lia.
Qed.

Example dirty_room : room (64,80) dirty 16.
Proof. repeat split; try (vm_compute; easy); intros; discriminate. Qed.

(** The interpreter asks for eight bytes. We check that the allocator
    clears the first byte of the variable and preserves the byte just
    past its end. *)
Example proceeds : validated md /\ compiles_to_amd64 md listing /\
  forall ge, exists fr c k, call_frame f [] = Some fr /\
    Semantics.step ge (mkConfig fr [] dirty (-1)) = Semantics.Next c /\
    Semantics.step ge c = Fresh (local_req 8) k /\ step_rel ge c (k 64) /\
    m_bytes (c_mem (k 64)) 64 = 0 /\ m_bytes (c_mem (k 64)) 72 = 1.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - eexists. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
  - intros ge. do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; reflexivity].
    match goal with |- step_rel _ ?c _ => refine (step_fresh ge c _ _ 64 eq_refl _) end.
    exact (clean_fresh _ _ _ _ 8 dirty_room ltac:(lia) ltac:(lia)).
Qed.

(** The linker puts the function object and its two origin records at
    the addresses that the caller's runtime uses for them. *)
Definition addr (pc : nat) := match pc with
  | 64%nat => 4080 | 87%nat => 896 | 76%nat => 1024 | 102%nat => 960 | 91%nat => 1280
  | _ => sample_address pc end.
Definition index_of x := match x with
  | 4080 => 64%nat | 896 => 87%nat | 1024 => 76%nat | 960 => 102%nat | 1280 => 91%nat
  | _ => Z.to_nat ((x-4096)/256) end.
Definition rt := mkLinkage (fun name => match label_pc listing name with
  | Some pc => Some (addr pc) | None => symbol_address runtime name end)
  (call_helper runtime) (helper_stop runtime).
Definition link : addresses rt listing.
Proof.
  refine (exact_addresses rt listing addr (fun x => if (Nat.ltb (index_of x) (List.length listing) &&
    (addr (index_of x) =? x)) then Some (index_of x) else None) _ _ (fun _ => None) _ _).
  - intros pc Bound. assert (Check : forallb (fun i => (0 <=? addr i) && (addr i <? size_modulus S64))
      (seq 0 (List.length listing)) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in Check; [|apply in_seq; lia].
    now rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Check.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff, Nat.ltb_lt, Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. assert (Check : forallb (fun i => Nat.eqb (index_of (addr i)) i)
        (seq 0 (List.length listing)) = true) by (vm_compute; reflexivity).
      apply forallb_forall with (x:=pc) in Check; [|apply in_seq; lia].
      apply Nat.eqb_eq in Check. rewrite Check, Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - discriminate.
  - intros name pc At. cbn [rt symbol_address]. now rewrite At.
Defined.

Example linked : honest model rt.
Proof.
  constructor; try (unfold contract; intros; discriminate); try (intros ? ? _; reflexivity).
  - intros n which o info [E|[E|[]]]; inversion E; subst; split; reflexivity.
  - reflexivity.
  - exact (linked_outside _ _ linked_argument).
  - intros n b Found. destruct (pin _ _ Found) as [-> ->]. split; [reflexivity|exact fixed_header].
  - intros v m [_ Keep]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros i I. change (0 <= i < 4) in I. apply Keep. unfold fixed. lia.
  - exact (poll_ok _ _ linked_argument).
  - exact (barrier_ok _ _ linked_argument).
  - exact (stops _ _ linked_argument).
  - exact (partial_ok _ _ linked_argument).
  - exact (borrowed_ok _ _ linked_argument).
  - exact (registered_ok _ _ linked_argument).
  - exact (total _ _ linked_argument).
  - unfold atomic_update. intros c v K m ro arrays b p [Bad|Bad]; discriminate.
  - unfold atomic_update. intros c v K m ro arrays b p [Bad|Bad]; discriminate.
  - intros name c v K m ro arrays [Bad|Bad]; discriminate.
Qed.

Definition quiet (_ : nat) (_ : nat) : havoc := fun _ => false.
Fixpoint run (n pc : nat) (v : machine) : option machine :=
  match n with
  | O => None
  | S k => match nth_error listing pc with
    | Some (Label (LSym _)) => run k (S pc) v
    | Some (Ins op suf args) => match file_step link (quiet O pc) pc (Ins op suf args) v with
      | Some (Go j,t) => run k j t
      | Some (Halt (Procedure (Returned 0)),t) => Some t
      | _ => None end
    | _ => None end
  end.

Lemma executed n pc u tick v : arrives link quiet (call_label request) s tick pc u ->
  run n pc u = Some v -> amd64_stops link request (Procedure (Returned 0)) v.
Proof.
  revert pc u tick. induction n as [|n IH]; intros pc u tick Reach; cbn [run]; [discriminate|].
  destruct (nth_error listing pc) as [l|] eqn:Here; [|discriminate].
  destruct l as [label|fixed|op suf args|dir]; try discriminate.
  - destruct label; try discriminate. eapply IH. eapply at_label; eassumption.
  - destruct (file_step _ _ _ _ _) as [[[j|why] t]|] eqn:Go; try discriminate.
    + eapply IH. eapply at_next; eassumption.
    + destruct why as [why| | | | |]; try discriminate. destruct why as [[|p|p]| |]; try discriminate.
      intro Eq. injection Eq as <-. exists quiet,tick,pc,u,op,suf,args. now repeat split.
Qed.

(** The processor initializes the local, restores the frame pointer
    and returns two. The saved return address lies outside the file. *)
Example machine_returns : returns_outside link request /\
  exists v, amd64_stops link request (Procedure (Returned 0)) v /\ reg64_at v RDX = 2.
Proof.
  split; [reflexivity|].
  assert (Result : match run 18 5 s with Some v => reg64_at v RDX = 2 | None => False end)
    by (vm_compute; reflexivity).
  destruct (run 18 5 s) as [v|] eqn:Run; [|contradiction]. exists v. split; [|exact Result].
  eapply executed; [apply at_entry; reflexivity|exact Run].
Qed.

(** The old arena recorded only heap objects. Ending a local's lifetime
    still leaves a stack entry in the IR's history. *)
Example no_stack_history : forall v m b r, Prior.arena_history v m ->
  object_region b (m_regions m) = Some r -> r_kind r <> Stack.
Proof.
  intros v m b r H Found. destruct (Prior.arena_used _ _ H _ _ Found) as (_ & _ & ->). discriminate.
Qed.

Definition occupied (b e : Z) := mkMem (fun _ => 0) [mkRegion (Oid b O) e Heap Live] (fun _ => CNone) (fun _ => None).

(** Only the last byte of the requested eight bytes is already live. *)
Example one_byte : ~ fresh (occupied 71 72) (local_req 8) 64.
Proof. intros (_ & _ & _ & H). specialize (H (Oid 71 O) _ eq_refl eq_refl eq_refl). discriminate. Qed.

(** No byte is live, but the empty object still needs its base. *)
Example empty_base : ~ fresh (occupied 64 64) (local_req 8) 64.
Proof. intros (_ & _ & _ & H). specialize (H (Oid 64 O) _ eq_refl eq_refl eq_refl). discriminate. Qed.

Example no_reservation : ~ room (64,80) (occupied 71 72) 16 /\ ~ room (64,80) (occupied 64 64) 16.
Proof.
  split; intro H; [apply one_byte|apply empty_base]; exact (clean_fresh _ _ _ _ 8 H ltac:(lia) ltac:(lia)).
Qed.
