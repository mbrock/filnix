(** The outer call stores its pointer argument in a local object. It then
    calls a function twice that allocates, polls the collector and calls
    back into the first function. Each callback writes a null pointer to
    its own local. We prove that the outer call still reads the address
    it stored before either callback. *)
From Stdlib Require Import List String ZArith Bool Lia Relations Operators_Properties.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics IRNotation Validate.
From Backend Require Import SelectTerms OpenIR.
From Backend Require SelectImportLive SelectTyped SelectLocalFrame SelectLibrarySite.
From Nanofil Require ExternalCalls.
From Backend Require Import Regs Amd64Procedure Amd64Compiled Amd64AuditCompiler Gimso SelectRep SelectDriver SelectFamilies.
From Backend Require SelectScope.
From Backend Require Flavours InitialCaps SelectLibrary SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

Definition remember := ir_fn{ "export" "remember"(P %"p", W %"again") -> (RClass L) {
  @"entry": alloca "cell" 8;
    %"write" : A = (CheckLocal (TAtom "cell") 0 8 Write 8);
    (RawStorePointer 0 (Tmp (TAtom "p")) (Tmp (TAtom "write")) local_store_effects)
    => br %"again" ? "call" : "read";
  @"call": call %"first" : L = $"reenter"(P #0);
    call %"second" : L = $"reenter"(P #0) => goto "read";
  @"read": %"addr" : A = (CheckLocal (TAtom "cell") 0 8 Read 8);
    %"saved" : P = (RawLoadPointer 0 local_load_effects) %"addr";
    %"result" : L = Ptoi %"saved" => ret %"result"
} }.

Definition reenter := ir_fn{ "export" "reenter"(P %"q") -> (RClass L) {
  @"entry": %"fresh" : P = (Alloc 8) #16 => goto poll "again";
  @"again": call %"n" : L = $"remember"(P %"q", W #0) => ret %"n"
} }.

Definition recursive := [IFunc remember; IFunc reenter].
Definition recursive_output := Eval vm_compute in match force_pieces (module_code_allocated recursive) with
  | Some pieces => pieces | None => [] end.

Lemma accepted : validated recursive /\ SelectScope.covered_on plain_caller_family recursive (fun _ => true) /\
  compiles_to_amd64 recursive (output_lines recursive_output).
Proof.
  split; [vm_compute; reflexivity|]. split; [|exists recursive_output; vm_compute; easy].
  apply SelectScope.whole. split; [intros g [E|[E|[]]]; injection E as <-; reflexivity|].
  split; [|vm_compute; reflexivity].
  intros g pl rc bs b i [E|[E|[]]]; injection E as <-; intros _ _ _ Block Inst;
    repeat (destruct Block as [<-|Block]; [repeat (destruct Inst as [<-|Inst]; [exact I|]); contradiction|]); contradiction.
Qed.

(** The ordinary checker rejects this program. The new checker also
    rejects a caller that still has a local to allocate after the call. *)
Definition late := ir_fn{ "export" "late"(P %"q") -> (RClass L) {
  @"entry": call %"n" : L = $"reenter"(P %"q"); alloca "later" 8 => ret %"n"
} }.

Example rejected : all_in_family family recursive = false /\
  all_in_family plain_caller_family (IFunc late :: recursive) = false.
Proof. vm_compute. easy. Qed.

Definition finishes E ge c o := exists last, open_reachable E ge c last /\ final ge last o.

Lemma advance E ge c o : finishes E ge c o ->
  match step ge c with
  | Next d => finishes E ge d o
  | Fresh q k => exists b, fresh (c_mem c) q b /\ finishes E ge (k b) o
  | Done x => o = x
  | Stuck _ => True
  end.
Proof.
  intros (last & Run & End). apply clos_rt_rt1n in Run. destruct Run as [|d last One Rest].
  - unfold final in End. now rewrite End.
  - apply clos_rt1n_rt in Rest. inversion One; subst.
    + match goal with H : step_rel _ _ _ |- _ => inversion H; subst end;
        match goal with H : step _ _ = _ |- _ => rewrite H end; unfold finishes; eauto 8.
    + match goal with H : open_site _ _ _ |- _ => rewrite (SelectImportLive.open_stuck _ _ _ H) end. exact I.
Qed.

(** A heap grant may retire another heap object. It cannot retire a live
    stack object or change any of the eight bytes that hold its address. *)
Definition cell m i := object_region i (m_regions m) = Some (mkRegion i (addr i + 8) Stack Live).
Definition saved m i z := cell m i /\ load_bytes m (addr i) 8 = z.

Lemma grant m q b i z : fresh m q b -> saved m i z -> saved (allocated m q b) i z.
Proof.
  intros Fresh [F Bytes]. split.
  - unfold cell. rewrite (lookup_old _ _ _ _ _ F). destruct q as [al n []]; reflexivity.
  - rewrite <- Bytes. apply ExternalCalls.load_bytes_agree; [lia|]. intros j J.
    cbn [allocated m_bytes]. rewrite (SelectLocalFrame.outside_grant _ _ _ _ _ (addr i + j) Fresh F eq_refl (or_intror eq_refl) ltac:(cbn; lia)). reflexivity.
Qed.

Lemma install m b : fresh m (local_req 8) b ->
  let i := new_id m b in let t := allocated m (local_req 8) b in
  cell t i /\ (forall r, access_res t b (Obj i) 8 r 8 = Some ok) /\ raw_address b 0 = b.
Proof.
  intros (Range & Align & _) i t. assert (F : cell t i).
  { unfold cell, t, i. cbn [allocated m_regions object_region r_id]. rewrite oid_eqb_refl. reflexivity. }
  split; [exact F|]. split.
  - intro r. unfold access_res,cap_access_res. unfold cell in F. rewrite F.
    change (b mod 16 = 0) in Align. change (Some (if (b <=? b)%Z && (b+8 <=? b+8)%Z then aligned_res b 8 else RTrap OutOfBounds) = Some ok).
    rewrite !Z.leb_refl. unfold aligned_res. assert (A : b mod 8 = 0) by (apply Z.mod_divide; [lia|apply Z.mod_divide in Align; [eapply Z.divide_trans; [exists 2; reflexivity|exact Align]|lia]]). rewrite A. reflexivity.
  - unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. lia.
Qed.

Definition written m b p := store_bytes (store_aux (allocated m (local_req 8) b) b (ptr_cap p)) b 8 (ptr_addr p).

Lemma older m b p i z : fresh m (local_req 8) b -> saved m i z -> saved (written m b p) i z.
Proof.
  intros Fresh S. destruct (grant _ _ _ _ _ Fresh S) as [F Bytes]. split; [exact F|].
  rewrite <- Bytes. apply ExternalCalls.load_bytes_agree; [lia|]. intros j J.
  cbn [written store_bytes store_aux m_bytes].
  pose proof (SelectLocalFrame.outside_grant _ _ _ _ _ (addr i+j) Fresh (proj1 S) eq_refl (or_intror eq_refl) ltac:(cbn; lia)) as Out.
  cbn [local_req req_extent] in Out. now rewrite Out.
Qed.

Lemma end_cell m i : cell m i -> exists t, invalidate_locals [(TAtom "cell",Some i)] m = Some t.
Proof.
  unfold cell. intro F. cbn [invalidate_locals fold_left snd]. unfold replace_region. rewrite F. eexists. reflexivity.
Qed.

Lemma read_cell m t i b : cell m i -> cell t i ->
  access_res m b (Obj i) 8 Read 8 = Some ok -> access_res t b (Obj i) 8 Read 8 = Some ok.
Proof. unfold cell,access_res,cap_access_res. intros A B. now rewrite A,B. Qed.

Ltac reduce_run H := cbn -[allocated new_id access_res raw_address load_bytes store_bytes store_aux invalidate_locals] in H.
Ltac tick H := apply advance in H; reduce_run H.
Ltac write_cell H id base Check Raw :=
  tick H; rewrite Z.add_0_r in H; change (addr id) with base in H; rewrite Check in H; reduce_run H;
  tick H; rewrite Raw, Check in H; reduce_run H.

(** Each callback starts with the saved address in the older frame.
    The new local has a different identity, so ending its lifetime
    leaves the older object live for the next callback. *)
Lemma callback E globals free registry opaque m i z n o caller dest :
  let ge := mkEnvironment recursive globals free registry opaque in
  saved m i z -> finishes E ge (mkConfig
    (mkFrame reenter (put (TAtom "q") (WPtr (mkPtr 0 CNone)) []) [] None
      (Exec (TAtom "entry") [ir{ %"fresh" : P = (Alloc 8) #16}] ir{ goto poll "again"}))
    [(caller,mkPending (CResult dest L) None)] m (Z.neg n)) o ->
  exists t v k, saved t i z /\ finishes E ge (mkConfig
    (mkFrame (fr_fn caller) (put dest (WInt v) (fr_env caller)) (fr_locals caller) (fr_doomed caller) (fr_at caller))
    [] t (Z.neg k)) o.
Proof.
  intros ge S Run. subst ge. tick Run. destruct Run as (h & Heap & Run). do 5 tick Run.
  destruct Run as (d & Local & Run).
  pose (t := allocated m (heap_req 8 16) h). fold t in Run, Local.
  destruct (install _ _ Local) as (G & CheckD & RawD).
  write_cell Run (new_id t d) d CheckD RawD.
  do 3 tick Run. rewrite Z.add_0_r in Run. change (addr (new_id t d)) with d in Run.
  pose (u := written t d (mkPtr 0 CNone)).
  pose proof (read_cell _ u _ _ G G (CheckD Read)) as ReadD. unfold u,written in ReadD. cbn [ptr_addr ptr_cap] in ReadD.
  rewrite ReadD in Run. reduce_run Run. tick Run. rewrite RawD,ReadD in Run. reduce_run Run. do 2 tick Run.
  destruct (end_cell u _ G) as (v & End).
  unfold return_step in Run. reduce_run Run. unfold u,written in End. cbn [ptr_addr ptr_cap] in End.
  change (put (TAtom "cell") (Some (new_id t d)) [(TAtom "cell", None)]) with [(TAtom "cell", Some (new_id t d))] in Run.
  rewrite End in Run. reduce_run Run. tick Run. cbn [return_step invalidate_locals fold_left c_frame fr_locals c_mem] in Run. reduce_run Run.
  assert (T : saved t i z) by exact (grant _ _ _ _ _ Heap S).
  pose proof (older _ _ (mkPtr 0 CNone) _ _ Local T) as [Old Bytes].
  assert (Apart : ~ In (Some i) (map snd [(TAtom "cell",Some (new_id t d))])).
  { cbn. intros [Eq|[]]. injection Eq as Eq. exact (proj1 (oid_eqb_neq _ _) (new_distinct t d _ _ (proj1 T)) Eq). }
  destruct (SelectLocalFrame.return_other _ _ _ _ Apart End) as (Obj & Same & _).
  exists v. eexists. eexists. split; [|exact Run]. split.
  - unfold cell. rewrite Obj. exact Old.
  - unfold load_bytes. rewrite Same. exact Bytes.
Qed.

Lemma value E ge p m fuel fr o : ge_module ge = recursive -> 0 <= ptr_addr p < 2^64 -> fuel < 0 ->
  call_frame remember [WPtr p; WInt 1] = Some fr -> finishes E ge (mkConfig fr [] m fuel) o ->
  same_exit (Returned 0) o -> o = Ret (WInt (ptr_addr p)).
Proof.
  intros Module Range Neg Frame Run Exit. destruct ge as [md globals free registry opaque]. cbn in Module. subst md.
  destruct fuel as [|n|n]; try lia.
  cbn in Frame. injection Frame as <-.
  tick Run. tick Run. destruct Run as (b & Fresh & Run).
  destruct (install _ _ Fresh) as (F & Check & Raw).
  write_cell Run (new_id m b) b Check Raw.
  assert (S : saved (written m b p) (new_id m b) (ptr_addr p)).
  { split; [exact F|]. change (load_bytes (written m b p) b 8 = ptr_addr p). unfold written.
    rewrite ExternalCalls.stored_bytes_value by lia. apply Z.mod_small. exact Range. }
  do 4 tick Run. apply (callback _ _ _ _ _ _ _ _ _ _ _ _ S) in Run as (t & v & k & T & Run).
  do 2 tick Run. apply (callback _ _ _ _ _ _ _ _ _ _ _ _ T) in Run as (u & y & j & [U Bytes] & Run).
  do 3 tick Run. rewrite Z.add_0_r in Run. change (addr (new_id m b)) with b in Run, Bytes.
  pose proof (read_cell _ _ _ _ F U (Check Read)) as Access.
  rewrite Access in Run. reduce_run Run. tick Run. rewrite Raw,Access in Run. reduce_run Run.
  rewrite Bytes in Run. do 2 tick Run. unfold return_step in Run. reduce_run Run.
  destruct (end_cell _ _ U) as (last & End).
  change (put (TAtom "cell") (Some (new_id m b)) [(TAtom "cell", None)]) with [(TAtom "cell", Some (new_id m b))] in Run.
  rewrite End in Run. reduce_run Run. now rewrite Z.mod_small in Run by exact Range.
Qed.

(** The compiled procedure may stop for any of the reasons allowed by
    the general theorem. If it returns normally, its IR result must be
    the address of the pointer supplied by the caller. *)
Definition recursion_case w ge := forall p, preserves_outcomes Flavours.flagged (SelectRuntime.honest w)
  (fun md c => from_entry (SelectLibrarySite.caller_ready ge w) remember md c /\ call_arguments c = [WPtr p; WInt 1])
  (fun c why v o m => FileCall.result (SelectRuntime.function_lower w) c why v o m /\
    forall j, why = Returned j -> o = Ret (WInt (ptr_addr p)))
  (SelectLibrarySite.links ge (fun _ => true) w (fun _ => None)) (SelectFamilies.sites w)
  recursive (output_lines recursive_output).

Theorem recursion w ge : recursion_case w ge.
Proof.
  intros p rt a env c why s Honest Env Links [Member [[Ready Args] Outside]] Sites Stops.
  destruct accepted as (Valid & (Plain & Reads & Closed & _) & Built).
  assert (Check : SelectScope.covered_on (family_with true false) recursive (fun _ => true)).
  { split; [exact Plain|]. split; [exact Reads|]. split; [exact Closed|vm_compute; reflexivity]. }
  destruct (outcomes_library_entry ge w (fun _ => None) recursive _ remember (fun _ => true)
    ltac:(intro Needed; discriminate) Valid (or_introl eq_refl) eq_refl Check Built rt a env c why s Honest Env Links (conj Member (conj Ready Outside)) Sites Stops)
    as [Outcome|Other]; [left|now right].
  destruct why; try exact Outcome.
  destruct Outcome as (o & m & Fin & Exit & Result). exists o,m. split; [exact Fin|].
  split; [exact Exit|]. split; [exact Result|]. intros j ->.
  destruct Ready as [[Initial _] Fn].
  destruct (SelectTyped.argument_bounds _ _ _ Valid Initial) as (_ & Bounds & _).
  rewrite Args in Bounds. inversion Bounds; subst.
  destruct Fin as (fr & fuel & last & Frame & Neg & Run & Done & _). rewrite Fn,Args in Frame.
  eapply value; [exact (proj1 (environment_base _ _ _ Env))|eassumption|exact Neg|exact Frame| |].
  - exists last. split; eassumption.
  - destruct o; exact Exit.
Qed.
