(** When does a global pointer first point to itself? The interpreter
    writes the address before the program starts. The compiled program
    waits until someone asks for the pointer. We show that the first
    [[getter]] can start while both words in memory still hold zero. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Run.
From Nanofil Require Validate.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine
  Amd64Checks Amd64NativeHeap Amd64Published Amd64Aux SelectTerms SelectHeap SelectRep
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64GetterCold
  Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Abi Regs Gimso
  SelectFootprint SelectRuntime SelectDriverExample SelectGetter.
From Backend Require PlainHandles.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The interpreter assigns the first object address 65536. We
    use the same address in the link so the disagreement cannot
    come from choosing different addresses for the two machines. *)
Definition node := TAtom "node".
Definition initialized :=
  match initial_memory Getter.program with Some (_,m) => m | None => empty_mem end.

Example self_reference : Validate.valid Getter.program = Some true /\
  (exists globals, initial_memory Getter.program = Some (globals,initialized) /\
    lookup node globals = Some (mkPtr data_base (Obj (global_id data_base)))) /\
  read_at S64 (m_bytes initialized) data_base = data_base /\ aux_at initialized data_base = Obj (global_id data_base).
Proof. split; [vm_compute; reflexivity|]. split; [eexists; split; reflexivity|split; reflexivity]. Qed.

(** What can the program see before it asks for the pointer? The
    loader has set the end address and both flags in the header.
    It has left the pointer and its shadow at zero. *)
Definition cold := set_bytes (write_at S64 (write_at S64 (bytes ArenaEntry.s) (data_base-16) (data_base+8))
  (data_base-8) (96 + aux_bits [FlGlobal; FlGlobalAux])) ArenaEntry.s.

Example cold_image : cache_pair cold (Cache 16 data_base) 0 /\
  word_at cold data_base = 0 /\ arrays_of cold (global_id data_base) = 96 /\ word_at cold 96 = 0 /\
  represents_headers initialized (fun _ => false) cold.
Proof.
  split; [repeat split|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros b obj Found. change (object_region b [mkRegion (global_id 65536) 65544 GlobalData Live] = Some obj) in Found.
  cbn [object_region r_id] in Found. destruct (oid_eqb (global_id 65536) b) eqn:Id; try discriminate; apply oid_eqb_eq in Id; subst b.
  injection Found as E. subst obj. constructor; vm_compute; easy.
Qed.

(** Even choosing different permissions or a different auxiliary
    layout cannot repair the primary word. The contradiction uses
    only the eight bytes that the relocation will write. *)
Theorem node_needs_relocation K ro arrays v :
  heap_on K initialized ro arrays v -> K (global_id data_base) -> word_at v data_base = data_base.
Proof.
  intros Heap Kept. rewrite <- (proj1 (proj2 (proj2 self_reference))) at 2.
  apply read_at_agree. intros i Range. change (0 <= i < 8) in Range.
  apply (proj1 (payload_on _ _ _ _ _ Heap (global_id data_base) (mkRegion (global_id 65536) 65544 GlobalData Live) Kept
    eq_refl (data_base + i) ltac:(change (65536 <= 65536+i < 65544); lia))).
Qed.

Theorem cold_excluded ro arrays : ~ heap initialized ro arrays cold.
Proof.
  intro Heap.
  pose proof (node_needs_relocation _ _ _ _ (heap_on_all _ _ _ _ Heap) I) as Nonzero.
  discriminate.
Qed.

(** ## A cold call

    The runtime remembers the IR initializer even when no object has
    reached the cache. This small runtime runs out of space at the
    first request to begin initialization. *)

Definition f := Eval vm_compute in match nth_error Getter.program 1 with
  | Some (IFunc fn) => fn | _ => ArenaEntry.f end.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols Getter.program) f) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition c := mkFunctionCall (symbol spec) f [] initialized cold.
Definition code := Eval vm_compute in output_lines Getter.outputs.
Definition pair := Cache 16 data_base.
Definition relocate := "filc_execute_constant_relocations".
(** A null store can clear both words of a published pointer. We
    distinguish the cold image by its empty cache. After publication,
    the address and shadow must agree with the current IR memory. *)
Definition node_history v m := m_regions m = m_regions initialized /\ arrays_of v (global_id data_base) = 96 /\
  ((m = initialized /\ word_at v 16 = 0 /\ word_at v 96 = 0) \/
   (published v pair /\ aux_at m data_base = (if word_at v 96 =? 0 then CNone else Obj (global_id (word_at v 96))) /\
    forall x, data_base <= x < data_base+8 -> bytes v x = m_bytes m x)).

Definition model := {| valid_call := fun name v => name = begin_name \/ (name = relocate /\ reg64_at v RCX = 0);
  borrows := fun _ _ _ => True;
  represents_memory := fun v m => accessible S32 32 v = true /\ node_history v m;
  lock_state := fun _ _ => released;
  getter_pair := fun _ => (data_base,data_base);
  data_cache := fun n => if name_eqb n node then Some (pair,false) else None;
  origin_table := sample_origins "address" 154; singleton := 2064; function_lower := fun _ => None;
  outside_function := fun _ => False; issued := fun _ _ => False;
  fast_object := fun _ => None; imported := fun _ => false; imported_data_names := [];
  registered_frame := empty_frame; local_space := (0,0) |}.
Definition addr pc := match pc with
  | 4%nat => data_base-16 | 11%nat => 16 | 14%nat => 96 | _ => sample_address pc end.
(** Begin can also return when the object is already published and
    the requested origin is already installed. The empty relocation
    batch returns without touching the caller's frame. *)
Definition installed v :=
  let g := begin_pair v in let p := address g in let b := payload_base g in
  accessible S64 p v && accessible S64 (p+8) v && (word_at v p =? b) && (word_at v (p+8) =? b) &&
  init_completed v && ((reg64_at v RSI =? 0) || (word_at v (top v+8) =? reg64_at v RSI)).
Definition runtime := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (addr pc) | None => sample_symbol [] name end)
  (fun name v => if String.eqb name relocate || (String.eqb name begin_name && installed v)
    then Some v else None) (fun _ _ => Some Exhausted).

Lemma entry n g flag : data_cache model n = Some (g,flag) -> n = node /\ g = pair /\ flag = false.
Proof.
  unfold model, data_cache. destruct (name_eqb n node) eqn:E; [|discriminate].
  intro Eq. injection Eq as A B. apply term_eqb_eq in E. auto.
Qed.

Example cold_honest : honest model runtime.
Proof.
  assert (Empty : forall v, coherent v released).
  { intro v. split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor]. }
  constructor; try (unfold contract; intros; discriminate); try (intros ? ? _; reflexivity).
  - intros n g flag Found. destruct (entry _ _ _ Found) as (-> & -> & ->). vm_compute. easy.
  - intros n which o info [E|[E|[]]]; inversion E; subst; split; reflexivity.
  - reflexivity.
  - intros v m [Map _]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|exact Map].
  - intros v t _ Call. change ((if installed v then Some v else None) = Some t) in Call.
    destruct (installed v) eqn:Ok; [|discriminate]. injection Call as E. subst t.
    unfold installed in Ok. rewrite !andb_true_iff, orb_true_iff, !Z.eqb_eq in Ok.
    destruct Ok as [[[[[Map Map'] Left] Right] Done] Origin].
    split; [split; [constructor; unfold Amd64AuditTransfer.kept_regs; auto|reflexivity]|]. split.
    + split; [apply Empty|]. split; [apply Empty|]. right. split.
      * rewrite <- owner_branch. congruence.
      * split; [reflexivity|]. left. unfold published,cache_pair. auto.
    + split.
      * intros _. destruct (Z.eqb_spec (reg64_at v RSI) 0); intuition.
      * intros K m ro arrays Hist [Auth _] Heap. split; [exact Hist|]. unfold keeps_heap; auto 8.
  - intros v t [Bad|[_ Count]] Call; [discriminate|]. injection Call as E. subst t.
    split; [split; [constructor; unfold Amd64AuditTransfer.kept_regs; auto|reflexivity]|]. split; [reflexivity|]. split.
    + intros K m ro arrays Hist [Auth _] Heap. split; [exact Hist|]. unfold keeps_heap; auto 8.
    + split; [intros; lia|]. split; [apply Empty|]. split; [apply Empty|]. split; [reflexivity|apply incl_refl].
  - intros name Report v t [Eq|[Eq _]]; subst name; unfold reporter in Report; simpl in Report; intuition discriminate.
  - intros name Partial v t [Eq|[Eq _]]; subst name; unfold partial,partial_helpers in Partial; simpl in Partial; intuition discriminate.
  - intros u name v t Valid _ Call. unfold runtime,call_helper in Call.
    match type of Call with context [if ?b then _ else _] => destruct b end; [|discriminate]. injection Call as E. subst t.
    split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|].
    split; [intros x Meta; auto|]. split; [unfold frame_storage; repeat split|]. split; [reflexivity|].
    apply checked_valid in Valid as [->|[-> _]].
    + intros. split; reflexivity.
    + intros K m ro arrays _ _ Data Heap Meta Shadows. exists K,ro,arrays. auto 10.
  - intros u name v t _ _ _ _ x Bad. contradiction.
  - intros name v _ _ _. exists Exhausted. reflexivity.
  - intros name v why Valid _ Stop. injection Stop as E. subst why.
    apply checked_valid in Valid as [->|[-> _]]; now right.
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [Bad|[Bad _]]; discriminate.
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [Bad|[Bad _]]; discriminate.
  - intros name c v K m ro arrays [Bad|[Bad _]]; discriminate.
Qed.

(** The same history rules out a zero-filled IR object. Writing the
    relocated address and lower into the cold image instead gives the
    two words that the interpreter assigned at startup. *)
Definition relocated_node := set_bytes (write_at S64 (write_at S64 (bytes cold) data_base data_base)
  96 data_base) cold.

(** Once another call has filled the cache, the helper can return.
    We try the call with and without an origin and then ask the
    runtime to relocate an empty batch using the same frame. *)
Definition warm origin := set_reg S64 RSI origin (set_reg S64 RDX 16 (set_reg S64 RCX (data_base-16)
  (set_bytes (write_at S64 (write_at S64 (write_at S64 (write_at S64 (bytes relocated_node)
    16 data_base) 24 data_base) 144 131352) 131360 43520) relocated_node))).

Example returning_origins :
  (forall origin, origin = 0 \/ origin = 43520 -> let v := warm origin in
    top v = 131352 /\ word_at v (top v + 8) = 43520 /\ valid_call model begin_name v /\
    call_helper runtime begin_name v = Some v) /\
  let v := set_reg S64 RCX 0 (warm 0) in
  valid_call model relocate v /\ call_helper runtime relocate v = Some v /\ word_at v (top v + 8) = 43520.
Proof.
  split.
  - intros origin [->| ->]; repeat split; now left.
  - split; [right; split; reflexivity|split; reflexivity].
Qed.

Theorem history_words v m : represents_memory model v m -> word_at v 16 = 0 -> word_at v 96 = 0 ->
  word_at relocated_node data_base = read_at S64 (m_bytes m) data_base /\
  aux_at m data_base = Obj (global_id (word_at relocated_node 96)).
Proof.
  intros (_ & _ & _ & [(-> & _)|[(_ & _ & Done & _) _]]) Zero _; [split; reflexivity|].
  change (word_at v 16 = data_base) in Done. rewrite Zero in Done. discriminate.
Qed.

Example zero_rejected u : word_at (call_machine u) 16 = 0 -> word_at (call_machine u) 96 = 0 ->
  read_at S64 (m_bytes (call_memory u)) data_base = 0 ->
  ~ SelectRuntime.ready model Getter.program u.
Proof.
  intros Empty Cold Zero R. destruct (history_words _ _ (initial_history _ _ _ R) Empty Cold) as [Primary _].
  rewrite Zero in Primary. discriminate.
Qed.

(** Why must the example stop on the first call? The example runtime
    never takes the lock and cannot fill the empty cache. Neither
    condition for returning can hold. *)
Lemma no_return rt v : honest model rt -> begin_pair v = pair -> word_at v 16 = 0 ->
  call_helper rt begin_name v = None.
Proof.
  intros H Pair Zero. destruct (call_helper rt begin_name v) as [t|] eqn:Call; [|reflexivity].
  assert (Valid : valid_call model begin_name v) by now left.
  pose proof (begin_branch model rt v t H Valid Call) as Branch.
  cbn [model lock_state] in Branch. rewrite Pair in Branch. destruct (init_completed t); [|discriminate].
  destruct Branch as (_ & _ & Hit). destruct (Hit eq_refl) as (_ & _ & Left & _).
  destruct (borrowed_ok _ _ H c begin_name v t Valid I Call) as (_ & _ & _ & _ & _ & _ & _ & Keep).
  assert (Same : word_at t 16 = word_at v 16).
  { apply read_at_agree. intros i Range. change (0 <= i < 8) in Range.
    exact (proj1 (Keep node pair false eq_refl (16+i) ltac:(change (16 <= 16+i < 16+16); lia))). }
  change (word_at t 16 = data_base) in Left. rewrite Same,Zero in Left. discriminate.
Qed.

(** To find the first call into the runtime, we follow the program
    from line 75 into the getter at line 26. The getter finds zero
    in the cache and calls the runtime at line 38. *)
Definition inside pc := (58 <= pc <= 75 \/ 26 <= pc <= 38)%nat.
Section Path.
Context {rt} (a : addresses rt code).
Fixpoint path (fuel pc : nat) (v : machine) : Prop :=
  match fuel with
  | O => False
  | S n => inside pc /\ match nth_error code pc with
    | Some (Label _) => path n (S pc) v
    | Some l => forall h, match file_step a h pc l v with
      | Some (Go j,t) => path n j t | Some (Halt (Escaped _),_) => False | _ => True end
    | None => False end
  end.

Lemma instruction n pc v op suf args : inside pc -> nth_error code pc = Some (Ins op suf args) ->
  (forall h, match file_step a h pc (Ins op suf args) v with
    | Some (Go j,t) => path n j t | Some (Halt (Escaped _),_) => False | _ => True end) -> path (S n) pc v.
Proof. intros I At Step. split; [exact I|]. now rewrite At. Qed.

Local Ltac advance :=
  eapply instruction; [unfold inside; lia|reflexivity|intro];
  match goal with |- context [file_step _ _ _ _ ?v] => let u := fresh "u" in set (u := v) end.

Local Ltac load_symbol E :=
  cbn [file_step local_call helper_form extra_decode is_ret procedure_step];
  match goal with |- context [flow_step ?r _ (Ins _ _ [ORip (ELit (LSym ?name)); OReg ?dst]) ?u] =>
    change (flow_step r _ _ u) with (symbolic_address r name dst u) end;
  unfold symbolic_address; rewrite E.

Lemma skip_label n v : path n 73 v -> path (S n) 72 v.
Proof. intro Rest. split; [unfold inside; lia|exact Rest]. Qed.

Lemma start_path : honest model rt -> path 27 58 cold.
Proof.
  intro H. pose proof (linked _ _ a ".Laddress..origin_c" 154 eq_refl) as Origin.
  destruct (linked_data _ _ H node pair false eq_refl) as (First & Second & Object & _).
  change (linked_word rt ".LpizlonatedGP_node" 0 = Some 16) in First.
  change (linked_word rt ".LpizlonatedGP_node" 8 = Some 24) in Second.
  change (symbol_address rt "pizlonatedDO_node" = Some (data_base - 16)) in Object.
  assert (GP : symbol_address rt ".LpizlonatedGP_node" = Some 16).
  { unfold linked_word in First. destruct (symbol_address rt ".LpizlonatedGP_node") as [p|]; [|discriminate].
    match type of First with context [if ?b then _ else _] => destruct b end; [|discriminate]. rewrite Z.add_0_r in First. exact First. }
  do 11 advance. load_symbol Origin. do 3 advance. apply skip_label.
  do 2 advance. load_symbol Origin. advance.
  advance. change (file_step a h16 26 _ u16) with (Amd64File.extra_step a h16 26 (LoadLinked ".LpizlonatedGP_node" 0 RAX) u16). unfold Amd64File.extra_step. rewrite First.
  advance. change (file_step a h17 27 _ u17) with (Amd64File.extra_step a h17 27 (LoadLinked ".LpizlonatedGP_node" 8 RDX) u17). unfold Amd64File.extra_step. rewrite Second.
  do 5 advance. load_symbol GP. advance. load_symbol Object.
  advance. rewrite (external_plt a _ 38 begin_name _ eq_refl ltac:(discriminate) ltac:(discriminate)).
  unfold helper_result. rewrite (no_return rt u24 H eq_refl eq_refl). unfold without_return,runtime_stop.
  rewrite (helpers_stay _ _ H) by (right; right; simpl; tauto). destruct (helper_stop _ _ _); exact I.
Qed.

Lemma cold_only pc v : honest model rt -> amd64_reaches a c pc v -> inside pc.
Proof.
  intros H (hs & tick & Reach).
  assert (Path : exists fuel, path fuel pc v).
  { induction Reach as [pc Start|n pc u name _ [fuel IH] Here|n pc u op suf args t j _ [fuel IH] Here Go|
      n pc u op suf args why t j _ [fuel IH] Here Go Back].
    - change (Some 58%nat = Some pc) in Start. injection Start as E. subst pc. exists 27%nat. now apply start_path.
    - destruct fuel; [contradiction|]. cbn [path] in IH. rewrite Here in IH. exists fuel. exact (proj2 IH).
    - destruct fuel; [contradiction|]. cbn [path] in IH. rewrite Here in IH.
      destruct IH as [_ Step]. specialize (Step (hs n pc)). rewrite Go in Step. now exists fuel.
    - destruct why; try discriminate. destruct fuel; [contradiction|]. cbn [path] in IH. rewrite Here in IH.
      destruct IH as [_ Step]. specialize (Step (hs n pc)). rewrite Go in Step. contradiction. }
  destruct Path as [[|fuel] Bound]; [contradiction|exact (proj1 Bound)].
Qed.
End Path.

Definition node_region := mkRegion (global_id 65536) 65544 GlobalData Live.

Lemma node_only m b r : m_regions m = m_regions initialized -> object_region b (m_regions m) = Some r ->
  b = (global_id data_base) /\ r = node_region.
Proof.
  intros Regions F. rewrite Regions in F. change (object_region b [node_region] = Some r) in F.
  cbn [object_region r_id node_region] in F. destruct (oid_eqb (global_id 65536) b) eqn:Id; try discriminate; apply oid_eqb_eq in Id; subst b.
  injection F as <-. now split.
Qed.

(** When can the collector follow the pointer back to the global
    itself? The getter must first replace the zero in the shadow
    array with the address of the global. *)
Lemma retained_node v m K ro arrays : node_history v m -> heap_on K m ro arrays v -> K (global_id data_base) ->
  published v pair /\ aux_at m data_base = (if word_at v 96 =? 0 then CNone else Obj (global_id (word_at v 96))).
Proof.
  intros (_ & Array & [(-> & _ & Zero)|(Cache & Aux & _)]) Heap Keep; [|now split].
  pose proof (shadows_on _ _ _ _ _ Heap (global_id data_base) node_region Keep eq_refl data_base ltac:(vm_compute; easy)) as Shadow.
  rewrite <- (proj2 (array_on _ _ _ _ _ Heap (global_id data_base) node_region Keep eq_refl)) in Shadow.
  unfold arrays_of in Array. rewrite Array in Shadow. destruct Shadow as (_ & _ & _ & _ & _ & Lower).
  change (lower_on K initialized ro v (resolved v (word_at v 96)) (Obj (global_id data_base))) in Lower.
  rewrite Zero in Lower. change (lower_on K initialized ro v 0 (Obj (global_id data_base))) in Lower.
  destruct Lower as [[[Root _]|(d & obj & There & Dead & _)]|[(f & Bad & _)|[(b & Bad & _)|(k & i & Bad & _)]]]; [inversion Root as [|key reg H]; destruct (node_only _ _ _ eq_refl H) as [E _]; subst; discriminate| |discriminate|discriminate|discriminate].
  destruct (node_only _ _ _ eq_refl There) as [_ ->]. discriminate.
Qed.

Lemma keep_cache v t : published v pair ->
  (forall x, 16 <= x < 32 -> bytes t x = bytes v x /\ mapped t x = mapped v x) -> published t pair.
Proof.
  intros (A & B & C & D) Same. unfold published,cache_pair,pair in *. cbn [address payload_base] in *.
  unfold accessible in *. rewrite all_mapped_spec in A,B. repeat split.
  - apply all_mapped_spec. intros i I. rewrite (proj2 (Same (16+i) ltac:(cbn in I; lia))). now apply A.
  - apply all_mapped_spec. intros i I. rewrite (proj2 (Same (16+8+i) ltac:(cbn in I; lia))). now apply B.
  - rewrite <- C. apply read_at_agree. intros i I. apply Same. cbn in I. lia.
  - rewrite <- D. apply read_at_agree. intros i I. apply Same. cbn in I. lia.
Qed.

(** The caller can start without keeping any objects alive. The
    interpreter has already created the global, but the program
    has yet to ask for its address. *)
Theorem cold_ready : SelectRuntime.ready_all model Getter.program c.
Proof.
  split; [constructor; try solve [intro Bad; exfalso; now apply Bad]|].
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i [E|[E|[]]] Found; [discriminate|injection E as <-].
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [right; now left|].
    exists spec, (Amd64AuditWorld.World cold initialized (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor.
      * vm_compute. easy.
      * reflexivity.
      * vm_compute. easy.
      * vm_compute. easy.
      * left. vm_compute. easy.
      * intros r Bad. contradiction.
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (SelectFootprint.plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [apply PlainHandles.empty_callers; reflexivity|].
      split; [intros n; exact I|].
      split.
      { intros n g flag Found. destruct (entry _ _ _ Found) as (-> & -> & ->).
        split; [reflexivity|]. split; [reflexivity|]. intro Bad. exfalso. apply Bad. reflexivity. }
      split; [|split; [apply PlainHandles.empty_shadows|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]]]. split.
      * intros fn [Bad|[E|[]]] which Kind; [discriminate|]. injection E as Eq. subst fn.
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
          [left; reflexivity| |right; left; reflexivity|];
          intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split.
      * split; [intros o info (key & [E|[E|[]]]); injection E as A B C; subst; vm_compute; easy|].
        intros x Meta. split; [reflexivity|].
        change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)).
        destruct Meta as [Free|[(o & info & (key & Entry) & Range)|[(n & b & Bad & _)|(b & Impossible & _)]]]; try contradiction;
          [change (2048 <= x < 2064) in Free; lia| |discriminate].
        destruct Entry as [E|[E|[]]]; injection E as A B C; subst; unfold sample_address in *; lia.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. left. repeat split.
  - intros n b x Bad. discriminate.
  - change (LocatedMemory.canonical_memory (store_bytes (mkMem (fun _ => 0)
      [mkRegion (global_id 65536) 65544 GlobalData Live] (fun _ => CNone) (fun _ => None)) data_base 8 data_base)).
    apply LocatedMemory.store_bound. intro x. change (0 <= 0 < 256). lia.
  - split; intros b r Found;
      change (object_region b [mkRegion (global_id 65536) 65544 GlobalData Live] = Some r) in Found;
      cbn [object_region r_id] in Found; destruct (oid_eqb (global_id 65536) b) eqn:Id; try discriminate; apply oid_eqb_eq in Id; subst b;
      try discriminate; injection Found as <-; vm_compute; easy.
  - reflexivity.
  - split.
    + intros n lk align items link flags [Eq|[Bad|[]]] Flags; [|discriminate].
      inversion Eq. subst. injection Flags as X Y. subst. exists pair. split; reflexivity.
    + intros n g flag Found x. destruct (entry _ _ _ Found) as (-> & -> & ->).
      change (16 <= x < 16 + 16 -> ~ (98304 <= x < 131400 + 8 + 8*0 \/ 128 <= x < 128 + 24 \/ 256 <= x < 768) /\
        ~ (98304 <= x < 131400 + 8 \/ 128 <= x < 128 + 24 \/ 256 <= x < 768)). lia.
  - intros n ((g & b & d & [E|[E|[]]] & B & I) & _ & h & Found); [discriminate|injection E as <-].
    destruct B as [<-|[]]. destruct I as [Eq|[]]. injection Eq as <- <-. discriminate.
  - intros n f sig (((g & b & d & [E|[E|[]]] & B & I) & _ & h & Found) & _); [discriminate|injection E as <-].
    destruct B as [<-|[]]. destruct I as [Eq|[]]. injection Eq as <- <-. discriminate.
  - intros n ((g & b & d & args & [E|[E|[]]] & B & I) & _); [discriminate|injection E as <-].
    destruct B as [<-|[]]. destruct I as [Bad|[]]. discriminate.
  - intros n ((g & b & d & [E|[E|[]]] & B & I) & Get & _); [discriminate|injection E as <-].
    destruct B as [<-|[]]. destruct I as [Eq|[]]. injection Eq as <- <-. discriminate.
  - intros v t m (Mark & Regions & Array & Hist) Change. split; [|reflexivity]. split.
    { unfold accessible in *. rewrite all_mapped_spec in Mark |- *. intros i I. cbn in I.
      rewrite (proj2 (Change (32+i) ltac:(change (~ (98304 <= 32+i < 131400 \/ 128+16 <= 32+i < 128+24 \/ 256 <= 32+i < 768)); lia))). now apply Mark. }
    assert (Same : forall x, x < 128 \/ 768 <= x < 98304 -> bytes t x = bytes v x).
    { intros x R. eapply proj1. apply Change. change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)). lia. }
    assert (Word : forall a, a+8 <= 128 \/ (768 <= a /\ a+8 <= 98304) -> word_at t a = word_at v a).
    { intros a A. apply read_at_agree. intros i I. cbn in I. apply Same. lia. }
    split; [exact Regions|]. split.
    + rewrite <- Array. unfold arrays_of,aux_address. cbv [Values.addr global_id]. f_equal. apply read_at_agree.
      intros i Bound. change (0 <= i < 8) in Bound. apply Same. unfold data_base. lia.
    + rewrite !Word by lia. destruct Hist as [Init|(Cache & Aux & Data)]; [now left|]. right. split.
      * apply (keep_cache v t Cache). intros x R. apply Change. change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)). lia.
      * split; [exact Aux|]. intros x Range. rewrite Same by (unfold data_base in Range; lia). now apply Data.
  - intros v t m K ro arrays b r a z value [Mark Hist] Heap Keep F _ Lo Hi Map Write.
    pose proof Hist as (Regions & Array & _). destruct (node_only _ _ _ Regions F) as [-> ->]. change (data_base <= a) in Lo.
    destruct (retained_node _ _ _ _ _ Hist Heap Keep) as [Cache Aux].
    split; [|reflexivity]. split; [unfold accessible; now rewrite Map|]. split; [exact Regions|]. split.
    + rewrite <- Array. unfold arrays_of,aux_address. cbv [Values.addr global_id]. f_equal. apply read_at_agree.
      intros i Bound. change (0 <= i < 8) in Bound. rewrite Write. apply write_bytes_outside. lia.
    + right. split.
      * apply (keep_cache v t Cache). intros x R. rewrite Map,Write. unfold write_at. rewrite write_bytes_outside by (unfold data_base in Lo; lia). now split.
      * assert (Same : word_at t 96 = word_at v 96).
        { apply read_at_agree. intros i R. cbn in R. rewrite Write. apply write_bytes_outside. unfold data_base in Lo. lia. }
        rewrite Same. split; [exact Aux|]. intros x Range. rewrite Write, <- write_at_store_bytes. unfold write_at,write_bytes.
        now rewrite (proj1 (payload_on _ _ _ _ _ Heap (global_id data_base) node_region Keep F x Range)).
  - intros v t m K ro arrays b r a p lw [Mark Hist] Heap Auth Keep F _ [Lo [Hi _]] _ Writable _ Lower _ Map Write.
    pose proof Hist as (Regions & Array & _). destruct (node_only _ _ _ Regions F) as [-> ->]. cbv [Values.addr global_id] in Lo.
    destruct (retained_node _ _ _ _ _ Hist Heap Keep) as [Cache _].
    assert (a = data_base) by (change (a+8 <= 65544) in Hi; cbv [global_id Values.addr data_base] in *; lia). subst a.
    rewrite <- (proj2 (array_on _ _ _ _ _ Heap (global_id data_base) node_region Keep F)) in Write.
    unfold arrays_of in Array. cbv [Values.addr global_id] in Write,Array. rewrite Array, Z.sub_diag, Z.add_0_r in Write.
    assert (Same : forall x, (x < 96 \/ 104 <= x) -> x < data_base -> bytes t x = bytes v x).
    { intros x Out Below. rewrite Write. unfold write_at. rewrite !write_bytes_outside by (cbn; lia). reflexivity. }
    split; [|reflexivity]. split; [unfold accessible; now rewrite Map|]. split; [exact Regions|]. split.
    + rewrite <- Array. unfold arrays_of,aux_address. cbv [Values.addr global_id]. f_equal. apply read_at_agree.
      intros i Bound. change (0 <= i < 8) in Bound. apply Same; unfold data_base; lia.
    + right. split.
      * apply (keep_cache v t Cache). intros x R. rewrite Map, Same by (unfold data_base; lia). now split.
      * assert (Shadow : word_at t 96 = wrap S64 lw).
        { rewrite <- (read_write_at_same S64 (bytes v) 96 lw). apply read_at_agree.
          intros i I. rewrite Write. apply write_bytes_outside. cbn in I. unfold data_base. lia. }
        rewrite Shadow. split.
        -- change (ptr_cap p = (if wrap S64 lw =? 0 then CNone else Obj (global_id (wrap S64 lw)))).
           destruct Lower as [[[Root _]|(d & obj & There & Dead & _)]|[(fn & _ & Pin & _)|[(b & _ & _ & Bad & _)|(k & i & _ & _ & Held)]]];
             [|destruct (node_only _ _ _ Regions There) as [_ ->]; discriminate|discriminate|contradiction|contradiction (Auth k i Held)].
           inversion Root as [|base obj There]; [reflexivity|].
           destruct (node_only _ _ _ Regions There) as [Eq _]. subst. rewrite Writable. reflexivity.
        -- intros x Range. rewrite Write. transitivity (write_at S64 (m_bytes m) data_base (ptr_addr p) x); [|reflexivity].
           unfold write_at,write_bytes. destruct (Z.leb_spec data_base x); [|lia].
           destruct (Z.ltb_spec x (data_base + Z.of_nat (size_bytes S64))); [reflexivity|cbn in *; lia].
  - apply flat_locals; [reflexivity|]. intros g [E|[E|[]]]; [discriminate|]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
  - intros rt listing a pc l name v m H (out & Build & Eq & _) _ Reach Here Actual _ _ _.
    assert (Compiled : force_pieces (module_code_allocated Getter.program) = Some Getter.outputs) by (vm_compute; reflexivity).
    rewrite Compiled in Build. injection Build as E. subst out listing.
    split; [|exact I]. pose proof (cold_only a pc v H Reach) as Bound. unfold inside in Bound.
    assert (Sites : forallb (fun i => match nth_error code i with
      | Some line => match file_decode code line with Some (Extra (Indirect _)) => false | _ => true end &&
        match local_call code line, helper_form line with
        | None, Ins "call" None [OPlt (LSym n)] => String.eqb n begin_name | _, _ => true end
      | None => false end) (seq 58 18 ++ seq 26 13)%list = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in Sites; [|rewrite in_app_iff, !in_seq; lia].
    change (nth_error code pc = Some l) in Here. rewrite Here in Sites. apply andb_true_iff in Sites as [D F].
    destruct Actual as [[Local Form]|[arg [Decode _]]].
    + change (local_call code l = None) in Local. rewrite Local,Form in F. left. now apply String.eqb_eq.
    + change (file_decode code l = Some (Extra (Indirect arg))) in Decode. rewrite Decode in D. discriminate.
Qed.

(** The warm node points to itself. Storing null replaces both its
    address and its shadow, but the cache still names the node. *)
Definition cleared := set_bytes (write_at S64 (write_at S64 (bytes (warm 0)) 96 0) data_base 0) (warm 0).

Example clear_published : represents_memory model cleared (store_aux (store_bytes initialized data_base 8 0) data_base CNone) /\
  word_at cleared data_base = 0 /\ word_at cleared 96 = 0 /\ published cleared pair.
Proof.
  split; [|repeat split].
  assert (Eight : forall x : Z, 65536 <= x < 65544 -> x = 65536 \/ x = 65537 \/ x = 65538 \/ x = 65539 \/
    x = 65540 \/ x = 65541 \/ x = 65542 \/ x = 65543) by lia.
  refine (proj1 (pointer_stable _ _ _ (proj1 cold_ready) (warm 0) cleared initialized (SelectFootprint.plain (fun _ => True))
    (fun _ => false) (fun _ => 96) (global_id data_base) node_region data_base (mkPtr 0 CNone) 0
    _ _ (PlainHandles.plain_authorized _ _) I eq_refl eq_refl _ _ eq_refl eq_refl _ _ eq_refl ltac:(intros; reflexivity))).
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. right. split; [repeat split|]. split; [reflexivity|].
    intros x R. destruct (Eight x R) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; reflexivity.
  - constructor; [|intros b obj d other _ _ G H Ne; destruct (node_only _ _ _ eq_refl G) as [-> _];
      destruct (node_only _ _ _ eq_refl H) as [-> _]; contradiction| | | | | | | | | |];
      try solve [intros k i Bad; contradiction | intros k i h j Bad; contradiction |
                 intros x Bad; now elim (PlainHandles.plain_word _ _ Bad)];
      try (intros b obj _ F; destruct (node_only _ _ _ eq_refl F) as [-> ->]).
    + constructor; vm_compute; easy.
    + intros x R. destruct (Eight x R) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; easy.
    + intros x R. destruct (Eight x R) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; reflexivity.
    + now split.
    + intros x [_ R] d other _ G. destruct (node_only _ _ _ eq_refl G) as [-> ->].
      change (96 <= x < 96 + (65544-65536)) in R. split; [left; cbv [Values.addr global_id data_base]; lia|contradiction].
    + intros a [Lo [Hi _]]. assert (a = data_base) by (change (a+8 <= 65544) in Hi; cbv [global_id Values.addr data_base] in *; lia). subst a.
      split; [vm_compute; easy|]. split; [vm_compute; easy|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      left. left. split; [exact (RegionRoot initialized (fun _ => false) (global_id data_base) node_region eq_refl)|right; eexists; split; [reflexivity|exact I]].
    + reflexivity.
    + intros b a q _ (obj & F & (Lo & Hi & _) & _ & Align & Tag).
      destruct (node_only _ _ _ eq_refl F) as [-> ->].
      assert (a = data_base) by (change (a+8 <= 65544) in Hi; cbv [global_id Values.addr data_base] in *; lia).
      subst a. change (65536 = q+1) in Tag. assert (q = 65535) by lia. subst q. discriminate.
  - vm_compute; easy.
  - discriminate.
  - left. left. split; [constructor|now left].
  - vm_compute; easy.
Qed.

(** ## The first request

    We give the three data labels their addresses in the initial
    memory image. We can then run the getter with an empty cache and
    check which arguments it passes to the runtime. *)

Definition index_of x := if x =? data_base-16 then 4%nat else if x =? 16 then 11%nat
  else if x =? 96 then 14%nat else Z.to_nat ((x-4096)/256).
Lemma inverse pc : (pc < List.length code)%nat -> index_of (addr pc) = pc.
Proof.
  intro Bound. change (pc < 173)%nat in Bound.
  destruct (Nat.eq_dec pc 4), (Nat.eq_dec pc 11), (Nat.eq_dec pc 14); try subst pc; try reflexivity.
  assert (Ordinary : addr pc = sample_address pc).
  { unfold addr. do 15 (destruct pc; [reflexivity || lia|]). reflexivity. }
  rewrite Ordinary. unfold index_of, data_base. rewrite sample_inverse. unfold sample_address.
  repeat match goal with |- context [if ?x =? ?y then _ else _] => destruct (Z.eqb_spec x y) end; lia.
Qed.

Definition link : addresses runtime code.
Proof.
  refine (exact_addresses runtime code addr (fun x => if (Nat.ltb (index_of x) (List.length code) &&
    (addr (index_of x) =? x)) then Some (index_of x) else None) _ _ (fun _ => None) _ _).
  - intros pc Bound. change (pc < 173)%nat in Bound. change (0 <= addr pc < 18446744073709551616).
    unfold addr,data_base,sample_address. do 15 (destruct pc; [cbn; lia|]). lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff, Nat.ltb_lt, Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. rewrite (inverse pc Bound), Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - discriminate.
  - intros name pc At. cbn [runtime symbol_address]. now rewrite At.
Defined.

Definition quiet (_ : nat) (_ : nat) : havoc := fun _ => false.
Definition request v := begin_pair v = pair /\ cache_pair v pair 0 /\
  site cold begin_name v /\ lock_state model (bytes v) (reg64_at v RDI) = released.

Lemma exhausted v : request v -> file_step link (quiet 0 38) 38 (ins0 "call" [plt begin_name]) v =
  Some (Halt (RuntimeStop begin_name Exhausted),v).
Proof.
  intros (Pair & (_ & _ & Zero & _) & _). rewrite external_plt by (reflexivity || discriminate).
  unfold helper_result. rewrite (no_return _ _ cold_honest Pair Zero). reflexivity.
Qed.

Fixpoint reaches_request (n pc : nat) (v : machine) : Prop :=
  match n with
  | O => pc = 38%nat /\ request v
  | S k => match nth_error code pc with
    | Some (Label (LSym _)) => reaches_request k (S pc) v
    | Some (Ins op suf args) => match file_step link (quiet O pc) pc (Ins op suf args) v with
      | Some (Go j,t) => reaches_request k j t | _ => False end
    | _ => False end
  end.

Theorem reached_begin : SelectRuntime.ready_all model Getter.program c /\ honest model runtime /\
  returns_outside link c /\ nth_error code 38 = Some (ins0 "call" [plt begin_name]) /\
  exists v, amd64_reaches link c 38 v /\ request v.
Proof.
  split; [exact cold_ready|]. split; [exact cold_honest|]. split; [reflexivity|]. split; [reflexivity|].
  enough (forall n pc u tick, reaches_request n pc u -> arrives link quiet (call_label c) cold tick pc u ->
    exists v, amd64_reaches link c 38 v /\ request v) as Run.
  { apply (Run 26%nat 58%nat cold O); [|apply at_entry; reflexivity].
    vm_compute. repeat split; try easy; [now left|right; right; now left]. }
  induction n as [|n IH]; intros pc u tick Path Start.
  - destruct Path as [-> End]. exists u. split; [now exists quiet,tick|exact End].
  - cbn [reaches_request] in Path.
    destruct (nth_error code pc) as [l|] eqn:Here; [|contradiction].
    destruct l as [label|fixed|op suf args|dir]; try contradiction.
    + destruct label; try contradiction. eapply IH; [exact Path|]. eapply at_label; eassumption.
    + destruct (file_step _ _ _ _ _) as [[ [dst|why] t]|] eqn:Go; try contradiction.
      eapply IH; [exact Path|]. eapply at_next; eassumption.
Qed.
