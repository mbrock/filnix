(** A caller needs its saved byte after a function returns. We show
    why a helper that protects the pointer's [[lower]] bound must also
    leave that separate byte alone when the function polls. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditTable Amd64File Amd64Poll Amd64Compiled Amd64AuditCompiler Amd64AuditInterface
  Amd64AuditWorld Amd64NativeHeap Amd64AuditTransfer SelectTerms SelectRep Gimso SelectRuntime
  SelectRuntimePoll SelectFramed SelectFamilies SelectDriver SelectExternal.
From Backend Require SelectPollExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition program := [IFunc pass_pointer].
Definition output := Eval vm_compute in
  match force_pieces (module_code_allocated program) with Some os => os | None => [] end.
Definition code := output_lines output.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols program) pass_pointer) in
  lazymatch value with Some ?x => exact x end.
Defined.

Example covered_pass : validated program /\ covered family program /\ compiles_to_amd64 program code.
Proof.
  split; [exact (proj1 pass_layout)|]. split; [|exists output; vm_compute; easy]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
    intros _ _ _ [<-|[<-|[]]] [].
Qed.

Definition origins := (None,1536,1792) :: sample_origins "pass" 109.
Definition s := mkMachine (fun r => match r with RSP => 131400 | RDI => 128 | _ => 0 end)
  (fun _ => false) (fun x => match x with
  | 130 | 136 | 146 => 2 | 144 => 128 | 145 => 1 | 131465 => 6
  | 32001 => 114 | 35841 => 129 | 29200 | 33040 => 1 | _ => sample_byte x end) (fun _ => true).
Definition null := WPtr (mkPtr 0 CNone).
Definition c := mkFunctionCall (symbol spec) pass_pointer [null] ArenaEntry.m s.
Definition F := Footprint (fun x => 131472 <= x <= 131480) (fun p cap => p = 131472 /\ cap = CNone).

(** The top frame starts at 131344 and links to the caller at 131456.
    Both frames have one ordinary root. A helper may change the top
    origin but must leave the caller's origin alone. *)
Definition handshake v := reg64_at v RSP = 131344 /\ reg64_at v RBP = 131392 /\ tls v = 128 /\
  top v = 131344 /\ word_at v 131344 = 131456 /\ word_at v 131456 = 0 /\
  word_at v 131384 = 128 /\ word_at v 131400 = 0 /\ word_at v 131472 = 0 /\
  (forall k o info, In (k,o,info) origins -> forall i, (ordinary v info i -> i = 0) /\ ~ aux_index v info i).
Definition model := SelectRuntime.World (fun n v => n = poll_helper /\ handshake v)
  (fun caller _ _ => caller = c) (fun v m => m = ArenaEntry.m /\ accessible S32 32 v = true)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) origins 2064 (fun _ => None) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] F (0,0).

Definition spill (damage : bool) v := if damage then
  set_bytes (fun x => if x =? 131480 then 1 else bytes v x) v else v.
Definition symbols n := match label_pc code n with
  | Some pc => Some (sample_address pc) | None => sample_symbol origins n end.
Definition runtime damage := mkLinkage symbols (fun n v =>
  if String.eqb n poll_helper then Some (spill damage v) else None) (fun _ _ => None).

Lemma spill_word damage v p : p+8 <= 131480 -> same_word v (spill damage v) p.
Proof.
  intros Bound. destruct damage; [|split; reflexivity]. split; [|reflexivity].
  apply read_at_agree. intros i I. cbn [spill bytes set_bytes]. change (0 <= i < 8) in I.
  destruct (Z.eqb_spec (p+i) 131480); [lia|reflexivity].
Qed.

Lemma frames damage v : handshake v -> frame_storage model c poll_helper v (spill damage v).
Proof.
  intros (_ & _ & TLS & Top & Next & Last & _ & _ & _ & Counts). split.
  2: { intros p o Link _ [k Listed] q (i & I & _). exact (False_rect _ (proj2 (Counts _ _ _ Listed i) I)). }
  intros origin p o Link _.
  change (frame_chain v (word_at v (128 + thread_top_frame)) origin p o) in Link.
  unfold top in Top. change (reg64_at v RDI = 128) in TLS. rewrite TLS in Top. rewrite Top in Link.
  assert (At : p = 131344 \/ p = 131456).
  { induction Link as [|p o Link IH NZ]; [now left|]. destruct IH as [->| ->]; [now right|contradiction]. }
  split; [apply spill_word; lia|]. split; [intro; apply spill_word; lia|].
  intros [k Listed] i Ordinary. pose proof (proj1 (Counts _ _ _ Listed i) Ordinary). apply spill_word. lia.
Qed.

Lemma away x : metadata model x -> 896 <= x < 40000.
Proof.
  intros [Range|[(o & info & (key & Entry) & Range)|[(n & b & Bad & _)|(b & Bad & _)]]];
    [change (2064-16 <= x < 2064) in Range; lia| |discriminate|contradiction].
  change (In (key,o,info) origins) in Entry.
  destruct Entry as [E|[E|[E|[]]]]; injection E as A B C; subst; unfold sample_address in *; lia.
Qed.

(** The ordinary helper contract protects the linked slots but stops
    just before the spill. Both implementations satisfy that contract. *)
Theorem accepted damage D : (damage = true -> D = empty_frame) -> honest (rebind model D) (runtime damage).
Proof.
  intro Empty.
  constructor; try (unfold contract; intros v t [Bad _]; discriminate); try (unfold contract; intros v t [[Bad _] _]; discriminate); try reflexivity.
  - intros n g flag Bad. discriminate.
  - intros n which o info [E|[E|[E|[]]]]; [discriminate| |]; inversion E; subst; split; reflexivity.
  - intros b Bad. contradiction.
  - intros n b Bad. discriminate.
  - intros n sig entry Bad. discriminate.
  - intros n b v m Bad. discriminate.
  - intros n g flag Bad. discriminate.
  - intros v m [_ M]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|exact M].
  - intros K v t [_ Hand] Call. change (Some (spill damage v) = Some t) in Call. injection Call as <-.
    destruct Hand as (SP & BP & TLS & _). split.
    + split.
      * constructor; [intros r _; destruct damage; reflexivity|].
        intros p [_ [Hi _]]. apply spill_word. lia.
      * apply spill_word. change (reg64_at v RDI = 128) in TLS. unfold thread_top_frame. lia.
    + intros m ro arrays [-> M] [Auth _] Heap. split; [split; [reflexivity|destruct damage; exact M]|].
      assert (NoneHeld : forall k i, ~ handles K k i) by exact Auth.
      assert (Clear : forall x, ~ handle_word K x) by (intros x (k & i & I & _); exact (NoneHeld k i I)).
      assert (EmptyHeap : forall u, heap_on K ArenaEntry.m ro arrays u).
      { intro u. constructor; intros; try discriminate; try solve [exfalso; eapply NoneHeld; eassumption];
          destruct H0 as (? & Bad & _); discriminate. }
      split; [apply EmptyHeap|]. split; [exact Auth|]. split; [intros k i I; contradiction (NoneHeld k i)|]. split.
      * intros caller _ _. split; [intros lw b flag (d & obj & a & _ & Bad & _); discriminate|].
        split; [intros lw n (d & obj & a & _ & Bad & _); discriminate|].
        split; [intros lw n (d & obj & a & _ & Bad & _); discriminate|].
        split; [exact Auth|intros x X; contradiction (Clear x)].
      * split; [intros caller _ _ x Word b obj _ Bad; discriminate|].
        split; [intros caller _ _ x X; split; [apply Clear|intros b obj _ Bad; discriminate]|].
        intros caller _ _ u _ _. apply EmptyHeap.
  - intros K v t [Bad _]. discriminate.
  - intros K v t [Bad _]. discriminate.
  - intros K v t [Bad _]. discriminate.
  - intros name Report v t [-> _]. unfold reporter in Report. repeat destruct Report as [E|Report]; contradiction || discriminate.
  - intros name Partial v t [-> _]. unfold partial,partial_helpers in Partial.
    repeat destruct Partial as [E|Partial]; contradiction || discriminate.
  - intros caller name v t Input -> Call. apply checked_valid in Input as [-> Hand]. change (Some (spill damage v) = Some t) in Call. injection Call as <-.
    split; [intros; destruct damage; reflexivity|]. split.
    + intros x Loan _ _. destruct damage; [|reflexivity]. cbn [spill bytes set_bytes].
      change (131072-stack_slack <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768) in Loan.
      destruct (Z.eqb_spec x 131480); [lia|reflexivity].
    + split; [intros _ Apart; split; [|exact Apart]|].
      * split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
      * split; [reflexivity|]. split.
        { intros x Meta. pose proof (away x Meta). destruct damage; [|auto].
          cbn [spill bytes mapped set_bytes]. destruct (Z.eqb_spec x 131480); [lia|auto]. }
        split; [now apply frames|]. split; [apply spill_word; change (128+8 <= 131480); lia|].
        intros; discriminate.
  - intros caller name v t Input _ Call _ x X. apply checked_valid in Input as [-> _]. change (Some (spill damage v) = Some t) in Call.
    injection Call as <-. destruct damage; [specialize (Empty eq_refl); subst D; contradiction|split; reflexivity].
  - intros n v Input _ Call. apply checked_valid in Input as [-> _]. discriminate.
  - intros n v why Input Call. apply checked_valid in Input as [-> _]. discriminate.
  - unfold atomic_update. intros c v K m ro arrays b p [Bad _]. discriminate.
  - unfold atomic_update. intros c v K m ro arrays b p [Bad _]. discriminate.
  - intros name c v K m ro arrays [Bad _]. discriminate.
Qed.

(** ## Where the call can go

    The fast entry has a single call at line 25. We follow every
    choice of undefined flags through the return so the generic
    adapter cannot introduce a second call. *)

Section Path.
Context {rt} (a : addresses rt code).
Fixpoint path (fuel pc : nat) (v : machine) : Prop :=
  match fuel with
  | O => False
  | S n => (5 <= pc <= 38)%nat /\ (pc = 25%nat -> handshake v) /\
    match nth_error code pc with
    | Some (Label _) => path n (S pc) v
    | Some l => forall h, match file_step a h pc l v with
      | Some (Go j,t) => path n j t | Some (Halt (Escaped _),_) => False | _ => True end
    | None => False end
  end.

Lemma instruction n pc v op suf args : (5 <= pc <= 38)%nat -> (pc = 25%nat -> handshake v) ->
  nth_error code pc = Some (Ins op suf args) ->
  (forall h, match file_step a h pc (Ins op suf args) v with
    | Some (Go j,t) => path n j t | Some (Halt (Escaped _),_) => False | _ => True end) -> path (S n) pc v.
Proof. intros I Hand At Step. split; [exact I|]. split; [exact Hand|]. now rewrite At. Qed.

Local Ltac advance :=
  eapply instruction; [lia|discriminate|reflexivity|intro];
  match goal with |- context [file_step _ _ _ _ ?v] => let u := fresh "u" in set (u := v) end.

Local Ltac load_symbol E :=
  cbn [file_step local_call helper_form extra_decode is_ret procedure_step];
  match goal with |- context [flow_step ?r _ (Ins _ _ [ORip (ELit (LSym ?name)); OReg ?dst]) ?u] =>
    change (flow_step r _ _ u) with (symbolic_address r name dst u) end;
  unfold symbolic_address; rewrite E.

Local Ltac memory_step :=
  cbn [file_step local_call helper_form extra_decode is_ret];
  match goal with |- context [procedure_step _ _ ?l _] =>
    let decoded := eval vm_compute in (audit_decode l) in
    lazymatch decoded with Some ?op =>
      rewrite (audit_decode_sound _ _ l op _ eq_refl); unfold procedure_failure;
      replace (audit_decode l) with (Some op) by reflexivity end end;
  cbn [audit_step step effective_address address_base address_displacement];
  destruct (accessible _ _ _); [|exact I].

Lemma pop t : line_at a 0 = None -> get_reg S64 RBP t = 131392 ->
  word_at t 131400 = 0 -> path 4 35 t.
Proof.
  intros Outside BP Last. do 2 advance. memory_step. advance. memory_step. advance.
  cbn [file_step local_call helper_form extra_decode is_ret procedure_step].
  unfold u2. rewrite get_set_reg_same by easy.
  assert (B : get_reg S64 RBP u1 = 131392) by exact BP.
  rewrite B. destruct (accessible _ _ _); [|exact I]. unfold u1,u0,u. cbn [binary_writes bytes set_flags set_reg].
  unfold word_at in Last. change (wrap S64 (131392+8)) with 131400. rewrite Last,Outside. exact I.
Qed.

Lemma label n pc v name : (5 <= pc <= 38)%nat -> pc <> 25%nat ->
  nth_error code pc = Some (Label name) -> path n (S pc) v -> path (S n) pc v.
Proof. intros I Ne Here Rest. split; [exact I|]. split; [contradiction|]. now rewrite Here. Qed.

Lemma after_poll t : returns_outside a c -> get_reg S64 RBP t = 131392 ->
  word_at t 131384 = 128 -> word_at t 131400 = 0 -> path 13 26 t.
Proof.
  intros Outside BP Thread Return. change (line_at a 0 = None) in Outside.
  pose proof (linked _ _ a ".Lpass..origin_c" 109 eq_refl) as Origin.
  advance. load_symbol Origin. advance.
  memory_step. cbn [advance_file next_pc].
  do 2 (eapply label; [lia|discriminate|reflexivity|]).
  do 2 advance. memory_step. advance. memory_step. advance. memory_step. advance. memory_step.
  apply pop; [exact Outside|exact BP|].
  assert (First : get_reg S64 RBP u0 = 131392) by exact BP.
  assert (Middle : get_reg S64 RBP u3 = 131392) by exact BP.
  assert (Saved : word_at u3 131384 = 128 /\ word_at u3 131400 = 0).
  { unfold word_at,u3,u2,u1. cbn [bytes set_reg set_bytes]. unfold effective_address.
    cbn [address_base address_displacement]. rewrite First.
    rewrite !read_write_at_apart by (right; vm_compute; easy). exact (conj Thread Return). }
  assert (TLS : get_reg S64 RSI u5 = 128).
  { unfold u5,u4. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by easy.
    unfold effective_address. cbn [address_base address_displacement]. rewrite Middle.
    unfold word_at in Saved. change (wrap S64 (read_at S64 (bytes u3) 131384) = 128). now rewrite (proj1 Saved). }
  unfold word_at. cbn [bytes set_bytes]. unfold effective_address.
  cbn [address_base address_displacement]. rewrite TLS. rewrite read_write_at_apart by (right; vm_compute; easy).
  unfold u5,u4. cbn [bytes set_reg]. exact (proj2 Saved).
Qed.

Lemma at_poll v : honest model rt -> returns_outside a c -> handshake v -> path 14 25 v.
Proof.
  intros H Outside Hand. eapply instruction; [lia|auto|reflexivity|]. intro h.
  change (Ins "call" None [OPlt (LSym "filc_pollcheck_slow")]) with (ins0 "call" [plt poll_helper]).
  rewrite (external_plt a h 25 poll_helper v eq_refl ltac:(discriminate) ltac:(discriminate)).
  unfold helper_result. destruct (call_helper rt poll_helper v) as [t|] eqn:Call.
  2: { unfold without_return,runtime_stop. rewrite (helpers_stay _ _ H) by (right; right; simpl; tauto). destruct (helper_stop _ _ _); exact I. }
  destruct (poll_ok _ _ H (plain (fun _ => False)) v t (conj eq_refl Hand) Call) as [[Conv _] _].
  destruct Hand as (SP & BP & _ & Top & _ & _ & Thread & Return & _).
  apply after_poll; [exact Outside|rewrite <- BP; apply (registers_kept _ _ _ _ Conv); vm_compute; intuition discriminate| |].
  - rewrite <- Thread. apply (stack_kept _ _ _ _ Conv). unfold stack_word. rewrite SP,BP,Top. split; [lia|]. split; [lia|right; lia].
  - rewrite <- Return. apply (stack_kept _ _ _ _ Conv). unfold stack_word. rewrite SP,BP,Top. split; [lia|]. split; [lia|right; lia].
Qed.

Lemma fast_path : honest model rt -> returns_outside a c -> path 34 5 s.
Proof.
  intros H Outside.
  assert (Origin : symbol_address rt ".Lpass..origin_c" = Some 32000).
  { exact (proj1 (linked_origins _ _ H "pass" "c" 32000 29184 (or_intror (or_introl eq_refl)))). }
  assert (Poll : symbol_address rt ".Lpass..origin_n" = Some 35840).
  { exact (proj1 (linked_origins _ _ H "pass" "n" 35840 33024 (or_intror (or_intror (or_introl eq_refl))))). }
  do 10 advance. load_symbol Origin. do 5 advance. eapply label; [lia|discriminate|reflexivity|].
  do 3 advance. cbn [file_step local_call helper_form extra_decode is_ret].
  match goal with |- context [procedure_step _ _ ?l _] =>
    rewrite (audit_decode_sound _ _ l (Jump (Some CondE) ".Lpass.entry..j.poll") _ eq_refl) end.
  cbn [audit_step]. assert (Miss : condition_holds CondE (flags u16) = false) by (vm_compute; reflexivity).
  rewrite Miss. advance. load_symbol Poll. apply at_poll; [exact H|exact Outside|].
  unfold handshake. do 9 (split; [vm_compute; reflexivity|]).
  intros k o info [E|[E|[E|[]]]] i; injection E as A B C; subst.
  all: split; [intros Count; change (0 <= i < 1) in Count; lia|intros (_ & _ & Range); change (1 <= i < 1) in Range; lia].
Qed.

Lemma fast_only pc v : honest model rt -> returns_outside a c -> amd64_reaches a c pc v ->
  (5 <= pc <= 38)%nat /\ (pc = 25%nat -> handshake v).
Proof.
  intros H Outside (hs & tick & Reach). assert (Path : exists fuel, path fuel pc v).
  { induction Reach as [pc Start|n pc u name _ [fuel IH] Here|n pc u op suf args t j _ [fuel IH] Here Go|
      n pc u op suf args why t j _ [fuel IH] Here Go Back].
    - change (Some 5%nat = Some pc) in Start. injection Start as E. subst pc. exists 34%nat. now apply fast_path.
    - destruct fuel; [contradiction|]. cbn [path] in IH. rewrite Here in IH. exists fuel. exact (proj2 (proj2 IH)).
    - destruct fuel; [contradiction|]. cbn [path] in IH. rewrite Here in IH.
      destruct IH as (_ & _ & Step). specialize (Step (hs n pc)). rewrite Go in Step. now exists fuel.
    - destruct why; try discriminate. destruct fuel; [contradiction|]. cbn [path] in IH. rewrite Here in IH.
      destruct IH as (_ & _ & Step). specialize (Step (hs n pc)). rewrite Go in Step. contradiction. }
  destruct Path as [[|fuel] Bound]; [contradiction|exact (conj (proj1 Bound) (proj1 (proj2 Bound)))].
Qed.
End Path.

(** ## The outside frame

    The caller passes a null pointer. Its last pointer slot ends just
    before the saved byte. A helper can overwrite that byte without
    changing the pointer. *)

Lemma outer_frame : caller_roots model (plain (fun _ => False)) s ArenaEntry.m.
Proof.
  assert (Only : forall p o, linked_frame s (saved_origin s) p o -> p = 131456 /\ o = 1536).
  { intros p o Link. induction Link as [Top|p o Link [-> _] Nonzero]; [split; reflexivity|].
    exfalso. apply Nonzero. reflexivity. }
  split; [exists [131456]; vm_compute; easy|]. split.
  - intros p o Link. destruct (Only _ _ Link) as [-> ->].
    split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. split; [reflexivity|].
    split; [exists None; now left|]. split; [change (131400+8 <= 131456); lia|].
    split; [apply sample_frame; [reflexivity|lia]|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [change (0+0 <= 1); lia|reflexivity].
  - split; [split; [intros k i Bad; contradiction|split; intros; contradiction]|].
    split.
    { intros p o Link. destruct (Only _ _ Link) as [-> ->]. split; [intros; change (1 < 2^32-1); lia|].
      intros i (_ & _ & Range). change (1 <= i < 1) in Range. lia. }
    intros b (p & o & Link & _ & _ & i & Range & _ & Word) Nonzero.
    destruct (Only _ _ Link) as [-> ->]. change (0 <= i < 1) in Range.
    assert (i = 0) by lia. subst i. exfalso. apply Nonzero. now rewrite <- Word.
Qed.

Lemma caller_ready : frame_ready F model program c.
Proof.
  split.
  - intros x Range. change (131472 <= x <= 131480) in Range. split; [|intros; discriminate].
    change (~ (131072-stack_slack <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia.
  - split; [intros p cap [-> ->]; split; [intros x R; change (131472 <= x <= 131480); lia|split; [reflexivity|intros Bad; elim Bad; reflexivity]]|].
    split; [|split; [constructor; [reflexivity|constructor]|]].
    2: { intros g i [E|[]] Found. injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec, (Amd64AuditWorld.World s ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    do 4 (split; [reflexivity|]). split.
    2: { split; [reflexivity|]. split; [intros i [Bad|[Bad|[]]]; discriminate|]. repeat split. }
    split.
    + constructor.
      * vm_compute. easy.
      * reflexivity.
      * vm_compute. easy.
      * vm_compute. easy.
      * left. vm_compute. easy.
      * intros r [<-|[]]. left. constructor.
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [exact outer_frame|]. split; [intros; discriminate|]. split.
      * split.
        -- intros fn [E|[]] which Kind. injection E as Eq. subst fn.
           destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
             [right; left; reflexivity| |right; right; left; reflexivity|];
             intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split.
        -- split; [intros o info (key & [E|[E|[E|[]]]]); injection E as A B C; subst; vm_compute; easy|].
           intros x Meta. split; [reflexivity|]. pose proof (away _ Meta).
           change (~ (131072-stack_slack <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). unfold stack_slack. lia.
      * split.
        { split; [intros lw b flag (d & r & a & Bad & _); contradiction|].
          split; [intros lw n (d & r & a & Bad & _); contradiction|].
          split; [intros lw n (d & r & a & Bad & _); contradiction|].
          split; [intros k i Bad|intros x (k & i & Bad & _)]; contradiction. }
        split; [intros x Meta b obj Bad; contradiction|]. split; [intros x P; split; [intros (k & i & Bad & _)|intros b obj Bad]; contradiction|].
        intros p cap [-> ->]. left. left. split; [constructor|now left].
Qed.

Lemma pass_ready : SelectRuntime.ready_all model program c.
Proof.
  split; [constructor; try solve [intro Bad; exfalso; now apply Bad]|].
  - apply ready_admitted. destruct caller_ready as (Out & Number & [Member (i & u & Plan & Name & Mem & S &
      (Well & (K & Heap & Away & Roots & Data & Loader & Shadows & Meta & Space & Slots) & Rest) & Args)] & Bounds).
    split; [|exact Bounds]. split; [exact Member|]. exists i,u.
    split; [exact Plan|]. split; [exact Name|]. split; [exact Mem|]. split; [exact S|].
    split; [|exact Args]. split; [exact Well|]. split; [|exact Rest]. exists K.
    refine (conj Heap (conj Away (conj Roots (conj _ (conj Data (conj Loader (conj Shadows
      (conj Meta (conj Out (conj _ (conj Space (conj Slots _)))))))))))).
    2: { intros p cap R. destruct (Number p cap R) as (Range & Access & Find).
         split; [exact Range|]. split; [exact Access|]. intro NZ. left. now apply Find. }
    2: { split; [intros id Bad|split; [intros k id Bad|split; intros b Bad]]; contradiction. }
    unfold public_packet. cbn zeta. apply paired_one.
    split; [reflexivity|]. exists 0. split; [reflexivity|]. left. left. split; [constructor|now left].
  - split; reflexivity.
  - intros n b x Bad. discriminate.
  - exact (initial_bytes _ _ _ arena_ready).
  - exact (initial_regions _ _ _ arena_ready).
  - reflexivity.
  - split; [intros n lk a items link flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[<-|[]]]; contradiction.
  - intros n f sig (((g & b & d & [E|[]] & B & I) & _) & _). injection E as <-. destruct B as [<-|[<-|[]]]; contradiction.
  - intros n ((g & b & d & args & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[<-|[]]]; contradiction.
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[<-|[]]]; contradiction.
  - intros v t m [-> M] Change. split; [split; [reflexivity|]|reflexivity].
    apply all_mapped_spec. intros i I. destruct (Change (32+i)) as [_ Map].
    + change (0 <= i < 4) in I. change (~ (131072-stack_slack <= 32+i < 131400 \/ 128+16 <= 32+i < 128+24 \/ 256 <= 32+i < 768)).
      unfold stack_slack. lia.
    + rewrite Map. exact (proj1 (all_mapped_spec _ _ _) M i I).
  - intros v t m K ro arrays b obj addr z value [-> _] _ _ Bad. discriminate.
  - intros v t m K ro arrays b obj addr p lw [-> _] _ _ Bad. discriminate.
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - exists (set_reg S64 RSP 131488 s). split; [vm_compute; easy|].
    intros x X. change (131472 <= x <= 131480) in X. split.
    + change (131400+8 <= x < 131488+8). lia.
    + exact (proj1 (proj1 caller_ready x X)).
  - intros rt listing a pc l name v m H (out & Build & Eq & _) Outside Reach Here Actual _ _ _.
    assert (Compiled : force_pieces (module_code_allocated program) = Some output) by (vm_compute; reflexivity).
    rewrite Compiled in Build. injection Build as E. subst out listing.
    destruct (fast_only a pc v H Outside Reach) as [Bound Hand]. split; [|reflexivity].
    assert (Sites : forallb (fun i => match nth_error code i with
      | Some line => match file_decode code line with Some (Extra (Indirect _)) => false | _ => true end &&
        match helper_form line with Ins "call" None [OPlt (LSym n)] => String.eqb n poll_helper && Nat.eqb i 25 | _ => true end
      | None => false end) (seq 5 34) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in Sites; [|apply in_seq; lia].
    change (nth_error code pc = Some l) in Here. rewrite Here in Sites. apply andb_true_iff in Sites as [D Check].
    destruct Actual as [[_ Form]|[arg [Decode _]]].
    + rewrite Form in Check. apply andb_true_iff in Check as [N At]. split; [now apply String.eqb_eq|apply Hand; now apply Nat.eqb_eq].
    + fold code in Decode. rewrite Decode in D. discriminate.
Qed.

(** ## Two executions of the same file

    We fix the undefined flags and run both versions through the
    same slow call. The return address is zero, outside the file. *)

Definition ge := mkGenv program [] (fun _ _ => None).
Lemma linked_program damage : environment_of program (runtime damage) ge.
Proof.
  apply function_environment.
  { intros n (g & b & d & [E|[]] & B & I). injection E as <-. destruct B as [<-|[<-|[]]]; contradiction. }
  split; [reflexivity|]. split; [intros n p Bad; contradiction|intros; discriminate].
Qed.

Section Run.
Variable damage : bool.
Local Abbreviation index := SelectPollExample.index_of.
Local Abbreviation quiet := SelectPollExample.quiet.
Definition link : addresses (runtime damage) code.
Proof.
  refine (exact_addresses _ code sample_address (fun x =>
    if Nat.ltb (index x) (List.length code) && (sample_address (index x) =? x) then Some (index x) else None)
    _ _ (fun _ => None) _ _).
  - intros pc Bound. vm_compute in Bound. change (0 <= 4096 + 256 * Z.of_nat pc < 18446744073709551616). lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff, Nat.ltb_lt, Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold SelectPollExample.index_of. rewrite sample_inverse, Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - discriminate.
  - intros name pc At. cbn [runtime symbol_address]. unfold symbols. now rewrite At.
Defined.

Fixpoint run (n pc : nat) (v : machine) : option machine := match n with
  | O => None
  | S k => match nth_error code pc with
    | Some (Label (LSym _)) => run k (S pc) v
    | Some (Ins op suf args) => match file_step link (quiet O pc) pc (Ins op suf args) v with
      | Some (Go j,t) => run k j t
      | Some (Halt (Procedure (Returned x)),t) => if x =? 0 then Some t else None
      | _ => None end
    | _ => None end end.

Lemma stops n pc v tick t : arrives link quiet (call_label c) s tick pc v ->
  run n pc v = Some t -> amd64_stops link c (Procedure (Returned 0)) t.
Proof.
  revert pc v tick. induction n as [|n IH]; intros pc v tick Reach; cbn [run]; [discriminate|].
  destruct (nth_error code pc) as [l|] eqn:Here; [|discriminate].
  destruct l as [name|fixed|op suf args|dir]; try discriminate.
  - destruct name; try discriminate. eapply IH. eapply at_label; eassumption.
  - destruct (file_step _ _ _ _ _) as [[[dst|why] u]|] eqn:Step; try discriminate.
    + eapply IH. eapply at_next; eassumption.
    + destruct why; try discriminate. destruct why as [target| |]; try discriminate.
      destruct (Z.eqb_spec target 0); [|discriminate]. subst target. intro E. injection E as <-.
      exists quiet,tick,pc,v,op,suf,args. exact (conj Reach (conj Here Step)).
Qed.

End Run.

Theorem returned damage : environment_of program (runtime damage) ge /\
  prepared (SelectRuntime.ready model) program (link damage) c /\ frame_ready F model program c /\
  exists t, amd64_stops (link damage) c (Procedure (Returned 0)) t /\
    word_at t 131472 = 0 /\ bytes t 131480 = (if damage then 1 else 0).
Proof.
  split; [apply linked_program|].
  split; [split; [now left|split; [exact (proj1 pass_ready)|reflexivity]]|]. split; [exact caller_ready|].
  assert (Result : match run damage 34 5 s with Some t => word_at t 131472 = 0 /\
    bytes t 131480 = (if damage then 1 else 0) | None => False end) by (destruct damage; vm_compute; easy).
  destruct (run damage 34 5 s) as [t|] eqn:Run; [|contradiction]. exists t. split; [|exact Result].
  eapply stops; [apply at_entry; reflexivity|exact Run].
Qed.

Example ordinary_helper : frame_runtime F model (runtime false) c.
Proof.
  intros name v t [-> (_ & _ & _ & _ & _ & _ & _ & _ & Null & _)] _ Call.
  change (Some v = Some t) in Call. injection Call as <-.
  split; [intros x _; split; reflexivity|]. intros K m ro arrays [-> _] Heap x P. split; [|intros b obj _ Bad; discriminate].
  intros (k & i & Held & Range). change (131472 <= x <= 131480) in P.
  destruct (special_headers _ _ _ _ _ Heap k i Held) as [(_ & _ & Bound & _) [Align _]].
  pose proof (Z.div_mod (Values.addr i) 16 ltac:(lia)) as Div. rewrite Align in Div.
  assert (Base : Values.addr i = 131488) by lia. rewrite Base in Bound.
  change (word_at v 131472 = 131488) in Bound. congruence.
Qed.

Example registered_poll : honest model (runtime false) /\ SelectRuntime.ready model program c.
Proof. split; [exact (accepted false F ltac:(discriminate))|exact (proj1 pass_ready)]. Qed.

Example lost_spill : honest (rebind model empty_frame) (runtime true) /\ ~ honest model (runtime true) /\
  exists t, amd64_stops (link true) c (Procedure (Returned 0)) t /\
  word_at t 131472 = word_at s 131472 /\ ~ unchanged F s t.
Proof.
  split; [apply accepted; auto|]. split.
  { intro H. set (v := mkMachine (fun r => match r with RSP => 131344 | RBP => 131392 | RDI => 128 | _ => 0 end)
      (fun _ => false) (write_at S64 (write_at S64 (write_at S64 (bytes s) 144 131344) 131344 131456) 131384 128)
      (fun _ => true)).
    assert (Hand : handshake v).
    { do 9 (split; [vm_compute; reflexivity|]).
      intros k o info [E|[E|[E|[]]]] i; injection E as A B C; subst.
      all: split; [intros Count; change (0 <= i < 1) in Count; lia|intros (_ & _ & Range); change (1 <= i < 1) in Range; lia]. }
    pose proof (proj1 (registered_ok _ _ H c poll_helper v (spill true v) (conj eq_refl Hand)
      eq_refl eq_refl (fun x X => proj1 (proj1 caller_ready x X)) 131480 ltac:(vm_compute; easy))) as Bad.
    vm_compute in Bad. discriminate. }
  destruct (returned true) as (_ & _ & _ & t & Stop & Slot & Byte).
  exists t. split; [exact Stop|]. split; [exact Slot|]. intro Same.
  pose proof (proj1 (Same 131480 ltac:(vm_compute; easy))) as Eq. rewrite Byte in Eq. discriminate.
Qed.

(** The child protects its parent's origin during the call. After the
    child returns, the parent passes a new origin to [begin_name]. The
    parent's loan covers that word, so the old registration must no
    longer prevent the helper from installing the new origin. *)
Section ParentOrigin.
Let saved := Footprint (fun x => 131352 <= x < 131360) (fun _ _ => False).
Let v := set_reg S64 RSI 35840 (set_reg S64 RSP 131344
  (set_bytes (write_at S64 (write_at S64 (write_at S64 (bytes s) 144 131344) 131344 131456) 131352 32000) s)).
Let child := mkFunctionCall (symbol spec) pass_pointer [null] ArenaEntry.m (set_reg S64 RSP 131336 v).

Example both_listed : listed model (saved_origin v) (word_at v (saved_origin v)) /\
  listed model (reg64_at v RSI) (word_at v (reg64_at v RSI)).
Proof.
  split; [exists (Some ("pass","c")); right; left|exists (Some ("pass","n")); right; right; left]; reflexivity.
Qed.

Example child_registers : registration saved model child (plain (fun _ => False)) (fun _ => false).
Proof.
  split.
  - intros x X. change (131352 <= x < 131360) in X. split; [|intros; discriminate].
    change (~ (131072-stack_slack <= x < 131336+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia.
  - split; [intros p cap Bad; contradiction|]. split; [intros x X; split; [intros (k & i & Bad & _)|intros b obj Bad]; contradiction|].
    split; [intros p cap Bad|split; [intros i Bad|split; [intros k i Bad|split; intros d Bad]]]; contradiction.
Qed.

Lemma must_change t : word_at t (top v + 8) = reg64_at v RSI -> ~ frame_unchanged saved v t.
Proof.
  intros New Same. change (word_at t 131352 = 35840) in New.
  assert (Eq : word_at t 131352 = word_at v 131352).
  { apply read_at_agree. intros i I. apply (proj1 (Same (131352+i) ltac:(change (131352 <= 131352+i < 131360);
      change (0 <= i < 8) in I; lia))). }
  rewrite Eq in New. discriminate.
Qed.

Lemma begin_changes_origin w rt t : honest w rt -> valid_call w Amd64GetterCold.begin_name v ->
  call_helper rt Amd64GetterCold.begin_name v = Some t -> ~ frame_unchanged saved v t.
Proof.
  intros H Valid Call. destruct (start_ok _ _ H v t Valid Call) as (_ & _ & New & _).
  apply must_change. exact (New ltac:(discriminate)).
Qed.

Example later_begin : exists t, word_at t (top v + 8) = reg64_at v RSI /\
  ~ frame_unchanged saved v t /\
  ((forall x, private saved x -> ~ lent c x) -> frame_unchanged saved v t).
Proof.
  exists (set_bytes (write_at S64 (bytes v) 131352 35840) v).
  split; [reflexivity|]. split; [apply must_change; reflexivity|].
  intro Guard. exfalso. apply (Guard 131352 ltac:(vm_compute; easy)). left. vm_compute. easy.
Qed.
End ParentOrigin.
