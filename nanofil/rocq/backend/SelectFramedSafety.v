(** A function owes the same protection to a caller in another file
    as to one in its own file. We state that obligation up to the
    return instruction and show how it covers a whole program when
    the caller supplies an external return address. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Gimso SelectRep SelectRuntime
  SelectFile SelectDriver SelectHomes SelectFramed SelectContext SelectAdmission
  SelectProjection SelectPrefix SelectMap.
From Backend Require SelectWire SelectInv SelectRetained.
Import ListNotations.
Local Open Scope Z_scope.

(** The label determines where the callee finds its arguments. Even
    when the stack check will fail, subtracting the frame size must
    not wrap the address before the processor compares it. *)
Definition target md F c := let f := call_function c in
  In (IFunc f) md /\ variadic_func f = false /\
  exists spec, function_interface (Abi.module_symbols md) f = Some spec /\
    Amd64AuditWorld.stack_depth (bounds spec) <= stack (call_machine c) + 16 /\
    ((call_label c = symbol spec /\ wire F = args_of f) \/
     (SelectWire.direct_mode md f = true /\ call_label c = private_label (name_text (fn_name f)) /\
      wire F = SelectWire.direct_args md f)).

(** The original runtime loan belongs to the first invocation. Each
    later caller adds only the stack words above the callee's return
    address. The collector can reach every saved [[root]] there. *)
Definition context_slots w base K m v floor := let h := top_link base v in let a := word_at v (h+8) in
  scan_shape w v (tls base) floor h a /\ slot_words w K m v h a /\ mapped_aux w base K m v h a.

Definition valid_context w F c := let s := call_machine c in
  SelectInv.callers_linked w (outer F) s s /\ registered w s (links F) (saved F) /\
  (forall x, private (saved F) x -> stack s + 8 <= x < stack (outer F) + 8) /\
  context_slots w (outer F) (kept F) (call_memory c) s (stack s+8).

(** The callee sees all earlier frames as outside its file. To restore
    the caller's view we need the same links, including those beyond
    the bytes that the caller saved for its own use. *)
Lemma returned_links w F c v : let s := call_machine c in
  valid_context w F c -> SelectInv.callers_linked w s s v ->
  (forall p o, linked_frame s (saved_origin s) p o -> word_at v p = word_at s p) ->
  SelectInv.callers_linked w (outer F) s v.
Proof.
  intros s [Old _] New Same p o Link.
  destruct (New p o Link) as (Low & Apart & Info & [Bad|Frame] & Order); [lia|].
  pose proof (Same p o Frame) as Word.
  assert (Head : top s <> 0).
  { clear -Frame. induction Frame; assumption. }
  unfold saved_origin in Frame. apply Z.eqb_neq in Head.
  rewrite Head in Frame.
  destruct (Old p o Frame) as (_ & _ & _ & Region & Next).
  split; [exact Low|]. split; [exact Apart|]. split; [exact Info|]. split; [exact Region|].
  now rewrite Word.
Qed.

(** Each file adds its own suspended frames to the older registration.
    The callee can use the argument area, so we exclude that loan from
    the bytes it must preserve. *)
Definition suspend md cs ls parent c D K :=
  let fresh := local_projection md cs ls (call_memory c) (call_machine parent) (call_machine c) in
  capture (fun x => private D x \/ (private fresh x /\ ~ lent c x))
    (fun x cap => roots D x cap \/ roots fresh x cap)
    (fun b => hidden D b \/ hidden fresh b) c K.

(** The pinned runtime visits every [[lower]] in a nonempty stack array
    in filc_runtime_inlines.h:480–496. A callee must therefore retain
    the objects that these entries name, even if no ordinary slot names
    them. Zero, function addresses and the free singleton need no region. *)
Definition kept_entries w s K m K' m' :=
  (forall b, frozen (private (registered_frame w)) s b -> pinned K m b K' m') /\
  forall k i, frozen (private (registered_frame w)) s (addr i) -> handles K k i -> handles K' k i.

Lemma kept_plain w s K m K' m' : kept_entries w s (plain K) m K' m' <->
  (forall b, frozen (private (registered_frame w)) s b -> pinned (plain K) m b K' m').
Proof. split; [intros [Old _]; exact Old|]. intros H. split; [exact H|]. intros k i _ Bad. contradiction. Qed.

Definition returned_slots w F c v K m := let h := top_link (outer F) v in
  all_slots w K m v (tls (outer F)) (stack v) h (word_at v (h+8)) /\
  kept_entries w (call_machine c) (kept F) (call_memory c) K m.

(** The IR reports the memory just before the final return. The caller
    sees that memory after the callee has released its own stack objects.
    The retained set may still contain the caller's stack objects. *)
Definition delivery (run : genv -> config -> config -> Prop) (scan : tracked -> Prop) F w ge c pc v o m := exists fr fuel ir (K : tracked) ro arrays,
  call_frame (call_function c) (call_arguments c) = Some fr /\ fuel < 0 /\
  run ge (mkConfig fr [] (call_memory c) fuel) ir /\ c_callers ir = [] /\ final ge ir o /\
  same_exit (Returned pc) o /\ invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some m /\
  (forall n b, In (n,Some b) (fr_locals (c_frame ir)) -> ~ K b) /\
  pc = continuation F /\ restored c pc v /\ SelectInv.callers_linked w (outer F) (call_machine c) v /\
  words_on w K m ro c pc v o /\
  retained w (outer F) m v K ro arrays /\ lock_state w (bytes v) (tls (outer F)) = released /\
  (forall x, loan F x -> mapped v x = mapped (outer F) x) /\ word_at v (tls (outer F)) = limit (outer F) /\
  scan K /\
  SelectRetained.holds (registered_frame w) w c m v K ro arrays /\
  SelectRuntime.preserves w (call_memory c) m.

Definition delivered_by run F w ge c pc v o m :=
  delivery run (fun K => returned_slots w F c v K m) F w ge c pc v o m.

(** An import must use the same result and memory for the caller's IR
    step and the callee's return. A file on its own can hide both. *)
Definition delivered_with := delivered_by reachable.
Definition delivered_open_with E := delivered_by (ir_runs E).

Definition delivered F w ge c pc v := exists o m, delivered_with F w ge c pc v o m.

Definition protects {rt code} (a : addresses rt code) F w ge c :=
  (forall hs tick pc v, prefix a F c hs tick pc v ->
    recognised code pc /\ amd64_can_step a pc v /\
    exists ir, ir_reaches OpenIR.E_safe ge c ir /\ forall access, amd64_attempts a pc v access ->
      owns FileCall.owned rt code c ir v access \/ capability_permits ir access) /\
  (forall why v, ends a F c why v ->
    (ir_outcome OpenIR.E_safe (FileCall.result (function_lower w)) ge c why v \/ processor_exception why \/ runtime_exception why v) /\
    forall pc, why = Procedure (Returned pc) -> delivered F w ge c pc v).

(** The runtime accepts helper calls along the outer execution. We
    require that it can reach this entry so that [from_outer] can
    carry that promise into the callee. *)
Definition framed_safety w md code := forall rt (a : addresses rt code) ge o image floor F c,
  honest w rt -> environment_of md rt ge -> static_link w md image floor -> outermost w o image floor ->
  outer F = call_machine o -> loan F = lent o ->
  (exists K, caller_roots w K (call_machine o) (call_memory o)) ->
  sites_for w md o a -> returns_outside a o ->
  (forall j, label_pc code (call_label c) = Some j -> amd64_reaches a o j (call_machine c)) ->
  target md F c -> valid_context w F c -> entered F w c -> protects a F w ge c.

Lemma first_call w md rt code (a : addresses rt code) ge c : framed_safety w md code ->
  honest w rt -> environment_of md rt ge -> prepared (ready w) md a c -> sites_for w md c a ->
  exists F, line_at a (continuation F) = None /\ protects a F w ge c.
Proof.
  intros Safe Honest Env Call Sites. pose proof (proj1 (proj2 Call)) as Ready.
  destruct (prepared_entered _ _ _ _ _ _ Honest Call) as
    [(Static & Outer & Member & Fixed & (spec & Plan & Label & Room) & K & ro & Roots & Enter) Outside].
  exists (initial_context c K ro). split; [exact Outside|].
  eapply Safe; [exact Honest|exact Env|exact Static|exact Outer|reflexivity|reflexivity|now exists K|
    exact Sites|exact Outside| | | |exact Enter].
  - intros j At. exists (fun _ _ _ => false),O. now apply at_entry.
  - split; [exact Member|]. split; [exact Fixed|]. exists spec. split; [exact Plan|]. split; [|left; now split].
    exact Room.
  - split; [exact (SelectInv.outer_links _ _ _ Ready)|]. split; [intros x cap Bad; contradiction|].
    split; [intros x Bad; contradiction|].
    exact (conj (proj1 (initial_map _ _ _ _ Roots)) (proj2 (initial_slots _ _ _ _ Roots))).
Qed.

Theorem outer_contract w md code : framed_safety w md code ->
  memory_safe OpenIR.E_safe (honest w) (ready w) FileCall.owned (fun _ _ _ _ _ => True) (fun _ _ a md c => sites_for w md c a) md code /\
  preserves_outcomes OpenIR.E_safe (honest w) (ready w) (FileCall.result (function_lower w))
    (fun _ _ _ _ _ => True) (fun _ _ a md c => sites_for w md c a) md code.
Proof.
  intro Safe. split.
  - intros rt a ge c pc v Honest Env _ Call Sites (hs & tick & Run).
    destruct (first_call _ _ _ _ _ _ _ Safe Honest Env Call Sites) as (F & Outside & Access & _).
    exact (Access hs tick pc v (external_prefix a F c Outside hs tick pc v Run)).
  - intros rt a ge c why v Honest Env _ Call Sites Stop.
    destruct (first_call _ _ _ _ _ _ _ Safe Honest Env Call Sites) as (F & Outside & _ & End).
    exact (proj1 (End why v (proj2 (external_ends a F c Outside why v) Stop))).
Qed.
