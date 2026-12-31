(** A function can call itself any number of times. We prove each
    call safe up to the point where the next function takes control.
    At that point the proof accounts for every caller still waiting
    for a result. When the function returns, we follow the address
    that the machine pops from the stack. *)

From Stdlib Require Import List String ZArith Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Layout Amd64Memory SelectFootprint OpenIR OpenLocated.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect Located LocatedAllocation SelectTerms Amd64File.
Import ListNotations.
Local Open Scope Z_scope.

(** A native program can run out of stack or exit through a callback.
    An imported runtime call can also fail an assertion about the
    runtime's own state, and a library can abort a call. The IR models
    none of these events. It leaves
    allocation requests to the runner, which reports [OutOfMemory] if the
    allocator refuses.

    On x86-64 the runtime rejects alignments above half a heap chunk
    (262144 bytes, filc_runtime.h:4029). The validator limits requests
    to 4096 bytes, so a correctly compiled allocation fits. *)
Definition runtime_exception why v :=
  match why with
  | RuntimeStop _ (Exhausted | BeginOverflow | CallbackExit | FailedAssertion | LibraryAbort) => True
  | RuntimeStop _ AlignmentPanic => 262144 < get_reg S64 RDX v
  | _ => False
  end.

(** Freeing an object twice and freeing a pointer into its middle can
    produce the same message. After the collector redirects the pointer,
    the runtime checks the global flag before it compares addresses.
    A freed region no longer records its old size, so [stops_at] uses
    [free_res] on the actual pointer to distinguish the two errors. *)
Definition free_global m v lw b why :=
  SelectFootprint.singleton_at v lw /\ b <> 0 /\ lw <> b /\
  exists base, object_region base (m_regions m) = Some (mkRegion base (addr base) Heap Freed) /\
    why = (if b =? addr base then DoubleFree else InvalidFree).

(** A check can report a freed pointer after the collector redirects
    its [[lower]]. The IR still sees the original object. *)
Definition runtime_trap m v (stop : stop_reason) (why : Memory.reason) :=
  match stop with
  | SizePanic => why = TooBig
  | AlignmentPanic => why = Misaligned
  | FailedFreeGlobal lw => lw = get_reg S64 RCX v /\ free_global m v lw (get_reg S64 RDX v) why
  | FailedCheck lw diagnostic => exists ro c, SelectFootprint.trap_matches m ro v lw c why
      (match diagnostic with Some r => SelectFootprint.Classified r | None => SelectFootprint.PointerToFree end)
  | _ => False
  end.

(** The native list check tests alignment before bounds. The IR tests
    bounds first. Only this helper can report misalignment when the
    same eight-byte list word also fails its bounds check. *)
Definition list_fault m v stop why cap :=
  let addr := get_reg S64 RDI v in let lw := get_reg S64 RSI v in
  stop = FailedCheck lw (Some Misaligned) /\ why = OutOfBounds /\
  lw <> 0 /\ addr mod 8 <> 0 /\ access_res m addr cap 8 Read 8 = Some (RTrap OutOfBounds).

(** Before collection the original [[lower]] can still name a freed
    object. The reporter tests the free flag before bounds. It reaches
    the cursor only after it has read the list word successfully. *)
Definition cursor_fault m v stop why cap :=
  let addr := get_reg S64 RDI v in
  why = OutOfBounds /\ exists b obj, stop = FailedCheck (Values.addr b) None /\ Values.addr b <> 0 /\
    object_region b (m_regions m) = Some obj /\ r_life obj = Freed /\
    ((get_reg S64 RSI v = Values.addr b /\ (cap = Obj b \/ cap = Ro b) /\ addr mod 8 = 0 /\
      access_res m addr cap 8 Read 8 = Some (RTrap OutOfBounds)) \/
     (access_res m addr cap 8 Read 8 = Some ok /\ (aux_at m addr = Obj b \/ aux_at m addr = Ro b))).

Definition helper_trap name m v stop why := runtime_trap m v stop why \/
  (name = "filc_get_next_ptr_bytes_for_va_arg"%string /\ exists K ro arrays cap,
   SelectFootprint.heap_on K m ro arrays v /\ SelectFootprint.lower_on K m ro v (get_reg S64 RSI v) cap /\
   (list_fault m v stop why cap \/ cursor_fault m v stop why cap)) \/
  (name = "pizlonated2ET1065"%string /\
   let thread := get_reg S64 RDI v in
   let lw := Amd64Memory.read_at S64 (bytes v) (thread + Layout.thread_cc_inline_aux_buffer) in
   stop = FailedFreeGlobal lw /\
   free_global m v lw (Amd64Memory.read_at S64 (bytes v) (thread + Layout.thread_cc_inline_buffer)) why).

(** Every segment in a file uses the same rule for outside calls. Rocq
    takes that rule from the surrounding proof, so even a segment that
    makes no calls can pass control to one that does. *)
Existing Class OpenIR.effect.

Section File.
Context {OutsideStep : OpenIR.effect}.
Context (ready : function_call -> Prop)
        (owned : function_call -> mem -> machine -> Z -> Z -> rights -> Prop)
        (result : function_call -> procedure_exit -> machine -> outcome -> mem -> Prop)
        {rt : linkage} {code : list line} (addrs : addresses rt code)
        (hs : nat -> nat -> havoc) (ge : genv) (lo : layout).

(** A [[capability]] can justify an ordinary operand, a reload from the
    fixed prefix of the snapshot or the cell that [VaArg] consumes.
    Only the machine's own storage can justify a local call or return. *)
Definition permitted s l u line :=
  exists o, file_decode code line = Some o /\
    forall p n need, file_attempted addrs o u p n need ->
      let lf := lc_frame l in
      owned s (lc_mem l) u p n need \/
      (file_read rt code p n need \/ singleton_read rt (mkMemoryAccess p n need) \/
       marking_read rt (mkMemoryAccess p n need) \/ function_object_read rt (mkMemoryAccess p n need)) \/
      (local_call code line = None /\ is_ret line = false /\
       let e := view (lo_place lo (lf_fn lf)) (lf_store lf) in
       access_through e (lc_mem l) (next_uses (lf_at lf)) p n need \/
       snapshot_read (lf_fn lf) (lf_at lf) e (lc_mem l) p n need \/
       cursor_read (lf_at lf) e (lc_mem l) p n need \/
       operand_header (lf_fn lf) (lf_at lf) e p n need).

(** A helper can finish an update before the processor reads the
    associated metadata. We may then use the next step's memory for the
    whole instruction, but never borrow a later operand's authority. *)
Definition line_permission s l u line := permitted s l u line \/
  exists last, lstep ge lo l last /\ exists o, file_decode code line = Some o /\
    forall p n need, file_attempted addrs o u p n need ->
      owned s (lc_mem last) u p n need \/
      file_read rt code p n need \/ singleton_read rt (mkMemoryAccess p n need) \/
      marking_read rt (mkMemoryAccess p n need) \/ function_object_read rt (mkMemoryAccess p n need).

Lemma permission_at s l u line : line_permission s l u line ->
  exists last, lreachable ge lo l last /\ permitted s last u line.
Proof.
  intros [Here|(last & Path & o & Decode & All)].
  - exists l. split; [apply rt_refl|exact Here].
  - exists last. split; [now apply rt_step|]. exists o. split; [exact Decode|].
    intros p n need Touch. destruct (All _ _ _ Touch); [now left|right; now left].
Qed.

(** The IR has neither a stack limit nor a divide exception. Its
    integer division is total, so allowing a divide fault establishes
    memory safety alone. The explicit invalid opcode must match a
    reachable [Unreachable] jump. The IR rules here have no [longjmp],
    so nothing justifies leaving the file through one. *)
Definition finished s l why v :=
  match why with
  | Procedure StackOverflow | DivisionFault => True
  | Escaped _ => False
  | InvalidOpcode => exists last, lreachable ge lo l last /\ lfinal ge lo last Unreachable
  | Reporter o => exists last, lreachable ge lo l last /\ lfinal ge lo last o
  | RuntimeStop name stop => runtime_exception (RuntimeStop name stop) v \/
      exists last reason, lreachable ge lo l last /\ lfinal ge lo last (Semantics.Trap reason) /\
        helper_trap name (lc_mem last) v stop reason
  | Procedure reason => exists last o, lreachable ge lo l last /\ lfinal ge lo last o /\
      same_exit reason o /\ result s reason v o (lc_mem last)
  end.

Record selected : Type := {
  sel_rep : function_call -> lconfig -> nat -> machine -> Prop;
  sel_entry : forall s pc,
    ready s -> label_pc code (call_label s) = Some pc ->
    exists fr st fuel, call_frame (call_function s) (call_arguments s) = Some fr /\ fuel < 0 /\
      loaded (lo_place lo (call_function s)) (fr_env fr) st /\
      sel_rep s (mkLConfig (placed fr st) [] (call_memory s) fuel) pc (call_machine s);
  sel_label : forall s l pc u name,
    sel_rep s l pc u -> nth_error code pc = Some (Label (LSym name)) ->
    exists next, lreachable ge lo l next /\ sel_rep s next (S pc) u;
  sel_step : forall s l tick pc u op suffix args v next,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (Go next,v) ->
    exists l', OpenLocated.open_lreachable OutsideStep ge lo l l' /\ sel_rep s l' next v;
  sel_access : forall s l pc u op suffix args,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    line_permission s l u (Ins op suffix args);
  sel_stop : forall s l tick pc u op suffix args why v,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (Halt why,v) ->
    finished s l why v;
  sel_progress : forall s l tick pc u op suffix args,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    exists act v, file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (act,v)
}.

Lemma line_state (sel : selected) s l pc u : sel_rep sel s l pc u ->
  exists last, lreachable ge lo l last /\ forall op suffix args,
    nth_error code pc = Some (Ins op suffix args) -> permitted s last u (Ins op suffix args).
Proof.
  intro Rep. destruct (nth_error code pc) as [[| |op suffix args|]|] eqn:At;
    try solve [exists l; split; [apply rt_refl|intros; discriminate]].
  destruct (permission_at _ _ _ _ (sel_access sel _ _ _ _ _ _ _ Rep At)) as (last & Path & All).
  exists last. split; [exact Path|]. intros o z xs [= <- <- <-]. exact All.
Qed.

Lemma arrives_located (sel : selected) s tick pc v :
  ready s -> arrives addrs hs (call_label s) (call_machine s) tick pc v ->
  exists fr st fuel l, call_frame (call_function s) (call_arguments s) = Some fr /\ fuel < 0 /\
    loaded (lo_place lo (call_function s)) (fr_env fr) st /\
    OpenLocated.open_lreachable OutsideStep ge lo (mkLConfig (placed fr st) [] (call_memory s) fuel) l /\ sel_rep sel s l pc v.
Proof.
  intros Ready Path. induction Path.
  - destruct (sel_entry sel _ _ Ready H) as (fr & st & fuel & F & N & L & R).
    exists fr, st, fuel, (mkLConfig (placed fr st) [] (call_memory s) fuel).
    repeat split; try assumption. apply rt_refl.
  - destruct IHPath as (fr & st & fuel & l & F & N & L & Reach & R).
    destruct (sel_label sel _ _ _ _ _ R H) as (next & More & Rep).
    exists fr, st, fuel, next. repeat split; try assumption. eapply rt_trans; [exact Reach|now apply OpenLocated.lift_run].
  - destruct IHPath as (fr & st & fuel & l & F & N & L & Reach & R).
    destruct (sel_step sel _ _ _ _ _ _ _ _ _ _ R H H0) as (l' & More & R').
    exists fr, st, fuel, l'. repeat split; try assumption. eapply rt_trans; eassumption.
  - destruct why; try discriminate. destruct IHPath as (fr & st & fuel & l & _ & _ & _ & _ & R).
    contradiction (sel_stop sel _ _ _ _ _ _ _ _ _ _ R H H0).
Qed.

(** ## Finite segments

    We split the program at lines where the proof can start again.
    Each segment must execute at least one instruction, even if it
    starts at such a line. Each branch ends when it reaches another
    such line and establishes the conditions for the next segment. *)
Context (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop).

Local Unset Elimination Schemes.
Inductive segment (s : function_call) : bool -> lconfig -> nat -> machine -> Prop :=
| leaf l pc u : rep s l pc u -> segment s true l pc u
| cross_label l next pc u name : nth_error code pc = Some (Label (LSym name)) ->
    lreachable ge lo l next -> segment s (cut (S pc)) next (S pc) u -> segment s false l pc u
| execute l pc u op suffix args : nth_error code pc = Some (Ins op suffix args) ->
    line_permission s l u (Ins op suffix args) ->
    (forall tick next v, file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (Go next,v) ->
      exists l', OpenLocated.open_lreachable OutsideStep ge lo l l' /\ segment s (cut next) l' next v) ->
    (forall tick why v, file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (Halt why,v) ->
      finished s l why v) ->
    (forall tick, exists act v, file_step addrs (hs tick pc) pc (Ins op suffix args) u = Some (act,v)) ->
    segment s false l pc u.

(** A label can stand for a jump that the compiler erased. When no
    IR step is needed, the located configuration stays the same. *)
Lemma skip_label s l pc u name : nth_error code pc = Some (Label (LSym name)) ->
  segment s (cut (S pc)) l (S pc) u -> segment s false l pc u.
Proof. intros At Tail. eapply cross_label; [exact At|apply rt_refl|exact Tail]. Qed.

(** A local proof can compute the step once for both continuations. *)
Lemma line_rule s l pc u op suffix args : nth_error code pc = Some (Ins op suffix args) ->
  permitted s l u (Ins op suffix args) ->
  (forall h, match file_step addrs h pc (Ins op suffix args) u with
    | Some (Go next,v) => exists l', lreachable ge lo l l' /\ segment s (cut next) l' next v
    | Some (Halt why,v) => finished s l why v
    | None => False end) -> segment s false l pc u.
Proof.
  intros At Access Step. eapply execute; [exact At|now left| | |].
  - intros tick dst v E. specialize (Step (hs tick pc)). rewrite E in Step.
    destruct Step as (next & Path & Tail). exists next. split; [now apply OpenLocated.lift_run|exact Tail].
  - intros tick dst v E. specialize (Step (hs tick pc)). now rewrite E in Step.
  - intro tick. specialize (Step (hs tick pc)).
    destruct (file_step addrs (hs tick pc) pc (Ins op suffix args) u) as [[act v]|].
    + now exists act, v.
    + contradiction.
Qed.

Hypothesis local_proofs : forall s l pc u, cut pc = true -> rep s l pc u -> segment s false l pc u.
Hypothesis entry_proof : forall s pc,
  ready s -> label_pc code (call_label s) = Some pc ->
  exists fr st fuel, call_frame (call_function s) (call_arguments s) = Some fr /\ fuel < 0 /\
    loaded (lo_place lo (call_function s)) (fr_env fr) st /\ cut pc = true /\
    rep s (mkLConfig (placed fr st) [] (call_memory s) fuel) pc (call_machine s).

Lemma restart s l pc u : segment s (cut pc) l pc u -> segment s false l pc u.
Proof.
  destruct (cut pc) eqn:C; [|trivial]. intro T. inversion T; subst. now apply local_proofs.
Qed.

Definition between s := segment s false.

(** We follow each branch until its segment ends. The proof for the
    next segment then takes over at the same line. *)
Theorem compose : selected.
Proof.
  refine {| sel_rep := between |}. all: unfold between.
  - intros s pc Ready At.
    destruct (entry_proof _ _ Ready At) as (fr & st & fuel & F & N & L & C & R).
    exists fr, st, fuel. repeat split; try assumption. now apply local_proofs.
  - intros s l pc u name T At. inversion T as [|i next j v n Here Reach Tail|]; subst; try congruence.
    exists next. split; [exact Reach|now apply restart].
  - intros s l tick pc u op suffix args v next T At GoTo.
    inversion T as [| |a i t o z xs Here Access Step End Progress]; subst; try congruence.
    rewrite At in Here. injection Here as <- <- <-.
    destruct (Step _ _ _ GoTo) as (l' & Reach & More). exists l'. split; [exact Reach|now apply restart].
  - intros s l pc u op suffix args T At.
    inversion T; subst; congruence.
  - intros s l tick pc u op suffix args why v T At Stop.
    inversion T as [| |a i t o z xs Here Access Step End Progress]; subst; try congruence.
    rewrite At in Here. injection Here as <- <- <-. exact (End _ _ _ Stop).
  - intros s l tick pc u op suffix args T At.
    inversion T as [| |a i t o z xs Here Access Step End Progress]; subst; try congruence.
    rewrite At in Here. injection Here as <- <- <-. exact (Progress tick).
Defined.
End File.
