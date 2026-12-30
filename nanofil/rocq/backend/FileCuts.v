(** A loop can call a function twice with the same arguments and
    memory. The processor can leave different flags after each return.
    Instead of predicting one answer, we show how the caller continues
    from every result the function can deliver. *)

From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEntry SelectCrossEdge FunctionImage ImageViews.
From Backend Require LinkedIR LinkedRows SelectReturn SelectMap SelectRetained SelectCrossMap SelectFileExit.
From Backend Require Plan Abi SelectOutsideForm SelectWindows Regs Amd64Compiled.
From Backend Require SelectLibrary SelectIndirectLink PacketRoot.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Cuts.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable unit_of : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let E := LinkedIR.E_link L.

(** The caller can name a symbol directly or through the linkage
    table. Both spellings identify a call instruction. *)
Lemma direct_shape l s : helper_form l = ins0 "call" [plt s] -> exists args, l = Ins "call" None args.
Proof.
  unfold helper_form. destruct l as [| |op suf args|]; try discriminate.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
    try discriminate; eauto.
Qed.

(** A function may call the runtime after a second function returns.
    We follow the first function from its entry to that point and
    check that it has regained control. *)
Definition active (inv : nat -> machine -> Prop) p u := inv p u /\
  exists log, reaches files locate relocate i c log i p u /\ depth log O.

Definition pushable p u := (S p < List.length (code A))%nat /\
  8 <= stack u /\ accessible S64 (stack u-8) u = true.

(** A return value alone cannot tell us what arguments the caller sent.
    We record them before the call and use them to check each possible
    result before the caller continues. *)
Definition resume_call (inv : nat -> machine -> Prop) p u site b xs m F D' :=
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  forall v, (exists o t, delivered_open_with E F (rebind w D') (environment b) child k v o t /\
    LinkedIR.accepted E (env A) site xs m o t) -> inv (S p) v.

(** A matching export takes control before the local thunk executes.
    Its return goes straight to the original call's successor. *)
Definition direct_cut inv := forall p u l name j q,
  active inv p u -> nth_error (code A) p = Some l -> helper_form l = ins0 "call" [plt name] ->
  overrides files unit_of i name j q -> pushable p u /\
  exists site b xs m F thread D', direct_ask w A c site b xs m p u F thread D' name /\
    resume_call inv p u site b xs m F D'.

(** How do we tell a thunk from an ordinary indirect call? Only
    the thunk jumps straight to its exit when the call returns.
    [Regs.rindirect_call] restores the stack or tests the flag in AL.

    We check the call through RSI. The compiler uses RDX instead
    when the caller supplies a result buffer. [SelectFamilies.no_buffer_on]
    rules out that convention for a callee in its covered scope. *)
Definition thunk_cut inv := forall p u l a j q,
  active inv p u -> nth_error (code A) p = Some l -> file_decode (code A) l = Some (Extra (Indirect a)) ->
  foreign files locate relocate i l u = Some (j,q) ->
  pushable p u /\
  ((l = fast_line /\ exists site b xs m F thread D' sig, ask w A c site b xs m p u F thread D' /\
    Abi.call_signature (site_result site) (site_args site) = Some sig /\
    nth_error (code A) (S p) = Some (ins0 "jmp" [sym (SelectOutsideForm.out (site_name site) sig)]) /\
    resume_call inv p u site b xs m F D') \/
   (l = SelectIndirectLink.generic_line /\ exists site b xs m F thread D' r,
    let k := address_of (addr A) (S p) in
    SelectLibrary.generic_ask w (program A) (addr A) (table A) c site b xs m p u F thread D' /\
    getter_route files locate i j r (site_name site) /\ defines_packet (files j) site /\
    forall v, generic_receives L A (files j) w D' F (invoke b xs m u k) k site xs m v -> inv (S p) v)).

(** How does the getter find its way back to the caller? The call
    must have room to save a return address on the stack. The caller
    then continues with the registers and memory the getter left. *)
Definition getter_cut inv := forall p u l name j q,
  active inv p u -> nth_error (code A) p = Some l -> local_call (code A) l = None ->
  helper_form l = ins0 "call" [plt name] -> foreign files locate relocate i l u = Some (j,q) ->
  pushable p u /\ stack u mod 16 = 0 /\ limit u = limit (call_machine c) /\
  limit u - stack_slack <= stack u - 8 /\ stack u <= stack (call_machine c) /\
  exists n m receive, name = getter_symbol (name_text n) /\ getter_route files locate i j q n /\
    represents_memory w u m /\
    getter_request files w c i j n l u receive /\ forall v, receive v -> inv (S p) v.

(** A caller needs the result of the current instruction. It should
    not have to replay any earlier calls to find out what happened.
    When the function returns, its result lets the caller resume. *)
Definition inside_cut inv :=
  (forall p, label_pc (code A) (call_label c) = Some p -> inv p (call_machine c)) /\
  forall p u, active inv p u ->
    recognised (code A) p /\ progress files locate relocate i p u /\
    (exists ir, ir_reaches E (env A) c ir /\ forall access, amd64_attempts (addr A) p u access ->
      owns PacketRoot.image_owned (rt A) (code A) c ir u access \/ capability_permits ir access) /\
    (forall name, nth_error (code A) p = Some (Label (LSym name)) -> inv (S p) u) /\
    forall op suf args h, let l := Ins op suf args in nth_error (code A) p = Some l ->
      foreign files locate relocate i l u = None ->
      let run := file_step (addr A) h p (routed_line files locate relocate i l) u in
      (forall q v, run = Some (Go q,v) -> inv q v) /\
      forall k v, run = Some (Halt (Procedure (Returned k)),v) ->
        k = SelectReturn.caller_pc (call_machine c) /\
        exists o m, PacketRoot.result E w (env A) c (Returned k) v o m.

(** The machine's registers need not tell us which IR arguments the
    caller sent. We let the callee start for every explanation of the
    call and check its return against each one. This covers every
    pending frame, including the one the caller chose before the call.
    For that choice, [resume_call] restores the caller's invariant. *)
Definition admitted_here := placed files locate unit_of relocate /\ links_at files locate unit_of relocate V L i /\
  entry files locate relocate w i c.

(** The compiler emits the ordinary pieces before the thunks. A call
    inside a thunk cannot straddle its boundary. The jump after its
    fast call and the getter in its body identify the same function. *)
Definition weak_structure : Prop := built A -> forall name a body,
  weak_body files i name a body ->
  (forall os, Amd64Compiled.force_pieces (Regs.module_code_allocated (program A)) = Some os ->
     (SelectWindows.file_offset os (List.length (program A)) <= a)%nat) /\
  (forall n sig p, label_pc (code A) (getter_symbol n) = Some p \/ label_pc (code A) (impl_symbol sig n) = Some p ->
     ~ (a <= p < a + List.length body)%nat) /\
  (forall p op args, nth_error (code A) p = Some (Ins "call" op args) ->
     ((a <= p < a + List.length body)%nat <-> (a <= S p < a + List.length body)%nat)) /\
  forall p, (a <= p < a + List.length body)%nat -> nth_error (code A) p = Some fast_line ->
    nth_error (code A) (S p) = Some (ins0 "jmp" [sym (".L" ++ name ++ ".out")]) /\
    exists s n, name = entry_symbol s n /\ In (ins0 "call" [plt (getter_symbol n)]) body.

(** A getter runs in the other file without starting another IR call.
    We charge its stack read to the original caller and its cache
    reads to the defining file. A helper can stop the processor
    before the getter returns the requested address. *)
Definition getter_structure : Prop := forall j q n p x u m receive,
  let B := files j in built B -> honest (active_world V j D) (rt B) ->
  (forall key g flag, data_cache w key = Some (g,flag) -> forall x, address g <= x < address g + 16 ->
    ~ (limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8)) ->
  getter_route files locate i j q n -> getter_binding files w i j n ->
  provider_row files w (at_file V j) i j n ->
  cold_sites files locate relocate w (active_world V j D) i c j q n ->
  nth_error (code A) p = Some x -> foreign files locate relocate i x u = Some (j,q) ->
  (exists log, reaches files locate relocate i c log i p u /\ depth log O) ->
  represents_memory w u m -> getter_request files w c i j n x u receive -> getter_return_pc files locate i p j ->
  pushable p u -> stack u mod 16 = 0 -> limit u = limit (call_machine c) ->
  limit u - stack_slack <= stack u - 8 -> stack u <= stack (call_machine c) ->
  exists state : nat -> machine -> Prop,
    state q (push_address u (address_of (addr A) (S p))) /\
    forall r t, state r t -> recognised (code B) r /\ progress files locate relocate j r t /\
      (forall ir access, amd64_attempts (addr B) r t access ->
        owns PacketRoot.image_owned (rt B) (code B) c ir t access) /\
      ((exists op suf args, nth_error (code B) r = Some (Ins op suf args)) \/
       (exists name, nth_error (code B) r = Some (Label (LSym name)) /\ state (S r) t)) /\
      forall op suf args h action v, let l := Ins op suf args in nth_error (code B) r = Some l ->
        step files locate relocate j r h l t = Some (action,v) ->
        (exists k, action = next j k None /\ state k v) \/
        (action = next i (S p) (Some (back j i (S p) v)) /\ receive v) \/
        exists name why, l = ins0 "call" [plt name] /\ action = done (RuntimeStop name why) /\
          call_helper (rt B) name t = None /\ helper_stop (rt B) name t = Some why /\
          allowed_stop (active_world V j D) name t why.

(** A direct call to a bare symbol and a call through a function object
    need a unique continuation. A [[getter]] uses the linkage table
    and checks only the two lookups that its return performs. *)
Definition unique_continuation : Prop := built A -> admitted_here ->
  image_linked files locate unit_of relocate -> forall inv,
  direct_cut inv -> getter_cut inv -> thunk_cut inv -> forall p u l h j q v,
    active inv p u -> nth_error (code A) p = Some l ->
    step files locate relocate i p h l u = Some (next j q (Some (into i p u j q)),v) ->
    (forall s, l <> ins0 "call" [plt s]) ->
    unique_line files locate i (S p).

(** A direct call reaches the implementation with RSI still zero.
    The callee starts with the return address from the original call. *)
Definition direct_admission : Prop := admitted_here -> forall site b xs m p u F thread D' name j q,
  let child := invoke b xs m u (address_of (addr A) (S p)) in
  unique_line files locate i (S p) ->
  direct_ask w A c site b xs m p u F thread D' name -> overrides files unit_of i name j q ->
  direct_route L A (files j) site b q /\ get_reg S64 RSI (call_machine child) = 0 /\
  entry files locate relocate (active_world V j D') j child.

(** The return address must tell us which file made the call.
    We can tell from the execution that this thunk belongs to one
    file, but the arguments alone do not identify the thunk. *)
Definition thunk_admission : Prop := admitted_here -> forall site b xs m p u F thread D' j q,
  let child := invoke b xs m u (address_of (addr A) (S p)) in
  unique_line files locate i (S p) ->
  ask w A c site b xs m p u F thread D' -> locate (word_at u (get_reg S64 RSI u)) = Some (j,q) ->
  routes L A (files j) site b u /\ label_pc (code (files j)) (symbol_name b) = Some q /\
  entry files locate relocate (active_world V j D') j child.

(** The callee reports its memory before it releases its locals. The
    caller receives the memory after that release. We keep the same
    outcome and require both contracts to use the same final memory. *)
Definition returned j site b xs m p u F D' :=
  let B := files j in let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  forall x v o before, PacketRoot.result E (active_world V j D') (env B) child (Returned x) v o before ->
    x = k /\ exists t, delivered_open_with E F (rebind w D') (env B) child k v o t /\
      LinkedIR.accepted E (env A) site xs m o t.

Definition direct_acceptance : Prop := LinkedRows.environments L -> admitted_here ->
  forall site b xs m p u F thread D' name j q,
    direct_ask w A c site b xs m p u F thread D' name -> overrides files unit_of i name j q ->
    returned j site b xs m p u F D'.

Definition thunk_acceptance : Prop := LinkedRows.environments L -> admitted_here ->
  forall site b xs m p u F thread D' j q,
    ask w A c site b xs m p u F thread D' -> locate (word_at u (get_reg S64 RSI u)) = Some (j,q) ->
    returned j site b xs m p u F D'.

End Cuts.

(** Can the function start with the stack and arguments it received?
    We can answer that question without knowing which library routines
    it will call later. *)
Definition cross_ready_without_sites : Prop := forall count (V : @views count) old i j src md o F c thread D caller_rt,
  let w := active_world V i old in let dst := active_world V j old in
  let base := call_machine o in let v := call_machine c in
  validated src -> ready w src o -> honest w caller_rt -> cross_file_entry dst md o c ->
  outer F = base -> loan F = lent o -> stack v < stack base -> wire F = args_of (call_function c) ->
  entered F w c -> SelectRetained.surviving base v -> SelectCrossMap.rows w src base v (top v) ->
  SelectMap.mapped_slots w base (kept F) (call_memory c) v -> SelectCrossMap.argument_sources w F c ->
  registered_at w thread c F D -> ready (rebind dst D) md c.
