(** A call through a function pointer can miss the fast signature even
    when the callee takes a fixed number of arguments. The processor
    then enters the adapter named by the second word of the function
    object. A named [[thunk]] can issue exactly the same instruction.

    We exclude a pointer route if a named generic import can use the
    same object and entry. The history records both the converted
    parameters and the original packet. When a variadic callee makes
    another call, [BufferedOrigin.source] checks the converted prefix
    without changing the words that va_arg reads.
    [BufferEntry.check] excludes single precision, aggregates and tuple
    results. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64File
  Amd64ProcedureLoop Gimso SelectRep SelectTerms SelectRuntime SelectContext SelectCrossEdge
  SelectImport SelectIndirectLink SelectFramedSafety FunctionImage ImageViews FileCuts.
From Backend Require BufferEntry Receipt LinkedIR BufferedOrigin SelectLibrary SelectVariadicDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Miss.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.

(** We exclude a named import only when the caller could use the same
    function object and the provider could enter the same instruction.
    This test depends on neither a history nor a choice of footprint. *)
Definition no_named_generic_row (i : id) (u : machine) (j : id) (q : nat) := forall n b,
  table (files i) n = Some b -> function_lower (at_file V i) n = Some (get_reg S64 RSI u) ->
  fast_object (at_file V i) n = None -> symbol_name b = impl_symbol 0 (name_text n) ->
  label_pc (code (files j)) (symbol_name b) <> Some q.

(** The adapter sees the original words even when conversion fails. The
    sender must leave room for the adapter because it does not check
    the stack limit before it promotes the arguments. This
    rule refuses tuple results, including the wide results whose signature
    now selects the generic entry. *)
Definition generic_entry_roots extra (i : id) (p : nat) (u : machine) (j : id) (q : nat) (D : footprint)
    (origin : function_call) how (D' : footprint) (child : function_call) site cfg F :=
  let A := files i in let B := files j in let w := active_world V i D in
  let k := address_of (addr A) (S p) in let base := get_reg S64 RSI u in
  nth_error (code A) p = Some generic_line /\ no_named_generic_row i u j q /\
  foreign files locate relocate i generic_line u = Some (j,q) /\ pushable files i p u /\
  unique_line files locate i (S p) /\
  exists xs f symbol sig thread,
    let n := site_name site in let args := site_args site in let m := c_mem cfg in
    BufferedOrigin.reaches_from how (LinkedIR.E_link_roots extra L) (env A) origin cfg /\ indirect_site (env A) cfg site /\ is_free_name n = false /\
    (exists g block tmp, In (IFunc g) (program A) /\ In block (fn_blocks g) /\
      In (RawCall (site_result site) (Tmp tmp) args) (b_insts block)) /\
    Semantics.map_option (arg_x (env A) (fr_env (c_frame cfg))) args = Some xs /\
    function_lower w n = Some base /\ represents_memory w u m /\
    Abi.call_signature (site_result site) args = Some sig /\
    (sig = Abi.never_signature \/ (accessible S64 (base+16) u = true /\ word_at u (base+16) <> sig)) /\
    base+24 <= size_modulus S64 /\ accessible S64 (base+8) u = true /\
    word_at u (base+8) = address_of (addr B) q /\
    L (env A) n = Some (env B,f) /\ find_fn (env B) n = Some (Semantics.Defined f) /\ fn_name f = n /\
    BufferEntry.check f site = true /\ BufferEntry.label f = Some symbol /\ label_pc (code B) symbol = Some q /\
    child = mkFunctionCall symbol f xs m (push_address u k) /\ continuation F = k /\ valid_context w F child /\
    BufferedOrigin.generic w (program A) origin how F child (buffer_args args) /\
    entered_generic F w child (buffer_args args) /\ registered_generic w thread child F D' /\
    limit u <= stack (call_machine child) - 24 + SelectVariadicDepth.promotion_depth args.
Definition generic_entry := generic_entry_roots [].

(** A fixed body binds the converted prefix. A variadic body retains the
    whole snapshot. Both use the frame fixed by this conversion. *)
Definition miss_roots extra i p u j q D origin how D' child bound receive :=
  exists raw site cfg F ys words fr,
  let f := call_function raw in let xs := call_arguments raw in
  generic_entry_roots extra i p u j q D origin how D' raw site cfg F /\
  indirect_call_conv f (site_result site) (site_args site) xs = Some (Converted ys words) /\
  child = BufferedOrigin.with_arguments raw (if variadic_func f then xs else ys) /\
  bound = BufferedOrigin.packet ys xs /\ packet_frame f (ys,xs) = Some fr /\
  receive = (fun v => exists o t, Receipt.receipt (LinkedIR.E_link_roots extra L) (active_world V i D)
    (env (files i)) (env (files j)) F D' raw (address_of (addr (files i)) (S p)) v site o t).
Definition miss := miss_roots [].

Theorem grounded {extra} i p u j q D origin how D' child bound receive :
  miss_roots extra i p u j q D origin how D' child bound receive ->
  call_machine child = push_address u (address_of (addr (files i)) (S p)) /\
  label_pc (code (files j)) (call_label child) = Some q /\
  (exists n, L (env (files i)) n = Some (env (files j), call_function child)) /\
  represents_memory (active_world V i D) (call_machine child) (call_memory child).
Proof.
  intros (raw & site & cfg & F & ys & words & fr & X & _ & -> & _).
  destruct X as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    Link & _ & _ & _ & _ & Pc & Child & _ & _ & _ & Enter & _).
  subst raw. destruct Enter as (_ & _ & _ & _ & _ & _ & _ & Ret & _). destruct Ret as [Hist].
  split; [reflexivity|]. split; [exact Pc|]. split; [eexists; exact Link|exact Hist].
Qed.

Lemma excludes units start first i p u j q D origin how D' raw site0 cfg F0 :
  generic_entry i p u j q D origin how D' raw site0 cfg F0 -> forall log rest dst caller B c,
  ~ explains files locate units V L start first (into i p u j q :: log) rest dst caller B c.
Proof.
  intros [At [Away _]] log rest dst caller B c Old.
  inversion Old; subst; cbn zeta in *.
  - match goal with H : direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & Line & _) end.
    pose proof (eq_trans (eq_sym Line) At) as Bad. cbv in Bad. discriminate Bad.
  - match goal with H : ask _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as [(_ & Line & _) _] end.
    pose proof (eq_trans (eq_sym Line) At) as Bad. cbv in Bad. discriminate Bad.
  - match goal with H : SelectLibrary.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _,
                    R : generic_route _ _ _ _ _ _ |- _ =>
      destruct H as (Row & Fast & _ & Pin & _); destruct R as (_ & _ & _ & Label & Pc);
      exact (Away _ _ Row Pin Fast Label Pc) end.
  - match goal with H : nth_error _ _ = Some ?l, G : helper_form ?l = _ |- _ =>
      pose proof (eq_trans (eq_sym H) At) as Bad; injection Bad as ->; discriminate G end.
Qed.
End Miss.
