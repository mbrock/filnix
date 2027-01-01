(** A generic-only function has no fast entry. The caller reads the
    second word of the function object and jumps to the size check
    in the same file. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Semantics.
From Backend Require Import Asm Amd64Flow SelectTerms SelectImport Plan Layout Regs EmitObject Amd64Word Amd64Machine Amd64Step
  Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard Amd64AuditCompiler Amd64Compiled Located
  SelectRep SelectDriver SelectFragment SelectGenericPosition SelectStack SelectAdapterCall SelectRoutes
  SelectRouting.
From Backend Require SelectFunctionGet SelectTrace SelectRuntime.
From Backend Require BufferedBase BufferedBuffer BufferedSegment RootSegment BufferEntry.
From Backend Require Import SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma only_jump {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} public w md os {rt} (a : addresses rt (output_lines os)) c ge lo (mode : routing a) l v pc f n base
    need ws res (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let s := call_machine c in let code := output_lines os in let cut := cuts os md in
  let name := impl_symbol 0 (name_text n) in let u := push_address v (address_of a (S pc)) in
  let body := tl (tl (tl (variadic_adapter name (name ++ ".body")%string need ws res))) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  SelectCall.local_exit result -> (exists apc, line_at a (caller_pc s) = Some apc) -> BufferedBase.setup w md public c -> SelectRuntime.honest w rt -> SelectRuntime.function_lower w n = Some base ->
  (exists q, label_pc code name = Some q /\ SelectImport.generic_header w base (address_of a q)) -> SelectFunctionGet.function_ok md n = true ->
  find_direct n md = Some (Semantics.Defined f) -> Abi.public_object f = Some (GenericOnly need ws res) ->
  backed c v -> SelectRuntime.represents_memory w v (lc_mem l) -> get_reg S64 RSI v = base ->
  reaches mode public pc v ->
  40 <= stack v <= stack s -> limit s - stack_slack <= stack v - 40 ->
  nth_error code pc = Some generic_line -> (S pc < List.length code)%nat ->
  (forall dst, line_at a (SelectRuntime.word_at v (effective_address (mkAddress RSI 8) v)) = Some dst -> stays mode generic_line v) ->
  (forall index, reaches mode public index u -> stack u = stack v - 8 -> placed_at code index body ->
    (forall j, (index <= j < index + List.length body)%nat -> cut j = false) ->
    run_by mode BufferEntry.owned result ge lo cut after public (cut index) l index u) ->
  run_by mode BufferEntry.owned result ge lo cut after public false l pc v.
Proof.
  intros s code cut name u body Built Unique Exit [apc Return] Ready Honest Pin Words Ok Find Object Back Hist Base Path Range Floor Here Last LocalTarget Next.
  destruct (variadic_position _ _ _ _ _ _ _ Built Unique Ok Find Object) as (Used & index & At & Body & Inside).
  fold name code in At,Body.
  assert (Index : (index < List.length code)%nat).
  { unfold variadic_adapter in Body. cbn zeta in Body. destruct (typed_locations _ _) as [[ls ns] nx].
    destruct (placed_cons _ _ _ _ Body) as [First _]. apply nth_error_Some. congruence. }
  destruct Words as (q & Label & Top & Read). rewrite At in Label. injection Label as <-.
  destruct (Read _ _ Hist) as (_ & _ & Map & Word).
  set (post := fun dest cfg t => dest = Some (Named name) /\ cfg = l /\ t = u).
  assert (Push : accessible S64 (stack v-8) v = true) by (apply (BufferedBuffer.word _ _ _ _ Ready _ _ Back); fold s; lia).
  assert (Dest : line_at a (SelectRuntime.word_at v (base+8)) = Some index).
  { rewrite Word. exact (enters_at _ _ _ _ _ At Index Used). }
  pose proof (enter_generic w a c ge lo result post pc n name base index v l Honest Pin Top Map Dest Base At Last
    ltac:(fold s; lia) ltac:(fold s; lia) Push ltac:(repeat split)) as Run.
  assert (Local : stays mode generic_line v).
  { apply (LocalTarget index). unfold effective_address. cbn [address_base address_displacement].
    pose proof (get_reg_range S64 RSI v). rewrite Base,wrap_small by lia. exact Dest. }
  apply (BufferedSegment.adapter_fragment Exit public c a ge lo post _ _ _ _ apc (BufferedBase.private_root _ _ _ _ Ready) Return) in Run.
  destruct Run as [Permit Go]. eapply routed_line; [exact Here|exact Local|exact Permit|].
  intro h. specialize (Go h). match goal with |- context[file_step _ _ _ ?line _] =>
    change generic_line with line in Go,Local; destruct (file_step a h pc line v) as [[[j|why] mid]|] eqn:Step; try exact Go end.
  destruct Go as (cfg & PathIR & [[_ [Bad _]]|(d & To & Eq & -> & ->)]); [discriminate|].
  injection Eq as ->. change (label_pc code name = Some j) in To. rewrite At in To. injection To as <-.
  exists l. split; [exact PathIR|]. refine (Next index _ _ Body Inside); [eapply reach_step; eassumption|apply pushed_stack; lia].
Qed.
