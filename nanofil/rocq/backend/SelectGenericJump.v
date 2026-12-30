(** A signature mismatch sends the caller through the second address
    in the function object. Pushing the return address leaves both the
    inline argument cells and the function object available to the adapter. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Located Gimso SelectRep SelectFile SelectDriver
  SelectFragment SelectPacket SelectFastCall SelectGenericWords SelectGenericEntry SelectGenericLines
  SelectGenericPosition SelectGenericRoute SelectGenericSetup SelectStack SelectAdapterCall SelectRoutes.
From Backend Require SelectFunctionGet SelectGenericSend SelectTrace SelectRuntime SelectImport.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A generic-only object has no fast entry. Its second word points to
    the size check, even when no caller names this function directly. *)
Lemma only_jump {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) c ge lo (mode : routing a) l v pc f n base
    need ws res (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let s := call_machine c in let code := output_lines os in let cut := cuts os md in
  let name := impl_symbol 0 (name_text n) in let u := push_address v (address_of a (S pc)) in
  let body := tl (tl (tl (variadic_adapter name (name ++ ".body")%string need ws res))) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  SelectRuntime.ready w md c -> SelectRuntime.honest w rt -> SelectRuntime.function_lower w n = Some base ->
  SelectImport.dynamic_links w md a ge -> SelectImport.needs_dynamic md = true ->
  Abi.weak_defined (Abi.module_symbols md) n = false -> SelectFunctionGet.function_ok md n = true ->
  find_direct n md = Some (Semantics.Defined f) -> Abi.public_object f = Some (GenericOnly need ws res) ->
  backed c v -> SelectRuntime.represents_memory w v (lc_mem l) -> get_reg S64 RSI v = base ->
  reaches mode c pc v ->
  40 <= stack v <= stack s -> limit s - stack_slack <= stack v - 40 ->
  nth_error code pc = Some generic_line -> (S pc < List.length code)%nat ->
  (forall dst, line_at a (SelectRuntime.word_at v (effective_address (mkAddress RSI 8) v)) = Some dst -> stays mode generic_line v) ->
  (forall index, reaches mode c index u -> stack u = stack v - 8 -> placed_at code index body ->
    (forall j, (index <= j < index + List.length body)%nat -> cut j = false) ->
    run_by mode FileCall.owned result ge lo cut after c (cut index) l index u) ->
  run_by mode FileCall.owned result ge lo cut after c false l pc v.
Proof.
  intros s code cut name u body Built Unique Ready Honest Pin Links Dynamic Strong Ok Find Object Back Hist Base Path Range Floor Here Last LocalTarget Next.
  destruct (variadic_position _ _ _ _ _ _ _ Built Unique Ok Find Object) as (Used & index & At & Body & Inside).
  fold name code in At,Body.
  assert (Index : (index < List.length code)%nat).
  { unfold variadic_adapter in Body. cbn zeta in Body. destruct (typed_locations _ _) as [[ls ns] nx].
    destruct (placed_cons _ _ _ _ Body) as [First _]. apply nth_error_Some. congruence. }
  destruct (Links Dynamic) as (_ & _ & _ & Only & _).
  destruct (Only _ _ _ _ _ _ Strong Find Pin Object) as (addr & _ & [Top Read] & Target).
  destruct (Read _ _ Hist) as (_ & _ & Map & Word). rewrite (Target _ At) in Word.
  set (post := fun dest cfg t => dest = Some (Named name) /\ cfg = l /\ t = u).
  assert (Push : accessible S64 (stack v-8) v = true) by (apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold s; lia).
  assert (Dest : line_at a (SelectRuntime.word_at v (base+8)) = Some index).
  { rewrite Word. exact (enters_at _ _ _ _ _ At Index Used). }
  pose proof (enter_generic w a c ge lo result post pc n name base index v l Honest Pin Top Map Dest Base At Last
    ltac:(fold s; lia) ltac:(fold s; lia) Push ltac:(repeat split)) as Run.
  assert (Local : stays mode generic_line v).
  { apply (LocalTarget index). unfold effective_address. cbn [address_base address_displacement].
    pose proof (get_reg_range S64 RSI v). rewrite Base,wrap_small by lia. exact Dest. }
  destruct Run as [Permit Go]. eapply routed_line; [exact Here|exact Local|exact Permit|].
  intro h. specialize (Go h). match goal with |- context[file_step _ _ _ ?line _] =>
    change generic_line with line in Go,Local; destruct (file_step a h pc line v) as [[[j|why] mid]|] eqn:Step; try exact Go end.
  destruct Go as (cfg & PathIR & [[_ [Bad _]]|(d & To & Eq & -> & ->)]); [discriminate|].
  injection Eq as ->. change (label_pc code name = Some j) in To. rewrite At in To. injection To as <-.
  exists l. split; [exact PathIR|]. refine (Next index _ _ Body Inside); [eapply reach_step; eassumption|apply pushed_stack; lia].
Qed.

Theorem jump {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) c ge lo hs l v pc f args xs R n base tag entry target
    need ws res (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let s := call_machine c in let ps := fn_params f in let code := output_lines os in
  let name := (".L" ++ name_text n ++ "..generic")%string in let impl := impl_symbol tag (name_text n) in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  let lines := prologue name need ws pop in let tail := epilogue name res pop in let cut := cuts os md in
  let u := push_address v (address_of a (S pc)) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  SelectRuntime.ready w md c -> SelectRuntime.honest w rt -> SelectRuntime.function_lower w n = Some base ->
  SelectImport.dynamic_links w md a ge -> SelectImport.needs_dynamic md = true ->
  SelectRuntime.fast_object w n = Some (tag,entry) -> SelectFunctionGet.function_ok md n = true ->
  find_direct n md = Some (Semantics.Defined f) -> Abi.public_object f = Some (FastAndGeneric tag need ws res) ->
  R 0 CNone -> Forall (fun p => In (fst p) [W;L;P;Double]) ps -> In (fn_ret f) [RVoid;RClass W;RClass L;RClass P;RClass Double] ->
  (List.length args <= 32)%nat ->
  (((List.length args < List.length ps)%nat /\ 8 * Z.of_nat (List.length ps) < 2147483648) \/
    ((List.length ps <= 32)%nat /\ 0 <= pop /\ pop + 24 <= stack v /\ limit s - stack_slack <= stack v - pop - 24)) ->
  backed c v -> SelectGenericSend.packet_at c R v 0 args xs -> SelectRuntime.represents_memory w v (lc_mem l) ->
  tls v = tls s -> get_reg S64 RDX v = 8 * Z.of_nat (List.length args) -> get_reg S64 RSI v = base ->
  24 <= stack v <= stack s -> limit s - stack_slack <= stack v - 24 ->
  nth_error code pc = Some generic_line -> (S pc < List.length code)%nat ->
  label_pc code impl = Some target -> (target < List.length code)%nat -> cut target = true ->
  ((List.length args < List.length ps)%nat -> lfinal ge lo l (Semantics.Trap ArgumentSize)) ->
  (forall resume h ys zs t, (List.length ps <= List.length args)%nat -> variadic_func f = false ->
    Abi.adapter_return (fn_ret f) = Some res -> ar_return res = Plan.Registers ->
    convert ps args xs = Some ys -> List.length ys = List.length ps -> SelectGenericRead.receipt R ps ys zs t ->
    SelectGenericRead.installed (ready_bank c u need h) t pop -> line_at a (address_of a resume) = Some resume -> placed_at code resume tail ->
    (forall j, (resume <= j < resume + List.length tail)%nat -> cut j = false) ->
    exists next, lreachable ge lo l next /\ after c next target
      (push_address t (address_of a resume))) ->
  segment FileCall.owned result a hs ge lo cut after c false l pc v.
Proof.
  intros s ps code name impl pop lines tail cut u Built Unique Ready Honest Pin Links Dynamic Row Ok Find Object Zero Types Result
    Len Fit Back Packet Hist TLS Size Base Range Floor Here Last Target Bound Cut Short Next.
  destruct (position _ _ _ _ _ _ _ _ Built Unique Ok Find Object) as (Used & index & At & Body & Inside).
  fold name code in At,Body.
  assert (Index : (index < List.length code)%nat).
  { unfold generic_entry in Body. cbn zeta in Body. destruct (typed_locations _ _) as [[ls ns] nx].
    destruct (placed_cons _ _ _ _ Body) as [First _]. apply nth_error_Some. congruence. }
  set (post := fun dest cfg t => dest = Some (Named name) /\ cfg = l /\ t = u).
  assert (Push : accessible S64 (stack v-8) v = true) by (apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold s; lia).
  pose proof (enter_adapter w md a c ge lo result post pc n f tag need ws res base index v l
    Honest Links Dynamic Find Pin Object Hist Base At Used Index Last ltac:(fold s; lia) ltac:(fold s; lia) Push ltac:(repeat split)) as Run.
  assert (Line : placed_at code pc [generic_line]).
  { intros [|[|k]] op E; try discriminate. injection E as <-. now rewrite Nat.add_0_r. }
  refine (placed_continuation FileCall.owned _ a hs c ge lo cut after post (S pc) l _ [generic_line] pc l v
    (rt_refl _ _ _) Line ltac:(cbn; lia) ltac:(intros; lia) Run).
  intros dst cfg t i _ (-> & -> & ->) To. change (label_pc code name = Some i) in To. rewrite At in To. injection To as <-.
  pose proof (SelectRuntime.initial_cc _ _ _ Ready) as Space.
  assert (Pos : stack u = stack v-8) by (apply pushed_stack; lia).
  assert (Same : forall x, (x < stack v-8 \/ stack v <= x) -> bytes u x = bytes v x).
  { intros x Away. unfold u,push_address. cbn [bytes set_reg set_bytes].
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP v); fold (stack v) in *; lia).
    apply write_bytes_outside. cbn. lia. }
  assert (Private : private_change s v u) by (intros x Away; split; [apply Same; lia|reflexivity]).
  pose proof (proj1 (SelectRuntime.private_stable _ _ _ Ready _ _ _ Hist Private)) as History.
  destruct (SelectRuntime.linked_fast _ _ Honest _ _ _ Row) as (b & generic & Pin' & Link & _ & Read).
  rewrite Pin in Pin'. injection Pin' as <-. destruct (Read _ _ History) as (Map & Addr & _).
  assert (Resolved : line_at a (read_at S64 (bytes u) base) = Some target).
  { fold impl in Link. rewrite (linked _ _ a _ _ Target) in Link.
    change (line_at a (SelectRuntime.word_at u base) = Some target). rewrite Addr. injection Link as Eq.
    rewrite <- Eq. apply (enters_at _ _ _ _ _ Target Bound). exact (fast_label _ _ _ _ _ _ _ _ Built Ok Find Object). }
  refine (SelectGenericRoute.route w md os a c ge lo hs l u index f args xs R n base tag entry target need ws res after Built Unique Ready
    Honest Pin Row Ok Find Object Zero Types Result Len ltac:(fold s ps pop; lia) Space Back _ TLS Size Base ltac:(fold s; lia) ltac:(fold s; lia)
    At Target Cut Map Resolved Short (Next _)).
  eapply move_packet with (c:=c) (u:=v); [reflexivity| |lia|lia|exact Packet].
  intros x Cell. apply Same. pose proof (proj2 (proj2 Space _ Cell)) as Away. fold s in Away. lia.
Qed.
