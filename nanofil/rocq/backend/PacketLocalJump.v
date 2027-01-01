(** A signature mismatch sends the caller through the second address
    in the function object. Pushing the return address leaves both the
    inline argument cells and the function object available to the adapter. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard Amd64AuditCompiler Amd64Compiled Located
  SelectRep SelectDriver SelectFragment SelectFastCall SelectGenericWords SelectGenericEntry
  SelectGenericLines SelectGenericPosition SelectGenericSetup SelectStack SelectAdapterCall SelectRoutes
  SelectRouting.
From Backend Require SelectFunctionGet SelectGenericSend SelectTrace SelectRuntime PacketLocalRoute
  ObjectWords.
From Backend Require BufferedBase BufferedBuffer BufferedSegment RootSegment BufferEntry.
From Backend Require SelectReturn.
From Backend Require BufferedLoan SelectRetained.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem jump {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} public w md os {rt} (a : addresses rt (output_lines os)) c ge lo (mode:routing a) l v pc f args xs R n base tag entry target
    need ws res (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let s := call_machine c in let ps := fn_params f in let code := output_lines os in
  let name := (".L" ++ name_text n ++ "..generic")%string in let impl := impl_symbol tag (name_text n) in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  let lines := prologue name need ws pop in let tail := epilogue name res pop in let cut := cuts os md in
  let u := push_address v (address_of a (S pc)) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  SelectCall.local_exit result -> (exists apc, line_at a (SelectReturn.caller_pc s) = Some apc) -> BufferedBase.setup w md public c -> SelectRuntime.honest w rt -> SelectRuntime.function_lower w n = Some base ->
  (exists q, label_pc code name = Some q /\ ObjectWords.header w base (Some entry) (address_of a q) tag) ->
  (forall t dst, line_at a (SelectRuntime.word_at t (effective_address (mkAddress RSI 8) t)) = Some dst -> stays mode generic_line t) ->
  (forall t, line_at a (SelectRuntime.word_at t (get_reg S64 RSI t)) = Some target -> stays mode indirect_line t) ->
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
    exists next, lreachable ge lo l next /\ after public next target
      (push_address t (address_of a resume))) ->
  run_by mode BufferEntry.owned result ge lo cut after public false l pc v.
Proof.
  intros s ps code name impl pop lines tail cut u Built Unique Exit [apc PC] Ready Honest Pin Header Generic Stay Row Ok Find Object Zero Types Result
    Len Fit Back Packet Hist TLS Size Base Range Floor Here Last Target Bound Cut Short Next.
  destruct (position _ _ _ _ _ _ _ _ Built Unique Ok Find Object) as (Used & index & At & Body & Inside).
  fold name code in At,Body.
  assert (Index : (index < List.length code)%nat).
  { unfold generic_entry in Body. cbn zeta in Body. destruct (typed_locations _ _) as [[ls ns] nx].
    destruct (placed_cons _ _ _ _ Body) as [First _]. apply nth_error_Some. congruence. }
  set (post := fun dest cfg t => dest = Some (Named name) /\ cfg = l /\ t = u).
  assert (Push : accessible S64 (stack v-8) v = true) by (apply (BufferedBuffer.word _ _ _ _ Ready _ _ Back); fold s; lia).
  destruct Header as (q & Label & Top & Read0). rewrite At in Label. injection Label as <-.
  destruct (Read0 _ _ Hist) as (_ & _ & Map0 & Word & _).
  assert (Dest : line_at a (SelectRuntime.word_at v (base+8)) = Some index).
  { rewrite Word. exact (enters_at _ _ _ _ _ At Index Used). }
  pose proof (enter_generic w a c ge lo result post pc n name base index v l Honest Pin Top Map0 Dest Base At Last
    ltac:(fold s; lia) ltac:(fold s; lia) Push ltac:(repeat split)) as Run.
  assert (Local : stays mode generic_line v).
  { apply (Generic v index). unfold effective_address. cbn [address_base address_displacement].
    pose proof (get_reg_range S64 RSI v). rewrite Base,wrap_small by lia. exact Dest. }
  apply (BufferedSegment.adapter_fragment Exit public c a ge lo post _ _ _ _ apc (BufferedBase.private_root _ _ _ _ Ready) PC) in Run.
  destruct Run as [Permit Go]. eapply routed_line; [exact Here|exact Local|exact Permit|].
  intro h. specialize (Go h). match goal with |- context[file_step _ _ _ ?line _] =>
    change generic_line with line in Go; destruct (file_step a h pc line v) as [[[j|why] mid]|] eqn:Step; try exact Go end.
  destruct Go as (cfg & PathIR & [[_ [Bad _]]|(d & To & Eq & -> & ->)]); [discriminate|].
  injection Eq as ->. change (label_pc code name = Some j) in To. rewrite At in To. injection To as <-.
  exists l. split; [exact PathIR|].
  pose proof (BufferedBuffer.space _ _ _ _ Ready) as Space.
  assert (Pos : stack u = stack v-8) by (apply pushed_stack; lia).
  assert (Same : forall x, (x < stack v-8 \/ stack v <= x) -> bytes u x = bytes v x).
  { intros x Away. unfold u,push_address. cbn [bytes set_reg set_bytes].
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP v); fold (stack v) in *; lia).
    apply write_bytes_outside. cbn. lia. }
  assert (Private : private_change s v u) by (intros x Away; split; [apply Same; lia|reflexivity]).
  pose proof (proj1 (SelectRetained.entry_stable _ _ _ (BufferedBase.preserve _ _ _ (BufferedBase.public _ _ _ _ Ready)) _ _ _ Hist (BufferedLoan.private _ _ _ _ (BufferedBase.private_root _ _ _ _ Ready) Private))) as History.
  destruct (SelectRuntime.linked_fast _ _ Honest _ _ _ Row) as (b & generic & Pin' & Link & _ & Read).
  rewrite Pin in Pin'. injection Pin' as <-. destruct (Read _ _ History) as (Map & Addr & _).
  assert (Resolved : line_at a (read_at S64 (bytes u) base) = Some target).
  { fold impl in Link. rewrite (linked _ _ a _ _ Target) in Link.
    change (line_at a (SelectRuntime.word_at u base) = Some target). rewrite Addr. injection Link as Eq.
    rewrite <- Eq. apply (enters_at _ _ _ _ _ Target Bound). exact (fast_label _ _ _ _ _ _ _ _ Built Ok Find Object). }
  refine (PacketLocalRoute.route public w md os a c ge lo mode l u index f args xs R n base tag entry target need ws res after Built Unique Exit (ex_intro _ apc PC) Ready
    Honest Pin Row Ok Find Object Zero Types Result Len ltac:(fold s ps pop; lia) Space Back _ TLS Size Base ltac:(fold s; lia) ltac:(fold s; lia)
    At Target Cut Map Resolved Stay Short (Next _)).
  eapply move_packet with (c:=c) (u:=v); [reflexivity| |lia|lia|exact Packet].
  intros x Cell. apply Same. pose proof (proj2 (proj2 Space _ Cell)) as Away. fold s in Away. lia.
Qed.
