(** Before the processor can call a variadic function, it must find
    its address. We follow the call to the local [[getter]] and its
    return to the code that saved the arguments. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64Labels
  Amd64AuditCompiler Amd64AuditTransfer Amd64AuditRegisters Amd64Compiled Located Gimso SelectRep SelectRuntime SelectFile SelectFragment SelectStack
  SelectDriver SelectCall SelectReturn SelectGetter SelectGetterCall SelectFunctionGet SelectRoutes
  SelectStubGuard SelectMismatch SelectSpanGuard SelectImport SelectStubPrefix SelectSpill SelectPacket SelectWire SelectReservation
  SelectMixed SelectMixedWire.
From Backend Require Import SelectRouting SelectLayout.
From Backend Require SelectInv SelectImportRun ImageLibraryLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.


Theorem named_getter {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) c ge (mode : routing a) rep l pc u n b :
  let lo := layout_of md in let code := output_lines os in let cut := cuts os md in let s := call_machine c in
  let run := run_by mode FileCall.owned result ge lo cut rep c in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  honest w rt -> function_lower w n = Some b -> function_ok md n = true -> represents_memory w u (lc_mem l) ->
  reaches mode c pc u -> nth_error code pc = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
  (S pc < List.length code)%nat -> 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 ->
  accessible S64 (stack u-8) u = true ->
  (forall state, stays mode (ins0 "call" [plt (getter_symbol (name_text n))]) state) ->
  (forall t, reaches mode c (S pc) t -> mapped t = mapped u ->
    (forall x, x < stack u-8 \/ stack u <= x -> bytes t x = bytes u x) -> kept_regs u t caller_saved ->
    get_reg S64 RAX t = b -> get_reg S64 RDX t = b -> run (cut (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros lo code cut s run Built Unique H Pin Test Hist Reach Here Bound Range Floor Map Getter Next.
  destruct (function_position _ _ _ Built Unique (local_definition _ _ Test)) as (dst & Label & Lines & Interior).
  destruct (linked_functions _ _ H n b Pin) as [Symbol Header].
  assert (Small : wrap S64 b = b) by (apply wrap_small; change (0 <= b < 2^64); pose proof (proj1 (Header _ _ Hist)); lia).
  eapply (getter_call_by a c ge lo mode cut rep result l pc _ dst u _ (Getter u) (or_intror eq_refl) Here Label Bound Reach Range Floor Map).
  set (v := push_address u (address_of a (S pc))). intros Arrive Word. fold cut in Interior. rewrite Interior by lia.
  set (y := set_reg S64 RDX b (set_reg S64 RAX b v)).
  set (t := set_reg S64 RSP (stack v+8) y).
  set (post := fun d next z => d = Some (Resume (S pc)) /\ next = l /\ z = t).
  assert (SP : stack v = stack u-8) by (apply pushed_stack; lia).
  assert (Steps : fragment result a c ge lo post (getter_lines n) dst l v).
  { eapply local_pair; [exact Symbol|exact Small|].
    eapply return_inside with (entry:=v) (resume:=S pc) (next:=l);
      [change (line_at a (caller_pc v) = Some (S pc)); rewrite Word; exact (Amd64File.returns_to _ _ a _ _ _ Here Bound)| |reflexivity|fold s; lia|apply rt_refl|now repeat split].
    change (accessible S64 (stack v) v = true). rewrite SP. exact Map. }
  assert (Stay : stays_on mode (getter_lines n)) by (apply ImageLibraryLines.plain; reflexivity).
  refine (SelectInv.placed_local mode c ge lo cut rep _ (dst+3)%nat l _ (getter_lines n) dst l v
    Stay (rt_refl _ _ _) Lines eq_refl ltac:(intros; apply Interior; lia) (SelectImportRun.follows_by md os a ge c (result:=result) mode post _ _ _ _ _ Stay Lines eq_refl Arrive Steps)).
  intros d next z j _ [[-> [-> ->]] Reached] Eq. change (j = S pc) in Eq. subst j.
  apply Next; [now apply Reached|reflexivity| | | |].
  - intros x Away. change (write_at S64 (bytes u) (wrap S64 (stack u-8)) (address_of a (S pc)) x = bytes u x).
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP u); unfold stack in *; lia). apply write_bytes_outside; cbn; lia.
  - intros r Safe. unfold t. assert (Dec : {r = RSP} + {r <> RSP}) by decide equality. destruct Dec as [->|Ne].
    + rewrite get_set_reg_same by reflexivity. rewrite SP,Z.sub_add. apply wrap_small,get_reg_range.
    + unfold y,v,push_address. rewrite !get_set_reg_other by (intro E; subst r; simpl in Safe; tauto). reflexivity.
  - unfold t,y. rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. exact Small.
  - unfold t,y. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. exact Small.
Qed.

(** A variadic function advertises signature zero. The thunk checks
    the header and saves the function object before it compares that
    zero with the nonzero signature of this call. *)
Lemma select_generic w md {rt code} (a : addresses rt code) c ge lo result post l pc v n g b fail sig generic dst :
  let p := get_reg S64 RBP v - 24 in
  honest w rt -> SelectRuntime.ready w md c -> variadic_link w md a n g -> variadic_site md n g ->
  function_lower w n = Some b -> represents_memory w v (lc_mem l) ->
  get_reg S64 RAX v = b -> get_reg S64 RDX v = b ->
  0 <= p -> limit (call_machine c) - stack_slack <= p -> p+8 <= stack (call_machine c) ->
  accessible S64 p v = true -> 0 < sig < size_modulus S64 -> label_pc code generic = Some dst ->
  (forall t, mapped t = mapped v -> bytes t = write_at S64 (bytes v) p b -> kept_regs v t caller_saved ->
    represents_memory w t (lc_mem l) -> post (Some (Named generic)) l t) ->
  fragment result a c ge lo post (checks fail sig generic) pc l v.
Proof.
  intros p H R Links Site Pin Hist A D Low Limit High Access Fits Label Done.
  destruct Links as (x & body & adapter & Row & [_ Object] & _). rewrite Pin in Row. injection Row as <-.
  destruct (linked_functions _ _ H n b Pin) as [Link Header].
  unfold checks. eapply prefix_trace; [exact (save_checked w md a c lo l n v _ b fail H R Pin Hist A D Low Limit High Access)|].
  intros z (Map & Bytes & Keep & New & C). destruct (Object z _ New) as (Mapped & Word & _).
  eapply dispatch; [exact Link|exact (proj1 (Header _ _ Hist))|exact C|exact Mapped|exact Word| |apply rt_refl|].
  - intros _. split; [lia|exact Label].
  - intros t Same. rewrite (proj2 (Z.eqb_neq 0 sig) ltac:(lia)). pose proof (preserved _ _ Same) as Reg.
    destruct Same as (B & M & _). apply Done; [exact (eq_trans M Map)|exact (eq_trans B Bytes)| |].
    + intros r Other. now rewrite Reg,Keep by assumption.
    + refine (proj1 (private_stable _ _ _ R z t _ New _)). intros q _. now rewrite B,M.
Qed.

(** The thunk saves its arguments and calls the getter. When the
    signature check rules out the fast call, the machine skips it.
    The source program still waits at the same call. *)
Theorem named_prefix {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) c ge (mode : routing a) rep l pc entry n g ws alloc zs fail sig generic dst :
  let lo := layout_of md in let code := output_lines os in let cut := cuts os md in let s := call_machine c in
  let run := run_by mode FileCall.owned result ge lo cut rep c in
  let sp := stack entry in let bottom := sp-24-alloc in let pop := reservation ws in
  let lines := prefix ws alloc n fail sig generic in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  honest w rt -> SelectRuntime.ready w md c -> variadic_link w md a n g -> variadic_site md n g ->
  function_ok md n = true -> represents_memory w entry (lc_mem l) -> tls entry = tls s -> limit entry = limit s ->
  (stack s + 8 <= tls s \/ tls s + 24 <= limit s - stack_slack) ->
  Forall2 fits_word ws zs -> packet ws zs entry (sp+8) -> sp+8+pop <= stack s ->
  8 + 8*Z.of_nat (List.length zs) <= alloc -> pop + alloc + 24 <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 ->
  (forall p, bottom-8 <= p -> p+8 <= stack s+8 -> accessible S64 p entry = true) ->
  reaches mode c pc entry -> placed_at code pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cut j = false) ->
  0 < sig < size_modulus S64 -> label_pc code generic = Some dst ->
  (forall state, stays mode (ins0 "call" [plt (getter_symbol (name_text n))]) state) ->
  (forall t, reaches mode c dst t -> guarded w s entry bottom (lc_mem l) n zs t -> run (cut dst) l dst t) ->
  run false l pc entry.
Proof.
  intros lo code cut s run sp bottom pop lines Built Unique H R Links Site Test Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Map Reach Here Clear Fits Label Getter Next.
  pose proof Links as (b & body & adapter & Pin & _).
  destruct (placed_split _ _ _ _ Here) as [First Rest]. destruct (placed_cons _ _ _ _ Rest) as [Call Tail].
  set (get := (pc + List.length (prepare ws alloc))%nat) in *.
  assert (After : (S get < List.length code)%nat).
  { apply nth_error_Some. rewrite (proj1 (placed_cons _ _ _ _ Tail)). discriminate. }
  assert (Inside : forall j, (pc < j < S get + List.length (checks fail sig generic))%nat -> cut j = false).
  { intros j J. apply Clear. unfold lines,prefix. rewrite !length_app. change (List.length [_]) with 1%nat. unfold get in J. lia. }
  assert (Pos : (pc < get)%nat) by (unfold get; apply Nat.lt_add_pos_r; apply Nat.lt_0_succ).
  assert (Size : (0 < List.length (checks fail sig generic))%nat) by apply Nat.lt_0_succ.
  pose proof (prepare_run w md a c lo l ws alloc n zs entry _ R Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Map) as Trace.
  set (post := fun d next x => d = (@None target) /\ next = l /\ prepared w s entry bottom (lc_mem l) n zs x).
  assert (Steps : fragment result a c ge lo post (prepare ws alloc) pc l entry).
  { refine (trace_fragment a c lo l ge pc (prepare ws alloc) entry _ post ltac:(discriminate) Trace _).
    intros x P. exists l. split; [apply rt_refl|]. exact (conj eq_refl (conj eq_refl P)). }
  assert (Stay : stays_on mode (prepare ws alloc)).
  { apply ImageLibraryLines.plain. unfold prepare. rewrite !ImageLibraryLines.append.
    repeat split. exact (proj1 (ImageLibraryLines.saved _ _ _ "")). }
  refine (SelectInv.placed_local mode c ge lo cut rep _ get l _ _ pc l entry
    Stay (rt_refl _ _ _) First eq_refl ltac:(intros; apply Inside; lia) (SelectImportRun.follows_by md os a ge c (result:=result) mode post _ _ _ _ _ Stay First eq_refl Reach Steps)).
  intros d next x j _ [[-> [-> (SP & M & Lim & HistX & Done)]] Path] D. change (j = get) in D. subst j.
  rewrite Inside by lia. pose proof (proj1 (proj2 (proj2 (proj2 (wire_layout ws))))) as Nonneg. fold pop in Nonneg.
  eapply (named_getter w md os a c ge mode rep l get x n b Built Unique H Pin Test HistX (Path get eq_refl) Call After);
    [fold s; lia|fold s; lia|unfold accessible; rewrite M; apply Map; lia|exact Getter|].
  intros y Arrive My By Ry A B. rewrite Inside by lia.
  assert (Bytes : forall p, ~ (limit x - stack_slack <= p < stack x) -> bytes y p = bytes x p) by (intros; apply By; lia).
  destruct (Done y b My Bytes Ry Pin A) as [BP Guard]. fold sp in BP.
  assert (HistY : represents_memory w y (lc_mem l)).
  { refine (proj1 (private_stable _ _ _ R x y _ HistX _)). intros p P. fold s in P. split; [apply By; lia|now rewrite My]. }
  set (finish := fun d next t => d = Some (Named generic) /\ next = l /\ guarded w s entry bottom (lc_mem l) n zs t).
  assert (Guarded : fragment result a c ge lo finish (checks fail sig generic) (S get) l y).
  { eapply (select_generic w md a c ge lo result finish l _ y n g b fail sig generic dst H R Links Site Pin HistY A B);
      fold s; try lia; try assumption.
    - unfold accessible. rewrite My,M. apply Map; lia.
    - intros. split; [reflexivity|]. split; [reflexivity|now apply Guard]. }
  clear Stay. assert (Stay : stays_on mode (checks fail sig generic)) by (apply ImageLibraryLines.plain; reflexivity).
  refine (SelectInv.placed_local mode c ge lo cut rep _ _ l _ _ (S get) l y
    Stay (rt_refl _ _ _) Tail eq_refl ltac:(intros; apply Inside; lia) (SelectImportRun.follows_by md os a ge c (result:=result) mode finish _ _ _ _ _ Stay Tail eq_refl Arrive Guarded)).
  intros d next t j _ [[-> [-> Saved]] Reached] To. change (label_pc code generic = Some j) in To.
  rewrite Label in To. injection To as <-. apply Next; [now apply Reached|exact Saved].
Qed.
