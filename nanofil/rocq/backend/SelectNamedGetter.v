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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The instruction that jumps out of a fragment may precede the
    last line. A named target or a return identifies its destination
    independently of how many lines the processor skipped. *)
Lemma follows {rt code} (a : addresses rt code) c ge lo result post lines pc l u last :
  placed_at code pc lines -> (pc + List.length lines)%nat = last -> amd64_reaches a c pc u ->
  fragment result a c ge lo post lines pc l u ->
  fragment result a c ge lo (fun dst next v => post dst next v /\
    forall j, destination code last dst j -> amd64_reaches a c j v) lines pc l u.
Proof.
  revert pc l u. induction lines as [|line lines IH]; intros pc l u Here Len Reach Run.
  - split; [exact Run|]. intros j Eq. change (j = last) in Eq. cbn in Len. now replace j with pc by lia.
  - destruct (placed_cons _ _ _ _ Here) as [At Tail]. cbn [List.length] in Len.
    destruct line as [[|name]| |op suf args|]; try contradiction.
    + apply IH; [exact Tail|lia| |exact Run]. destruct Reach as (flags & tick & Path).
      exists flags,tick. eapply at_label; eassumption.
    + destruct Run as [Safe Step]. split; [exact Safe|]. intro h. specialize (Step h).
      destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|] eqn:Go; [|exact Step|contradiction].
      pose proof (reaches_step _ _ _ _ _ _ _ _ _ _ Reach At Go) as Next.
      destruct Step as (next & Path & [[-> More]|(dst & D & Done)]).
      * exists next. split; [exact Path|]. left. split; [reflexivity|]. apply IH; [exact Tail|lia|exact Next|exact More].
      * exists next. split; [exact Path|]. right. exists dst. split; [exact D|]. split; [exact Done|].
        intros k E. replace k with j; [exact Next|]. destruct dst; cbn [destination] in *; congruence.
Qed.

Theorem named_getter {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) c ge lo hs rep l pc u n b :
  let code := output_lines os in let cut := cuts os md in let s := call_machine c in
  let run := segment FileCall.owned result a hs ge lo cut rep c in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  honest w rt -> function_lower w n = Some b -> function_ok md n = true -> represents_memory w u (lc_mem l) ->
  amd64_reaches a c pc u -> nth_error code pc = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
  (S pc < List.length code)%nat -> 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 ->
  accessible S64 (stack u-8) u = true ->
  (forall t, amd64_reaches a c (S pc) t -> mapped t = mapped u ->
    (forall x, x < stack u-8 \/ stack u <= x -> bytes t x = bytes u x) -> kept_regs u t caller_saved ->
    get_reg S64 RAX t = b -> get_reg S64 RDX t = b -> run (cut (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros code cut s run Built Unique H Pin Test Hist Reach Here Bound Range Floor Map Next.
  destruct (function_position _ _ _ Built Unique (local_definition _ _ Test)) as (dst & Label & Lines & Interior).
  destruct (linked_functions _ _ H n b Pin) as [Symbol Header].
  assert (Small : wrap S64 b = b) by (apply wrap_small; change (0 <= b < 2^64); pose proof (proj1 (Header _ _ Hist)); lia).
  eapply (getter_call a c ge lo hs cut rep result l pc _ dst u _ (or_intror eq_refl) Here Label Bound Reach Range Floor Map).
  set (v := push_address u (address_of a (S pc))). intros Arrive Word. fold cut in Interior. rewrite Interior by lia.
  set (y := set_reg S64 RDX b (set_reg S64 RAX b v)).
  set (t := set_reg S64 RSP (stack v+8) y).
  set (post := fun d next z => d = Some (Resume (S pc)) /\ next = l /\ z = t).
  assert (SP : stack v = stack u-8) by (apply pushed_stack; lia).
  assert (Steps : fragment result a c ge lo post (getter_lines n) dst l v).
  { eapply local_pair; [exact Symbol|exact Small|].
    eapply return_inside with (entry:=v) (resume:=S pc) (next:=l);
      [exact Bound|exact Word| |reflexivity|fold s; lia|apply rt_refl|now repeat split].
    change (accessible S64 (stack v) v = true). rewrite SP. exact Map. }
  refine (placed_continuation FileCall.owned result a hs c ge lo cut rep _ (dst+3)%nat l _ (getter_lines n) dst l v
    (rt_refl _ _ _) Lines eq_refl ltac:(intros; apply Interior; lia) (follows a c ge lo result post _ _ _ _ _ Lines eq_refl Arrive Steps)).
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
  honest w rt -> SelectRuntime.ready w md c -> variadic_links w md a -> variadic_site md n g ->
  function_lower w n = Some b -> represents_memory w v (lc_mem l) ->
  get_reg S64 RAX v = b -> get_reg S64 RDX v = b ->
  0 <= p -> limit (call_machine c) - stack_slack <= p -> p+8 <= stack (call_machine c) ->
  accessible S64 p v = true -> 0 < sig < size_modulus S64 -> label_pc code generic = Some dst ->
  (forall t, mapped t = mapped v -> bytes t = write_at S64 (bytes v) p b -> kept_regs v t caller_saved ->
    represents_memory w t (lc_mem l) -> post (Some (Named generic)) l t) ->
  fragment result a c ge lo post (checks fail sig generic) pc l v.
Proof.
  intros p H R Links Site Pin Hist A D Low Limit High Access Fits Label Done.
  destruct (Links _ _ Site) as (x & body & adapter & Row & [_ Object] & _). rewrite Pin in Row. injection Row as <-.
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

(** The thunk saves its arguments before it calls the getter. On
    return, the signature test branches past the fast call. Neither
    operation advances the source program. *)
Theorem named_prefix {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) c ge lo hs rep l pc entry n g ws alloc zs fail sig generic dst :
  let code := output_lines os in let cut := cuts os md in let s := call_machine c in
  let run := segment FileCall.owned result a hs ge lo cut rep c in
  let sp := stack entry in let bottom := sp-24-alloc in let pop := reservation ws in
  let lines := prefix ws alloc n fail sig generic in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  honest w rt -> SelectRuntime.ready w md c -> variadic_links w md a -> variadic_site md n g ->
  function_ok md n = true -> represents_memory w entry (lc_mem l) -> tls entry = tls s -> limit entry = limit s ->
  (stack s + 8 <= tls s \/ tls s + 24 <= limit s - stack_slack) ->
  Forall2 fits_word ws zs -> packet ws zs entry (sp+8) -> sp+8+pop <= stack s ->
  8 + 8*Z.of_nat (List.length zs) <= alloc -> pop + alloc + 24 <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 ->
  (forall p, bottom-8 <= p -> p+8 <= stack s+8 -> accessible S64 p entry = true) ->
  amd64_reaches a c pc entry -> placed_at code pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cut j = false) ->
  0 < sig < size_modulus S64 -> label_pc code generic = Some dst ->
  (forall t, amd64_reaches a c dst t -> guarded w s entry bottom (lc_mem l) n zs t -> run (cut dst) l dst t) ->
  run false l pc entry.
Proof.
  intros code cut s run sp bottom pop lines Built Unique H R Links Site Test Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Map Reach Here Clear Fits Label Next.
  destruct (Links _ _ Site) as (b & body & adapter & Pin & _).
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
  refine (placed_continuation FileCall.owned result a hs c ge lo cut rep _ get l _ _ pc l entry
    (rt_refl _ _ _) First eq_refl ltac:(intros; apply Inside; lia) (follows a c ge lo result post _ _ _ _ _ First eq_refl Reach Steps)).
  intros d next x j _ [[-> [-> (SP & M & Lim & HistX & Done)]] Path] D. change (j = get) in D. subst j.
  rewrite Inside by lia. pose proof (proj1 (proj2 (proj2 (proj2 (wire_layout ws))))) as Nonneg. fold pop in Nonneg.
  eapply (named_getter w md os a c ge lo hs rep l get x n b Built Unique H Pin Test HistX (Path get eq_refl) Call After);
    [fold s; lia|fold s; lia|unfold accessible; rewrite M; apply Map; lia|].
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
  refine (placed_continuation FileCall.owned result a hs c ge lo cut rep _ _ l _ _ (S get) l y
    (rt_refl _ _ _) Tail eq_refl ltac:(intros; apply Inside; lia) (follows a c ge lo result finish _ _ _ _ _ Tail eq_refl Arrive Guarded)).
  intros d next t j _ [[-> [-> Saved]] Reached] To. change (label_pc code generic = Some j) in To.
  rewrite Label in To. injection To as <-. apply Next; [now apply Reached|exact Saved].
Qed.
