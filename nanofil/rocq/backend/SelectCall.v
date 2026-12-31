(** A direct call saves a return address in memory. The callee
    starts with that word at the top of its stack. Its return must
    reach the instruction after the call, even when that instruction
    has no label. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Backend Require Import Asm Plan Layout EmitInst Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditDecodeProof Amd64AllocatedHome Amd64StaticUsesLines Amd64EmitStack Amd64NativeHeap Amd64AuditWorld Amd64File.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Located LocatedAllocation Gimso SelectHeap SelectRep SelectStack SelectFile
  SelectFragment SelectCopy SelectMoves SelectReturn SelectEntry SelectFlight SelectHomes SelectPacket SelectRelease.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The IR records the rest of the caller's block before it enters
    the callee. Neither the call nor the return consumes block fuel. *)
Lemma suspend ge lo f st locals b rest j cs m fuel res name args g xs fr init :
  map_option (arg_x ge (view (lo_place lo f) st)) args = Some xs ->
  find_fn ge name = Some (Defined g) -> call_frame g xs = Some fr ->
  loaded (lo_place lo (fr_fn fr)) (fr_env fr) init ->
  let saved := mkLFrame f st locals None (Exec b rest j) in
  lstep ge lo (mkLConfig (mkLFrame f st locals None (Exec b (Call res (Global name) args :: rest) j)) cs m fuel)
    (mkLConfig (Located.placed fr init) ((saved,mkPending res None)::cs) m fuel).
Proof.
  intros Args Find Frame Load saved.
  eapply lstep_call with (s0:=st) (suspended:=frame_of lo saved)
    (c':=mkConfig fr ((frame_of lo saved,mkPending res None)::callers_of lo cs) m fuel);
    [apply loses_same|apply step_next|reflexivity|exact Load].
  change (packet_frame g (xs,xs) = Some fr) in Frame.
  cbn -[view map_option find_fn packet_frame]. rewrite Args, Find.
  cbn -[view packet_frame]. now rewrite Frame.
Qed.

(** A caller must supply a real continuation and space for the push.
    The inverse linker map identifies that continuation from the saved
    word without consulting a separate return stack. *)
Section Transfer.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout)
  (post : option target -> lconfig -> machine -> Prop).
Let s := call_machine c.

Lemma invoke {result : FileCall.exit_contract} pc name dst u l next tail : label_pc code name = Some dst ->
  (S pc < List.length code)%nat -> 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 ->
  accessible S64 (stack u - 8) u = true -> lreachable ge lo l next ->
  post (Some (Named name)) next (push_address u (address_of a (S pc))) ->
  fragment result a c ge lo post (ins0 "call" [sym name] :: tail) pc l u.
Proof.
  intros Label Next Range Low Map Reach Done.
  assert (Local : local_call code (ins0 "call" [sym name]) = Some dst) by exact Label.
  assert (SP : wrap S64 (stack u - 8) = stack u - 8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  split.
  - exists (Direct dst). split; [unfold file_decode; now rewrite Local|].
    intros p n r Touch. rewrite file_attempted_direct in Touch.
    change (Some (wrap S64 (stack u - 8),8,Write) = Some (p,n,r)) in Touch.
    rewrite SP in Touch. injection Touch as <- <- <-. left. left. fold s. intuition lia.
  - intro h. unfold file_step. rewrite Local. fold (stack u).
    apply Nat.ltb_lt in Next. rewrite Next, SP, Map. exists next. split; [exact Reach|].
    right. exists (Named name). split; [exact Label|]. unfold push_address in Done. now rewrite SP in Done.
Qed.

Lemma return_inside {result : FileCall.exit_contract} pc resume entry u l next :
  line_at a (caller_pc u) = Some resume -> accessible S64 (stack u) u = true ->
  stack u = stack entry -> limit s - stack_slack <= stack entry <= stack s ->
  lreachable ge lo l next -> post (Some (Resume resume)) next (set_reg S64 RSP (stack entry + 8) u) ->
  fragment result a c ge lo post [ins0 "ret" []] pc l u.
Proof.
  intros Resolve Readable SP Range Reach Done. split.
  - exists (Basic Return). split; [reflexivity|]. intros p n r Touch.
    rewrite file_attempted_basic in Touch.
    change (Some (wrap S64 (stack u + 0),8,Read) = Some (p,n,r)) in Touch.
    rewrite Z.add_0_r, wrap_small in Touch by apply get_reg_range.
    injection Touch as <- <- <-. left. left. fold s. split; [lia|]. split; [lia|discriminate].
  - intro h. rewrite pop_address by exact Readable.
    rewrite Resolve, SP. exists next. split; [exact Reach|]. right. exists (Resume resume). now split.
Qed.
End Transfer.

Lemma saved_address {rt code} (a : addresses rt code) u pc : (pc < List.length code)%nat ->
  caller_pc (push_address u (address_of a pc)) = address_of a pc.
Proof.
  intro Bound. unfold caller_pc, stack, push_address. rewrite get_set_reg_same by easy.
  cbn [bytes set_reg set_bytes]. rewrite wrap_wrap, read_write_at_same. apply wrap_small, address_word. assumption.
Qed.

(** ## Arguments in registers

    The first scalar argument goes in RDX. Both entry paths restore
    the thread pointer from its slot. Only a public call clears the
    closure register, so its return address lies one line later. *)
Definition prepare (private : bool) h thread u :=
  let t := set_reg S64 RDI thread u in
  if private then t else
    set_flags h (binary_flags BXor S32 (get_reg S32 RSI t) (get_reg S32 RSI t)) (set_reg S32 RSI 0 t).

Definition direct_lines rc (private : bool) ws name :=
  if private then rprivate_call rc ws name else rfast_call rc Plan.Registers ws (Some (sym name)).

Definition continuation (private : bool) pc := if private then S (S pc) else S (S (S pc)).

Section Arguments.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout)
  (post : option target -> lconfig -> machine -> Prop).
Let s := call_machine c.

Lemma fast_entry {result : FileCall.exit_contract} pc rc d private name dst u l next :
  slot (rc_cx rc) KThread = Some d -> fits_signed S32 (-d) = true ->
  get_reg S64 RBP u = stack s - 8 -> contents s u d = tls s ->
  0 <= at_slot s d -> limit s - 16 <= at_slot s d -> 8 <= d ->
  accessible S64 (at_slot s d) u = true -> label_pc code name = Some dst ->
  let resume := continuation private pc in
  (resume < List.length code)%nat -> 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 ->
  accessible S64 (stack u - 8) u = true -> (forall h : havoc, lreachable ge lo l (next h)) ->
  (forall h, post (Some (Named name)) (next h) (push_address (prepare private h (tls s) u) (address_of a resume))) ->
  fragment result a c ge lo post (direct_lines rc private [] name) pc l u.
Proof.
  intros Slot Fits BP Thread Low Floor D Map Label resume Bound SP Room Push Reach Done.
  assert (Addr : effective_address (mkAddress RBP (-d)) u = at_slot s d).
  { unfold effective_address. cbn [address_base address_displacement].
    pose proof (get_reg_range S64 RBP u). rewrite BP, wrap_small; unfold at_slot in *; lia. }
  set (t := set_reg S64 RDI (tls s) u).
  assert (Load : moves a c lo l u [ins "mov" "q" [Layout.mem (-d) "rbp";reg "rdi"]] t).
  { eapply decoded_move; [auto|exact (decode_stack_load _ "rdi" RDI Fits eq_refl)| |].
    - intros p n r Touch. cbn [attempted touches ordinary_footprint] in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. left. split; [fold s; unfold stack_slack; lia|].
      split; [change (at_slot s d + 8 <= stack s + 8); unfold at_slot; lia|discriminate].
    - intro h. cbn [Amd64Step.step]. rewrite Addr, Map. unfold contents in Thread. now rewrite Thread. }
  assert (Lines : direct_lines rc private [] name = ins "mov" "q" [Layout.mem (-d) "rbp";reg "rdi"] ::
    (if private then [ins0 "call" [sym name]] else [ins "xor" "l" [reg "esi";reg "esi"];ins0 "call" [sym name]])).
  { destruct private; unfold direct_lines,rprivate_call,rfast_call; cbn [typed_locations map bank_locations];
      unfold entry_call,slot_load,with_slot; rewrite Slot; reflexivity. }
  rewrite Lines. destruct Load as (? & ? & ? & E & Safe & Run). injection E as <- <- <-.
  split; [exact Safe|]. intro h. rewrite Run. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  destruct private.
  { eapply invoke; [exact Label|exact Bound|exact SP|exact Room|exact Push|exact (Reach h)|exact (Done h)]. }
  split.
  - exists (Basic (Ordinary (IBinary BXor S32 (SReg RSI) RSI))). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h'. assert (Step : file_step a h' (S pc) (ins "xor" "l" [reg "esi";reg "esi"]) t =
      Some (Go (S (S pc)),prepare false h' (tls s) u)).
    { unfold prepare. fold t. rewrite <- (Z.lxor_nilpotent (get_reg S32 RSI t)) at 1. reflexivity. }
    rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    eapply invoke; [exact Label|exact Bound|exact SP|exact Room|exact Push|exact (Reach h')|apply Done].
Qed.

End Arguments.

(** ## Suspending the caller

    The push writes below every suspended frame. The prologue can
    then write below the new return address and change the thread's
    top link without changing any caller's private words. *)
Lemma chain_above md outer cs entry u links v : chain md outer cs entry u links ->
  (forall p, stack entry <= p < stack outer + 8 -> bytes v p = bytes u p) ->
  chain md outer cs entry v links.
Proof.
  intro Chain. induction Chain; intro Same; [constructor|].
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
  rewrite pushed_stack in Same by lia.
  eapply chain_cons; try eassumption.
  - apply IHChain. intros. apply Same. lia.
  - intros p Private i Range. rewrite Same; [eauto|].
    match goal with H : forall a, private_word _ _ a -> _ |- _ => specialize (H p Private) end. lia.
  - intros x Range. rewrite Same by lia. auto.
Qed.

(** The caller reserves the outgoing arguments below its frame. The
    callee sees those new words above its return address, but every
    byte from the caller's original stack pointer up stays in place. *)
Definition suspended md outer cs parent before rest rc entry v :=
  chain md outer cs parent v rest /\ SelectRep.intact rc parent before v /\
  (stack entry + 8 <= stack parent /\ stack entry + 8 <= stack before) /\
  (forall p, stack before <= p < stack outer + 8 -> bytes entry p = bytes before p) /\
  (forall a, private_word rc parent a -> stack before <= a <= stack parent) /\
  tls entry = tls parent /\ top_link parent entry = top_link parent before /\
  get_reg S64 RBP entry = get_reg S64 RBP before /\
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) entry = get_reg S64 (home_register r) before).

Lemma suspended_floor rc parent before : frame rc parent before ->
  (forall a, private_word rc parent a -> stack before <= a <= stack parent) ->
  stack before <= stack parent.
Proof.
  intros (_ & _ & [d Slot] & _) Bounds.
  specialize (Bounds (at_slot parent d) (or_introl (ex_intro _ KThread (ex_intro _ d (conj Slot eq_refl))))). lia.
Qed.

Lemma suspended_stack md outer lf pd cs entry u links :
  chain md outer ((lf,pd)::cs) entry u links ->
  forall p, stack entry + 8 <= p < stack outer + 8 -> bytes u p = bytes entry p.
Proof.
  intro Chain. inversion Chain as [|? ? ? parent before v addr ? rest p r
    sy' f' Tail Lower Context State Bounds High TLS Limit Link Regs Intact Args Slots Safe]; subst.
  rewrite pushed_stack by lia. intros x X. apply Args. lia.
Qed.

Theorem push_packet_frame md outer cs parent before links lf pd pl rc u addr :
  let sy := Abi.module_symbols md in let f := lf_fn lf in let entry := push_address u addr in
  chain md outer cs parent before links -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (function_placement sy f) rc parent (lf_store lf) before ->
  stack before <= stack parent -> 8 <= stack u <= stack before -> tls u = tls parent ->
  (forall p, p < stack u \/ stack before <= p ->
    stack before <= p < stack outer + 8 \/ tls parent <= p < tls parent + 24 -> bytes u p = bytes before p) ->
  get_reg S64 RBP u = get_reg S64 RBP before ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) u = get_reg S64 (home_register r) before) ->
  (stack parent + 8 <= tls parent \/ tls parent + 24 <= stack u - 8) ->
  read_at S64 (bytes before) (tls parent) = limit parent ->
  (forall a, private_word rc parent a -> stack before <= a /\ a <= stack parent) ->
  (rc_framed rc = true -> frame_link rc parent <> 0 /\ frame_link rc parent <> tls parent + 16) ->
  suspended md outer cs parent before links rc entry entry /\
  chain md outer ((lf,pd)::cs) entry entry (if rc_framed rc then frame_link rc parent :: links else links).
Proof.
  intros sy f entry Chain Plan Ctx State Range SP TLS Bytes BP Regs Apart Limit Slots Link.
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
  assert (Same : forall p, stack before <= p < stack outer + 8 \/ tls parent <= p < tls parent + 24 -> bytes entry p = bytes before p).
  { intros p Outside. rewrite <- Bytes by lia. unfold entry,push_address. rewrite wrap_small.
    - apply write_bytes_outside. cbn. lia.
    - pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  assert (Parents : chain md outer cs parent entry links) by (eapply chain_above; [exact Chain|intros; apply Same; lia]).
  assert (Private : SelectRep.intact rc parent before entry) by (intros p H i Hi; specialize (Slots p H); apply Same; lia).
  assert (Top : top_link parent entry = top_link parent before).
  { apply read_at_agree. intros i Hi. change (0 <= i < 8) in Hi. apply Same. lia. }
  split.
  - split; [exact Parents|]. split; [exact Private|].
    assert (Low : stack entry = stack u - 8) by (unfold entry; rewrite pushed_stack by lia; lia).
    split; [split; lia|]. split; [intros; apply Same; lia|].
    split; [intros p H; specialize (Slots p H); lia|]. split; [unfold entry; now rewrite pushed_tls|].
    split; [exact Top|]. split; [exact BP|]. intros r CS. specialize (Regs r CS). destruct r; exact Regs.
  - eapply chain_cons with (before:=before) (pl:=pl) (parent:=parent); try eassumption; try lia; try solve [intros; reflexivity].
    + unfold limit at 1. rewrite pushed_tls, TLS, <- Limit. apply read_at_agree. intros i Hi. change (0 <= i < 8) in Hi. apply Same. lia.
    + left. split; [exact BP|]. intros r CS. left. now apply Regs.
Qed.

(** A register call needs no reservation. Its return address sits
    immediately below the caller's frame. *)
Theorem push_frame md outer cs parent before links lf pd pl rc u addr :
  let sy := Abi.module_symbols md in let f := lf_fn lf in let entry := push_address u addr in
  chain md outer cs parent before links -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (function_placement sy f) rc parent (lf_store lf) before ->
  8 <= stack before <= stack parent -> stack u = stack before -> tls u = tls parent ->
  bytes u = bytes before -> get_reg S64 RBP u = get_reg S64 RBP before ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) u = get_reg S64 (home_register r) before) ->
  (stack parent + 8 <= tls parent \/ tls parent + 24 <= stack before - 8) ->
  read_at S64 (bytes before) (tls parent) = limit parent ->
  (forall a, private_word rc parent a -> stack before <= a /\ a <= stack parent) ->
  (rc_framed rc = true -> frame_link rc parent <> 0 /\ frame_link rc parent <> tls parent + 16) ->
  suspended md outer cs parent before links rc entry entry /\
  chain md outer ((lf,pd)::cs) entry entry (if rc_framed rc then frame_link rc parent :: links else links).
Proof.
  intros sy f entry Chain Plan Ctx State Range SP TLS Bytes BP Regs Apart Limit Slots Link.
  eapply push_packet_frame; try eassumption; try lia. intros. now rewrite Bytes.
Qed.

Theorem entered md outer lf pd cs entry links v fr m fuel :
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  chain md outer ((lf,pd)::cs) entry entry links -> untouched entry v ->
  (stack outer + 8 <= tls entry \/ tls entry + 24 <= stack entry) ->
  active md entry l v -> represents md outer l v.
Proof.
  intros l Chain Same Apart Active. exists entry,links. split; [|exact Active].
  eapply chain_above; [exact Chain|]. intros p Range. apply Same; lia.
Qed.

Definition packet_at f xs src s := forall world, initial world = s ->
  paired world (lower_argument f xs src) src (bindings f xs).

Definition packet f xs := packet_at f xs (args_of f).

Definition sent rc s u e args xs v := exists R zs, packed rc s u e R args xs zs /\
  (List.length zs <= List.length bank)%nat /\ v = place bank zs u.

Lemma sent_values ge rc s u e args xs v : sent rc s u e args xs v -> map_option (arg_x ge e) args = Some xs.
Proof.
  intros (R & zs & Given & _). exact (packed_values _ _ _ _ _ _ _ _ _ Given).
Qed.

Lemma packet_frame_at g first bs xs : List.length xs = List.length (fn_params g) ->
  fn_blocks g = first::bs -> variadic_func g = false ->
  call_frame g xs = Some (Semantics.mkFrame g (bindings g xs)
    (map (fun xs => (fst xs,None)) (local_objects g)) None (Enter (b_label first) None)).
Proof.
  intros Len Blocks Fixed. unfold call_frame. rewrite Blocks,Fixed,<- Len,Nat.ltb_irrefl,firstn_all. reflexivity.
Qed.

(** Each register takes one move, so a pointer contributes two lines
    to the distance between the call site and its return address. *)
Theorem direct_scalar {result : FileCall.exit_contract} md outer {rt code} (a : addresses rt code) c ge pc f st locals b rest j cs m fuel
    res name dst args xs v g first bs init pl rc u links d start :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let s := call_machine c in
  let private := private_callee rc name in
  forall target,
  let saved := mkLFrame f st locals None (Exec b rest j) in let callers := (saved,mkPending res None)::cs in
  let resume := continuation private (pc + List.length (Abi.fast_args args))%nat in
  lreachable ge lo start (mkLConfig (mkLFrame f st locals None
    (Exec b (Call res (Global name) args::rest) j)) cs m fuel) ->
  chain md outer cs s u links -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (lo_place lo f) rc s st u -> exit_area rc s u -> sent rc s u (view (lo_place lo f) st) args xs v ->
  find_fn ge name = Some (Defined g) -> map fst (fn_params g) = map arg_class args -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P) ->
  (forall entry, packet g xs entry ->
    loaded (lo_place lo g) (bindings g xs) (init entry)) ->
  slot (rc_cx rc) KThread = Some d -> fits_signed S32 (-d) = true ->
  0 <= at_slot s d -> limit s - 16 <= at_slot s d -> 8 <= d -> accessible S64 (at_slot s d) u = true ->
  label_pc code target = Some dst -> (resume < List.length code)%nat ->
  8 <= stack u <= stack s -> limit s - 16 <= stack u - 8 -> accessible S64 (stack u - 8) u = true ->
  (stack s + 8 <= tls s \/ tls s + 24 <= stack u - 8) -> read_at S64 (bytes u) (tls s) = limit s ->
  (forall p, private_word rc s p -> stack u <= p /\ p <= stack s) ->
  (rc_framed rc = true -> frame_link rc s <> 0 /\ frame_link rc s <> tls s + 16) ->
  fragment result a c ge lo (fun dest next entry => dest = Some (Named target) /\ next = entry_state g (init entry) first callers m fuel /\
    (exists h, entry = push_address (prepare private h (tls s) v) (address_of a resume)) /\
    caller_pc entry = address_of a resume /\ wrap S64 (stack entry + 8) = get_reg S64 RBP entry - depth rc /\
    (suspended md outer cs s u links rc entry entry /\
    chain md outer callers entry entry
      (if rc_framed rc then frame_link rc s :: links else links)) /\
    packet g xs entry)
    (direct_lines rc private (Abi.fast_args args) target) pc start u.
Proof.
  intros sy lo s private target saved callers resume Prefix Chain Plan Ctx State Area Sent Find Params Blocks Fixed Unique Loaded Slot Fits Low Floor D Map
    Label Bound Range Room Push Apart Limit Slots Link.
  set (arrive := fun h => push_address (prepare private h (tls s) v) (address_of a resume)).
  pose proof Sent as (R & zs & Given & FitsBank & V).
  destruct (packed_size _ _ _ _ _ _ _ _ Given) as [Count Size].
  assert (Same : unchanged u v) by (rewrite V; apply placed,incl_refl).
  destruct Same as (B & M & G).
  assert (Stack : stack v = stack u) by (apply G; cbn; intuition discriminate).
  assert (Base : get_reg S64 RBP v = get_reg S64 RBP u) by (apply G; cbn; intuition discriminate).
  assert (Len : List.length xs = List.length (fn_params g)).
  { apply (f_equal (@List.length class)) in Params. rewrite !length_map in Params. lia. }
  assert (Incoming : forall h, packet g xs (arrive h)).
  { intros h w Initial. apply (packet_pair _ _ _ R). eapply received; [exact Given|exact FitsBank|exact Params|exact Unique|].
    intros r Lane. rewrite Initial,<- V. unfold arrive. destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; destruct private; reflexivity. }
  set (next := fun h => entry_state g (init (arrive h)) first callers m fuel).
  assert (Reach : forall h, lreachable ge lo start (next h)).
  { intro h. eapply rt_trans; [exact Prefix|]. apply rt_step. eapply suspend with (g:=g) (xs:=xs)
      (fr:=Semantics.mkFrame g (bindings g xs) (map (fun xs => (fst xs,None)) (local_objects g)) None
        (Enter (b_label first) None)); [|exact Find|exact (packet_frame_at _ _ _ _ Len Blocks Fixed)|exact (Loaded _ (Incoming h))].
    exact (sent_values ge _ _ _ _ _ _ _ Sent). }
  match goal with |- fragment _ _ _ _ _ ?post _ _ _ _ => assert (Done : forall h, post (Some (Named target)) (next h) (arrive h)) end.
  { intro h. split; [reflexivity|]. split; [reflexivity|]. split; [now exists h|]. split; [now apply saved_address|]. split.
    { destruct (body_frame _ _ _ _ _ State) as (BP & SP & _).
      unfold arrive. rewrite pushed_stack by (destruct private; change (8 <= stack v); lia).
      destruct private; change (wrap S64 (stack v - 8 + 8) = get_reg S64 RBP v - depth rc);
        replace (stack v - 8 + 8) with (stack v) by lia; rewrite wrap_small by apply get_reg_range;
        now rewrite Stack,Base,BP,SP. }
    split.
    + eapply push_frame with (before:=u) (pl:=pl); try eassumption;
        try solve [destruct private; first [exact Stack|exact B|exact Base]].
      * destruct private; change (get_reg S64 RDI (set_reg S64 RDI (tls s) v) = tls s);
          rewrite get_set_reg_same by easy; apply wrap_wrap.
      * intros r CS. destruct private,r; apply G; cbn; intuition discriminate.
    + exact (Incoming h). }
  unfold direct_lines. rewrite (packet_lines _ _ _ _ _ _ _ _ target private Given FitsBank).
  pose proof (body_frame _ _ _ _ _ State) as Frame.
  eapply run_packet; [exact Area|exact (proj1 Frame)|exact Given|apply incl_refl|repeat split; auto|exact FitsBank|].
  rewrite <- V,<- Size. apply (fast_entry a c ge lo _ _ rc d private target dst v start next Slot Fits); try assumption.
  - rewrite Base. exact (proj1 Frame).
  - destruct Frame as (_ & _ & _ & _ & Words). unfold contents. rewrite B.
    apply Words. right. right. left. exists d. auto.
  - unfold accessible. now rewrite M.
  - now rewrite Stack.
  - rewrite Stack. fold s. unfold stack_slack. lia.
  - unfold accessible. now rewrite Stack,M.
Qed.

(** ## Returning to the caller

    The caller cannot use the callee's local objects after it returns.
    The caller gets its old values back except where the call can
    overwrite a register or write its result. *)
Lemma bind_result ge sy f st locals b src caller cs m m' fuel d source k x y v st' :
  let lo := allocated_layout sy in let pm := lo_place lo (lf_fn caller) in
  fn_ret f = RClass source -> value_x ge (view (lo_place lo f) st) source src = Some x ->
  invalidate_locals locals m = Some m' -> word_at_class k x = Some y ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  read_temp pm st' d k = Some y ->
  (forall h, ~ occupies pm d k h -> st' h = refresh (lf_store caller) v h) ->
  lstep ge lo (mkLConfig (mkLFrame f st locals None (Exec b [] (JRet src)))
    ((caller,mkPending (CResult d k) None)::cs) m fuel)
    (mkLConfig (with_store caller st') cs m' fuel).
Proof.
  intros lo pm Ret Value Free Cast Member Unique Read Other.
  eapply lstep_return with (s1:=refresh (lf_store caller) v)
    (c':=mkConfig (Semantics.mkFrame (lf_fn caller) (put d y (view pm (lf_store caller)))
      (lf_locals caller) (lf_doomed caller) (lf_at caller)) (callers_of lo cs) m' fuel);
    [apply step_next|reflexivity|apply refresh_loses|].
  - cbn -[value_x view invalidate_locals word_at_class]. rewrite Ret.
    cbn -[value_x view invalidate_locals word_at_class] in Value |- *. rewrite Value.
    unfold return_step. cbn -[view invalidate_locals word_at_class]. rewrite Free.
    unfold returned_env. cbn -[view word_at_class]. now rewrite Cast.
  - change (writes pm [d] (view pm (lf_store caller)) (put d y (view pm (lf_store caller)))
      (refresh (lf_store caller) v) st').
    split; [|intros h FreeH; apply Other; exact (FreeH d k Member (or_introl (or_introl eq_refl)))].
    intros n t InT Write. rewrite lookup_put_name in *.
    destruct (name_eqb n d) eqn:Eq.
    + apply name_eqb_true in Eq. subst n. now rewrite (Unique t InT).
    + apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
Qed.

(** The callee restores the registers it received at entry. The
    caller first removes any outgoing stack arguments. At that point
    the saved frame supplies the other half of each register equality. *)
Theorem pop_frame md outer lf cs entry v parent rest pl rc before u :
  let sy := Abi.module_symbols md in let f := lf_fn lf in let pm := function_placement sy f in
  suspended md outer cs parent before rest rc entry u ->
  (forall p, stack before <= p < stack outer + 8 -> bytes v p = bytes u p) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body pm rc parent (lf_store lf) before ->
  get_reg S64 RBP v = get_reg S64 RBP entry -> top_link entry v = top_link entry entry ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) entry) ->
  stack v = get_reg S64 RBP v - depth rc ->
  chain md outer cs parent v rest /\ homes pm rc parent (refresh (lf_store lf) v) v /\ frame rc parent v.
Proof.
  intros sy f pm (Tail & Private & Low & _ & Slots & TLS & Link & Base & Saved) Bytes Plan Ctx State BP Top Regs SP.
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Tail)) as High.
  pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ State) Slots) as Floor.
  split; [eapply chain_above; [exact Tail|intros; apply Bytes; lia]|].
  assert (Place : pm = allocated_placement f pl rc) by (unfold pm,function_placement; now rewrite Plan,Ctx).
  rewrite Place in State |- *.
  eapply resume_frame; [exact State| | | | | ].
  - intros p H i I. rewrite Bytes; [now apply Private|specialize (Slots p H); lia].
  - rewrite BP. exact Base.
  - destruct (body_frame _ _ _ _ _ State) as (OldBP & OldSP & _).
    now rewrite SP,BP,OldSP,Base,OldBP.
  - unfold top_link in Top. rewrite TLS in Top. now rewrite <- Link.
  - intros r CS. rewrite Regs by exact CS. now apply Saved.
Qed.

(** The return instruction pops the address, but leaves the packet
    on the stack. The following addition restores the caller's frame
    without disturbing any of the words the callee saved. *)
Lemma released_body md outer lf cs entry v parent rest pl rc before pop h :
  let sy := Abi.module_symbols md in let f := lf_fn lf in let pm := function_placement sy f in
  suspended md outer cs parent before rest rc entry entry ->
  (forall p, stack entry + 8 <= p < stack outer + 8 -> bytes v p = bytes entry p) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body pm rc parent (lf_store lf) before ->
  get_reg S64 RBP v = get_reg S64 RBP entry -> top_link entry v = top_link entry entry ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) entry) ->
  stack v = wrap S64 (stack entry + 8) -> 0 <= pop ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc ->
  body pm rc parent (refresh (lf_store lf) (released pop h v)) (released pop h v).
Proof.
  intros sy f pm Suspended Bytes Plan Ctx Body BP Top Regs SP Pos Floor.
  assert (Range : 0 <= get_reg S64 RBP entry - depth rc < size_modulus S64).
  { destruct Suspended as (_ & _ & _ & _ & _ & _ & _ & Base & _).
    destruct (body_frame _ _ _ _ _ Body) as (OldBP & OldSP & _).
    unfold at_slot in OldSP. rewrite Base,OldBP,<- OldSP.
    exact (get_reg_range S64 RSP before). }
  enough (chain md outer cs parent (released pop h v) rest /\
    homes pm rc parent (refresh (lf_store lf) (released pop h v)) (released pop h v) /\
    frame rc parent (released pop h v)) as (_ & Homes & Frame) by now constructor.
  refine (pop_frame md outer lf cs entry (released pop h v) parent rest pl rc before entry
    Suspended _ Plan Ctx Body _ _ _ _).
  - intros. rewrite released_bytes. apply Bytes. destruct Suspended as (_ & _ & Order & _). lia.
  - now rewrite released_reg by discriminate.
  - unfold top_link. now rewrite released_bytes.
  - intros r Saved. rewrite released_reg by (destruct r; discriminate). now apply Regs.
  - rewrite released_reg,BP by discriminate. exact (released_floor _ _ _ _ _ Pos SP Floor Range).
Qed.

Definition tested h v := set_flags h (binary_flags BTest S8 0 1) v.

(** The caller tests just the exception bit. A callee that clears the
    whole register also clears that bit. *)
Lemma clear_bit v : get_reg S64 RAX v = 0 -> Z.land (get_reg S8 RAX v) 1 = 0.
Proof.
  unfold get_reg. intro Zero. rewrite <- (wrap_narrower S8 S64) by discriminate. now rewrite Zero.
Qed.

Lemma result_test {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo post pc l v exc tail :
  Z.land (get_reg S8 RAX v) 1 = 0 ->
  (forall h, fragment result a c ge lo post tail (S (S pc)) l (tested h v)) ->
  fragment result a c ge lo post (ins "test" "b" [imm 1;reg "al"]::ins0 "jnz" [sym exc]::tail) pc l v.
Proof.
  intros Clear Done. split.
  - exists (Basic (Ordinary (IBinary BTest S8 (SImm 1) RAX))). split; [reflexivity|].
    intros p n need T. rewrite file_attempted_basic in T. discriminate.
  - intro h.
    assert (Test : file_step a h pc (ins "test" "b" [imm 1;reg "al"]) v = Some (Go (S pc),tested h v)).
    { change (Some (Go (S pc),set_flags h (logic_flags S8 (Z.land (get_reg S8 RAX v) 1)) v) =
        Some (Go (S pc),tested h v)).
      now rewrite Clear. }
    rewrite Test. exists l. split; [apply rt_refl|]. left. split; [reflexivity|]. split.
    + exists (Basic (Jump (Some CondNE) exc)). split; [reflexivity|].
      intros p n need T. rewrite file_attempted_basic in T. discriminate.
    + intro h'. assert (Skip : file_step a h' (S pc) (ins0 "jnz" [sym exc]) (tested h v) =
        Some (Go (S (S pc)),tested h v)) by reflexivity.
      rewrite Skip. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
      apply Done.
Qed.

(** The callee returns its result in RDX. The caller must still move
    that value into the register it chose for the result. *)
Definition pending_register (post : machine -> Prop) rc d v :=
  let x := get_reg (width (temp_is_w rc d)) RDX v in
  get_reg S64 RAX v = 0 /\ exists r, nm_find d (rc_reg rc) = Some r /\
    forall h, post (set_reg S64 (home_register r) x (tested h v)).

Theorem bind_register md ge v parent pl rc source
    f st locals b src lf cs m m' fuel d r :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let pm := lo_place lo (lf_fn lf) in
  let half := temp_is_w rc d in let k := if half then W else L in
  let l := mkLConfig (mkLFrame f st locals None (Exec b [] (JRet src)))
    ((lf,mkPending (CResult d k) None)::cs) m fuel in
  Abi.lower_function sy (lf_fn lf) = Some pl ->
  allocated_context sy (lf_fn lf) pl = Some rc ->
  body pm rc parent (refresh (lf_store lf) v) v ->
  fn_ret f = RClass source -> value_x ge (view (lo_place lo f) st) source src = Some (WInt (get_reg S64 RDX v)) ->
  invalidate_locals locals m = Some m' -> get_reg S64 RAX v = 0 ->
  nm_find d (rc_reg rc) = Some r -> pm_home pm d = HReg r ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc)) ->
  exists st', let next := mkLConfig (with_store lf st') cs m' fuel in
    lstep ge lo l next /\ pending_register (active md parent next) rc d v.
Proof.
  intros sy lo pm half k l Plan Ctx Body Ret Value Free Clear Dest Home Member Unique Saved.
  set (x := get_reg (width half) RDX v).
  destruct (replace_cell (refresh (lf_store lf) v) (HReg r) (integer_cell k x)) as (st' & Other & Cell).
  exists st'. split.
  - eapply bind_result with (v:=v) (y:=WInt x); [exact Ret|exact Value|exact Free| |exact Member|exact Unique| |].
    + transitivity (Some (WInt (wrap (width half) (get_reg S64 RDX v)))).
      * unfold k. destruct half; reflexivity.
      * unfold x,get_reg. now rewrite wrap_narrower by (destruct half; cbn; lia).
    + change (read_temp pm st' d k = Some (WInt x)). unfold k. destruct half; unfold read_temp; now rewrite Home,Cell.
    + intros h FreeH. apply Other. intro Eq. apply FreeH. left. exact (eq_trans Eq (eq_sym Home)).
  - split; [exact Clear|]. exists r. split; [exact Dest|]. intro h.
    set (u := set_reg S64 (home_register r) x (tested h v)).
    exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
    refine (register_write pm rc parent _ (tested h v) st' r x (flags_body _ _ _ _ _ _ _ Body) Other _ Saved).
    rewrite Cell. apply integer_write. unfold k,x,get_reg. destruct half; apply wrap_wrap.
Qed.

Definition channel (d : option name) := ChSlots (match d with Some n => [KTmp n] | None => [] end).
Definition destination_result rc (d : option name) := match d with
  | Some n => CResult n (if temp_is_w rc n then W else L) | None => CVoid end.
Definition destination_type rc (d : option name) := match d with
  | Some n => RClass (if temp_is_w rc n then W else L) | None => RVoid end.

Definition pending_result (post : machine -> Prop) rc d v := match d with
  | Some n => pending_register post rc n v
  | None => Z.land (get_reg S8 RAX v) 1 = 0 /\ forall h, post (tested h v) end.

Theorem resume_register {result : FileCall.exit_contract} post {rt code} (a : addresses rt code) c ge lo pc v rc d l :
  pending_result post rc d v ->
  fragment result a c ge lo (fun dst next u => dst = None /\ next = l /\ post u /\
    bytes u = bytes v /\ mapped u = mapped v /\ get_reg S64 RBP u = get_reg S64 RBP v)
    (rfast_result rc Plan.Registers (channel d)) pc l v.
Proof.
  destruct d as [d|].
  - intros [Clear (r & Dest & Done)]. unfold rfast_result,channel. cbn [rreg_slot_stores_acc rstore_key]. rewrite Dest.
    apply result_test; [now apply clear_bit|]. intro h. eapply complete_move with (l':=l)
      (v:=set_reg S64 (home_register r) (get_reg (width (temp_is_w rc d)) RDX v) (tested h v)); [|apply rt_refl|].
    + eapply decoded_move with (i:=IMov (width (temp_is_w rc d)) (SReg RDX) (home_register r)); [auto| |intros; discriminate|].
      * destruct (temp_is_w rc d),r; reflexivity.
      * intro g. unfold get_reg. rewrite <- zero_upper. reflexivity.
    + split; [reflexivity|]. split; [reflexivity|]. split; [apply Done|]. destruct r; repeat split; reflexivity.
  - intros [Clear Done]. unfold rfast_result,channel. apply result_test; [exact Clear|].
    intro h. split; [reflexivity|]. split; [reflexivity|]. split; [apply Done|]. repeat split; reflexivity.
Qed.

(** Unlike the outer return, a nested return must reach a particular
    instruction. The saved address selects that instruction, and the
    IR returns to its caller on the same step as the machine. *)
Lemma numeric_exit {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo post pc resume l rc u :
  let s := call_machine c in
  frame rc s u -> exit_area rc s u ->
  line_at a (caller_pc s) = Some resume ->
  (forall v, mapped v = mapped u ->
    (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes v p = bytes u p) ->
    get_reg S64 RAX v = 0 -> get_reg S64 RDX v = get_reg S64 RDX u ->
    get_reg S64 RCX v = get_reg S64 RCX u -> xmm_bits v = xmm_bits u -> stack v = wrap S64 (stack s + 8) ->
    get_reg S64 RBP v = get_reg S64 RBP s -> top_link s v = top_link s s ->
    (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) ->
    exists next, lreachable ge lo l next /\ post (Some (Resume resume)) next v) ->
  fragment result a c ge lo post (rframe_pop rc ++ rsuccess rc Plan.Registers) pc l u.
Proof.
  intros s Frame Area Address End. apply unwind; [exact Area|exact Frame|].
  intros j t Map Bytes Top Base Link RA Saved Word Clear D C X Regs.
  pose proof (exit_limit _ _ _ Area) as Limit. pose proof (exit_nonneg _ _ _ Area). unfold at_slot in Limit.
  set (v := set_reg S64 RSP (stack s) (set_reg S64 RBP (get_reg S64 RBP s) t)).
  split.
  - exists (Basic Leave). split; [reflexivity|]. intros p n r Touch. rewrite file_attempted_basic in Touch.
    change (Some (wrap S64 (get_reg S64 RBP t + 0),8,Read) = Some (p,n,r)) in Touch.
    rewrite Z.add_0_r,Base,wrap_small in Touch by (rewrite <- Base; apply get_reg_range).
    injection Touch as <- <- <-. left. left. fold s. unfold stack_slack. split; [lia|]. split; [lia|discriminate].
  - intro h. assert (Run : file_step a h j (ins0 "leave" []) t = Some (Go (S j),v)).
    { unfold file_step. cbn [ins0 local_call helper_form is_ret extra_decode].
      rewrite (audit_decode_sound _ _ (Ins "leave" None []) Leave _ eq_refl). cbn [audit_step].
      rewrite Base,Link,Saved. fold s. replace (stack s - 8 + 8) with (stack s) by lia. reflexivity. }
    rewrite Run. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    assert (SP : stack v = stack s) by (unfold v,stack; rewrite get_set_reg_same by easy; apply wrap_wrap).
    destruct (End (set_reg S64 RSP (stack s + 8) v) Map Bytes Clear D C X) as (next & Return & Done).
    + unfold stack at 1. now rewrite get_set_reg_same by easy.
    + change (wrap S64 (wrap S64 (get_reg S64 RBP s)) = get_reg S64 RBP s). unfold get_reg. now rewrite !wrap_wrap.
    + exact Top.
    + intros r CS. specialize (Regs r CS). destruct r; exact Regs.
    + eapply return_inside with (entry:=s) (next:=next) (resume:=resume);
        [ | |exact SP|fold s; unfold stack_slack; lia|exact Return|exact Done].
      * unfold caller_pc. rewrite SP. change (line_at a (read_at S64 (bytes t) (stack (call_machine c))) = Some resume). now rewrite Word.
      * rewrite SP. exact RA.
Qed.

(** The scalar move loads the result before the collector link
    changes. The callee can then restore every saved register without
    disturbing RDX. *)
Theorem return_scalar {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc resume f st locals b src first
    lf pd cs m fuel rc u x (half : bool) (post : option target -> lconfig -> machine -> Prop) :
  let s := call_machine c in let k := if half then W else L in let pm := lo_place lo f in
  let l := mkLConfig (mkLFrame f st locals None (Exec b [] (JRet src))) ((lf,pd)::cs) m fuel in
  lreachable ge lo first l ->
  frame rc s u -> exit_area rc s u -> input_word half rc s u (view pm st) src x ->
  line_at a (caller_pc s) = Some resume ->
  (forall v, (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes v p = bytes u p) /\
    mapped v = mapped u /\ get_reg S64 RAX v = 0 /\
    value_x ge (view pm st) k src = Some (WInt (get_reg S64 RDX v)) /\
    stack v = wrap S64 (stack s + 8) /\ get_reg S64 RBP v = get_reg S64 RBP s /\
    top_link s v = top_link s s /\
    (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) ->
    exists next, lreachable ge lo l next /\ post (Some (Resume resume)) next v) ->
  fragment result a c ge lo post
    (rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Plan.Registers))) pc first u.
Proof.
  intros s k pm l Skip (BP & SP & TP & Regs & Words) Area Input Address Finish.
  assert (Lines : rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Plan.Registers)) =
    rload rc src k "d" ++ rframe_pop rc ++ rsuccess rc Plan.Registers).
  { unfold k. destruct half; reflexivity. }
  destruct (return_load a c lo first rc u _ src x half "d" RDX (or_introl (conj eq_refl eq_refl)) Input BP)
    as (op & suf & args & Load & Safe & Step).
  rewrite Lines. fold k in Load. rewrite Load. split; [exact Safe|]. intro h. rewrite Step.
  exists l. split; [exact Skip|]. left. split; [reflexivity|].
  eapply numeric_exit; [| |exact Address|].
  - split; [exact BP|]. split; [exact SP|]. split; [exact TP|]. split; [|exact Words].
    intros r CS Miss. specialize (Regs r CS Miss). destruct r; exact Regs.
  - destruct Area. constructor; assumption.
  - intros v Map Bytes Clear D C _ Stack Base Top Saved. apply Finish.
    split; [exact Bytes|]. split; [exact Map|]. split; [exact Clear|]. split; [|auto].
    unfold k. rewrite D,(input_value _ _ _ ge _ _ _ half Input),get_set_reg_same by easy.
    now rewrite wrap_wider by (destruct half; cbn; lia).
Qed.

(** The callee restores the caller's physical homes before binding
    the result register. The retained state accounts for heap effects. *)
Theorem return_register {result : FileCall.exit_contract} md outer {rt code} (a : addresses rt code) c ge pc resume f st locals b src first
    lf cs m m' fuel rc u links x pl caller d r parent before rest (source : bool) :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let s := call_machine c in
  let pm := lo_place lo (lf_fn lf) in let half := temp_is_w caller d in let k := if half then W else L in
  let pd := mkPending (CResult d k) None in
  lreachable ge lo first (mkLConfig (mkLFrame f st locals None (Exec b [] (JRet src))) ((lf,pd)::cs) m fuel) ->
  chain md (call_machine outer) ((lf,pd)::cs) s u links -> frame rc s u -> exit_area rc s u ->
  suspended md (call_machine outer) cs parent before rest caller s s -> body pm caller parent (lf_store lf) before ->
  (stack (call_machine outer) + 8 <= tls s \/ tls s + 24 <= stack s) ->
  fn_ret f = RClass (if source then W else L) -> input_word source rc s u (view (lo_place lo f) st) src x ->
  line_at a (caller_pc s) = Some resume ->
  0 <= packet_bytes c -> stack s + 8 + packet_bytes c = get_reg S64 RBP s - depth caller ->
  Abi.lower_function sy (lf_fn lf) = Some pl -> allocated_context sy (lf_fn lf) pl = Some caller ->
  invalidate_locals locals m = Some m' -> nm_find d (rc_reg caller) = Some r -> pm_home pm d = HReg r ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves caller)) ->
  fragment result a c ge lo (fun dst next v => dst = Some (Resume resume) /\
    (exists st', next = mkLConfig (with_store lf st') cs m' fuel /\
      lstep ge lo (mkLConfig (mkLFrame f st locals None (Exec b [] (JRet src))) ((lf,pd)::cs) m fuel) next) /\
    mapped v = mapped u /\ private_change (call_machine outer) u v /\
    (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes v p = bytes u p) /\
    forall h, pending_register (active md parent next) caller d (released (packet_bytes c) h v))
    (rejump_lines rc b None (EJumpPlain (PReturnValue (RClass (if source then W else L)) src Plan.Registers))) pc
    first u.
Proof.
  intros sy lo s pm half k pd Skip Chain Frame Area Suspended State Apart Ret Input Address Pos Stack Plan Ctx Free Dest Home
    Member Unique Saved.
  eapply return_scalar with (half:=source); [exact Skip|exact Frame|exact Area|exact Input|exact Address|].
  intros v (Bytes & Map & Clear & Value & SP & BP & Top & Regs).
  fold s in Bytes.
  pose proof (released_body md (call_machine outer) lf cs s v parent rest pl caller before (packet_bytes c) (fun _ => false)
    Suspended ltac:(intros p Range; rewrite Bytes by lia; exact (suspended_stack _ _ _ _ _ _ _ _ Chain p Range))
    Plan Ctx State BP Top Regs SP Pos Stack) as Body.
  destruct (bind_register md ge _ parent pl caller _ f st locals b src lf cs m m' fuel d r
    Plan Ctx Body Ret ltac:(rewrite released_reg by discriminate; exact Value) Free
    ltac:(rewrite released_reg by discriminate; exact Clear) Dest Home Member Unique Saved) as (st' & Step & Pending).
  eexists. split; [apply rt_step; exact Step|]. split; [reflexivity|]. split; [exists st'; auto|].
  split; [exact Map|]. split.
  - intros p Away. split; [|now rewrite Map]. destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS).
    apply Bytes. rewrite TLS. lia.
  - split; [exact Bytes|]. intro h. destruct Pending as (Zero & reg & Place & Write).
    split; [now rewrite released_reg by discriminate|]. exists reg. split; [exact Place|]. intro h'.
    destruct (Write h') as (p & q & A & B & [Homes Frame']). exists p,q. split; [exact A|]. split; [exact B|].
    unfold released in *. destruct (packet_bytes c >? 0); constructor; assumption.
Qed.

(** A void return refreshes the caller's volatile registers. The
    caller tests the exception flag without assigning any result. *)
Lemma return_empty {result : FileCall.exit_contract} md outer {rt code} (a : addresses rt code) c ge pc resume f st locals b first
    lf cs prior m fuel rc u links pl caller parent before rest :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let s := call_machine c in
  let pm := lo_place lo (lf_fn lf) in let pd := mkPending CVoid None in
  let l := mkLConfig (mkLFrame f st locals None (Exec b [] JRetVoid)) ((lf,pd)::cs) prior fuel in
  lreachable ge lo first l -> invalidate_locals locals prior = Some m ->
  chain md (call_machine outer) ((lf,pd)::cs) s u links -> frame rc s u -> exit_area rc s u ->
  suspended md (call_machine outer) cs parent before rest caller s s -> body pm caller parent (lf_store lf) before ->
  (stack (call_machine outer) + 8 <= tls s \/ tls s + 24 <= stack s) -> fn_ret f = RVoid ->
  line_at a (caller_pc s) = Some resume ->
  0 <= packet_bytes c -> stack s + 8 + packet_bytes c = get_reg S64 RBP s - depth caller ->
  Abi.lower_function sy (lf_fn lf) = Some pl -> allocated_context sy (lf_fn lf) pl = Some caller ->
  fragment result a c ge lo (fun dst next v => dst = Some (Resume resume) /\
    (exists st', next = mkLConfig (with_store lf st') cs m fuel /\ lstep ge lo l next) /\
    mapped v = mapped u /\ private_change (call_machine outer) u v /\
    (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes v p = bytes u p) /\
    forall h, pending_result (active md parent next) caller None (released (packet_bytes c) h v))
    (rejump_lines rc b None (EJumpPlain (PReturnVoid Plan.Registers))) pc first u.
Proof.
  intros sy lo s pm pd l Skip Pop Chain Frame Area Suspended State Apart Ret Address Pos Stack Plan Ctx.
  eapply numeric_exit; [exact Frame|exact Area|exact Address|].
  intros v Map Bytes Clear D C _ SP BP Top Regs.
  fold s in Bytes.
  set (st' := refresh (lf_store lf) v).
  assert (Step : lstep ge lo l (mkLConfig (with_store lf st') cs m fuel)).
  { eapply lstep_return with (s1:=st') (c':=mkConfig (frame_of lo lf) (callers_of lo cs) m fuel);
      [apply step_next|reflexivity|apply refresh_loses|].
    - cbn -[return_step]. unfold return_step. cbn -[invalidate_locals]. now rewrite Pop.
    - split; [intros n k H [Bad|Bad]; [exact (False_rect _ Bad)|now elim Bad]|reflexivity]. }
  exists (mkLConfig (with_store lf st') cs m fuel). split; [eapply rt_trans; [exact Skip|now apply rt_step]|]. split; [reflexivity|].
  split; [exists st'; auto|]. split; [exact Map|]. split.
  - intros p Away. split; [|now rewrite Map]. destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS).
    apply Bytes. rewrite TLS. lia.
  - split; [exact Bytes|]. intro h. split; [apply clear_bit; now rewrite released_reg by discriminate|]. intro h'.
    exists pl,caller. split; [exact Plan|]. split; [exact Ctx|]. apply flags_body.
    pose proof (released_body md (call_machine outer) lf cs s v parent rest pl caller before (packet_bytes c) h
      Suspended ltac:(intros p Range; rewrite Bytes by lia; exact (suspended_stack _ _ _ _ _ _ _ _ Chain p Range))
      Plan Ctx State BP Top Regs SP Pos Stack) as Body.
    unfold released in *. destruct (packet_bytes c >? 0); exact Body.
Qed.

(** ## Running a fragment inside the file

    A nested call can use only the stack space that the original
    caller supplied. Returning to another function in the same file
    leaves the original call in progress. *)
Lemma keeps_backing {rt code} (a : addresses rt code) c lines :
  (forall line, In line lines -> forall h pc op u j v, backed c u -> file_decode code line = Some op ->
    file_step a h pc line u = Some (Go j,v) -> ~ internal_step a op u -> backed c v) ->
  keeps a (backed c) lines.
Proof.
  intros External line Here h pc op u j v Back Decode Step.
  assert (Dec : internal_step a op u \/ ~ internal_step a op u).
  { destruct op as [o| |extra]; [destruct o| |destruct extra]; cbn [internal_step]; try tauto.
    destruct (line_at _ _); [left; discriminate|right; auto]. }
  destruct Dec as [Internal|Helper]; [|eapply External; eassumption].
  intros x Lent. rewrite (file_step_mapped a h pc line op u j v x Decode Step Internal). now apply Back.
Qed.

(** The decoder recognizes a return only in its bare form. In
    particular, rewriting a local helper call cannot create one. *)
Lemma decoded_ret line : audit_decode (helper_form line) = Some Return -> is_ret line = true.
Proof.
  assert (Bare : forall l, audit_decode l = Some Return -> l = ins0 "ret" []).
  { intros [| |op [suffix|] [|arg [|dst [|third [|fourth rest]]]]|]; try discriminate;
      cbn [audit_decode]; intro D.
    all: try (destruct (String.eqb op "leave"); [discriminate|];
      destruct (String.eqb op "ret") eqn:R; [apply String.eqb_eq in R; subst; reflexivity|]).
    all: unfold audit_target,audit_one,audit_to_register,audit_to_memory,audit_indexed_store,audit_plain,compare_operand in D;
      repeat first [discriminate D | match type of D with
      | option_map _ ?o = _ => destruct o
      | context [match ?v with _ => _ end] => destruct v end]. }
  intro D. apply Bare in D. unfold helper_form in D.
  destruct line as [| |name suf args|]; try discriminate.
  repeat first [discriminate D | solve [rewrite D; reflexivity] |
    match type of D with context [match ?v with _ => _ end] => destruct v end].
Qed.

Lemma never_returned rt name u why v :
  without_return rt name u <> Some (Halt (Procedure why),v).
Proof.
  unfold without_return,runtime_stop. destruct (helper_stop _ _ _); [discriminate|].
  destruct (helper_resume _ _ _); discriminate.
Qed.

Lemma returned_outside {rt code} (a : addresses rt code) h pc line u v op addr :
  file_decode code line = Some op ->
  file_step a h pc line u = Some (Halt (Procedure (Returned addr)),v) -> line_at a addr = None.
Proof.
  unfold file_decode,file_step. destruct (local_call code line); [destruct (_ && _); discriminate|].
  destruct (extra_decode line) as [extra|].
  - destruct extra; cbn [extra_step].
    + destruct (accessible _ _ _); discriminate.
    + destruct (accessible _ _ _); discriminate.
    + destruct (linked_word _ _ _); [destruct (accessible _ _ _)|]; discriminate.
    + destruct (symbol_address _ _); discriminate.
    + destruct (accessible _ _ _); [|discriminate]. destruct (line_at _ _).
      * unfold enter_local. destruct (_ && _); discriminate.
      * destruct (external_at _ _) as [name|]; [|discriminate]. destruct (reporter_reason name); [discriminate|].
        destruct (String.eqb _ _); [discriminate|]. unfold helper_result.
        destruct (call_helper _ _ _); [discriminate|]. intros _ Bad. destruct (never_returned _ _ _ _ _ Bad).
    + discriminate.
    + destruct (capture_input _ _ _); [|discriminate]. unfold helper_result. destruct (call_helper _ _ _); [discriminate|].
      intros _ Bad. destruct (never_returned _ _ _ _ _ Bad).
    + destruct (Amd64Step.step _ _ _); discriminate.
    + discriminate.
    + discriminate.
    + discriminate.
  - destruct (audit_decode (helper_form line)) as [o|] eqn:D; [|discriminate].
    intros Eq. injection Eq as <-. destruct (is_ret line) eqn:Ret.
    + destruct (procedure_step rt h (helper_form line) u) as [[[dst|why] t]|]; try discriminate.
      destruct why; try discriminate. destruct (line_at a _) eqn:E; try discriminate. intros H. injection H as <- <-. exact E.
    + rewrite (audit_decode_sound _ _ _ _ _ D). destruct (audit_step rt h o u) as [[[dst|why] t]|] eqn:Step.
      * cbn [advance_file]. destruct (next_pc _ _ _); discriminate.
      * intro Halt. injection Halt as -> ->. destruct o; try solve [apply decoded_ret in D; congruence].
        all: cbn [audit_step] in Step; try discriminate; repeat match type of Step with
        | context [if ?b then _ else _] => destruct b
        | context [option_map _ ?o] => destruct o; cbn [option_map] in Step
        | context [match Amd64Step.step ?h ?i ?s with _ => _ end] => destruct (Amd64Step.step h i s)
        end; discriminate.
      * unfold procedure_failure. rewrite D. destruct o; try discriminate.
        -- destruct (Amd64Step.step _ _ _) as [|fault]; [|destruct fault]; discriminate.
        -- intro Bad. destruct (never_returned _ _ _ _ _ Bad).
Qed.

(** A local return must use the saved address, which the caller resolves
    inside this file. A failed access stops the whole file regardless
    of which function called the reporter. *)
Definition local_exit (exit : FileCall.exit_contract) :=
  (forall c j v o m, exit c (Returned j) v o m ->
    j = read_at S64 (bytes (call_machine c)) (stack (call_machine c))) /\
  (forall c d v o m, exit c AccessFailure v o m -> exit d AccessFailure v o m).

Lemma local_result T : local_exit (FileCall.result T).
Proof. split; [intros c j v o m H; exact (proj1 (proj2 H))|intros c d v o m H; exact H]. Qed.

Theorem nested_fragment {result : FileCall.exit_contract} (LocalExit : local_exit result) md outer inner cs entry links {rt code} (a : addresses rt code) ge lo post lines pc l u resume :
  chain md (call_machine outer) cs (call_machine inner) entry links -> borrowed outer inner ->
  line_at a (caller_pc (call_machine inner)) = Some resume ->
  fragment result a inner ge lo post lines pc l u -> fragment result a outer ge lo post lines pc l u.
Proof.
  intros Chain Borrow Local. revert pc l u. induction lines as [|line tail IH]; intros pc l u Run; [exact Run|].
  specialize (IH (S pc)).
  destruct line as [[|name]| |op suf args|]; try contradiction; [now apply IH|].
  destruct Run as [(o & Decode & Access) Step]. split.
  - exists o. split; [exact Decode|]. intros p n need Touch. destruct (Access p n need Touch) as [Own|Cap]; [left|now right].
    eapply local_owned; eassumption.
  - intro h. specialize (Step h). destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|] eqn:Run; [| |contradiction].
    + destruct Step as (next & Path & [[-> More]|Exit]); exists next; split; try assumption.
      * left. split; [reflexivity|now apply IH].
      * now right.
    + destruct why as [[addr| |]| | | | |]; try exact Step.
      2: { destruct Step as (last & out & Path & Final & Exit & Fail).
           exists last,out. split; [exact Path|]. split; [exact Final|]. split; [exact Exit|].
           exact (proj2 LocalExit inner outer _ _ _ Fail). }
      destruct Step as (last & outcome & _ & _ & _ & ReturnedHere).
      pose proof (proj1 LocalExit _ _ _ _ _ ReturnedHere) as Eq.
      pose proof (returned_outside _ _ _ _ _ _ _ _ Decode Run) as Outside.
      unfold caller_pc in Local. congruence.
Qed.
