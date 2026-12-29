(** A caller passes its extra words on the stack. The thunk saves
    those words across the getter and builds a second packet below
    its own frame. Both packets must fit before the callee can check
    the stack limit. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditWorld Amd64AuditInterface
  Amd64StaticUsesLines Amd64AllocatedHome Located LocatedAllocation Gimso SelectRep
  SelectFile SelectFragment SelectStack SelectMoves SelectEntry SelectReturn SelectCall
  SelectInstall SelectHomes SelectPacket SelectWire SelectReservation SelectOutgoing SelectTransmit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition import_pop args := reservation (Abi.fast_args args).
Definition import_alloc args := round16 (8 + 8 * Zlength (Abi.fast_args args)).
Definition import_room args := 2 * import_pop args + import_alloc args + 48 <=? stack_slack.

Lemma import_alloc_nonnegative args : 0 <= import_alloc args.
Proof.
  unfold import_alloc,round16,fifteen,sixteen. rewrite Zlength_correct.
  apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia.
Qed.

(** The two calls each push a return address. The thunk saves three
    registers and the callee pushes its frame pointer. The caller
    checks these six words without knowing the callee's frame size. *)
Lemma import_bounds args before entry child lim :
  import_room args = true -> 0 <= import_pop args -> lim <= before ->
  entry + 8 + import_pop args = before ->
  child + 8 + import_pop args + import_alloc args + 24 = entry ->
  lim - stack_slack + 24 <= entry /\ lim - stack_slack + 8 <= child /\
  child + 8 + import_pop args <= entry - 24 /\
  lim <= child + 2 * import_pop args + import_alloc args + 40.
Proof.
  unfold import_room. rewrite Z.leb_le. intros Room Pop Floor Entry Child.
  pose proof (import_alloc_nonnegative args). lia.
Qed.

(** The interface counts the callee's frame and another 24 bytes.
    The link check covers the subtraction before the overflow test. *)
Lemma import_depth args child spec :
  2 * import_pop args + import_alloc args + 24 + stack_depth (bounds spec) <= stack_slack ->
  limit child <= stack child + 2 * import_pop args + import_alloc args + 40 ->
  0 <= limit child - stack_slack -> stack_depth (bounds spec) <= stack child + 16.
Proof. lia. Qed.

Lemma import_inputs rc s u e R args xs zs f : packed rc s u e R args xs zs ->
  map fst (fn_params f) = map arg_class args ->
  0 <= import_pop args /\ forall i, In (LocStack i) (inputs f) -> 0 <= i /\ 8*i + 8 <= import_pop args.
Proof.
  intros Given Params. unfold import_pop,inputs,typed_locations.
  rewrite (packed_classes _ _ _ _ _ _ _ _ _ Given Params).
  assert (Types : Forall (fun w => float_class (word_class w) = false) (Abi.fast_args args)).
  { clear Params. induction Given; [constructor|destruct half|]; unfold Abi.fast_args in *;
      cbn; repeat constructor; assumption. }
  exact (proj2 (proj2 (reservation_size _ Types))).
Qed.

(** Both sides bind arguments in order. If a name occurs twice, the
    last binding wins on both sides. The caller therefore needs only
    the classes of the parameters in the other file. *)
Lemma import_received rc s u e R args xs zs f w : packed rc s u e R args xs zs ->
  map fst (fn_params f) = map arg_class args ->
  (forall r, In r (firstn (List.length zs) bank) -> get_reg S64 (snd r) (initial w) = get_reg S64 (snd r) (place bank zs u)) ->
  overflow_words false (initial w) (skipn 4 zs) ->
  paired w (fun low cap => exists lw, incoming w low = Some lw /\ R lw cap) (args_of f) (bindings f xs).
Proof.
  intros Given Params Regs Extra.
  pose proof (direct_words false _ _ _ _ _ _ _ _ _ _ Given Params Regs Extra) as All.
  change (map (direct_location false) (inputs f)) with (map (fun x => x) (inputs f)) in All.
  rewrite map_id in All. clear Regs Extra. unfold args_of,bindings.
  set (root := fun low cap => exists lw, incoming w low = Some lw /\ R lw cap).
  enough (forall src env, paired w root src env -> paired w root (sources (fn_params f) (inputs f) src)
    (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine (fn_params f) xs) env)) as Bind
    by (apply Bind; now intros n).
  revert Params All. generalize (fn_params f), (inputs f). induction Given;
    intros [|[k n] ps] ls Eq Lines src0 env Old; try discriminate.
  - exact Old.
  - injection Eq as -> Tail. inversion Lines as [|l z more zs' Word Rest]; subst.
    destruct half; cbn [sources combine fold_left fst snd].
    all: eapply IHGiven; [exact Tail|exact Rest|apply paired_put; [exact Old|]].
    + cbn [describes]. rewrite Word. cbn [option_map width]. now rewrite wrap_wrap.
    + exact Word.
  - injection Eq as -> Tail. inversion Lines as [|addr z more zs' Word Rest]; subst.
    inversion Rest as [|low z tail ys Lower End]; subst. cbn [sources combine fold_left fst snd].
    eapply IHGiven; [exact Tail|exact End|apply paired_put; [exact Old|]].
    split; [exact Word|now exists lw].
Qed.

(** The caller cannot use the result until the imported function
    returns. While the thunk looks up that function, the IR still
    points to the call. *)
Theorem import_transmit {functions : FileCall.table} md outer {rt code} (a : addresses rt code) c ge pc l at_call
    saved pd args xs zs R pl rc u links d target dst :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let s := call_machine c in
  let f := lf_fn saved in let st := lf_store saved in let cs := lc_callers l in
  let ws := Abi.fast_args args in let pop := import_pop args in
  let resume := continuation false (pc + List.length (setup_lines rc false ws))%nat in
  lreachable ge lo l at_call -> chain md outer cs s u links -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (lo_place lo f) rc s st u -> exit_area rc s u -> packed rc s u (view (lo_place lo f) st) R args xs zs ->
  slot (rc_cx rc) KThread = Some d -> fits_signed S32 (-d) = true ->
  0 <= at_slot s d -> limit s - 16 <= at_slot s d -> 8 <= d -> accessible S64 (at_slot s d) u = true ->
  label_pc code target = Some dst -> (resume < List.length code)%nat ->
  import_room args = true -> 0 <= limit s - stack_slack -> stack u <= stack s -> limit s <= stack u ->
  (forall p, stack u - pop - 8 <= p -> p + 8 <= stack u -> accessible S64 p u = true) ->
  (stack s + 8 <= tls s \/ tls s + 24 <= stack u - pop - 8) -> read_at S64 (bytes u) (tls s) = limit s ->
  (forall p, private_word rc s p -> stack u <= p /\ p <= stack s) ->
  rc_framed rc = true -> frame_link rc s <> 0 -> frame_link rc s <> tls s + 16 ->
  fragment (FileCall.result functions) a c ge lo (fun dest next entry => dest = Some (Named target) /\
    next = at_call /\ caller_pc entry = address_of a resume /\
    stack entry + 8 + pop = stack u /\ stack u = get_reg S64 RBP entry - depth rc /\ mapped entry = mapped u /\
    (forall p, p < stack entry \/ stack u <= p -> bytes entry p = bytes u p) /\
    (suspended md outer cs s u links rc entry entry /\
    chain md outer ((saved,pd)::cs) entry entry (frame_link rc s :: links)) /\
    (forall r, In r bank -> get_reg S64 (snd r) entry = get_reg S64 (snd r) (place bank zs u)) /\
    overflow_words false entry (skipn 4 zs)) (transmit rc false ws target) pc l u.
Proof.
  intros sy lo s f st cs ws pop resume Path Chain Plan Ctx State Area Given Slot Fits Low Floor D Map Label Bound
    Guard Safe High Limit Access Apart Read Slots Framed Link Away.
  destruct (body_frame _ _ _ _ _ State) as (BP & SP & _ & _ & Words).
  pose proof (packed_loads a c lo l rc u Area BP _ _ _ _ _ Given) as Loads.
  assert (Types : Forall (fun w => float_class (word_class w) = false) ws).
  { clear -Loads. unfold ws. induction Loads as [|[k src] z more tail Head Rest IH]; constructor; auto.
    destruct Head as [[->| ->] _]; reflexivity. }
  pose proof (proj1 (proj2 (proj2 (reservation_size _ Types)))) as Pos.
  unfold import_room in Guard. apply Z.leb_le in Guard. pose proof (import_alloc_nonnegative args).
  change (0 <= pop) in Pos. fold pop in Guard.
  assert (Room : 0 <= pop <= stack_slack - 16) by lia.
  unfold transmit. eapply (run_setup a c lo l rc u _ _ _ _ _ _ _ Loads Room); fold s ws; try change (reservation ws) with pop; try lia.
  - intros; apply Access; lia.
  - intros v (Cells & M & Base & Reg) Stack Bytes Bank Extra. change (stack v = stack u - pop) in Stack.
    apply (fast_entry a c ge lo _ _ rc d false target dst v l (fun _ => at_call) Slot Fits); fold s; try assumption; try lia.
    + unfold contents. rewrite (read_at_agree S64 _ (bytes u)).
      * apply Words. right. right. left. exists d. auto.
      * intros. apply Bytes. right. destruct (Slots (at_slot s d) ltac:(left; exists KThread,d; auto)). fold s. lia.
    + unfold accessible. now rewrite M.
    + unfold accessible. rewrite M. apply Access; lia.
    + intro. exact Path.
    + intro h. fold resume. split; [reflexivity|]. split; [reflexivity|]. split; [now apply saved_address|].
      assert (Pre : stack (prepare false h (tls s) v) = stack v) by reflexivity.
      rewrite pushed_stack by lia. split; [lia|]. split.
      * change (stack u = get_reg S64 RBP v - depth rc). rewrite Base,BP,SP. reflexivity.
      * split; [exact M|]. split.
        -- intros p Outside. unfold push_address. cbn [bytes set_reg set_bytes]. unfold write_at.
           rewrite write_bytes_outside.
           ++ apply Bytes. lia.
           ++ change (Z.of_nat (size_bytes S64)) with 8. rewrite wrap_small; [lia|].
              pose proof (get_reg_range S64 RSP v). fold (stack v) in H0. lia.
        -- split.
           ++ replace (frame_link rc s :: links) with (if rc_framed rc then frame_link rc s :: links else links) by now rewrite Framed.
              eapply push_packet_frame with (before:=u) (pl:=pl); try eassumption; try lia.
              ** change (get_reg S64 RDI (set_reg S64 RDI (tls s) v) = tls s).
                 rewrite get_set_reg_same by easy. apply wrap_wrap.
              ** intros r CS. destruct r; apply Reg.
           ++ split; [|apply Extra; lia]. intros r Lane. rewrite <- Bank by exact Lane.
              destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; reflexivity.
Qed.
