(** A public call and a private call without stack arguments use
    the same moves. A private call with stack arguments also loads
    two extra registers. In both cases we follow the arguments
    across the push of the return address into the callee's homes. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditDecodeProof Amd64File Located Gimso SelectRep SelectFile SelectFragment
  SelectMoves SelectPacket SelectReservation SelectOutgoing SelectWire SelectCall SelectStack.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectTransmit.
From Backend Require Import LocatedAllocation SelectEntry SelectReturn Amd64AuditWorld Amd64StaticUsesLines SelectHomes.
From Backend Require Import SelectDirectPacket.
From Backend Require SelectMixed SelectMixedLoad SelectMixedWire SelectMixedCaller SelectSpanGuard SelectPrivatePacket.

Definition direct_setup rc private ws := if extra_moves private ws then SelectPrivatePacket.setup rc ws else SelectMixedCaller.setup rc ws.
Definition direct_send rc private ws target := direct_setup rc private ws ++ direct_lines rc private [] target.

Lemma send_lines rc private ws target : supported private ws ->
  direct_lines rc private ws target = direct_send rc private ws target ++ release (reservation ws).
Proof.
  intro Types. unfold direct_send,direct_setup. destruct (extra_moves private ws) eqn:Extra.
  - destruct private; [apply SelectPrivatePacket.private_lines|discriminate].
  - destruct (ordinary_moves _ _ Extra) as [->|Zero]; [apply SelectMixedCaller.invoke_lines|].
    destruct private; [now apply private_lines|apply SelectMixedCaller.invoke_lines].
Qed.

Lemma run_direct_setup {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c lo l rc u ge post tail private pc
    e R args xs zs g :
  let s := call_machine c in let ws := Abi.fast_args args in let pop := reservation ws in
  exit_area rc s u -> get_reg S64 RBP u = stack s - 8 -> SelectMixed.mixed rc s u e R args xs zs ->
  map fst (fn_params g) = map arg_class args ->
  (forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P) ->
  forall md, ((List.length zs <= 4)%nat \/ private = direct_mode md g) -> supported private ws ->
  0 <= pop <= stack_slack - 16 -> 8 <= stack u - pop -> limit s <= stack u ->
  stack u <= stack s -> stack u <= at_slot s (depth rc) ->
  (forall p, stack u - pop <= p -> p+8 <= stack u -> accessible S64 p u = true) ->
  (forall v, sources_intact rc s u v -> stack v = stack u - pop ->
    (forall p, p < stack v \/ stack u <= p -> bytes v p = bytes u p) ->
    (forall h addr w, initial w = push_address (prepare private h (tls s) v) addr ->
      paired_at w R (fn_params g) [] (direct_args md g) (bindings g xs)) ->
    fragment result a c ge lo post tail (pc + List.length (direct_setup rc private ws))%nat l v) ->
  fragment result a c ge lo post (direct_setup rc private ws ++ tail) pc l u.
Proof.
  intros s ws pop Area BP Given Params Unique md Mode Types Room Low Floor High Slots Access Done.
  pose proof (SelectMixedLoad.argument_loads a c lo l rc u _ _ _ _ _ Area BP Given) as Loads.
  unfold direct_setup in *. destruct (extra_moves private ws) eqn:Extra.
  - destruct private; [|discriminate]. destruct Mode as [Short|Mode].
    { assert (Zero : reservation ws = 0) by (apply short_packet; unfold ws;
        now rewrite (proj2 (SelectMixed.mixed_size _ _ _ _ _ _ _ _ Given))).
      unfold extra_moves in Extra. rewrite Zero in Extra. discriminate. }
    eapply SelectSpanGuard.prefix_trace.
    + apply (SelectPrivatePacket.build_packet a c lo l rc u ws zs Loads (SelectMixed.mixed_fit _ _ _ _ _ _ _ _ Given));
        fold s pop; try lia; exact Access.
    + intros v (Keep & Stack & Bytes & Packet). apply Done; try assumption. intros h addr w Init.
      unfold direct_args,bindings. rewrite <- Mode. unfold inputs,typed_locations.
      rewrite (SelectMixed.mixed_classes _ _ _ _ _ _ _ _ _ Given Params).
      eapply mixed_bind; [exact Given|exact Params|apply incl_refl|exact Unique|exact (Packet h addr w Init)|].
      intros n. exact (fun p => p).
  - eapply SelectSpanGuard.prefix_trace.
    + apply (SelectMixedCaller.build_packet a c lo l rc u ws zs Loads (SelectMixed.mixed_fit _ _ _ _ _ _ _ _ Given));
        fold s pop; try lia; exact Access.
    + intros v (Keep & Stack & Bytes & Packet). apply Done; try assumption. intros h addr w Init.
      eapply mixed_direct; [exact Given|exact Params|exact Unique| |].
      * destruct Mode as [Short|Mode].
        -- right. apply short_packet. now rewrite (proj2 (SelectMixed.mixed_size _ _ _ _ _ _ _ _ Given)).
        -- rewrite <- Mode. now apply ordinary_moves.
      * rewrite Init. assert (Pre : stack (prepare private h (tls s) v) = stack v) by (destruct private; reflexivity).
        fold pop in Stack. rewrite pushed_stack by lia. replace (stack (prepare private h (tls s) v) - 8 + 8) with (stack v) by lia.
        eapply SelectMixedWire.packet_change; [exact Packet| |destruct private; reflexivity|].
        -- intros r [<-|[<-|[<-|[<-|[]]]]]; destruct private; reflexivity.
        -- intros p P _. unfold push_address. cbn [bytes set_reg set_bytes]. unfold write_at.
           rewrite write_bytes_outside; [destruct private; reflexivity|]. change (Z.of_nat (size_bytes S64)) with 8.
           rewrite wrap_small; [lia|]. pose proof (get_reg_range S64 RSP v). fold (stack v) in H. lia.
Qed.

(** A call pushes the return address just below the arguments. The
    caller keeps its own frame above them, and the callee can read
    every argument from its incoming register or stack slot. *)
Theorem direct_transmit {result : FileCall.exit_contract} md outer {rt code} (a : addresses rt code) c ge pc f st locals b rest j cs m fuel
    res name dst args xs zs R g first bs init pl rc u links d start target :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let s := call_machine c in
  let private := private_callee rc name in let ws := Abi.fast_args args in let pop := reservation ws in
  let saved := mkLFrame f st locals None (Exec b rest j) in let callers := (saved,mkPending res None)::cs in
  let resume := continuation private (pc + List.length (direct_setup rc private ws))%nat in
  lreachable ge lo start (mkLConfig (mkLFrame f st locals None
    (Exec b (Call res (Global name) args::rest) j)) cs m fuel) ->
  chain md outer cs s u links -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (lo_place lo f) rc s st u -> exit_area rc s u -> SelectMixed.mixed rc s u (view (lo_place lo f) st) R args xs zs ->
  supported private ws ->
  find_fn ge name = Some (Semantics.Defined g) -> map fst (fn_params g) = map arg_class args -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P) ->
  (forall entry, packet_at g xs (direct_args md g) entry -> loaded (lo_place lo g) (bindings g xs) (init entry)) ->
  slot (rc_cx rc) KThread = Some d -> fits_signed S32 (-d) = true ->
  0 <= at_slot s d -> limit s - 16 <= at_slot s d -> 8 <= d -> accessible S64 (at_slot s d) u = true ->
  label_pc code target = Some dst -> (resume < List.length code)%nat ->
  (List.length zs <= 4)%nat \/ private = direct_mode md g ->
  0 <= pop <= stack_slack - 16 -> 8 <= stack u - pop -> stack u <= stack s -> limit s <= stack u ->
  (forall p, stack u - pop - 8 <= p -> p + 8 <= stack u -> accessible S64 p u = true) ->
  (stack s + 8 <= tls s \/ tls s + 24 <= stack u - pop - 8) -> read_at S64 (bytes u) (tls s) = limit s ->
  (forall p, private_word rc s p -> stack u <= p /\ p <= stack s) ->
  (rc_framed rc = true -> frame_link rc s <> 0 /\ frame_link rc s <> tls s + 16) ->
  fragment result a c ge lo (fun dest next entry => dest = Some (Named target) /\
    next = entry_state g (init entry) first callers m fuel /\ caller_pc entry = address_of a resume /\
    stack entry = stack u - pop - 8 /\ stack u = get_reg S64 RBP entry - depth rc /\ mapped entry = mapped u /\
    (forall p, p < stack entry \/ stack u <= p -> bytes entry p = bytes u p) /\
    (suspended md outer cs s u links rc entry entry /\ chain md outer callers entry entry
      (if rc_framed rc then frame_link rc s :: links else links)) /\
    forall w, initial w = entry -> paired_at w R (fn_params g) [] (direct_args md g) (bindings g xs))
    (direct_send rc private ws target) pc start u.
Proof.
  intros sy lo s private ws pop saved callers resume Prefix Chain Plan Ctx State Area Given Types Find Params Blocks Fixed Unique
    Loaded Slot Fits Low Floor D Map Label Bound Mode Room Enough High Limit Access Apart Read Slots Link.
  pose proof (body_frame _ _ _ _ _ State) as Frame. destruct Frame as (BP & SP & _ & _ & Words).
  unfold direct_send. eapply (run_direct_setup a c lo start rc u ge _ _ private pc _ _ _ _ _ g Area BP Given Params Unique md Mode Types Room); fold s ws pop; try lia.
  - intros; apply Access; lia.
  - intros v (Cells & M & Base & Reg) Stack Bytes Packet.
    set (arrive := fun h => push_address (prepare private h (tls s) v) (address_of a resume)).
    assert (Incoming : forall h w, initial w = arrive h -> paired_at w R (fn_params g) [] (direct_args md g) (bindings g xs)).
    { intros h w Init. exact (Packet h _ w Init). }
    set (next := fun h => entry_state g (init (arrive h)) first callers m fuel).
    assert (Reach : forall h, lreachable ge lo start (next h)).
    { intro h. eapply rt_trans; [exact Prefix|]. apply rt_step. eapply suspend with (g:=g) (xs:=xs)
        (fr:=Semantics.mkFrame g (bindings g xs) (map (fun xs => (fst xs,None)) (local_objects g)) None
          (Enter (b_label first) None)); [exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Given)|exact Find| |].
      - apply (packet_frame_at _ _ bs _); try assumption. apply (f_equal (@List.length class)) in Params. rewrite !length_map in Params.
        now rewrite (proj1 (SelectMixed.mixed_size _ _ _ _ _ _ _ _ Given)),Params.
      - apply Loaded. intros w Init. exact (packet_pair _ _ _ R (Incoming h w Init)). }
    apply (fast_entry a c ge lo _ _ rc d private target dst v start next Slot Fits); fold s; try assumption; try lia.
    + unfold contents. rewrite (read_at_agree S64 _ (bytes u)).
      * apply Words. right. right. left. exists d. auto.
      * intros. apply Bytes. right. destruct (Slots (at_slot s d) ltac:(left; exists KThread,d; auto)). fold s. lia.
    + unfold accessible. now rewrite M.
    + unfold accessible. rewrite M. apply Access; lia.
    + intro h. fold resume. fold (arrive h). split; [reflexivity|]. split; [reflexivity|]. split; [now apply saved_address|].
      assert (Pre : stack (prepare private h (tls s) v) = stack v) by (destruct private; reflexivity).
      assert (New : stack (arrive h) = stack u - pop - 8) by (unfold arrive; rewrite pushed_stack; lia).
      split; [exact New|]. split.
      * destruct private; change (stack u = get_reg S64 RBP v - depth rc); rewrite Base,BP,SP; reflexivity.
      * split; [destruct private; exact M|]. split.
        -- intros p Outside. unfold arrive,push_address. cbn [bytes set_reg set_bytes]. unfold write_at.
           rewrite write_bytes_outside.
           ++ destruct private; apply Bytes; lia.
           ++ change (Z.of_nat (size_bytes S64)) with 8. rewrite wrap_small; [lia|].
              pose proof (get_reg_range S64 RSP v). fold (stack v) in H. lia.
        -- split; [|apply Incoming]. eapply push_packet_frame with (before:=u) (pl:=pl); try eassumption; try lia.
           ++ destruct private; change (get_reg S64 RDI (set_reg S64 RDI (tls s) v) = tls s);
                rewrite get_set_reg_same by easy; apply wrap_wrap.
           ++ intros p H _. destruct private; now apply Bytes.
           ++ destruct private; exact Base.
           ++ intros r CS. destruct private,r; apply Reg.
Qed.
