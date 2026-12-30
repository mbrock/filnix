(** A redirected call leaves the file before the local [[thunk]] runs.
    We stop the argument moves just before the call, when the stack
    arguments are in place and the closure register is zero. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout EmitInst Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditDecodeProof Amd64AllocatedHome Amd64StaticUsesLines Amd64EmitStack Amd64NativeHeap Amd64AuditWorld Amd64File
  Located LocatedAllocation Gimso SelectHeap SelectRep SelectStack SelectFile SelectFragment SelectCopy SelectMoves
  SelectReturn SelectEntry SelectFlight SelectHomes SelectPacket SelectRelease SelectCall SelectReservation
  SelectMixed SelectMixedLoad SelectMixedWire SelectMixedCaller SelectSpanGuard SelectImportPacket SelectRouting.
From Backend Require ImageLibraryLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition prefix rc ws d := setup rc ws ++
  [ins "mov" "q" [Layout.mem (-d) "rbp";reg "rdi"];ins "xor" "l" [reg "esi";reg "esi"]].

Lemma split_call rc ws d name : slot (rc_cx rc) KThread = Some d ->
  SelectMixedCaller.invoke rc ws name = prefix rc ws d ++ [ins0 "call" [sym name]].
Proof.
  intro Slot. unfold SelectMixedCaller.invoke,prefix. rewrite <- app_assoc.
  unfold direct_lines,rfast_call. cbn [typed_locations map bank_locations].
  unfold entry_call,slot_load,with_slot. now rewrite Slot.
Qed.

Lemma local {rt code} {a : addresses rt code} (mode : routing a) rc ws d : stays_on mode (prefix rc ws d).
Proof.
  apply ImageLibraryLines.plain. unfold prefix,setup. rewrite !ImageLibraryLines.append.
  split; [split; [unfold reserve; destruct (_ >? _); reflexivity|apply ImageLibraryLines.moves]|reflexivity].
Qed.

Definition prepared s u args zs k v := let pop := import_pop args in
  mapped v = mapped u /\ stack v + pop = stack u /\ tls v = tls s /\
  (forall x, x < stack v \/ stack u <= x -> bytes v x = bytes u x) /\ get_reg S64 RBP v = get_reg S64 RBP u /\
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) /\
  get_reg S64 RSI v = 0 /\ limit v <= stack v + pop /\ 8 <= stack v /\ accessible S64 (stack v-8) v = true /\
  packet (Abi.fast_args args) zs (push_address v k) (stack (push_address v k)+8).

Lemma send {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc l next
    args xs zs R rc u e d k :
  let s := call_machine c in let ws := Abi.fast_args args in let pop := import_pop args in
  lreachable ge lo l next -> frame rc s u -> exit_area rc s u -> mixed rc s u e R args xs zs ->
  slot (rc_cx rc) KThread = Some d -> fits_signed S32 (-d) = true ->
  0 <= at_slot s d -> limit s - 16 <= at_slot s d -> 8 <= d -> accessible S64 (at_slot s d) u = true ->
  0 <= pop <= stack_slack - 16 -> 0 <= limit s - stack_slack -> stack u <= stack s -> limit s <= stack u ->
  (forall p, stack u - pop - 8 <= p -> p + 8 <= stack u -> accessible S64 p u = true) ->
  (stack s + 8 <= tls s \/ tls s + 24 <= stack u - pop - 8) -> read_at S64 (bytes u) (tls s) = limit s ->
  (forall p, private_word rc s p -> stack u <= p /\ p <= stack s) ->
  fragment result a c ge lo (fun dst here v => dst = None /\ here = next /\ prepared s u args zs k v)
    (prefix rc ws d) pc l u.
Proof.
  intros s ws pop Path (BP & SP & _ & _ & Words) Area Given Slot Fits Low Floor D Map Room Safe High Limit Access Apart Read Slots.
  pose proof (argument_loads a c lo l rc u _ _ _ _ _ Area BP Given) as Loads.
  unfold prefix. eapply prefix_trace.
  - apply (build_packet a c lo l rc u ws zs Loads (mixed_fit _ _ _ _ _ _ _ _ Given)); fold s; change (reservation ws) with pop; try lia.
    intros; apply Access; lia.
  - intros v ((_ & M & Base & Reg) & Stack & Bytes & Packet). change (stack v = stack u - pop) in Stack.
    assert (Addr : effective_address (mkAddress RBP (-d)) v = at_slot s d).
    { unfold effective_address. cbn [address_base address_displacement].
      pose proof (get_reg_range S64 RBP u). rewrite Base,BP,wrap_small; unfold at_slot in *; lia. }
    assert (Thread : contents s v d = tls s).
    { unfold contents. rewrite (read_at_agree S64 _ (bytes u)).
      - apply Words. right. right. left. exists d. auto.
      - intros. apply Bytes. right. destruct (Slots (at_slot s d) ltac:(left; exists KThread,d; auto)). lia. }
    set (t := set_reg S64 RDI (tls s) v).
    assert (Load : moves a c lo l v [ins "mov" "q" [Layout.mem (-d) "rbp";reg "rdi"]] t).
    { eapply decoded_move; [auto|exact (decode_stack_load _ "rdi" RDI Fits eq_refl)| |].
      - intros p n r Touch. cbn [attempted touches ordinary_footprint] in Touch.
        rewrite Addr in Touch. injection Touch as <- <- <-. left. split; [fold s; unfold stack_slack; lia|].
        split; [change (at_slot s d + 8 <= stack s + 8); unfold at_slot; lia|discriminate].
      - intro h. cbn [Amd64Step.step]. rewrite Addr. unfold accessible. rewrite M. unfold accessible in Map. rewrite Map.
        unfold contents in Thread. now rewrite Thread. }
    destruct Load as (? & ? & ? & E & Allowed & Run). injection E as <- <- <-.
    split; [exact Allowed|]. intro h. rewrite Run. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    split.
    { exists (Basic (Ordinary (IBinary BXor S32 (SReg RSI) RSI))). split; [reflexivity|].
      intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate. }
    intro h'. set (j := (pc + List.length (setup rc ws))%nat).
    assert (Step : file_step a h' (S j) (ins "xor" "l" [reg "esi";reg "esi"]) t =
      Some (Go (S (S j)),prepare false h' (tls s) v)).
    { unfold prepare. fold t. rewrite <- (Z.lxor_nilpotent (get_reg S32 RSI t)) at 1. reflexivity. }
    rewrite Step. exists next. split; [exact Path|]. left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    set (out := prepare false h' (tls s) v).
    assert (T : tls out = tls s).
    { change (get_reg S64 RDI (set_reg S64 RDI (tls s) v) = tls s). rewrite get_set_reg_same by easy. apply wrap_wrap. }
    assert (U : stack out = stack v) by reflexivity.
    split; [exact M|]. split; [lia|]. split; [exact T|]. split; [exact Bytes|]. split; [exact Base|].
    split; [intros r _; destruct r; apply Reg|]. split; [reflexivity|]. split.
    + unfold limit at 1. rewrite T. change (read_at S64 (bytes v) (tls s) <= stack out + pop).
      rewrite (read_at_agree S64 _ (bytes u)),Read; [lia|].
      intros i I. change (0 <= i < 8) in I. apply Bytes. lia.
    + split; [lia|]. split; [unfold accessible; change (mapped out) with (mapped v); rewrite M; apply Access; lia|].
      rewrite pushed_stack by lia. replace (stack out - 8 + 8) with (stack v) by lia.
      eapply packet_change; [exact Packet| |reflexivity|].
      * intros r [<-|[<-|[<-|[<-|[]]]]]; reflexivity.
      * intros p P _. unfold push_address. cbn [bytes set_reg set_bytes]. unfold write_at.
        rewrite write_bytes_outside; [reflexivity|]. change (Z.of_nat (size_bytes S64)) with 8.
        rewrite wrap_small; [lia|]. pose proof (get_reg_range S64 RSP v) as Range. fold (stack v) in Range. lia.
Qed.
