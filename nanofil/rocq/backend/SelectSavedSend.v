(** A buffered call pushes its return address below the result area
    and the argument packet. The caller keeps its saved registers
    and the collector can still read its slots above that packet. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout EmitInst EmitObject Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File
  Amd64AuditCompiler Amd64StaticUsesLines Amd64Survives Amd64AllocatedHome Located LocatedAllocation
  Gimso SelectTerms SelectRep SelectStack SelectCall SelectReturn SelectInv SelectLocal SelectMap
  SelectRetained ResultArea ResultExit SelectBuffer.
From Backend Require SelectSuspended SelectRuntime SelectSavedMap SelectMapActive SelectBufferCall SelectPollLayout.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition setup rc n ws := ins "sub" "q" [imm (buffer_bytes n); reg "rsp"] :: area_setup rc n ws.

(** Neither argument bank uses the callee-saved registers as scratch.
    The last three instructions write only RSI, RDI and EDX. *)
Lemma registers {rt code} (a : addresses rt code) rc n ws u v :
  0 <= n -> buffer_bytes n + packet n ws <= stack u -> passes a (setup rc n ws) u v ->
  forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) (taken v) = get_reg S64 (home_register r) u.
Proof.
  intros N Room Run r Saved. pose proof (buffer_holds n N) as Hold.
  destruct (packet_range n ws) as [Pos Each]. pose proof (get_reg_range S64 RSP u) as Ru. unfold stack in Room.
  change (passes a ([ins "sub" "q" [imm (buffer_bytes n); reg "rsp"]] ++ area_setup rc n ws) u v) in Run.
  apply passes_app in Run as (u1 & R1 & Run).
  destruct (stack_arith a _ _ _ _ (or_introl eq_refl) R1) as (_ & _ & S1 & Q1).
  cbn [String.eqb Ascii.eqb Bool.eqb] in S1. rewrite (wrap_small S64 (buffer_bytes n)),wrap_small in S1 by lia.
  unfold area_setup in Run. cbv zeta in Run. apply passes_app in Run as (u2 & R2 & Run).
  assert (E : get_reg S64 RSP u2 = get_reg S64 RSP u1 - packet n ws /\
    forall q, q <> RSP -> get_reg S64 q u2 = get_reg S64 q u1).
  { unfold reserve_stack in R2. destruct (packet n ws >? 0) eqn:P.
    - destruct (stack_arith a _ _ _ _ (or_introl eq_refl) R2) as (_ & _ & S2 & Q2).
      cbn [String.eqb Ascii.eqb Bool.eqb] in S2. rewrite (wrap_small S64 (packet n ws)),wrap_small in S2 by lia. auto.
    - inversion R2; subst. rewrite Z.gtb_ltb in P. apply Z.ltb_ge in P. split; [lia|auto]. }
  destruct E as [S2 Q2]. set (m := packet n ws) in *.
  apply passes_app in Run as (u3 & R3 & Run). apply (stack_args_run a rc m) in R3; [|exact Each|lia].
  apply passes_app in Run as (u4 & R4 & Run). apply (register_args_run a rc m) in R4; [|apply bank_lanes; cbn; intuition].
  pose proof (steady_trans m _ _ _ R3 R4) as (_ & Q4 & _).
  apply passes_app in Run as (u5 & R5 & Run). unfold slot_load,with_slot in R5.
  destruct (slot _ KThread); [|destruct (passes_one a _ _ _ R5) as (? & ? & ? & D & _); discriminate].
  apply (load_run a _ _ RSI _ RBP) in R5; [|reflexivity|reflexivity].
  change (passes a ([ins "lea" "q" [mem m "rsp";reg "rdi"]] ++ [ins "xor" "l" [reg "edx";reg "edx"]]) u5 v) in Run.
  apply passes_app in Run as (u6 & R6 & Run). apply lea_run in R6.
  assert (Last : steady m u6 v).
  { eapply steady_harmless; [|exact Run]. apply one_line. intros op D. left. cbn in D. injection D as <-.
    eexists _,_. split; [reflexivity|]. split; [reflexivity|]. cbn; tauto. }
  destruct Last as (_ & Q6 & _).
  assert (NS : ~ In (home_register r) scratch) by (destruct r; cbn; intuition discriminate).
  unfold taken. rewrite !get_set_reg_other by (destruct r; discriminate). rewrite Q6 by exact NS.
  rewrite R6,R5,!get_set_reg_other by (destruct r; discriminate). rewrite Q4 by exact NS.
  rewrite Q2,Q1 by (destruct r; discriminate). reflexivity.
Qed.

Lemma push {rt code} (a : addresses rt code) h pc g sig dst v e :
  file_decode code (area_call g sig) = Some (Direct dst) ->
  file_step a h pc (area_call g sig) v = Some (Go dst,e) -> e = push_address v (address_of a (S pc)).
Proof.
  intros D Step. unfold file_decode in D. unfold file_step in Step.
  destruct (local_call code (area_call g sig)) as [q|].
  - change (enter_local a pc q v = Some (Go dst,e)) in Step. unfold enter_local in Step.
    cbv zeta in Step. destruct (_ && _); [|discriminate]. now injection Step as _ <-.
  - destruct (extra_decode _); [discriminate D|]. destruct (audit_decode _); discriminate D.
Qed.

(** We push the saved address on a copy of the outgoing machine
    with the thread already in RDI. The actual push and register
    moves produce the same bytes, so the chain protects the real
    machine without changing the caller's frame invariant. *)
Theorem send w md os rt (a : addresses rt (output_lines os)) outer l parent u K ro arrays
    pl rc lf pd c n ws v h pc g sig dst :
  let o := call_machine outer in let f := lf_fn (lc_frame l) in let cs := lc_callers l in
  let s := entry c in let t := push_address (taken v) (address_of a (S pc)) in
  let grant := fun x => stack u - buffer_bytes n <= x < stack u in
  validated md -> SelectRuntime.ready w md outer -> SelectRuntime.honest w rt ->
  active_frame w md os a outer parent l u -> backed outer u -> retained_on w md outer l u K ro arrays ->
  mapped_slots w o K (lc_mem l) u -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> lf_fn lf = f -> lf_store lf = lf_store (lc_frame l) -> SelectSuspended.call_suffix lf ->
  call_memory c = lc_mem l -> 0 <= n -> buffer_bytes n + packet n ws + 8 <= stack_slack ->
  packet n ws = packet n (incoming_words c) -> passes a (setup rc n ws) u v ->
  file_decode (output_lines os) (area_call g sig) = Some (Direct dst) ->
  file_step a h pc (area_call g sig) v = Some (Go dst,call_machine c) ->
  (exists ls, suspended md o cs parent u ls rc s s /\
    chain md o ((lf,pd)::cs) t s (frame_link rc parent::ls) /\
    Forall2 (SelectSuspended.caller md rt s) ((lf,pd)::cs) (frame_link rc parent::ls)) /\
  callers_linked w o s s /\ backed outer s /\ retained_on w md outer l s K ro arrays /\
  loan grant c n /\ base c <= stack o /\ limit s = limit o /\ tls s = tls o /\
  scan_shape w s (tls s) (stack s+8) (top_link s s) (SelectRuntime.word_at s (top_link s s+8)) /\
  mapped_slots w o K (call_memory c) s /\ SelectRuntime.metadata_kept w u s /\
  area_passed rc n ws u v /\ enters v (call_machine c) /\ limit s - stack_slack + 8 <= stack s /\ stack s mod 16 = 8.
Proof.
  intros o f cs s t grant Valid Ready Honest State Back Heap Slots Member Plan Ctx Framed Fn Store Suffix Mem N Small Packet Run Decode Step.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (here _ _ _ _ _ _ _ _ State) as (p & r & P & C & Body).
  fold f in P,C,Body. assert (p = pl) by congruence. subst p. assert (r = rc) by congruence. subst r.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (SelectInv.area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & Thread). fold o in High,Lim,Thread.
  pose proof (limit_apart w md outer o u [] [] Ready (chain_nil _ _ _)) as Far. fold o in Far.
  destruct (area_room w md outer rc n ws parent u Ready Frame Area Lim Small) as [Low Room]. fold o in Low.
  pose proof (area_sent a rc n ws u v N ltac:(fold (stack u); lia) Run) as Passed.
  pose proof (passed_stack _ _ _ _ _ Passed) as SP. fold (stack u) (stack v) in SP.
  pose proof (buffer_holds n N) as Hold. pose proof (proj1 (packet_range n ws)) as Pos.
  pose proof (direct_entry a h pc g sig dst v _ _ ltac:(lia) Decode Step) as Entered.
  pose proof (push a h pc g sig dst v _ Decode Step) as Push.
  destruct (SelectBufferCall.from_caller w md outer c rt rc n ws parent u v l _ pl Ready State Back
    Plan Ctx Framed Small Passed Entered Packet N) as (Loan & TLS & Limit & Bounds & _).
  fold grant in Loan. fold s o in TLS,Limit,Bounds.
  destruct (SelectSavedMap.anchor v (address_of a (S pc))) as (SP' & TLS' & _ & Head).
  rewrite <- Push in SP',TLS',Head. fold t (entry c) s in SP',TLS',Head.
  assert (Bytes : bytes t = bytes s) by (unfold s,entry; rewrite Push; reflexivity).
  assert (Map : mapped s = mapped u) by exact (eq_trans (entered_map _ _ Entered) (passed_map _ _ _ _ _ Passed)).
  assert (Stack : stack s = stack v - 8) by exact (eq_trans (proj1 (taken_facts _)) (entered_stack _ _ Entered)).
  assert (Top : stack u <= stack parent).
  { pose proof (exit_nonneg _ _ _ Area). rewrite (proj1 (proj2 Frame)). unfold at_slot. lia. }
  assert (Same : forall x, x < stack s \/ stack u <= x -> bytes s x = bytes u x).
  { intros x X. unfold s,entry. rewrite (proj1 (proj2 (proj2 (proj2 (taken_facts _))))),
      (entered_bytes _ _ Entered),(passed_bytes _ _ _ _ _ Passed) by (fold (stack u); lia). reflexivity. }
  assert (Change : private_change o u s).
  { intros x Away. split; [apply Same; lia|now rewrite Map]. }
  pose proof (private_metadata _ _ _ _ _ Ready Change) as Meta.
  pose proof (retained_change _ _ _ _ _ _ _ _ _ Ready Heap Map Change) as New.
  pose proof (metadata_at _ _ _ _ _ _ _ _ New) as Full.
  assert (Back' : backed outer s) by (intros x X; rewrite Map; now apply Back).
  destruct (taken_facts v) as (Vsp & _ & Vbp & Vbytes & _).
  assert (Vtls : tls (taken v) = tls parent) by (unfold t in TLS'; rewrite pushed_tls in TLS'; congruence).
  assert (Link : frame_link rc parent <> 0 /\ frame_link rc parent <> tls parent + 16).
  { pose proof (proj1 (exit_link _ _ _ Area Framed)). pose proof (exit_low _ _ _ Area).
    pose proof (exit_apart _ _ _ Area). unfold frame_link,at_slot in *. lia. }
  pose proof (private_bounds md f pl rc parent u Valid Member Plan Ctx Framed Area) as Private.
  destruct (push_packet_frame md o cs parent u ls lf pd pl rc (taken v) (address_of a (S pc)) Chain
    ltac:(now rewrite Fn) ltac:(now rewrite Fn) ltac:(now rewrite Fn,Store) Top ltac:(lia) Vtls
    ltac:(intros x X _; rewrite Vbytes; apply (passed_bytes _ _ _ _ _ Passed); fold (stack u); lia)
    (eq_trans Vbp (passed_base _ _ _ _ _ Passed)) (registers a rc n ws u v N ltac:(lia) Run)
    ltac:(lia) (current_limit _ _ _ _ _ _ _ _ State) ltac:(rewrite (proj1 (proj2 Frame)); exact Private)
    (fun _ => Link)) as [Saved Child].
  rewrite Framed in Child. fold t in Child,Saved.
  assert (At : suspended md o cs parent u ls rc t s).
  { destruct Saved as (Tail & Intact & Rest). split; [exact (chain_bytes _ _ _ _ _ _ _ Tail (eq_sym Bytes))|].
    split; [unfold SelectRep.intact; now rewrite <- Bytes|exact Rest]. }
  pose proof (chain_bytes _ _ _ _ _ _ _ Child (eq_sym Bytes)) as Live.
  destruct (suspend_links w md rt outer cs parent u ls lf pd pl rc t s Ready Honest Full Chain Parents
    (keep_links _ _ _ _ _ _ Ready (links _ _ _ _ _ _ _ _ State) Change ltac:(intros; apply Same; lia))
    ltac:(now rewrite Fn) Suffix ltac:(now rewrite Fn) ltac:(now rewrite Fn) Framed Frame Area
    ltac:(rewrite Fn; exact (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed))
    At SP' TLS' Bytes ltac:(fold o; lia)) as [Count Linked].
  assert (Keep : mapped_slots w o K (call_memory c) s).
  { rewrite Mem. refine (SelectMapActive.push_map w md os rt a outer parent l u K ro arrays s Valid Ready
      (SelectRuntime.linked_origins _ _ Honest) Back Member State Heap Slots Map Meta _ (fun x X _ => Same x (or_intror X))).
    apply read_at_agree. intros i I. cbn in I. apply Same. lia. }
  assert (Actual : suspended md o cs parent u ls rc s s).
  { destruct At as (Tail & Intact & Order & Old & Slots' & Th & Link' & BP & Saves).
    split; [exact Tail|]. split; [exact Intact|]. split; [now rewrite <- SP'|].
    split; [now rewrite <- Bytes|]. split; [exact Slots'|]. split; [congruence|].
    split; [unfold top_link; now rewrite <- Bytes|].
    unfold s,entry. rewrite Push. split; [exact BP|]. intros r I. specialize (Saves r I). destruct r; exact Saves. }
  split; [exists ls; auto|]. split; [exact Linked|]. split; [exact Back'|]. split; [exact New|].
  split; [exact Loan|]. split.
  - specialize (Bounds (base c) ltac:(unfold SelectBuffer.area,SetjmpResult.space; lia)). lia.
  - split; [exact Limit|]. split; [exact TLS|]. split.
    2: { split; [exact Keep|]. split; [exact Meta|].
         split; [exact Passed|]. split; [exact Entered|]. split.
         { unfold stack_slack,buffer_bytes,round16,packet,stack_bytes,sixteen in Small,SP |- *. lia. }
         assert (Align : stack u mod 16 = 0).
         { rewrite (proj1 (proj2 Frame)). unfold at_slot.
           rewrite Zminus_mod,(SelectPollLayout.aligned _ _ _ _ Ctx),(Zminus_mod (stack parent) 8),
             (entry_aligned _ _ _ _ _ _ _ _ State). reflexivity. }
         rewrite Stack,SP. unfold buffer_bytes,round16,packet,stack_bytes,sixteen.
         rewrite Zminus_mod,(Zminus_mod (_ - _) (_ * 16)),(Zminus_mod (stack u) (_ * 16)),
           Align,!Z.mod_mul by lia. reflexivity. }
    exact (SelectSavedMap.caller_scan w md rt outer _ _ t s Valid Ready (SelectRuntime.linked_origins _ _ Honest)
      Back' (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ New)) (proj1 Keep) Full Live Count SP' TLS' Head ltac:(fold o; lia)).
Qed.
