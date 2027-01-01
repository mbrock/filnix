(** The caller copies each result word through RAX. A destination can
    reuse a register that held an argument. We refresh the caller's
    volatile registers once, then update the homes in emission order.
    Only the final addition releases the result buffer. *)
From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Emit EmitObject Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditCompiler Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines Amd64File
  Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectMoves SelectSpill SelectTerms
  SelectStack SelectCall SelectRelease SelectReservation ResultArea ResultExit SelectBuffer.
From Backend Require SelectBufferCall SelectSavedReturn SelectSavedStatus SelectRuntime SelectInv SelectCarry SetjmpResult.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module S := SelectSavedStatus.

Definition destination rc s t k h := match h with
  | HReg r => rstore_key rc "rax" k = [ins "mov" "q" [reg "rax";reg (hreg64 r)]] /\
      (In r callee_saved_hregs -> exists d, In (r,d) (rc_saves rc))
  | HSlot d => rstore_key rc "rax" k = [ins "mov" "q" [reg "rax";mem (-d) "rbp"]] /\ slot_ok rc s t d
  | HGhost _ _ => False end.

Definition put st h (x : cell) : store := fun q => if home_dec q h then x else st q.
Definition write s v h x := let u := set_reg S64 RAX x v in match h with
  | HReg r => set_reg S64 (home_register r) x u
  | HSlot d => set_bytes (write_at S64 (bytes u) (at_slot s d) x) u
  | HGhost _ _ => u end.

Fixpoint replay s t p hs v := match hs with
  | [] => v
  | h::rest => replay s t (p+8) rest (write s v h (read_at S64 (bytes t) p)) end.
Fixpoint install (st : store) hs xs := match hs,xs with
  | h::tail,x::rest => install (put st h x) tail rest
  | _,_ => st end.

Lemma accumulate rc ks off acc : rbuffer_slot_copies_acc rc ks off acc =
  rev acc ++ rbuffer_slot_copies_acc rc ks off [].
Proof.
  revert off acc. induction ks as [|k ks IH]; intros off acc; cbn [rbuffer_slot_copies_acc].
  - unfold rev'. rewrite <- !rev_alt. now rewrite app_nil_r.
  - rewrite IH, (IH _ (rev_append _ [])), !rev_append_rev, app_nil_r, rev_app_distr, rev_involutive.
    now rewrite app_assoc.
Qed.

Section Copies.
Context {rt code} (a : addresses rt code) (outer : function_call) (lo : layout) (at_return : lconfig)
  (md : Syntax.module) (s : machine) (l : lconfig) (lf : lframe) (rc : rctx) (n : Z) (t : machine) (b : Z).
Let o := call_machine outer.
Let pm := function_placement (module_symbols md) (lf_fn lf).
Let size := buffer_bytes n.
Hypothesis Room : 0 < size <= stack_slack - 8.
Hypothesis Bounds : SelectFragment.within outer s.
Hypothesis Top : b + size = at_slot s (depth rc).
Hypothesis Region : forall p, b <= p < b + 8 + 8*n -> limit o - stack_slack <= p < stack o.

(** We compare the machine to the parent's frame as if the stack
    pointer had already risen. Spills change bytes above the buffer,
    so every unread word still has the value the child returned. *)
Definition current st v := stack v = b /\ mapped v = mapped t /\
  (forall p, b <= p < b+size -> bytes v p = bytes t p) /\
  (exists ls, chain md o (lc_callers l) s v ls) /\
  forall j, body pm rc s st (released size j v).

Lemma load v d : stack v = b -> 0 <= d -> d+8 <= size -> d+8 <= 8+8*n ->
  accessible S64 (b+d) v = true ->
  moves a outer lo at_return v [ins "mov" "q" [mem d "rsp";reg "rax"]]
    (set_reg S64 RAX (read_at S64 (bytes v) (b+d)) v).
Proof.
  intros SP D Hi End Map. pose proof (Region (b+d) ltac:(lia)). pose proof (Region (b+d+7) ltac:(lia)).
  assert (Addr : effective_address (mkAddress RSP d) v = b+d).
  { change (wrap S64 (stack v + d) = b+d). rewrite SP. apply wrap_small.
    pose proof (get_reg_range S64 RSP v). pose proof (get_reg_range S64 RSP o). unfold stack in *. lia. }
  apply decoded_move with (i:=ILoad S64 (mkAddress RSP d) RAX); [now left| | |].
  - assert (Fit : fits_signed S32 d = true).
    { apply fits_signed_iff. change (-2147483648 <= d < 2147483648). unfold stack_slack in Room. lia. }
    lazy -[fits_signed]. now rewrite Fit.
  - intros p z req T. injection T as <- <- <-. rewrite Addr.
    change (FileCall.owned outer (lc_mem at_return) v (b+d) 8 Read). left. fold o. repeat split; lia.
  - intro j. cbn [Amd64Step.step]. now rewrite Addr,Map.
Qed.

Lemma store_move st v k h x : current st v -> destination rc s t k h -> wrap S64 x = x ->
  moves a outer lo at_return (set_reg S64 RAX x v) (rstore_key rc "rax" k) (write s v h x).
Proof.
  intros (_ & Map & _ & _ & Body) Dest Small. destruct h as [r|d|]; [| |contradiction]; destruct Dest as [-> Valid].
  - apply decoded_move with (i:=IMov S64 (SReg RAX) (home_register r));
      [auto|destruct r; reflexivity|intros; discriminate|].
    intro j. cbn [Amd64Step.step source_value]. rewrite get_set_reg_same,Small by easy. reflexivity.
  - pose proof (proj1 (body_frame _ _ _ _ _ (Body (fun _ => false)))) as BP.
    rewrite released_reg in BP by discriminate.
    pose proof (save_slot a outer lo at_return s Bounds rc (set_reg S64 RAX x v) d "rax" RAX eq_refl
      (SelectCarry.slot_still _ _ _ (set_reg S64 RAX x v) _ Map Valid) BP) as M.
    rewrite get_set_reg_same,Small in M by easy. exact M.
Qed.

Lemma project_write st v h x j : body pm rc s st (write s (released size j v) h x) ->
  body pm rc s st (released size j (write s v h x)).
Proof.
  unfold released. destruct (size >? 0); [|auto].
  intros [Homes (BP & Stack & Thread & Rest & Saved)]. constructor.
  - intros name kind q InT Occ. specialize (Homes _ _ _ InT Occ).
    destruct h, q as [q| |]; try destruct q; exact Homes.
  - split; [destruct h; exact BP|]. split; [destruct h as [r| |]; try destruct r; exact Stack|].
    split; [exact Thread|]. split; [intros q; destruct h,q; apply Rest|destruct h; exact Saved].
Qed.

Lemma advance st v k h x y : current st v -> destination rc s t k h -> encodes y (wrap S64 x) ->
  current (put st h y) (write s v h x).
Proof.
  intros (SP & Map & Same & (ls & Chain) & Body) Dest Value.
  assert (Other : changes st (put st h y) h) by (intros q Ne; unfold put; destruct (home_dec q h); congruence).
  assert (Here : encodes (put st h y h) (wrap S64 x)) by (unfold put; destruct (home_dec h h); congruence).
  destruct h as [r|d|]; [| |contradiction]; destruct Dest as [_ Valid].
  - split; [destruct r; exact SP|]. split; [exact Map|]. split; [exact Same|]. split.
    + exists ls. eapply chain_above; [exact Chain|reflexivity].
    + intro j. apply project_write. exact (register_write _ _ _ _ _ _ _ _
        (scratch_body _ _ _ _ _ x RAX (Body j) (or_introl eq_refl)) Other Here Valid).
  - pose proof (slot_range _ _ _ _ Valid) as Range. unfold at_slot in Top.
    split; [exact SP|]. split; [exact Map|]. split.
    + intros p P. rewrite <- Same by exact P. apply write_bytes_outside. cbn. unfold at_slot. lia.
    + split.
      * exists ls. eapply chain_above; [exact Chain|]. intros p P. apply write_bytes_outside. cbn. unfold at_slot. lia.
      * intro j. apply project_write. exact (spill _ _ _ _ _ _ _ _
          (scratch_body _ _ _ _ _ x RAX (Body j) (or_introl eq_refl)) Other Here Range
          (slot_align _ _ _ _ Valid) (slot_clear _ _ _ _ Valid)).
Qed.

Fixpoint reads p xs := match xs with
  | [] => True
  | x::rest => encodes x (read_at S64 (bytes t) p) /\ reads (p+8) rest end.

Hypothesis Map : forall p, b <= p < b+8+8*n -> mapped t p = true.
Hypothesis Count : 0 <= n.

Lemma copy ks hs : Forall2 (destination rc s t) ks hs -> forall xs d st v,
  List.length hs = List.length xs -> 0 <= d -> d + 8 * Z.of_nat (List.length xs) <= 8+8*n ->
  reads (b+d) xs -> current st v ->
  trace a outer lo at_return (rbuffer_slot_copies_acc rc ks d []) v
    (fun z => z = replay s t (b+d) hs v /\ current (install st hs xs) z).
Proof.
  intro Dests. induction Dests as [|k h ks hs Dest More IH]; intros [|y ys] d st v Len D End Read Cur;
    try discriminate; [now split|].
  cbn [List.length] in End. rewrite Nat2Z.inj_succ in End. injection Len as Len.
  destruct Read as [Enc Read]. pose proof (buffer_holds n Count) as Size. fold size in Size.
  pose proof Cur as (SP & SameMap & Same & Rest).
  assert (Access : accessible S64 (b+d) v = true).
  { unfold accessible. rewrite SameMap. apply all_mapped_spec. intros i I. cbn in I. apply Map. lia. }
  assert (Word : read_at S64 (bytes v) (b+d) = read_at S64 (bytes t) (b+d)).
  { apply read_at_agree. intros i I. cbn in I. apply Same. lia. }
  pose proof (load v d SP D ltac:(lia) ltac:(lia) Access) as Load. rewrite Word in Load.
  assert (Fit : wrap S64 (read_at S64 (bytes t) (b+d)) = read_at S64 (bytes t) (b+d))
    by (apply wrap_small,read_at_range).
  pose proof (store_move _ _ _ _ _ Cur Dest Fit) as Store.
  pose proof (advance _ _ _ _ _ y Cur Dest ltac:(now rewrite Fit)) as Next.
  cbn [rbuffer_slot_copies_acc replay install]. rewrite accumulate,rev_append_rev,app_nil_r,rev_involutive.
  cbn [app].
  destruct Load as (op & suf & args & Eq & Safe & Run). injection Eq as E1 E2 E3. subst op suf args.
  split; [exact Safe|]. intros j pc. eexists. split; [apply Run|].
  eapply trace_app with (prefix:=rstore_key rc "rax" k) (mid:=fun z => z = write s v h (read_at S64 (bytes t) (b+d))).
  - eapply trace_move; [exact Store|reflexivity].
  - intros z ->. rewrite <- Z.add_assoc in Read |- *.
    apply IH; [exact Len|unfold eight; lia|unfold eight; lia|exact Read|exact Next].
Qed.

(** The final addition has no memory operand. It restores the parent
    stack pointer and permits the located return to finish here. *)
Lemma release v : trace a outer lo at_return [ins "add" "q" [imm size;reg "rsp"]] v
    (fun z => exists j, z = released size j v).
Proof.
  assert (Fit : fits_signed S32 size = true).
  { apply fits_signed_iff. change (-2147483648 <= size < 2147483648). unfold stack_slack in Room. lia. }
  assert (Decode : audit_decode (ins "add" "q" [imm size;reg "rsp"]) =
    Some (Ordinary (IBinary BAdd S64 (SImm size) RSP))).
  { lazy -[fits_signed size]. now rewrite Fit. }
  split.
  - exists (Basic (Ordinary (IBinary BAdd S64 (SImm size) RSP))). split.
    + change (file_decode code (ins "add" "q" [imm size;reg "rsp"])) with
        (option_map Basic (audit_decode (ins "add" "q" [imm size;reg "rsp"]))). now rewrite Decode.
    + intros p z r T. rewrite file_attempted_basic in T. discriminate.
  - intros j pc. exists (released size j v). split; [|now exists j].
    unfold file_step. cbn [ins local_call extra_decode helper_form is_ret].
    rewrite (audit_decode_sound rt j _ _ v Decode). unfold released.
    rewrite (proj2 (Z.gtb_lt size 0) ltac:(lia)). reflexivity.
Qed.
End Copies.

(** A pointer occupies two consecutive words. The located store keeps
    its capability in the second home. The replay copies the actual
    lower word, even when the capability has no unique encoding. *)
Definition cells out := match out with
  | Rets xs => flat_map (fun x => match x with
      | WPtr p => [CWord (WInt (ptr_addr p)); CCap (ptr_cap p)]
      | _ => [CWord x] end) xs
  | _ => [] end.

Lemma payload_reads T K ro m c n t out : payload T K ro m c n t out ->
  Z.of_nat (List.length (cells out)) = n /\ reads t (base c+8) (cells out).
Proof.
  intro Payload. unfold payload in Payload. cbv zeta in Payload.
  repeat match type of Payload with match ?v with _ => _ end => destruct v; try contradiction end.
  all: destruct Payload as (-> & A & B); cbn [cells flat_map app reads encodes];
    try apply proj1 in A; try apply proj1 in B;
    replace (base c+8+8) with (base c+16) by lia;
    replace (base c+16+8) with (base c+24) by lia; repeat split; assumption.
Qed.

Section Ordinary.
Context {rt os} (a : addresses rt (output_lines os)) {result : FileCall.exit_contract}
  (w : SelectRuntime.world) (md : Syntax.module) (outer parent c : function_call)
  (l : lconfig) (before : machine) (lf : lframe) (caller : plan) (rc : rctx)
  (n : Z) (ws : list Plan.word) (site : nat) (u : machine).
Hypothesis Ready : SelectRuntime.ready w md outer.
Hypothesis Cont : SelectSavedReturn.continuation w md os rt a outer parent c l before lf caller rc n ws site u.
Let s := call_machine parent.
Let pm := function_placement (module_symbols md) (lf_fn lf).

(** The located return may take its steps on the last addition. Its
    continuation receives the exact machine, including RAX, and the
    store after every address, lower and integer has been installed. *)
Theorem ordinary ge lo post at_return t ks hs T K ro m target out :
  backed outer t -> reply T K ro m c n target t out ->
  SelectSavedReturn.restored md outer parent c l lf rc n ws t ->
  Forall2 (destination rc s t) ks hs -> Z.of_nat (List.length hs) = n ->
  (forall h k j, let y := S.checked k (released (packet n ws) h t) in
    let z := released (buffer_bytes n) j (replay s t (base c+8) hs y) in
    mapped z = mapped t -> (exists ls, chain md (call_machine outer) (lc_callers l) s z ls) ->
    body pm rc s (install (refresh (lf_store lf) t) hs (cells out)) z ->
    exists next, lreachable ge lo at_return next /\ post None next z) ->
  fragment result a outer ge lo post (S.suffix rc n ws ks) (S site) at_return t.
Proof.
  intros Back Reply Restored Dest Length Done.
  apply (S.ordinary a w md outer parent c l before lf caller rc n ws site u Ready Cont ge lo post
    at_return t ks T K ro m target out Back Reply Restored).
  intros h k v y _ SP Bytes Mapping Project.
  destruct Reply as (_ & Map & _ & Payload & _).
  destruct (payload_reads _ _ _ _ _ _ _ _ Payload) as [Count Read].
  destruct Cont as (_ & State & Old & _ & _ & Plan & Alloc & Fr & N & Small & Packet & Loan & _ & _ &
    (raw & ls & Passed & Entered & _) & _).
  destruct (SelectBufferCall.from_caller w md outer c rt rc n ws s before raw l _ caller
    Ready State Old Plan Alloc Fr Small Passed Entered Packet N) as (_ & _ & _ & Region & _).
  pose proof (SelectInv.bounds_at _ _ _ _ _ _ _ _ State) as Bounds.
  pose proof (proj1 (packet_range n ws)) as Pos. pose proof (buffer_holds n N) as Size.
  assert (Room : 0 < buffer_bytes n <= stack_slack-8) by lia.
  assert (Initial : current outer md s l lf rc n t (base c) (refresh (lf_store lf) t) y).
  { split; [exact SP|]. split; [exact Mapping|]. split; [intros; now rewrite Bytes|]. split.
    - destruct (proj1 (Project (fun _ => false))) as [links Chain]. exists links.
      eapply chain_above; [exact Chain|intros; now rewrite released_bytes].
    - intro j. pose proof (proj2 (Project j)) as Body.
      unfold refresh in Body. rewrite !released_reg in Body by discriminate.
      unfold y,S.checked in Body. rewrite !get_reg_set_flags in Body. unfold v in Body.
      rewrite !released_reg in Body by discriminate. exact Body. }
  assert (Top : base c + buffer_bytes n = at_slot s (depth rc)).
  { pose proof (proj1 (proj2 (body_frame _ _ _ _ _ (proj2 (Project (fun _ => false)))))) as Stack.
    rewrite released_stack,SP in Stack by lia. rewrite wrap_small in Stack; [exact Stack|].
    pose proof (placement _ _ _ Loan) as Place. rewrite <- Packet in Place.
    pose proof (passed_stack _ _ _ _ _ Passed) as Sent. fold (stack raw) (stack before) in Sent.
    pose proof (entered_stack _ _ Entered) as Push. unfold entry in Place. rewrite (proj1 (taken_facts _)),Push in Place.
    pose proof (get_reg_range S64 RSP before). unfold stack in *. lia. }
  pose proof (copy a outer lo at_return md s l lf rc n t (base c) Room Bounds Top Region Map N ks hs Dest
    (cells out) eight _ y ltac:(lia) ltac:(unfold eight; lia) ltac:(unfold eight; lia) Read Initial) as Run.
  unfold S.copies. eapply trace_fragment with (post:=fun z => exists j, z = released (buffer_bytes n) j
    (replay s t (base c+8) hs y) /\ current outer md s l lf rc n t (base c)
      (install (refresh (lf_store lf) t) hs (cells out)) (replay s t (base c+8) hs y)).
  - intro E. apply app_eq_nil in E as [_ E]. discriminate.
  - eapply trace_app; [exact Run|]. intros z [-> Cur].
    destruct (release a outer lo at_return n Room (replay s t (base c+8) hs y)) as [Safe Step].
    split; [exact Safe|]. intros j pc. destruct (Step j pc) as (r & Next & q & Eq).
    exists r. split; [exact Next|]. exists q. auto.
  - intros z (j & -> & _ & Same & _ & (links & Chain) & Body). apply (Done h k j).
    + now rewrite released_map.
    + exists links. eapply chain_above; [exact Chain|intros; now rewrite released_bytes].
    + apply Body.
Qed.
End Ordinary.
