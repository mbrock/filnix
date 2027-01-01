(** The buffered entry moves the thread pointer before publishing
    the new frame. The collector follows the caller's old link through
    those moves. It reads the new slots using the original parameter
    names and the buffered locations of their lower words. *)
From Stdlib Require Import String List ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64StaticUsesLines Amd64File Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld
  Located LocatedAllocation Gimso SelectRep SelectStack SelectReturn SelectRetained SelectInv SelectMap
  SelectMapOrigin SelectMapKeep SelectMapLocal SelectEntry SelectInstall SelectHomes SelectFragment
  SelectTerms Amd64Survives ResultArea ResultExit SelectBuffer SelectRuntime Amd64EmitFrame
  Amd64Labels Amd64EmitListing SelectFile.
From Backend Require SelectMapActive SelectMapEntry SelectAuxEntry SelectAuxRow SelectSuspended
  SelectSavedBuffer SelectSavedBody SelectSavedCall SetjmpExit ResultRow.
Import ListNotations.
Local Open Scope Z_scope.
Module B := SelectSavedBuffer.
Module D := SelectSavedBody.

(** A caller chain names the machine just after a push. The stack
    pointer, thread pointer and old link suffice to reuse its scan
    after the register moves. *)
Lemma caller_scan w md rt outer cs ls anchor s :
  let base := call_machine outer in
  validated md -> ready w md outer -> origin_links w rt -> backed outer s ->
  surviving base s -> outer_mapped base s -> metadata_kept w base s ->
  chain md base cs anchor s ls -> Forall2 (SelectSuspended.caller md rt s) cs ls ->
  stack anchor = stack s -> tls anchor = tls s -> top_link anchor anchor = top_link s s ->
  limit base - stack_slack <= stack s+8 ->
  scan_shape w s (tls s) (stack s+8) (top_link s s) (word_at s (top_link s s+8)).
Proof.
  intros base Valid Ready Origins Back Links Pages Meta Chain Count SP TLS Head Floor.
  rewrite <- SP,<- TLS,<- Head. exact (SelectMapActive.caller_shape _ _ _ _ _ _ _ _
    Valid Ready Origins Back Links Pages Meta Chain Count ltac:(now rewrite SP)).
Qed.

(** The prologue may write the frame and the thread link. It leaves
    the older ordinary and auxiliary slots and all metadata intact. *)
Theorem activate w md rt outer c n K ro pl rc im v :
  let base := call_machine outer in let s := entry c in let f := call_function c in
  ready w md outer -> origin_links w rt -> metadata_kept w base s ->
  stack s <= stack base -> limit s = limit base -> tls s = tls base ->
  scan_shape w s (tls s) (stack s+8) (top_link s s) (word_at s (top_link s s+8)) ->
  mapped_slots w base K (call_memory c) s -> mapped v = mapped s -> untouched s v ->
  In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  frame rc s v -> exit_area rc s v -> stack s mod 16 = 8 -> origin_set rt f rc s v ->
  paired (D.bank c ro) (D.lower w c K ro) (D.actual f n) (bindings f (call_arguments c)) ->
  agrees rt rc (B.view c) im v -> SelectMapEntry.check_entry_slots rc pl im (D.actual f n) = true ->
  mapped_slots w base K (call_memory c) v.
Proof.
  intros base s f Ready Origins Init High Limit TLS Shape (Pages & Words & Arrays) Map Safe Fn Plan Frame Area Align Origin Args Image Test.
  assert (Meta : metadata_kept w s v).
  { apply (private_metadata _ _ _ _ _ Ready). intros x Away. fold base in Away.
    split; [apply Safe; lia|now rewrite Map]. }
  pose proof (keep_metadata _ _ _ _ Init Meta) as Full.
  assert (NZ : rc_framed rc = true -> frame_link rc s <> 0).
  { intro H. pose proof (proj1 (exit_link _ _ _ Area H)). pose proof (exit_low _ _ _ Area). unfold frame_link,at_slot. lia. }
  split; [unfold outer_mapped; now rewrite Map|]. split.
  2: { apply (SelectAuxRow.frame_arrays _ _ _ _ _ _ _ _ TLS Frame eq_refl NZ). split.
       - intro Framed. exact (SelectAuxEntry.entry_arrays w md outer K (call_memory c) f pl rc rt (B.view c) im _ v _ Ready
           (limit_apart w md outer base base [] [] Ready ltac:(constructor)) High Limit Align Area Image Test Framed
           (loaded_origin _ _ _ _ v _ _ "c"%string _ Ready Origins Full Fn Plan (or_intror (or_introl eq_refl)) (Origin Framed))).
       - eapply private_aux with (low:=stack s+8) (u:=s); [lia|now rewrite <- TLS| |exact Meta|exact Map|].
         + unfold top_link in *. now rewrite TLS.
         + intros x X Away _. apply Safe; [right; lia|now rewrite TLS]. }
  apply (frame_words _ _ _ _ _ _ _ _ TLS Frame eq_refl NZ). split.
  - intros Framed i I.
    destruct (loaded_origin _ _ _ _ v _ _ "c"%string _ Ready Origins Full Fn Plan (or_intror (or_introl eq_refl)) (Origin Framed))
      as (_ & _ & _ & _ & Total & _).
    eapply classified_more with (K:=K); [exact Meta| |auto|eapply (SelectMapEntry.entry_words w K ro rt rc (B.view c) pl im v _ _ Args Image Test Framed)].
    + intros x obj Live At. split; [exact Live|now exists obj].
    + unfold ordinary,word_at in I. unfold word_at,entry_plan,share_param_lowers in Total.
      pose proof (read_at_range S32 (bytes v) (word_at v (word_at v (frame_link rc s+8))+36)) as A.
      pose proof (read_at_range S32 (bytes v) (word_at v (word_at v (frame_link rc s+8))+40)) as C.
      unfold word_at in A,C. destruct (shared_flights f); cbn [pl_frame fr_roots] in Total; lia.
  - eapply saved_map; [split|exact Meta|intros; apply Safe; [right; lia|assumption]].
    + exact Shape.
    + unfold top_link in *. now rewrite TLS.
Qed.

(** Moving the two registers before the push gives a caller anchor
    with the same stack, thread and link as the actual buffered entry.
    We do not need equality of the two register files. *)
Lemma anchor v addr :
  let t := push_address (taken v) addr in let s := taken (push_address v addr) in
  stack t = stack s /\ tls t = tls s /\ limit t = limit s /\ top_link t t = top_link s s.
Proof.
  intros t s. destruct (taken_facts v) as (SP & Th & _ & Bytes & _).
  destruct (taken_facts (push_address v addr)) as (Stack & Thread & _ & Memory & _).
  fold s in Stack,Thread,Memory.
  assert (TLS : tls t = tls s).
  { unfold t. rewrite pushed_tls,Th,Thread. unfold push_address. now rewrite get_set_reg_other by discriminate. }
  assert (Same : bytes t = bytes s).
  { rewrite Memory. unfold t,push_address. cbn [bytes set_reg set_bytes]. now rewrite SP,Bytes. }
  split; [|unfold limit,top_link; now rewrite TLS,Same]. rewrite Stack. unfold t,push_address.
  unfold stack in *. rewrite !get_set_reg_same by discriminate. now rewrite SP.
Qed.

(** The result starts immediately above the aligned packet. Bounding
    that address suffices for argument reads. The entry never needs
    permission to write the result itself. *)
Lemma outer_owned outer c n lend : let s := entry c in let top := call_machine outer in
  loan lend c n -> base c <= stack top -> limit s = limit top -> tls s = tls top ->
  limit s - stack_slack <= stack s + 8 ->
  forall m u p width r, FileCall.owned (B.view c) m u p width r -> FileCall.owned outer m u p width r.
Proof.
  intros s top Loan Upper Limit TLS Floor m u p width r.
  pose proof (SelectBuffer.placement _ _ _ Loan) as Place. fold s in Place.
  pose proof (proj1 (packet_range n (incoming_words c))).
  unfold FileCall.owned. change (call_machine (B.view c)) with s. fold top.
  intros [Stack|[Thread|[[Read (i & InArg & Lo & Hi)]|Heap]]].
  - left. intuition lia.
  - right. left. now rewrite <- TLS.
  - change (In (LocStack i) (inputs (B.shifted (call_function c)))) in InArg.
    rewrite (B.locations _ n) in InArg. destruct InArg as [Bad|I]; [discriminate|].
    destruct (below_result _ _ _ _ Loan I) as [Nonneg End]. fold s in End. left. intuition (congruence || lia).
  - right. right. right. now rewrite <- TLS.
Qed.

(** The prologue works for every exit contract. We instantiate it
    with the outer call's contract throughout, so transferring access
    permissions needs no assumption about the return address. *)
Lemma lift {rt code} (a : addresses rt code) (result : FileCall.exit_contract) outer inner ge lo
    (post done : option target -> lconfig -> machine -> Prop) lines pc l u :
  (forall m v p width r, FileCall.owned inner m v p width r -> FileCall.owned outer m v p width r) ->
  (forall dst next v, post dst next v -> done dst next v) ->
  fragment (fun _ => result outer) a inner ge lo post lines pc l u -> fragment result a outer ge lo done lines pc l u.
Proof.
  intros Own End. revert pc l u. induction lines as [|line tail IH]; intros pc l u Run; [now apply End|].
  destruct line as [[|name]| |op suf args|]; try contradiction; [now apply IH|].
  destruct Run as [(o & Decode & Access) Step]. split.
  - exists o. split; [exact Decode|]. intros p n need Touch. destruct (Access p n need Touch); [left; now apply Own|now right].
  - intro h. specialize (Step h). destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|]; [|exact Step|contradiction].
    destruct Step as (next & Path & [[-> More]|(dst & At & Exit)]); exists next; split; try assumption.
    + left. split; [reflexivity|now apply IH].
    + right. exists dst. split; [exact At|now apply End].
Qed.

(** The caller supplies the map just before the first push. The
    emitted entry installs the original function's bindings, extends
    that map and keeps every access within the outer call's grant. *)
Theorem emitted {rt code} (a : addresses rt code) {result : FileCall.exit_contract}
    w outer lend md c n K ro pl rc im ge pc b bs cs fuel :
  let f := call_function c in let s := entry c in let sy := module_symbols md in
  let pm := allocated_placement f pl rc in let st := D.initial_store rt c n pl rc im in
  let l := entry_state f st b cs (call_memory c) fuel in let o := call_machine outer in
  ready w md outer -> origin_links w rt -> metadata_kept w o s ->
  base c <= stack o -> limit s = limit o -> tls s = tls o ->
  scan_shape w s (tls s) (stack s+8) (top_link s s) (word_at s (top_link s s+8)) ->
  mapped_slots w o K (call_memory c) s ->
  admit (function_lower w) lend md c n K ro -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> fn_blocks f = b::bs -> fits_signed S32 (depth rc) = true ->
  (forall name, In name (symbolic_labels (allocated_tail f pl rc)) -> exists p, symbol_address rt name = Some p) ->
  (rc_framed rc = true -> exists p, symbol_address rt (origin_label (cx_name (rc_cx rc)) "c"%string) = Some p /\
    0 <= p < size_modulus S64) ->
  B.image_for f pl rc = Some im -> B.checked rc im = true -> origin_image f rc im = true ->
  parameters im pm (D.actual f n) (incoming_registers pl) = true -> free_homes rc pm = true ->
  SelectMapEntry.check_entry_slots rc pl im (D.actual f n) = true ->
  Located.loaded (function_placement sy f) (bindings f (call_arguments c)) st /\
  fragment result a outer ge (allocated_layout sy) (fun dst next v => dst = None /\ next = l /\
    mapped v = mapped s /\ untouched s v /\ origin_set rt f rc s v /\ SelectRep.active md s l v /\
    SetjmpExit.returns_at rc s v (base c) /\ installed_bits (D.represented w c K ro) pm s st v /\
    agrees rt rc (B.view c) im v /\ exit_area rc s v /\ mapped_slots w o K (call_memory c) v)
    (rentry_lines rc (entry_plan f pl)) pc l (call_machine c).
Proof.
  intros f s sy pm st l o Ready Origins Meta Upper Limit TLS Scan Slots Admit Low Alloc Blocks Fits Names Addr Run Test Origin Params Free Check.
  destruct (D.emitted a (result:=fun _ => result outer) w lend md c n K ro pl rc im ge pc b bs cs fuel
    Admit Low Alloc Blocks Fits Names Addr Run Test Origin Params Free) as (Pair & Load & Steps).
  split; [exact Load|].
  destruct Admit as (V & Member & _ & Loan & _ & _ & _ & p & r & auth & Plan & Context & _ & _ & Place & Room & Back & _).
  fold sy f in Plan,Context. assert (p = pl) by congruence. subst p. assert (r = rc) by congruence. subst r.
  destruct (base_bounds _ _ (context_frame _ _ _ _ _ V Member Low Alloc)) as [Cnt Bound].
  fold (depth rc) in Bound. assert (Pos : 0 <= depth rc) by lia.
  change (limit s < stack s - (depth rc + 8 + 16) + 16) in Room.
  assert (Floor : limit s - stack_slack <= stack s+8) by (unfold stack_slack; lia).
  refine (lift a result outer (B.view c) ge (allocated_layout sy) _ _ _ pc l _
    (outer_owned _ _ _ _ Loan Upper Limit TLS Floor) _ Steps).
  intros dst next v (Dst & Next & Map & Safe & Published & Active & Cell & Bits & Image).
  do 9 (split; [assumption|]).
  assert (Area : exit_area rc s v).
  { unfold B.checked in Test. apply andb_true_iff in Test as [Saved _].
    refine (exit_image rc (B.view c) (Amd64AuditWorld.World s (call_memory c) ro auth) (incoming_registers pl)
      v im Pos Fits Saved _ eq_refl (table:=function_lower w) (conj Place (conj Room Back)) _).
    - unfold stack_words,typed_locations. pose proof (bank_range
        (map word_class (fast_params (fn_params (call_function (B.view c))))) (form_short_regs Registers) 0 0) as H.
      destruct (bank_locations _ _ _ _) as [[ls ns] nx]. exact (proj1 H).
    - intros x _. now rewrite Map. }
  split; [exact Area|].
  destruct Active as (p & r & P & C & Body).
  change (lower_function sy f = Some p) in P. assert (p = pl) by congruence. subst p.
  change (allocated_context sy f pl = Some r) in C. assert (r = rc) by congruence. subst r.
  refine (activate w md rt outer c n K ro pl rc im v Ready Origins Meta _ Limit TLS Scan Slots Map Safe
    Member Low (body_frame _ _ _ _ _ Body) Area (call_aligned _ _ Place) Published Pair Image Check).
  pose proof (SelectBuffer.placement _ _ _ Loan) as Position. fold s in Position.
  pose proof (proj1 (packet_range n (incoming_words c))). fold s o. lia.
Qed.
