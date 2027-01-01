(** A buffered call changes the incoming argument registers. Once the
    prologue has copied them, the first instruction can use the same
    [[frame]] and collector invariant as any other instruction. The
    caller keeps its result area until the child returns. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Abi Layout EmitObject Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64LoopGuard Amd64AuditWorld Amd64AuditInterface
  Amd64AuditCompiler Amd64Compiled Amd64Survives Amd64StaticUsesLines Amd64AllocatedHome Amd64Labels
  Amd64EmitListing Located LocatedAllocation LocatedNeed LocatedLive Gimso SelectRep SelectFile SelectFragment
  SelectStack SelectCall SelectReturn SelectEntry SelectInstall SelectHomes SelectDriver SelectInv SelectMap
  SelectRetained ResultArea ResultExit SelectBuffer SelectRuntime SelectCopy SelectWindows SelectLayout SelectTerms
  SelectRouting.
From Backend Require SelectSavedChild SelectSavedMap SelectSavedSuspend SelectSavedSend SelectSavedBuffer
  SelectSavedBody SelectSuspended SelectFamilies SelectMapEntry SelectLocalState SelectLocalStart SelectRest
  SelectLocalPrefix SelectLibraryRoom SelectCallRoots SelectAuxSlot SelectLocal SelectForwardWindow LocatedReplay
  SelectReservation.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module B := SelectSavedBuffer.
Module D := SelectSavedBody.

(** The call defines its destinations only when it returns. Every other
    lower needed by the suffix already had a live home before the call.
    The argument stores and the push leave those homes intact. *)
Lemma waiting_parent w md ge c f st locals b lead rest j cs m fuel rs g args pl rc s u ls v K ro rt :
  let call := Call (CTuple rs) (Global (fn_name g)) args in
  let l := at_inst f st locals cs b (lead ++ call::rest) j m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in
  let pd := mkPending (CTuple rs) None in let sy := module_symbols md in
  program_ok md ge -> ready w md c -> reached md ge c l -> prepared_insts lead = [] ->
  empty_ok lf -> rc_framed rc = true -> SelectLocalState.live w md c l u ->
  local_roots w md c l u K ro -> active_demands w md c l u K ro -> caller_demands w md c l u K ro ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (function_placement sy f) rc s st u -> chain md (call_machine c) cs s u ls ->
  Forall2 (SelectSuspended.caller md rt v) cs ls -> metadata_kept w u v -> suspended md (call_machine c) cs s u ls rc v v ->
  waiting_all w md K m ro v ((lf,pd)::cs) (frame_link rc s::ls).
Proof.
  intros call l lf pd sy (V & Plain & Reads & Env) Ready Path Skip Empty Framed Local Homes Active Older
    Plan Ctx Body Chain Count Meta (_ & Intact & _ & Same & Bounds & _).
  split.
  2: { assert (State : SelectRep.active md s l u) by (exists pl,rc; auto).
       pose proof (waiting_at w md c l u K ro s ls Chain State Count Older) as Prev.
       pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ Body) Bounds).
       eapply waiting_change; [exact Chain|exact Prev|reflexivity|apply same_rows|exact Meta|intros; apply Same; lia]. }
  refine (SelectCallRoots.suspend_cells w md c c f st locals b (lead ++ call::rest) rest j cs m fuel pl rc s u ls v K ro pd
    Empty Framed Local (skip_declarations _ _ Skip) Homes Plan Ctx Body Chain Meta Same _).
  intros plan ctx Lower Alloc n p Class Need SkipResult Read off Low.
  change (lower_function sy f = Some plan) in Lower. rewrite Plan in Lower. injection Lower as <-.
  change (allocated_context sy f pl = Some ctx) in Alloc. rewrite Ctx in Alloc. injection Alloc as <-.
  pose proof (local_locations ge (layout_of md) [] f st locals cs b lead (call::rest) j m fuel Skip) as Locs.
  destruct (carry_path _ _ _ _ _ _ _ V Plain Reads Env Ready Path Locs) as (At & _ & Back).
  destruct (reached_ready _ _ _ _ _ V Plain Reads Env Ready At) as [_ [Defs Before]].
  assert (Live : needed f (Exec b (call::rest) j) n).
  { eapply carry; [exact Before|apply instr|exact Need|exact SkipResult]. }
  pose proof (Active n p Class (proj1 (Back n Live Class ltac:(auto) off Low)) ltac:(auto) Read off Low) as Root.
  change (pm_lower (function_placement sy f) n = HSlot off) in Low.
  unfold function_placement in Low. rewrite Plan,Ctx in Low.
  destruct (home_slot _ _ _ n P off (or_intror (conj eq_refl (eq_sym Low)))) as [key Slot].
  replace (frame_link rc s + cx_base (rc_cx rc)) with (get_reg S64 RBP u) by
    (rewrite (proj1 (body_frame _ _ _ _ _ Body)); unfold frame_link,at_slot; lia).
  unfold word_at. rewrite (read_at_agree S64 (bytes v) (bytes u)).
  - eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
  - rewrite (proj1 (body_frame _ _ _ _ _ Body)). apply Intact. left. now exists key,off.
Qed.

(** The stack chain records the push after the register moves. The
    processor does them in the other order. They agree on every home,
    saved word and bound used by the ordinary frame. *)
Lemma anchor v addr rc pm st u :
  let t := push_address (taken v) addr in let s := taken (push_address v addr) in
  body pm rc s st u -> exit_area rc s u -> body pm rc t st u /\ exit_area rc t u.
Proof.
  intros t s [Homes [BP [SP [Thread [Regs Words]]]]] Area.
  destruct (SelectSavedMap.anchor v addr) as (Stack & TLS & Limit & Head). fold t s in Stack,TLS,Limit,Head.
  assert (Bytes : bytes t = bytes s) by reflexivity.
  assert (Same : forall r, get_reg S64 r t = get_reg S64 r s) by (intros []; reflexivity).
  split.
  - constructor.
    + intros x k h X Occ. specialize (Homes x k h X Occ). destruct h; unfold contents,at_slot in *; now rewrite ?Stack.
    + split; [now rewrite Stack|]. split; [unfold at_slot in *; now rewrite Stack|].
      split; [exact Thread|]. split; [intros; rewrite Same; now apply Regs|].
      intros p d Saved. apply Words. unfold SelectRep.saved,at_slot in Saved |- *. rewrite Stack,TLS,Bytes in Saved.
      rewrite (Same RBP),(Same RAX) in Saved. destruct Saved as [A|[A|[A|[(r & off & A)|A]]]].
      * now left.
      * right; now left.
      * right; right; now left.
      * right; right; right; left. exists r,off. now rewrite Same in A.
      * right; right; right; now right.
  - destruct Area. constructor; unfold at_slot in *; rewrite ?Stack,?TLS,?Limit; assumption.
Qed.

(** The prologue can write the new top link but cannot change an
    older frame. We match the links in the saved continuation with
    the collector's list before moving that list to the new machine. *)
Lemma activate {rt os} (a : addresses rt (output_lines os)) w md outer c site st g cs m fuel b ins p r t K ro nodes :
  let o := call_machine outer in let s := entry c in let sy := module_symbols md in
  let l := at_inst g st (SelectLocalStart.pending g) cs (b_label b) ins (b_jump b) m (fuel-1) in
  ready w md outer -> lower_function sy g = Some p -> allocated_context sy g p = Some r ->
  free_homes r (allocated_placement g p r) = true -> SelectLocalState.entry_credit w md outer s g cs ->
  SelectSavedChild.linked w md os rt a outer c l site -> callers_linked w o s s ->
  waiting_all w md K m ro s cs nodes -> linked_prefix s (top_link o o) (top_link s s) nodes ->
  stack s mod 16 = 8 -> limit s - stack_slack + 8 <= stack s ->
  mapped t = mapped s -> untouched s t -> origin_set rt g r s t ->
  SelectRep.active md s l t -> exit_area r s t ->
  (exists base, active_frame w md os a outer base l t) /\ caller_demands w md outer l t K ro /\ private_change o s t.
Proof.
  intros o s sy l Ready Plan Alloc Free Credit (v & ls & Push & Chain & Count & Cont) Links Wait Prefix
    Align Room Map Safe Origin (q & rc & Low & Ctx & Body) Area.
  set (addr := address_of a (S site)) in *. set (base := push_address (taken v) addr) in *.
  change (lower_function sy g = Some q) in Low. rewrite Plan in Low. injection Low as <-.
  change (allocated_context sy g p = Some rc) in Ctx. rewrite Alloc in Ctx. injection Ctx as <-.
  change (body (function_placement sy g) r s st t) in Body.
  assert (Shift : s = taken (push_address v addr)) by (unfold s,entry; now rewrite Push).
  destruct (SelectSavedMap.anchor v addr) as (SP & TLS & Lim & Top).
  fold base in SP,TLS,Lim,Top. rewrite <- Shift in SP,TLS,Lim,Top.
  rewrite Shift in Body,Area. destruct (anchor v addr r _ _ _ Body Area) as [Body' Area']. fold base in Body',Area'.
  change (chain md o cs base s ls) in Chain. change (Forall2 (SelectSuspended.caller md rt s) cs ls) in Count.
  pose proof (chain_links _ _ _ _ _ _ Chain) as Seen. rewrite Top in Seen.
  rewrite (prefix_unique _ _ _ _ _ Prefix Seen
    (eq_trans (eq_sym (Forall2_length (waiting_all_temps _ _ _ _ _ _ _ _ Wait))) (Forall2_length Count))) in Wait.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Hi & Limit & Thread).
  pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md o o)) as Sep. fold o in Sep.
  assert (Above : forall z, stack base <= z < stack o + 8 -> bytes t z = bytes s z) by (intros; apply Safe; lia).
  assert (Change : private_change o s t) by (intros z Away; split; [apply Safe; lia|now rewrite Map]).
  pose proof (chain_above _ _ _ _ _ _ _ Chain Above) as Older.
  assert (Active : SelectRep.active md base l t) by (exists p,r; auto).
  split.
  2: { split; [|exact Change]. change (suspended_demands w md outer l t K ro).
       eapply waiting_intro; [exact Older|exact Active|].
       eapply waiting_change; [exact Chain|exact Wait|reflexivity|apply same_rows|exact (private_metadata _ _ _ _ _ Ready Change)|].
       intros; apply Above; lia. }
  exists base. constructor.
  - exact Active.
  - apply (SelectRest.credit_after_check _ _ _ _ _ _ t).
    + unfold SelectLocalState.entry_credit in *. now rewrite SP,Lim.
    + intros q rc Q R. change (lower_function sy g = Some q) in Q. rewrite Plan in Q. injection Q as <-.
      change (allocated_context sy g p = Some rc) in R. rewrite Alloc in R. now injection R as <-.
  - intros q rc Q R. change (lower_function sy g = Some q) in Q. rewrite Plan in Q. injection Q as <-.
    change (allocated_context sy g p = Some rc) in R. rewrite Alloc in R. now injection R as <-.
  - intros q rc x k d f pm Q R Member Home. change (lower_function sy g = Some q) in Q. rewrite Plan in Q. injection Q as <-.
    change (allocated_context sy g p = Some rc) in R. rewrite Alloc in R. injection R as <-. subst pm f.
    pose proof (free_at _ _ _ _ _ Free Member Home) as Test. apply andb_true_iff in Test as [_ Spare].
    apply (proj1 (SelectAuxSlot.aux_slot_ok r (mkPlacement [] (pm_home (allocated_placement g p r))
      (pm_lower (allocated_placement g p r))) d base t ltac:(unfold SelectAuxSlot.aux_slot; now rewrite Spare) Area')).
  - exists ls. split; [exact Older|exact (SelectSuspended.keep_callers _ _ _ _ _ _ _ _ Chain Count Above)].
  - unfold callers_linked. rewrite SP,TLS,Top. eapply keep_links; [exact Ready|exact Links|exact Change|intros; apply Safe; lia].
  - exact Cont.
  - now rewrite SP.
  - rewrite TLS,Lim. apply read_at_agree. intros i I. cbn in I. apply Safe; lia.
  - intros q rc f Q R Framed. change (lower_function sy g = Some q) in Q. rewrite Plan in Q. injection Q as <-.
    change (allocated_context sy g p = Some rc) in R. rewrite Alloc in R. injection R as <-.
    exists "c"%string. split; [right; now left|]. unfold frame_link,at_slot. rewrite SP. now apply Origin.
Qed.

Section File.
Context {rt os} (a : addresses rt (output_lines os)) (mode : routing a)
  (result : FileCall.exit_contract) (outside : OpenIR.effect) (w : world) (md : Syntax.module) (ge : genv) (allow : bool).
Let lo := layout_of md.
Let inv := inv_by w md os a ge allow mode.
Let steps m := run_by mode (OutsideStep:=outside) FileCall.owned result ge lo (cuts os md)
  (region_post m (rep os md inv)).

(** The seven instructions before the checked transfers contain no
    call. The last move can therefore take the IR through the block
    label before the next ordinary cut, even for an empty block. *)
Lemma entry_run outer i g p r n im b bs st cs m fuel raw (post : machine -> Prop) :
  let x := Item i g p r Entry in let l := entry_state g st b cs m fuel in
  let lines := rentry_lines r (entry_plan g p) in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) -> listing os i g p r ->
  pl_return p = Buffer n -> B.image_for g p r = Some im -> fn_blocks g = b::bs -> b_phis b = [] -> fuel < 0 ->
  fragment result a outer ge lo (fun dst after v => dst = None /\ after = l /\ post v) lines (start os x) l raw ->
  (forall locs rest v, b_insts b = locs ++ rest -> prepared_insts locs = [] -> post v ->
    let next := at_inst g st (SelectLocalStart.pending g) cs (b_label b) rest (b_jump b) m (fuel-1) in
    item_start os md (S (List.length (head os i g p r))) -> inv outer next (S (List.length (head os i g p r))) v) ->
  steps m outer false l (start os x) raw.
Proof.
  intros x l lines Built X Listed Buf Image Blocks Phis Neg Run Finish.
  assert (Ret : pl_return (entry_plan g p) = Buffer n).
  { unfold entry_plan,share_param_lowers. destruct (shared_flights g); exact Buf. }
  assert (Public : has_private_entry (entry_plan g p) = false) by (unfold has_private_entry; now rewrite Ret,andb_false_r).
  assert (Code : emitted x = lines) by (unfold x; cbn [emitted action fn lowered context]; now rewrite Public).
  assert (Parts : lines = [ins "push" "q" [reg "rbp"]; ins "mov" "q" [reg "rsp";reg "rbp"];
    ins "sub" "q" [imm (depth r);reg "rsp"]; ins "mov" "q" [reg "rdi";reg "rax"];
    ins "mov" "q" [reg "rsi";reg "rdi"]; ins "cmp" "q" [reg "rsp";mem thread_stack_limit "rdi"];
    ins0 "jae" [plt "filc_stack_overflow_failure"]] ++ B.rows g p r).
  { unfold lines,B.rows,rentry_lines. now rewrite Ret. }
  destruct (SelectFamilies.transfer_lines _ _ _ _ _ _ Image) as (Forms & _ & No).
  assert (NoCall : resumes os md x = []) by (unfold resumes; rewrite Code,Parts; apply No).
  destruct (first_site os md i g p r b bs X Listed Blocks) as ([Cut Begin] & locs & rest & Insts & Empty & Site).
  set (next := at_inst g st (SelectLocalStart.pending g) cs (b_label b) rest (b_jump b) m (fuel-1)).
  pose proof (SelectFamilies.enter ge lo g st b bs cs fuel m locs rest Neg Blocks Phis Insts Empty) as Advance.
  set (all := lines ++ [label (target_name r b)]).
  set (pre := output_lines (firstn i os) ++ symbol_lines (entry_plan g p) (rc_cx r)).
  assert (Head : head os i g p r = pre ++ lines).
  { unfold head,allocated_head,pre. rewrite Public,<- app_assoc. reflexivity. }
  assert (Here : placed_at (output_lines os) (start os x) all).
  { pose proof (proj1 (prologue_end os i g p r Listed (lower_aligned _ _ _ (proj1 (proj2 (proj2 (item_facts _ _ X))))) b bs Blocks)) as Label.
    destruct Listed as [tail File]. rewrite File,nth_error_app2,Nat.sub_diag in Label by lia.
    destruct (reblocks_lines_acc _ _ [] ++ tail) as [|line more] eqn:E; [discriminate|].
    injection Label as ->. rewrite File,Head, <- app_assoc.
    pose proof (placed_in_piece pre all more) as H. unfold all in H. rewrite <- app_assoc in H. exact H. }
  assert (Len : List.length (head os i g p r) = (start os x + List.length lines)%nat) by (rewrite Head,length_app; reflexivity).
  refine (SelectFamilies.entry_segment (OutsideStep:=outside) (result:=result) w md os a ge allow mode outer
    (fun dst last v => dst = None /\ last = next /\ exists prev, prev = l /\ post v)
    (S (List.length (head os i g p r))) l _ all (start os x) l raw _ (rt_refl _ _ _) Here _ _ _).
  - intros dst last v j _ [-> [-> (prev & _ & Done)]] Dst.
    change (j = S (List.length (head os i g p r))) in Dst. subst j.
    split; [exact Cut|]. split; [reflexivity|]. split; [now apply Site|exact (Finish locs rest v Insts Empty Done Begin)].
  - unfold all. rewrite Parts. apply Forall_app. split; [|repeat constructor]. apply Forall_app.
    split; [repeat constructor; discriminate|eapply SelectFamilies.local_transfers; exact Image].
  - unfold all. rewrite length_app. cbn [List.length]. lia.
  - intros j Range. destruct (Nat.eq_dec j (List.length (head os i g p r))) as [->|Ne].
    + eapply prologue_label; [exact Built|exact X|exact Blocks|now rewrite Public].
    + apply (SelectFamilies.straight _ _ Built _ _ X Code NoCall). lia.
  - apply (SelectFamilies.through_label a outer ge lo (fun last v => last = l /\ post v) lines).
    + rewrite Parts. discriminate.
    + rewrite Parts. apply Forall_app. split; [repeat constructor|exact Forms].
    + intros last v [-> _]. exact (local_run _ _ _ _ _ Advance).
    + exact Run.
Qed.

(** A direct call stops at a mandatory entry cut. We supply the run
    from that cut instead of pretending that the child arrived with
    the register convention. A successful prologue establishes the
    ordinary invariant. A stack overflow takes the checked halt path. *)
Theorem send x outer parent st locals cs b pre lead rs g args rest m fuel u eb idx payload reads tag n ks :
  let res := CTuple rs in let call := Call res (Global (fn_name g)) args in let sy := module_symbols md in
  let l := at_inst (fn x) st locals cs (b_label b) (lead ++ call::rest) (b_jump b) m fuel in
  let saved := mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)) in
  let rc := context x in let ws := fast_args args in let lines := SelectSavedSend.setup rc n ws in
  let pc := start os x in let name := impl_symbol tag (name_text (fn_name g)) in
  let actions := SelectSavedSuspend.actions g tag n args (ChSlots ks) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true -> honest w rt ->
  In (IFunc g) md -> setjmp_func g = false -> In x (items md) -> In b (fn_blocks (fn x)) ->
  b_insts b = pre ++ lead ++ call::rest -> prepared_insts lead = [] ->
  In eb (allocated_blocks (lowered x)) -> In (EPlain idx (PAbi actions)) (eb_insts eb) ->
  lower_inst sy payload reads (FPlain call) = Some (PAbi actions) ->
  placed_at (output_lines os) pc (flat_map (raction_lines rc (eb_label eb) (Text.decimal idx)) actions) ->
  buffered_site md x g n args rs saved l -> rc_framed rc = true ->
  local_objects g = [] -> (allow = false -> local_objects (fn x) = []) ->
  (fn x = call_function outer -> SelectLocalPrefix.declarations rest <> [] -> SelectLibraryRoom.nesting md = true) ->
  (forall first bs, fn_blocks g = first::bs -> b_phis first = []) ->
  (forall p r, lower_function sy g = Some p -> allocated_context sy g p = Some r ->
    buffer_bytes n + ResultArea.packet n ws + 16 + Z.max 0 (depth r) <= stack_slack /\
    exists im, B.image_for g p r = Some im /\ parameters im (allocated_placement g p r) (D.actual g n) (incoming_registers p) = true /\
      fits_signed S32 (depth r) = true /\ B.checked r im = true /\ origin_image g r im = true /\
      free_homes r (allocated_placement g p r) = true /\ SelectMapEntry.check_entry_slots r p im (D.actual g n) = true) ->
  borrowed outer parent -> inv outer l pc u -> frame_ready l -> active_frame w md os a outer (call_machine parent) l u ->
  fragment result a outer ge lo (fun dest next raw => dest = Some (Named name) /\
    exists dst, label_pc (output_lines os) name = Some dst /\ cuts os md dst = true /\ steps m outer false next dst raw)
    (lines ++ [area_call (fn_name g) tag]) pc l u.
Proof.
  intros res call sy l saved rc ws lines pc name actions Built Unique Honest Member Plain X Block Split Skip EB At Lower Here
    Site Framed NoChild NoCaller Nest Phis Checks Borrow
    [Ready External Origin Path Replay Back _ (K & ro & arrays & Heap & Homes & [Live _] & Older & Slots & Lock) Program Local Bank]
    (_ & Empty & Neg & _) State.
  change (fuel < 0) in Neg.
  assert (Small : buffer_bytes n + ResultArea.packet n ws + 8 <= stack_slack).
  { destruct (In_nth_error _ _ Member) as (i & Found).
    destruct (emitted_listing _ _ _ _ Built Found Plain) as (p & r & P & R & _).
    pose proof (proj1 (Checks _ _ P R)). lia. }
  destruct (SelectSavedChild.through (result:=result) w md os rt a ge x outer parent st locals cs b pre lead res g args rest m fuel u
    eb idx payload reads tag n (ChSlots ks) pc K ro arrays Program Built Unique Member Plain X Block Split Skip EB At Lower Here
    Framed Small (fun p r P R => proj2 (Checks p r P R)) Ready Honest Back Borrow Path State Heap Slots Live)
    as (xs & first & bs & i & p & r & im & Blocks & Plan & Alloc & Listed & Buf & Image & ItemAt & Label & Run).
  destruct (Checks _ _ Plan Alloc) as (Fits & im' & Image' & _ & _ & _ & _ & Free & _).
  refine (result_post md os a ge outer _ _ _ _ _ _ Run _).
  intros dest next raw (Dest & Eq & CallStep & Links & _ & Child & Link). split; [exact Dest|].
  exists (start os (Item i g p r Entry)). split; [exact Label|]. split; [eapply cut_member; [exact ItemAt|now left]|].
  specialize (Link rs eq_refl eq_refl Site Local (fun _ => Nest)). subst next.
  set (c := mkFunctionCall name g xs m raw) in *. set (s := entry c) in *. set (o := call_machine outer) in *.
  set (par := call_machine parent) in *. set (init := D.initial_store rt c n p r im) in *.
  set (callers := (saved,mkPending res None)::cs) in *.
  set (arrived := entry_state g init first callers m fuel) in *.
  destruct Child as (N & _ & _ & Align & Lim & TLS & _ & (v & ls & _ & Passed & Entered & Push & Floor & Susp & Chain & Count) & Start).
  destruct (item_facts _ _ X) as (_ & _ & ParentPlan & ParentCtx & _).
  fold sy in ParentPlan,ParentCtx.
  destruct (here _ _ _ _ _ _ _ _ State) as (q & t & Q & T & Body).
  change (lower_function sy (fn x) = Some q) in Q. rewrite ParentPlan in Q. injection Q as <-.
  change (allocated_context sy (fn x) (lowered x) = Some t) in T. rewrite ParentCtx in T. injection T as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (frame_stack outer _ _ _ (bounds_at _ _ _ _ _ _ _ _ State) Frame
    (SelectInv.area _ _ _ _ _ _ _ _ State _ _ ParentPlan ParentCtx)) as Range.
  pose proof (passed_stack _ _ _ _ _ Passed) as SP. fold (stack u) (stack v) in SP.
  assert (Height : stack s = stack v - 8) by exact (eq_trans (proj1 (taken_facts _)) (entered_stack _ _ Entered)).
  fold o par in Range. fold rc ws in SP. fold s o in Floor,Lim,Align,Links.
  pose proof (SelectReservation.packet_room md outer (stack u) _ r
    ltac:(exists (function_lower w); now apply ready_at) (proj1 Range) Fits) as Margin.
  specialize (Start ltac:(change (depth r + 8 <= stack s); lia)).
  pose proof (buffer_holds n N). pose proof (proj1 (packet_range n ws)).
  assert (Change : private_change o u s).
  { intros z Away. split.
    - change (bytes (call_machine c) z = bytes u z). rewrite (entered_bytes _ _ Entered),(passed_bytes _ _ _ _ _ Passed)
        by (fold (stack u) ws; lia). reflexivity.
    - assert (Same : mapped s = mapped u) by exact (eq_trans (entered_map _ _ Entered) (passed_map _ _ _ _ _ Passed)).
      now rewrite Same. }
  assert (Credit : SelectLocalState.entry_credit w md outer s g callers).
  { apply (SelectRest.credit_at_call w md outer par saved cs s g (mkPending res None) (lowered x) rc
      (paid _ _ _ _ _ _ _ _ State) ParentPlan ParentCtx).
    - rewrite (proj1 (proj2 Frame)) in SP. unfold at_slot in SP. fold rc par in SP. lia.
    - exact (eq_trans Lim (eq_sym (proj2 (bounds_at _ _ _ _ _ _ _ _ State)))).
    - intros. unfold local_target. now rewrite NoChild. }
  assert (Old : chain md o cs par u ls).
  { apply (chain_above _ _ _ _ _ _ _ (proj1 Susp)). intros z Z. symmetry.
    apply (proj1 (proj2 (proj2 (proj2 Susp)))). split; [|exact (proj2 Z)].
    exact (Z.le_trans _ _ _ (suspended_floor _ _ _ Frame (proj1 (proj2 (proj2 (proj2 (proj2 Susp)))))) (proj1 Z)). }
  assert (Parents : Forall2 (SelectSuspended.caller md rt s) cs ls) by (inversion Count; assumption).
  pose proof (waiting_parent w md ge outer (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel rs g args (lowered x) rc par u ls s K ro rt
    Program Ready Path Skip Empty Framed Local Homes Live Older ParentPlan ParentCtx Body Old Parents
    (private_metadata _ _ _ _ _ Ready Change) Susp) as Wait.
  pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix.
  destruct (SelectSavedMap.anchor v (address_of a (S (pc + List.length lines)))) as (_ & _ & _ & Top).
  fold rc ws lines in Push,Prefix.
  rewrite <- Push in Top. rewrite Top in Prefix.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Locs.
  pose proof Program as (V & Simple & Reads & Env).
  assert (AtChild : reached md ge outer arrived).
  { destruct Path as (ticks & initial & first' & Neg' & Begin & Past). exists ticks,initial,first'.
    split; [exact Neg'|]. split; [exact Begin|]. eapply append_core; [exact Past|].
    eapply rt_trans; [exact (local_run _ _ _ _ _ Locs)|now apply rt_step]. }
  pose proof (replay_one _ _ _ _ _ _ Program Ready (replay_local _ _ _ _ _ _ _ Program Ready Replay Locs) CallStep eq_refl) as ReplayChild.
  refine (entry_run outer i g p r n im first bs init callers m fuel raw _ Built ItemAt Listed Buf Image Blocks
    (Phis _ _ Blocks) Neg Start _).
  intros locs tail t Insts Quiet (Map & Safe & Published & Active & _ & Area & Backed & Held & [Demand _] & Scan) next Begin.
  pose proof (SelectFamilies.enter ge lo g init first bs callers fuel m locs tail Neg Blocks (Phis _ _ Blocks) Insts Quiet) as Advance.
  destruct (carry_path _ _ _ _ _ _ _ V Simple Reads Env Ready AtChild Advance) as (NewPath & _ & Carry).
  destruct (activate a w md outer c (pc + List.length lines)%nat init g callers m fuel first tail p r t K ro _ Ready Plan Alloc Free
    Credit Link Links Wait Prefix Align Floor Map Safe Published Active Area) as (Running & Suspended & Private).
  constructor; try assumption.
  - exact (replay_local _ _ _ _ _ _ _ Program Ready ReplayChild Advance).
  - apply running; [|exact Running|exact Begin]. split; [reflexivity|].
    split; [change (local_objects g = [] -> SelectLocalStart.pending g = []); unfold SelectLocalStart.pending; now rewrite NoChild|].
    split; [change (fuel-1 < 0); lia|intros; discriminate].
  - exists K,ro,arrays. split; [destruct Held; constructor; assumption|]. split; [apply empty_locals; exact NoChild|]. split.
    + apply at_cut.
      * intros pm y z Win. eapply (SelectForwardWindow.arrival _ _ _ None Blocks pm y z).
        eapply (SelectForwardWindow.block_start g (b_label first) first locs tail);
          [rewrite Blocks; cbn [find_block]; now rewrite Walk.name_eqb_refl|exact Insts|exact Quiet|exact Win].
      * intros y ptr Class Need Except Read off Low.
        exact (Demand y ptr Class (proj1 (Carry y Need Class Except off Low)) Except Read off Low).
    + split; [exact Suspended|]. split; [exact Scan|].
      assert (Both : private_change o u t).
      { intros z Away. destruct (Change z Away) as [U M], (Private z Away) as [T N']. exact (conj (eq_trans T U) (eq_trans N' M)). }
      exact (eq_trans (proj2 (private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Both)) Lock).
  - intro Has. exact (False_rect _ (Has NoChild)).
  - change (balance w allow outer (mkLFrame g init (SelectLocalStart.pending g) None
      (Exec (b_label first) tail (b_jump first))) callers m).
    unfold SelectLocalStart.pending. rewrite NoChild. unfold balance in Bank |- *.
    destruct allow; [exact Bank|]. specialize (NoCaller eq_refl).
    split; [constructor; [exact (conj NoCaller (Empty NoCaller))|exact (proj1 Bank)]|].
    specialize (Empty NoCaller). change (locals = []) in Empty.
    cbn [l at_inst lc_frame lf_locals] in Bank. rewrite Empty in Bank. exact (proj2 Bank).
Qed.
End File.
