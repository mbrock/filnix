(** The caller lends space for a tuple. The callee must fill that space
    with the words of the very operands that the source jump reads.
    Validation gives each operand a class. Allocation gives it a home,
    and the live frame tells us what that home contains. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Frame Amd64AllocatedHome Amd64Survives Amd64StaticUsesLines Amd64EmitAllocation
  Located LocatedAllocation LocatedTyped SelectDriver SelectRep SelectTerms
  SelectCopy SelectFamilies SelectBuffer SelectBufferLoad
  SelectBufferTyped.
From Backend Require SelectJumpInput SelectRuntime SelectRetained SelectRejected ResultRow.
Import ListNotations.
Local Open Scope Z_scope.

(** A buffer row retains both source operands. In particular a global
    symbol cannot occur as the source of a lower: the validator already
    rules it out in a tuple return. *)
Theorem row md sy x pb ws : valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function sy (fn x) = Some (lowered x) ->
  allocated_context sy (fn x) (lowered x) = Some (context x) ->
  In pb (pl_blocks (lowered x)) -> pb_jump pb = PReturnBuffer ws ->
  exists k h n v z, fn_ret (fn x) = RTuple [k;h] /\ In ([k;h],n) ResultRow.large /\
    pl_return (lowered x) = Buffer n /\ ws = ResultRow.result_words [k;h] v z /\
    SelectJumpInput.input x k v = true /\ SelectJumpInput.input x h z = true.
Proof.
  intros V M Low C B J.
  destruct (ResultRow.row_in_plan _ _ _ _ _ _ V M Low B J) as (ks & n & v & z & Ret & Large & R & Code).
  set (eb := build_eblock (plan_read_counts_acc (pl_blocks (lowered x)) nm_empty) pb).
  assert (Block : In eb (allocated_blocks (lowered x))) by (rewrite allocated_blocks_map; now apply in_map).
  assert (Jump : eb_jump eb = EJumpPlain (PReturnBuffer ws)) by (unfold eb,build_eblock; rewrite J; reflexivity).
  destruct (SelectJumpInput.origin md sy x V M Low C _ _ Block Jump) as (src & Eq & _ & Good & Use).
  rewrite Ret,R in Eq. destruct src as [| | |vs| |]; try discriminate Eq.
  cbn [valid_jump] in Good. rewrite Ret in Good. apply andb_true_iff in Good as [Len Good].
  apply Nat.eqb_eq in Len.
  assert (Size : length ks = 2%nat) by (destruct Large as [E|[E|[E|[]]]]; injection E as <- _; reflexivity).
  destruct ks as [|k [|h [|]]]; try discriminate Size.
  destruct vs as [|a [|b [|]]]; try discriminate Len.
  cbn [forallb combine fst snd] in Good. rewrite !andb_true_iff in Good.
  destruct Good as [A [D _]].
  assert (Left : SelectJumpInput.input x k a = true).
  { apply Use; [|exact A]. change (incl (value_temps [a]) (value_temps ([a] ++ [b]))).
    unfold value_temps. rewrite flat_map_app. apply incl_appl,incl_refl. }
  assert (Right : SelectJumpInput.input x h b = true).
  { apply Use; [|exact D]. change (incl (value_temps [b]) (value_temps ([a] ++ [b]))).
    unfold value_temps. rewrite flat_map_app. apply incl_appr,incl_refl. }
  exists k,h,n,a,b. rewrite (proj1 (ResultRow.row_made _ _ a b Large)) in Eq.
  injection Eq as E. auto 8.
Qed.

(** Each pointer contributes an address and a lower. We keep the exact
    lower from the source slot because the payload check alone does not
    identify the collector's singleton or exclude linked functions. *)
Definition roots w K m ro u o (zs : list Z) :=
  let root p a := SelectRuntime.home_lower w K m ro u a (ptr_cap p) in
  match o,zs with
  | Rets [WPtr p;WPtr q],[_;a;_;b] => root p a /\ root q b
  | Rets [WPtr p;WInt _],[_;a;_] | Rets [WInt _;WPtr p],[_;_;a] => root p a
  | _,_ => False end.

(** The live frame supplies the exact function table entry for each
    returned function pointer. The loan must also leave the header of
    each returned pointer outside the area that the callee writes. *)
Section Return.
Variables (w : SelectRuntime.world) (md : Syntax.module) (x : plan_item)
  (c : function_call) (rt : Amd64Flow.linkage) (ge : genv) (K : SelectFootprint.tracked)
  (ro : oid -> bool) (m : Memory.mem) (st : store) (locals : list (name * option oid))
  (cs : list (lframe * pending)) (b : name) (v z : value) (fuel n : Z) (u : machine).
Let s := SelectBuffer.entry c.
Let rc := context x.
Let e := view (lo_place (layout_of md) (fn x)) st.
Let j := JRets [v;z].
Let l := at_inst (fn x) st locals cs b [] j m fuel.
Let T := SelectRuntime.function_lower w.
Hypothesis Low : lower_function (module_symbols md) (fn x) = Some (lowered x).
Hypothesis C : allocated_context (module_symbols md) (fn x) (lowered x) = Some rc.
Hypothesis Homes : SelectRep.homes (placement_of x) rc s st u.
Hypothesis Reads : located_operands (layout_of md) l.
Hypothesis Bp : regs u RBP = stack s - 8.
Hypothesis Current : SelectRetained.demands w md K m ro u (lc_frame l) (stack s - 8) [].
Hypothesis Apart : forall src p lw, In src [v;z] -> value_x ge e P src = Some (WPtr p) ->
  lower rc u src lw -> SelectRuntime.home_lower w K m ro u lw (ptr_cap p) ->
  forall y, lw-16 <= y < lw -> ~ area c n y.

Lemma placement : lo_place (layout_of md) (fn x) = placement_of x.
Proof. change (function_placement (module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Low,C. Qed.

Lemma used t : In (Tmp t) [v;z] -> In t (next_uses (lf_at (lc_frame l))).
Proof. intros [->|[->|[]]]; [now left|destruct v; cbn; auto]. Qed.

(** The address or integer word can live in a register or a spill.
    Both cases read the same bits as the located store. *)
Lemma temporary t k : In (Tmp t) [v;z] -> word_input x k (Tmp t) = true ->
  exists val a, value_x ge e k (Tmp t) = Some val /\ read_temp (placement_of x) st t k = Some val /\
    allocated_word rc u t a /\ encodes (st (pm_home (placement_of x) t)) a.
Proof.
  intros Here Ok. pose proof (word_member _ _ _ Ok) as Member.
  pose proof (Reads t k (used t Here)) as Read. cbn [l at_inst lc_frame lf_fn lf_store] in Read.
  rewrite placement in Read. destruct (Read Member) as (val & Lookup & Get & Kind).
  assert (Val : value_x ge e k (Tmp t) = Some val) by (unfold value_x,e; rewrite placement,Lookup; exact Kind).
  pose proof (Homes t k _ Member (or_introl eq_refl)) as H.
  unfold word_input,register_input,spilled in Ok. unfold allocated_word,key_pm_loc,rc.
  destruct (pm_home _ _) as [r|d|] eqn:E; try discriminate.
  - exists val,(get_reg S64 (home_register r) u). rewrite (reg_at _ _ _ E).
    split; [exact Val|]. split; [exact Get|]. split; [now exists (PmReg r)|exact (proj2 H)].
  - exists val,(contents s u d). destruct (spill_at _ _ _ E) as [No S]. rewrite No,S.
    split; [exact Val|]. split; [exact Get|]. split; [|exact (proj2 (proj2 (proj2 H)))].
    exists (PmSlot d). split; [reflexivity|]. cbn [read_home]. unfold slot_address,contents,at_slot. now rewrite Bp.
Qed.

Lemma pointer_at src : In src [v;z] -> SelectJumpInput.input x P src = true ->
  exists p lw, value_x ge e P src = Some (WPtr p) /\ carries T K ro m c n u p lw /\
    wide rt rc u src (ptr_addr p) /\ lower rc u src lw /\ SelectRuntime.home_lower w K m ro u lw (ptr_cap p).
Proof.
  intros InRow Ok.
  assert (Pair : exists p lw, value_x ge e P src = Some (WPtr p) /\ wide rt rc u src (ptr_addr p) /\
    lower rc u src lw /\ SelectRuntime.home_lower w K m ro u lw (ptr_cap p)).
  { destruct src as [t|a|]; [|exists (mkPtr (wrap S64 a) CNone),0; repeat split; left; left; split; [constructor|now left]|discriminate].
    apply andb_true_iff in Ok as [Word Slot]. destruct (lower_at _ _ Slot) as (d & S & Place).
    destruct (temporary t P InRow Word) as (val & a & Val & Get & Addr & Bits).
    pose proof Get as Exact. unfold read_temp in Get. rewrite Place in Get.
    destruct (st (pm_home _ _)) as [[i| |]| |]; try discriminate Get.
    destruct (st (HSlot d)) as [| |cap]; try discriminate Get. injection Get as <-.
    cbn [encodes] in Bits. subst i. exists (mkPtr a cap),(contents s u d).
    split; [exact Val|]. split; [exact Addr|]. split.
    - exists d. split; [exact S|]. unfold slot_address,contents,at_slot. now rewrite Bp.
    - pose proof (Current t (mkPtr a cap) (word_member _ _ _ Word) (LocatedNeed.operand _ _ _ (used t InRow)) ltac:(simpl; tauto)) as Root.
      cbn [l at_inst lc_frame lf_fn lf_store] in Root. rewrite placement in Root.
      exact (Root Exact d Place). }
  destruct Pair as (p & lw & Val & Addr & Lower & Root). exists p,lw. split; [exact Val|].
  split; [|auto].
  split; [exact (proj1 (SelectRetained.home_evidence _ _ _ _ _ _ _ Root))|].
  split; [exact (Apart src p lw InRow Val Lower Root)|].
  destruct (ptr_cap p); try exact I. exact (SelectRejected.pinned_function _ _ _ _ _ _ _ Root).
Qed.

Lemma long_at src : In src [v;z] -> SelectJumpInput.input x L src = true ->
  exists a, value_x ge e L src = Some (WInt a) /\ wide rt rc u src a.
Proof.
  intros InRow Ok. cbn [SelectJumpInput.input] in Ok. unfold integer_source in Ok.
  rewrite orb_false_r in Ok.
  destruct src as [t|a|]; [|exists (wrap S64 a); now split|discriminate].
  destruct (temporary t L InRow Ok) as (val & a & Val & Get & Addr & Bits).
  rewrite (integer_read _ _ _ _ _ _ (or_intror eq_refl) Get Bits) in Val. now exists a.
Qed.

(** The same two reads give the source outcome and the machine words
    that [SelectBufferTyped.install] consumes. *)
Theorem supplied pb ws : valid md = Some true -> In (IFunc (fn x)) md -> call_function c = fn x ->
  In pb (pl_blocks (lowered x)) -> pb_jump pb = PReturnBuffer ws ->
  pl_return (lowered x) = Buffer n -> lower_jump (fn_ret (fn x)) (Buffer n) j = PReturnBuffer ws ->
  exists ks vals, fn_ret (fn x) = RTuple ks /\ map2_option (value_x ge e) ks [v;z] = Some vals /\
    exists zs, encoding T K ro m c n u ks (Rets vals) zs /\
      Forall2 (source_at rt rc u) ws zs /\ roots w K m ro u (Rets vals) zs.
Proof.
  intros V M Fn B J R Jump.
  destruct (row md _ x pb ws V M Low C B J)
    as (k & h & size & a & d & Ret & Large & Proto & Code & A & D).
  rewrite R in Proto. injection Proto as <-. rewrite Ret in Jump. unfold j in Jump.
  rewrite (proj1 (ResultRow.row_made _ _ v z Large)),Code in Jump.
  assert (Same : v = a /\ z = d).
  { destruct Large as [H|[H|[H|[]]]]; injection H as <- <- _; now injection Jump. }
  destruct Same as [<- <-]. subst ws.
  assert (First : In v [v;z]) by now left.
  assert (Second : In z [v;z]) by (right; now left).
  destruct Large as [H|[H|[H|[]]]]; injection H as <- <- _.
  - destruct (pointer_at _ First A) as (p & i & U & I & W & L1 & R1).
    destruct (pointer_at _ Second D) as (q & r & Y & G & Z & L2 & R2).
    exists [P;P],[WPtr p;WPtr q]. split; [exact Ret|]. split; [cbn [map2_option]; now rewrite U,Y|].
    exists [ptr_addr p;i;ptr_addr q;r]. split; [now constructor|]. split; [|now split].
    repeat constructor; assumption.
  - destruct (pointer_at _ First A) as (p & i & U & I & W & L1 & R1).
    destruct (long_at _ Second D) as (r & Y & Z).
    exists [P;L],[WPtr p;WInt r]. split; [exact Ret|]. split; [cbn [map2_option]; now rewrite U,Y|].
    exists [ptr_addr p;i;r]. split; [now constructor|]. split; [|exact R1].
    repeat constructor; assumption.
  - destruct (long_at _ First A) as (r & Y & Z).
    destruct (pointer_at _ Second D) as (p & i & U & I & W & L1 & R1).
    exists [L;P],[WInt r;WPtr p]. split; [exact Ret|]. split; [cbn [map2_option]; now rewrite U,Y|].
    exists [r;ptr_addr p;i]. split; [now constructor|]. split; [|exact R1].
    repeat constructor; assumption.
Qed.
End Return.

(** The assembly driver checks each emitted list for unfinished
    instructions. Even without validation, a global lower would leave
    such an instruction in the return sequence. *)
Lemma global_lower rc g ws off acc : In (Wf L (SrcLower (Global g))) ws ->
  exists line, In line (rbuffer_words_acc rc ws off acc) /\ is_todo line = true.
Proof.
  revert off acc. induction ws as [|[k src] ws IH]; intros off acc; [contradiction|]. intros [E|Here].
  - injection E as -> ->. cbn [rbuffer_words_acc]. rewrite SelectBufferStore.unpack,rev_append_rev,rev_app_distr,rev_involutive.
    eexists. split; [apply in_or_app; left; apply in_or_app; right; left; reflexivity|reflexivity].
  - cbn [rbuffer_words_acc]. now apply IH.
Qed.

Theorem emitted rc from next ws lines : first_todo lines = None ->
  incl (rpjump_lines rc from next (PReturnBuffer ws)) lines ->
  forall g, ~ In (Wf L (SrcLower (Global g))) ws.
Proof.
  intros Clean Part g Bad. destruct (global_lower rc g ws eight [] Bad) as (i & I & Todo).
  assert (Here : In i lines).
  { apply Part. cbn [rpjump_lines]. apply in_or_app. right. apply in_or_app. now left. }
  clear Part. induction lines as [|line lines IH]; [contradiction|]. cbn [first_todo] in Clean.
  destruct (is_todo line) eqn:E.
  - destruct line; repeat match type of Clean with context [match ?x with _ => _ end] => destruct x end; discriminate.
  - destruct Here as [<-|Here]; [congruence|now apply IH].
Qed.
