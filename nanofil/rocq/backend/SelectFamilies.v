(** The coverage check admits a family only after its entry and every
    instruction can restore the shared invariant. A constant return
    exercises both the frame setup and the external return address. *)

From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Located LocatedAllocation Gimso SelectRep SelectFile
  SelectLayout SelectFragment SelectCopy SelectMoves SelectReturn SelectEntry SelectDriver SelectInv.
From Backend Require SelectRuntime SelectGate SelectSegmentsExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition block_of b z := mkBlock b [] [] (JRet (Const z)).
Definition constant n b z := mkFunc n (TAtom "export") (RClass L) [] [block_of b z].
Definition leaf_frame rc :=
  match rc_saves rc, slot (rc_cx rc) KThread with
  | [], Some d => negb (rc_framed rc) && Z.eqb (depth rc) 32 && Z.eqb d 8
  | _, _ => false end.

Definition constants x := match fn x with
  | mkFunc _ lk (RClass L) [] [mkBlock _ [] [] (JRet (Const _))] =>
      term_eqb lk (TAtom "export") && leaf_frame (context x)
  | _ => false end.

Lemma recognize x : constants x = true -> exists n b z, fn x = constant n b z /\ leaf_frame (context x) = true.
Proof.
  unfold constants. destruct (fn x) as [n lk ret ps bs]. destruct ret as [k| | |]; try discriminate.
  destruct k; try discriminate. destruct ps; try discriminate.
  destruct bs as [|[b ph ins j] bs]; try discriminate. destruct ph; try discriminate.
  destruct ins; try discriminate. destruct j; try discriminate. destruct v; try discriminate.
  destruct bs; try discriminate. rewrite andb_true_iff.
  intros [E Frame]. apply term_eqb_eq in E. subst lk. do 3 eexists. now split.
Qed.

Definition save_thread := ins "mov" "q" [reg "rdi"; Layout.mem (-8) "rbp"].
Definition exit_lines rc b z := rejump_lines rc b None
  (EJumpPlain (PReturnValue (RClass L) (Const z) Plan.Registers)).

Definition block_code b z := mkEBlock b [] [] (EJumpPlain (PReturnValue (RClass L) (Const z) Plan.Registers)).

Lemma shape sy n b z pl : Abi.lower_function sy (constant n b z) = Some pl ->
  pl_linkage pl = TAtom "export" /\ pl_return pl = Plan.Registers /\ (pl_incoming pl = [] /\ pl_ret pl = RClass L) /\
  allocated_blocks pl = [block_code b z] /\ entry_plan (constant n b z) pl = pl.
Proof.
  intro P. cbn in P. match type of P with context [Abi.frame_of ?s ?ps ?bs ?r] =>
    destruct (Abi.frame_of s ps bs r) as [fr|]; [|discriminate] end.
  injection P as <-. repeat split; reflexivity.
Qed.

Lemma leaf_ok rc : leaf_frame rc = true -> rc_framed rc = false /\ rc_saves rc = [] /\
  depth rc = 32 /\ slot (rc_cx rc) KThread = Some 8.
Proof.
  unfold leaf_frame. destruct (rc_saves rc); [|discriminate]. destruct (slot _ _) as [d|]; [|discriminate].
  rewrite !andb_true_iff, negb_true_iff, !Z.eqb_eq. intros [[F D] ->]. auto.
Qed.

(** ## Finding the two cuts

    The module may include other functions and data. We recover the
    actual index of each item so that its line numbers include every
    preceding piece of assembly. *)
Local Open Scope nat_scope.

Section Function.
Context (sy : Abi.symbols) (n b : name) (z : Z) (pl : plan) (rc : rctx) (i : nat).
Let f := constant n b z.
Hypothesis Plan : Abi.lower_function sy f = Some pl.
Hypothesis Leaf : leaf_frame rc = true.
Let first := Item i f pl rc Entry.
Let last := Item i f pl rc (Terminator 0 (block_code b z)).

Lemma two_items : function_items i f pl rc = [first;last].
Proof.
  destruct (shape _ _ _ _ _ Plan) as (Link & _ & _ & Blocks & Ep). fold f in Ep.
  unfold function_items. rewrite Ep,Blocks. unfold has_private_entry. rewrite Link. reflexivity.
Qed.

Lemma entry_code : rentry_lines rc (entry_plan f pl) = setup_lines rc ++ [save_thread].
Proof.
  destruct (shape _ _ _ _ _ Plan) as (Link & Ret & [Inputs _] & _ & Ep). fold f in Ep.
  destruct (leaf_ok _ Leaf) as (Frame & Saves & _ & Slot).
  unfold rentry_lines, has_private_entry, slot_store, with_slot. rewrite Ep,Link,Ret,Inputs,Frame,Saves,Slot. reflexivity.
Qed.

Lemma exit_code : exists op suf args, exit_lines rc b z =
  [Ins op suf args; ins "xor" "l" [reg "eax";reg "eax"]; ins0 "leave" []; ins0 "ret" []] /\
  (op = "mov" \/ op = "movabs").
Proof.
  destruct (leaf_ok _ Leaf) as (Frame & Saves & _).
  unfold exit_lines, rejump_lines, rpjump_lines, rframe_pop, rsuccess, rleave_ret. rewrite Frame,Saves.
  cbn [rret_value rload class_half]. unfold load_const_reg.
  repeat match goal with |- context [if ?t then _ else _] => destruct t end;
    (do 3 eexists; split; [reflexivity|auto]).
Qed.

Context (os : list (list (list line))).
Let pre := output_lines (firstn i os) ++ symbol_lines pl (rc_cx rc).
Lemma locations : start os first = List.length pre /\ start os last = List.length pre + 7 /\
  emitted first = setup_lines rc ++ [save_thread] /\ emitted last = exit_lines rc b z.
Proof.
  destruct (shape _ _ _ _ _ Plan) as (Link & _ & _ & Blocks & Ep). fold f in Ep.
  assert (Public : has_private_entry pl = false) by (unfold has_private_entry; now rewrite Link).
  cbn [start emitted first last index fn lowered context action block_code eb_label eb_jump eb_insts].
  unfold before_block,head,allocated_head,SelectEdges.following. rewrite entry_code,Ep,Public,Blocks.
  split; [reflexivity|]. split; [|now split]. unfold pre. rewrite !length_app.
  change (S (List.length (output_lines (firstn i os)) + (List.length (symbol_lines pl (rc_cx rc)) + 6) + 0) + 0 =
    List.length (output_lines (firstn i os)) + List.length (symbol_lines pl (rc_cx rc)) + 7). lia.
Qed.
Let symbol_name := impl_symbol (pl_sig pl) (cx_name (rc_cx rc)).
Let prefix := setup_lines rc ++ [save_thread; label (target_name rc (block_of b z))].

Lemma layout : listing os i f pl rc ->
  (exists before, pre = before ++ [label symbol_name]) /\
  (exists tail, output_lines os = pre ++ prefix ++ tail) /\
  position os i f pl rc (Exec b [] (JRet (Const z))) (List.length pre + 7) (exit_lines rc b z).
Proof.
  intros [tail File]. destruct (shape _ _ _ _ _ Plan) as (Link & Ret & [_ Class] & Blocks & Ep). fold f in Ep.
  assert (Public : has_private_entry pl = false) by (unfold has_private_entry; now rewrite Link).
  assert (Head : head os i f pl rc = pre ++ setup_lines rc ++ [save_thread]).
  { unfold head,allocated_head,pre. rewrite entry_code,Ep,Public. now rewrite app_assoc. }
  split.
  - exists (output_lines (firstn i os) ++ [Dir (DSection SText); p2align 4] ++
      linkage_globl (pl_linkage pl) symbol_name ++ [Dir (DType (LSym symbol_name) (LSym "function"))]).
    unfold pre,symbol_lines. now rewrite <- !app_assoc.
  - split.
    + rewrite Head,Blocks,Amd64EmitSafety.emitted_cons, <- !app_assoc in File.
      exists (exit_lines rc b z ++ [] ++ tail). exact File.
    + assert (At : nth_error (allocated_blocks pl) 0 = Some (block_code b z)) by now rewrite Blocks.
      assert (Aligned : aligned pl (block_of b z) (block_code b z) ([] ++ [])).
      { unfold aligned. rewrite Ret,Class. repeat split; constructor. }
      pose proof (executing os i f pl rc 0 (block_of b z) (block_code b z) [] [] eq_refl At Aligned) as Pos.
      unfold before_block,jump_lines in Pos. rewrite Head,Blocks,!length_app in Pos.
      replace (List.length pre + 7) with (List.length pre + (5 + 1) + 0 + 1) by lia. exact Pos.
Qed.
End Function.

Definition family := constants.

Section Program.
Context (md : Syntax.module) (os : list (list (list line))).
Let sy := Abi.module_symbols md.
Hypothesis All : all_in_family family md = true.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.

Lemma describe x : In x (items md) -> exists i n b z pl rc,
  Abi.lower_function sy (constant n b z) = Some pl /\ allocated_context sy (constant n b z) pl = Some rc /\
  leaf_frame rc = true /\ listing os i (constant n b z) pl rc /\
  (x = Item i (constant n b z) pl rc Entry \/ x = Item i (constant n b z) pl rc (Terminator 0 (block_code b z))).
Proof.
  intro Member. apply item_origin in Member as (i & f & pl & rc & At & Plain & P & R & Part).
  assert (EntryIn : In (Item i f pl rc Entry) (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  destruct (recognize _ (checked _ _ _ All EntryIn)) as (n & b & z & Eq & Leaf). cbn [fn] in Eq. subst f.
  destruct (emitted_listing _ _ _ _ Built At Plain) as (p & r & Lower & Ctx & List).
  rewrite P in Lower. injection Lower as <-. rewrite R in Ctx. injection Ctx as <-.
  rewrite (two_items _ _ _ _ _ _ _ P) in Part. exists i,n,b,z,pl,rc.
  repeat split; try assumption. destruct Part as [<-|[<-|[]]]; auto.
Qed.

Lemma boundaries x : In x (items md) -> resumes os x = [] /\
  exists k name, start os x = S k /\ nth_error (output_lines os) k = Some (label name).
Proof.
  intro Member. destruct (describe _ Member) as (i & n & b & z & pl & rc & P & R & Leaf & List & Choice).
  destruct (locations _ _ _ _ _ _ i P Leaf os) as (A & B & Enter & Exit).
  destruct (layout _ _ _ _ _ _ i P Leaf os List) as ((before & Pre) & (tail & File) & _).
  destruct Choice as [->| ->]; unfold resumes.
  - rewrite Enter,A. split; [reflexivity|]. rewrite Pre in File |- *. rewrite length_app.
    exists (List.length before), (impl_symbol (pl_sig pl) (cx_name (rc_cx rc))).
    split; [cbn; lia|]. rewrite File, <- app_assoc, nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - destruct (exit_code b z rc Leaf) as (op & suf & args & Lines & Form). rewrite Exit, Lines,B.
    split; [destruct Form as [->| ->]; reflexivity|].
    exists (List.length (output_lines (firstn i os) ++ symbol_lines pl (rc_cx rc)) + 6),
      (target_name rc (block_of b z)). split; [lia|].
    rewrite File,nth_error_app2 by lia. rewrite Nat.add_sub_swap by lia. now rewrite Nat.sub_diag, Nat.add_0_l.
Qed.

Lemma no_resume pc : ~ resume_at md os pc.
Proof. intros (x & InX & At). rewrite (proj1 (boundaries x InX)) in At. contradiction. Qed.

Lemma interior pc ls : placed_at (output_lines os) pc ls ->
  (forall k name, k + 1 < List.length ls -> nth_error ls k <> Some (label name)) ->
  forall j, pc < j < pc + List.length ls -> cuts os md j = false.
Proof.
  intros Here Lines j Range. destruct (cuts os md j) eqn:C; [|reflexivity].
  apply existsb_exists in C as (x & Member & C). destruct (boundaries _ Member) as (Empty & k & name & Start & At).
  rewrite Empty,Start in C. cbn [existsb] in C. rewrite orb_false_r in C. apply Nat.eqb_eq in C. subst j.
  exfalso. assert (H : k-pc < List.length ls) by lia. apply nth_error_Some in H.
  destruct (nth_error ls (k-pc)) as [line|] eqn:E; [|contradiction].
  specialize (Here _ _ E). replace (pc+(k-pc)) with k in Here by lia. rewrite At in Here.
  injection Here as <-. exact (Lines (k-pc) name ltac:(lia) E).
Qed.
Hypothesis Unique : unique_labels (output_lines os) = true.

Lemma initial_item c pc : FileCall.ready md c -> label_pc (output_lines os) (call_label c) = Some pc ->
  exists i n b z pl rc world,
    call_function c = constant n b z /\ call_machine c = initial world /\
    caller (CallBounds 56 []) world /\
    Abi.lower_function sy (constant n b z) = Some pl /\ allocated_context sy (constant n b z) pl = Some rc /\
    leaf_frame rc = true /\ listing os i (constant n b z) pl rc /\
    nth_error md i = Some (IFunc (constant n b z)) /\
    pc = start os (Item i (constant n b z) pl rc Entry).
Proof.
  intros [(Member & spec & world & Spec & Name & Mem & Machine & Call & _) _] At.
  apply In_nth_error in Member as [i Index].
  unfold function_interface,selected_emitter in Spec.
  destruct (Abi.lower_function _ _) as [pl|] eqn:P; [|discriminate].
  assert (Plain : setjmp_func (call_function c) = false).
  { unfold all_in_family,pieces in All. apply forallb_forall with (x:=items_of sy i (IFunc (call_function c))) in All.
    - cbn [items_of] in All. now destruct (setjmp_func _).
    - apply numbered_in. exists i,(IFunc (call_function c)). split; [exact Index|now left]. }
  rewrite Plain in Spec. destruct (pl_return pl) eqn:Ret; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:R; [|discriminate]. injection Spec as <-.
  assert (EntryIn : In (Item i (call_function c) pl rc Entry) (items md)).
  { apply item_origin. exists i,(call_function c),pl,rc. repeat split; try assumption. now left. }
  destruct (recognize _ (checked _ _ _ All EntryIn)) as (n & b & z & Eq & Leaf). cbn [fn context] in Eq,Leaf.
  rewrite Eq in P,R,EntryIn,Index,Plain.
  destruct (emitted_listing _ _ _ _ Built Index Plain) as (p & r & Lower & Ctx & List).
  rewrite P in Lower. injection Lower as <-. rewrite R in Ctx. injection Ctx as <-.
  destruct (layout _ _ _ _ _ _ i P Leaf os List) as ((before & Pre) & (tail & File) & _).
  rewrite Pre, <- app_assoc in File. pose proof (label_pc_at _ _ _ _ Unique File) as Label.
  rewrite Name in At. change (label_pc (output_lines os) (impl_symbol (pl_sig pl) (cx_name (rc_cx rc))) = Some pc) in At.
  exists i,n,b,z,pl,rc,world. split; [exact Eq|]. split; [exact Machine|]. split.
  - destruct (shape _ _ _ _ _ P) as (_ & _ & [Inputs _] & _).
    destruct (leaf_ok _ Leaf) as (_ & _ & Size & _). unfold depth in Size.
    change (caller (bounds (from_plan pl (rc_cx rc))) world) in Call.
    unfold from_plan,incoming_registers in Call. rewrite Size,Inputs,Ret in Call. exact Call.
  - repeat split; try assumption. rewrite (proj1 (locations _ _ _ _ _ _ i P Leaf os)),Pre,length_app. cbn [List.length].
    rewrite Label in At. injection At as <-. lia.
Qed.
End Program.

(** ## Entering the first block

    The prologue leaves the IR at block entry. Its final store can
    take the IR step into the block, so skipping the label requires
    no further change to the located state. *)
Local Open Scope Z_scope.

Lemma through_label {rt code} (a : addresses rt code) c ge lo (post : lconfig -> machine -> Prop)
    lines pc l u name next : lines <> [] ->
  Forall (fun line => match line with Ins _ _ _ => True | _ => False end) lines ->
  (forall last v, post last v -> lreachable ge lo last next) ->
  fragment a c ge lo (fun dst last v => dst = None /\ post last v) lines pc l u ->
  fragment a c ge lo (fun dst last v => dst = None /\ last = next /\ exists prev, post prev v)
    (lines ++ [label name]) pc l u.
Proof.
  revert pc l u. induction lines as [|line tail IH]; intros pc l u Nonempty Forms Advance Run; [contradiction|].
  inversion Forms as [|? ? Form More]; subst. destruct line; try contradiction.
  destruct Run as [Safe Run]. split; [exact Safe|]. intro h. specialize (Run h).
  match type of Run with context [file_step _ _ _ ?i _] => destruct (file_step a h pc i u) as [[[j|why] v]|] end;
    [|exact Run|contradiction].
  destruct Run as (last & Path & [[-> Rest]|(dst & _ & Bad & _)]); [|discriminate].
  destruct tail as [|x xs].
  - destruct Rest as [_ End]. exists next. split; [eapply rt_trans; [exact Path|eapply Advance; exact End]|].
    left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|now exists last].
  - exists last. split; [exact Path|]. left. split; [reflexivity|]. now apply IH.
Qed.

Lemma saved_words rc s p x : leaf_frame rc = true -> saved rc s p x ->
  (p = stack s /\ x = caller_pc s) \/ (p = stack s - 8 /\ x = get_reg S64 RBP s) \/
  (p = stack s - 16 /\ x = tls s) \/ (p = tls s + 16 /\ x = top_link s s).
Proof.
  intros Leaf. destruct (leaf_ok _ Leaf) as (Frame & Saves & _ & Slot).
  unfold saved. rewrite Slot,Saves,Frame. intros [H|[H|[(d & D & -> & ->)|[(r & d & Bad & _)|H]]]];
    [now left|right; now left| |contradiction|right; right; now right].
  injection D as <-. right; right; left. unfold at_slot. split; [lia|reflexivity].
Qed.

Lemma install_thread rt c rc w pm st : leaf_frame rc = true -> pm_temps pm = [] ->
  initial w = call_machine c -> caller (CallBounds 56 []) w ->
  forall u, opened rc (call_machine c) u ->
  installs rt rc c (fun v => frame rc (call_machine c) v /\
    homes pm rc (call_machine c) (objects w) (read_only w) st v) [save_thread] u.
Proof.
  intros Leaf Temps Init (Layout & _) u Open. destruct (leaf_ok _ Leaf) as (_ & _ & Size & Slot).
  pose proof (stack_extent _ _ Layout) as Range. change (8 <= 56 <= sp w) in Range.
  pose proof (stack_top _ _ Layout) as High. pose proof (distinct_areas _ _ Layout) as Apart.
  change (thread w + 24 <= sp w - 56 \/ sp w + 8 <= thread w) in Apart.
  rewrite <- Init in Open. destruct Open as [Bytes Map BP SP Regs].
  assert (Addr : effective_address (mkAddress RBP (-8)) u = sp w - 16).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite BP.
    unfold stack. fold (sp w). rewrite wrap_small by lia. lia. }
  eapply save_in with (addr:=mkAddress RBP (-8)) (src:=RDI); [reflexivity| |].
  - rewrite Addr, <- Init. left. unfold area,at_slot,stack. fold (sp w). rewrite Size. lia.
  - constructor. rewrite Addr, <- Init, (Regs RDI) by discriminate. split.
    + split; [now rewrite get_reg_set_bytes|]. split; [exact SP|]. split; [now exists 8|]. split.
      * intros r CS _. rewrite get_reg_set_bytes. apply Regs; destruct r; discriminate.
      * intros p x Saved. cbn [bytes set_bytes]. rewrite Bytes. unfold pushed.
        apply saved_words in Saved; [|exact Leaf]. unfold stack,tls,caller_pc,top_link in *.
        unfold stack,tls in *. fold (sp w) (thread w) in *.
        destruct Saved as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
          repeat rewrite read_write_at_apart by (cbn; lia); try reflexivity;
          rewrite read_write_at_same; apply wrap_small, get_reg_range.
    + intros n k h InT. rewrite Temps in InT. contradiction.
Qed.

Definition begin_at n b z st m := entry_state (constant n b z) st (block_of b z) [] m (-1).
Definition end_at n b z st m := at_inst (constant n b z) st [] b [] (JRet (Const z)) m (-2).

Lemma enter sy ge n b z pl rc st m : Abi.lower_function sy (constant n b z) = Some pl ->
  allocated_context sy (constant n b z) pl = Some rc ->
  lreachable ge (allocated_layout sy) (begin_at n b z st m) (end_at n b z st m).
Proof.
  intros P R. apply rt_step. eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=config_of (allocated_layout sy) (end_at n b z st m)); try apply loses_same; try reflexivity.
  - apply step_next. cbn -[view name_eqb]. rewrite Walk.name_eqb_refl. reflexivity.
  - split; [|intros; reflexivity]. intros x k H. change (In (x,k) (pm_temps (function_placement sy (constant n b z)))) in H.
    unfold function_placement in H. rewrite P,R in H. contradiction.
Qed.

Section Simulation.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Let rel := inv w md os a ge.
Let run := segment FileCall.owned FileCall.result a hs ge lo (cuts os md) (rep os md rel).
Hypothesis All : all_in_family family md = true.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.

Lemma begin_run c pc fr st : SelectRuntime.ready w md c -> returns_outside a c ->
  label_pc (output_lines os) (call_label c) = Some pc ->
  call_frame (call_function c) (call_arguments c) = Some fr ->
  run c false (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc (call_machine c).
Proof.
  intros Ready Outside At Fr. pose proof (SelectRuntime.ready_file _ _ _ Ready) as FileReady.
  destruct (initial_item md os All Built Unique c pc FileReady At)
    as (i & n & b & z & pl & rc & world & Fn & Machine & Call & P & R & Leaf & List & Member & Start).
  rewrite Fn in Fr. injection Fr as <-.
  set (f := constant n b z) in *.
  set (l := begin_at n b z st (call_memory c)). set (next := end_at n b z st (call_memory c)).
  destruct (shape _ _ _ _ _ P) as (_ & Ret & [Inputs _] & _).
  destruct (leaf_ok _ Leaf) as (Frame & Saves & Size & Slot).
  assert (Spec : function_interface sy f = Some (from_plan pl (rc_cx rc))).
  { unfold function_interface,selected_emitter. unfold sy in *. rewrite P,Ret,R. reflexivity. }
  assert (Bounds : bounds (from_plan pl (rc_cx rc)) = CallBounds 56 []).
  { unfold from_plan,incoming_registers. unfold depth in Size. now rewrite Size,Inputs,Ret. }
  assert (Saved : saved_layout rc (call_machine c)).
  { intros p x H. split; [|congruence]. rewrite Size. unfold at_slot.
    destruct (saved_words _ _ _ _ Leaf H) as [[-> _]|[[-> _]|[[-> _]|[-> _]]]]; auto; left; lia. }
  destruct (locations _ _ _ _ _ _ i P Leaf os) as (A & B & _). fold f in A,B. rewrite A in Start. subst pc.
  set (pre := output_lines (firstn i os) ++ symbol_lines pl (rc_cx rc)) in *.
  destruct (prologue md c a ge i f pl rc (block_of b z) [] st [] (-1) (List.length pre) [save_thread]
    _ FileReady Fn Spec P R List eq_refl ltac:(rewrite Bounds,Size; reflexivity) ltac:(lia)
    ltac:(rewrite Size; reflexivity) Saved (entry_code _ _ _ _ _ _ P Leaf)
    ltac:(intros world' _ _ _ d r x H; contradiction)
    ltac:(intros world' u Init Mem Caller _ _ Open; rewrite Bounds in Caller;
      eapply install_thread; [exact Leaf| |exact Init|exact Caller|exact Open];
      change (pm_temps (function_placement sy f) = []); unfold function_placement,sy; now rewrite P,R))
    as (_ & _ & Steps).
  pose proof (entry_code _ _ _ _ _ _ P Leaf) as Lines. fold f in Lines. rewrite Lines in Steps.
  destruct (layout _ _ _ _ _ _ i P Leaf os List) as (_ & (tail & File) & Pos).
  set (lines := setup_lines rc ++ [save_thread; label (target_name rc (block_of b z))]).
  assert (Here : placed_at (output_lines os) (List.length pre) lines) by (rewrite File; apply placed_in_piece).
  set (post := fun (last : lconfig) v => last = l /\ mapped v = mapped (call_machine c) /\
    untouched (call_machine c) v /\ active md (call_machine c) l v).
  refine (placed_segment FileCall.owned FileCall.result a hs c ge lo (cuts os md) (rep os md rel)
    (fun dst last v => dst = None /\ last = next /\ exists prev, post prev v) (List.length pre + 7)%nat l _ lines
    (List.length pre) l (call_machine c) (rt_refl _ _ _) Here eq_refl _ _).
  - intros dst last v j Path [-> [-> (prev & _ & Map & _ & Active)]] Dst.
    change (j = List.length pre + 7)%nat in Dst. subst j.
    set (y := Item i f pl rc (Terminator 0 (block_code b z))).
    assert (InY : In y (items md)).
    { apply item_origin. exists i,f,pl,rc. repeat split; try assumption.
      unfold f. rewrite (two_items _ _ _ _ _ _ i P). right. now left. }
    split.
    + apply existsb_exists. exists y. split; [exact InY|]. apply existsb_exists. exists (start os y).
      split; [now left|apply Nat.eqb_eq; symmetry; exact B].
    + split.
      * exists y. split; [exact InY|]. split; [reflexivity|]. split; [exact List|]. split; [symmetry; exact B|].
        destruct (shape _ _ _ _ _ P) as (_ & _ & [_ Class] & Blocks & _).
        exists (block_of b z),[],[]. split; [reflexivity|]. split.
        -- cbn [y lowered]. now rewrite Blocks.
        -- split; [cbn [y lowered]; unfold aligned; rewrite Ret,Class; repeat split; constructor|repeat split].
      * constructor; try assumption.
        -- now exists (List.length pre).
        -- exists (-1), (mkConfig (Semantics.mkFrame f [] [] None (Enter b None)) [] (call_memory c) (-1)), l.
           split; [lia|]. split; [|exact Path]. exists (Semantics.mkFrame f [] [] None (Enter b None)),st.
           rewrite Fn. split; [now destruct (call_arguments c)|]. split; [intros ? ? ? ? H; discriminate|auto].
        -- intros x _. now rewrite Map.
        -- apply running; [|now split]. split; [reflexivity|]. split; [reflexivity|]. split; [intros H; now elim H|].
           intros name. discriminate.
  - apply (interior md os All Built _ _ Here). intros k name H.
    change (k + 1 < 7)%nat in H. do 6 (destruct k; [discriminate|]). lia.
  - apply (through_label a c ge lo post (setup_lines rc ++ [save_thread]));
      [discriminate|repeat constructor| |exact Steps].
    intros last v [-> _]. exact (enter _ ge _ _ _ _ _ _ _ P R).
Qed.

Lemma finish_run x c l pc u : site os md x l pc -> rel c l pc u -> frame_ready md os l ->
  represents md (call_machine c) l u -> run c false l pc u.
Proof.
  intros (Member & Fn & Listing & Match) [Ready Outside [entry At] _ Map _] Control State.
  destruct (initial_item md os All Built Unique c entry (SelectRuntime.ready_file _ _ _ Ready) At)
    as (ii & nn & bb & zz & pp & rr & world & InitFn & Machine & (_ & _ & Room & _ & _ & Mapped) & _).
  change (limit (initial world) < stack (initial world) - 56 + 16) in Room.
  assert (Access : forall d, -8 <= d <= 0 -> accessible S64 (stack (call_machine c) + d) u = true).
  { intros d D. apply all_mapped_spec. intros k K. change (0 <= k < 8) in K. rewrite Map.
    - rewrite Machine. apply Mapped. left. change (sp world - 56 <= sp world + d + k < sp world + 8). lia.
    - left. rewrite Machine,InitFn. change (limit (initial world) - 16 <= stack (initial world) + d + k <
        stack (initial world) + 8 + 8*0). lia. }
  destruct (describe md os All Built _ Member) as (i & n & b & z & pl & rc & P & R & Leaf & List & Choice).
  destruct l as [[f st locals doom pt] cs m fuel]. cbn [lc_frame lf_at lf_fn] in Fn,Match. subst f.
  destruct Control as (Doom & Locals & Callers & Block).
  cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Doom,Locals,Callers,Block. subst doom.
  destruct cs; [|destruct (Callers ltac:(discriminate)) as [j J]; exact (False_rect _ (no_resume md os All Built j J))].
  destruct Choice as [->| ->]; cbn [fn] in Locals;
    destruct pt as [|name [pred|]|name rest jump]; try contradiction;
    try solve [exfalso; exact (Block name eq_refl)].
  specialize (Locals eq_refl). subst locals.
  destruct Match as (Start & src & prefix & post & Src & _ & (_ & _ & Body & _) & _ & _ & Point).
  injection Src as <-. cbn [block_of b_insts] in Body. rewrite flat_map_app, <- app_assoc in Body.
  symmetry in Body. apply app_eq_nil in Body as [_ Empty]. rewrite Empty in Point. injection Point as -> -> ->.
  rewrite (proj1 (proj2 (locations _ _ _ _ _ _ i P Leaf os))) in Start. subst pc.
  destruct (layout _ _ _ _ _ _ i P Leaf os List) as (_ & _ & Pos).
  set (pc := (List.length (output_lines (firstn i os) ++ symbol_lines pl (rc_cx rc)) + 7)%nat) in *.
  destruct (leaf_ok _ Leaf) as (Frame & Saves & _).
  set (last := at_inst (constant n b z) st [] b [] (JRet (Const z)) m fuel).
  change (position os i (constant n b z) pl rc (Exec b [] (JRet (Const z))) pc (exit_lines rc b z)) in Pos.
  destruct (exit_code b z rc Leaf) as (op & suf & args & Lines & _).
  refine (position_segment md c rt hs ge lo os i (constant n b z) pl rc last last pc (exit_lines rc b z) u
    (fun _ _ => False) _ _ a (fun _ => True) List Pos _ (rt_refl _ _ _) Map State _ _ I _ _).
  - rewrite Lines. discriminate.
  - refine (scalar_return md c a ge lo rc (constant n b z) st b m fuel u (Const z) z false
      _ Frame Saves eq_refl Outside _ _ _ eq_refl).
    + exists pl. auto.
    + rewrite Machine. lia.
    + exact (Access (-8) ltac:(lia)).
    + specialize (Access 0 ltac:(lia)). now rewrite Z.add_0_r in Access.
  - intros line _ h j opcode before k after _ _ _. exact I.
  - apply (interior md os All Built _ _ (position_lines _ _ _ _ _ List _ _ _ Pos)). rewrite Lines.
    intros k label H. change (k + 1 < 4)%nat in H. do 3 (destruct k; [discriminate|]). lia.
  - intros dst next v j _ [].
Qed.

Theorem constants_run : run_family w md os a ge hs constants.
Proof.
  intros x c l pc u _ Site Cut Inv. pose proof Inv as [Ready Outside _ _ _ Phase].
  destruct Phase as [fr st pc Frame Load Seed At|l pc u Control State|l pc u rc d Resume _].
  - now apply begin_run.
  - exact (finish_run x c l pc u Site Inv Control State).
  - destruct Resume as (y & InY & Here & _). exfalso. apply (no_resume md os All Built pc). now exists y.
Qed.

Theorem simulation : family_sound family (SelectRuntime.ready w) FileCall.owned FileCall.result md os a hs ge rel.
Proof.
  constructor; [|exact constants_run]. intros c pc Ready Outside At.
  destruct (initial_item md os All Built Unique c pc (SelectRuntime.ready_file _ _ _ Ready) At)
    as (i & n & b & z & pl & rc & world & Fn & _ & _ & P & R & Leaf & List & Index & Start).
  set (fr := Semantics.mkFrame (constant n b z) [] [] None (Enter b None)).
  set (st := incoming_store (call_machine c)).
  assert (Frame : call_frame (call_function c) (call_arguments c) = Some fr) by (rewrite Fn; reflexivity).
  assert (Load : loaded (lo_place lo (call_function c)) (fr_env fr) st) by (intros ? ? ? ? H; discriminate).
  exists fr,st,(-1). split; [exact Frame|]. split; [lia|]. split; [exact Load|].
  refine (seed_at w md os a ge c pc fr st _ Ready Outside At Frame Load (fun _ _ => eq_refl) Start _).
  split.
  - apply item_origin. exists i,(constant n b z),pl,rc. repeat split; try assumption. now left.
  - split; [reflexivity|]. split; [exact List|]. split; [exact Start|]. now exists (block_of b z),[].
Qed.
End Simulation.

(** The check applies to the whole listing. The two compiler theorems
    require no further proof about the instructions of a covered file. *)
Theorem sound w md : SelectDriver.sound family (SelectRuntime.honest w) (SelectRuntime.ready w)
  FileCall.owned FileCall.result md.
Proof.
  intros os rt a hs ge _ (_ & _ & All) Built Unique _ _. exists (inv w md os a ge).
  now apply simulation.
Qed.

Theorem safe w md code : validated md -> covered family md -> compiles_to_amd64 md code ->
  memory_safe (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned md code.
Proof. exact (SelectDriver.safe _ _ _ _ _ (sound w) md code). Qed.

Theorem outcomes w md code : validated md -> covered family md -> compiles_to_amd64 md code ->
  preserves_outcomes (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.result md code.
Proof.
  exact (partial_correctness (covered family) (SelectRuntime.honest w) (SelectRuntime.ready w)
    FileCall.owned FileCall.result (fun _ H => conj (proj1 H) (proj1 (proj2 H)))
    (fun program => driver _ _ _ _ _ program (sound w program)) md code).
Qed.

Example gate_covered : covered family SelectGate.md.
Proof.
  destruct (SelectGate.covered_allocates _ eq_refl) as [Plain Reads].
  split; [exact Plain|]. split; [exact Reads|]. vm_compute. reflexivity.
Qed.

Example rejects_loop : all_in_family family SelectSegmentsExample.program = false.
Proof. vm_compute. reflexivity. Qed.
