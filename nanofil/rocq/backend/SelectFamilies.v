(** The coverage check admits a family only after its entry and every
    instruction can restore the shared invariant. A constant return
    exercises both the frame setup and the external return address. *)

From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectFragment SelectCopy SelectMoves SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require SelectRuntime SelectGate SelectSegmentsExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition leaf_frame rc :=
  match rc_saves rc, slot (rc_cx rc) KThread with
  | [], Some d => negb (rc_framed rc) && Z.eqb (depth rc) 32 && Z.eqb d 8
  | _, _ => false end.

Definition save_thread := ins "mov" "q" [reg "rdi"; Layout.mem (-8) "rbp"].

(** A spill must miss both words written by the prologue. The
    remaining homes retain their incoming contents. *)
Definition free_home rc k h := match h with
  | HGhost _ _ => true
  | _ => match k with W | L | P => true | _ => false end &&
      match h with HSlot d => (16 <=? d) && (d <=? depth rc) && (d mod 8 =? 0) | _ => true end
  end.

Definition free_homes rc pm := forallb (fun nk => let '(n,k) := nk in
  free_home rc k (pm_home pm n) && match k with
  | P => free_home rc P (pm_lower pm n) | _ => true end) (pm_temps pm).

Definition entry_ok f pl rc :=
  match fn_params f, fn_blocks f, local_objects f, pl_return pl, pl_incoming pl with
  | [], mkBlock _ [] _ _ :: _, [], Plan.Registers, [] =>
      negb (has_private_entry pl) && negb (variadic_func f) && leaf_frame rc &&
      free_homes rc (allocated_placement f pl rc)
  | _,_,_,_,_ => false end.

Definition fam_entry x := match action x with
  | Entry => entry_ok (fn x) (lowered x) (context x)
  | _ => false end.

Definition placement_of x := allocated_placement (fn x) (lowered x) (context x).

Definition register_input x k src := match src with
  | Const _ => true
  | Tmp n => match pm_home (placement_of x) n with
    | HReg _ => existsb (fun nk => name_eqb n (fst nk) && class_eqb k (snd nk)) (pm_temps (placement_of x))
    | _ => false end
  | _ => false end.

Definition exit_ok x p := match p, fn_ret (fn x) with
  | PReturnValue (RClass W) src Plan.Registers, RClass W => register_input x W src
  | PReturnValue (RClass L) src Plan.Registers, RClass L => register_input x L src
  | PReturnVoid Plan.Registers, RVoid => true
  | _,_ => false end.

Definition fam_return x := match action x with
  | Terminator _ eb => match eb_jump eb, local_objects (fn x) with
    | EJumpPlain p, [] => leaf_frame (context x) && exit_ok x p
    | _,_ => false end
  | _ => false end.

Definition family x := fam_entry x || fam_return x.

Lemma entry_spec f pl rc : entry_ok f pl rc = true ->
  exists b bs, fn_params f = [] /\ fn_blocks f = b :: bs /\ b_phis b = [] /\ local_objects f = [] /\
  pl_return pl = Plan.Registers /\ pl_incoming pl = [] /\ has_private_entry pl = false /\
  variadic_func f = false /\ leaf_frame rc = true /\ free_homes rc (allocated_placement f pl rc) = true.
Proof.
  unfold entry_ok. destruct (fn_params f); [|discriminate].
  destruct (fn_blocks f) as [|[n [|ph ps] ins j] bs]; try discriminate.
  destruct (local_objects f), (pl_return pl), (pl_incoming pl); try discriminate.
  rewrite !andb_true_iff,!negb_true_iff. intros [[[A B] C] D]. do 2 eexists. repeat split; assumption.
Qed.

Lemma public_plan f pl : fn_params f = [] -> entry_plan f pl = pl.
Proof.
  intro Params. unfold entry_plan,share_param_lowers,shared_flights. rewrite Params.
  assert (No : forall xs, flight_param_lowers_acc [] xs [] = []).
  { induction xs as [|i xs IH]; [reflexivity|]. destruct i; try exact IH.
    match goal with h : flight_lower |- _ => destruct h as [|v]; [|destruct v]; exact IH end. }
  assert (Empty : forall bs, fold_left (fun acc b => flight_param_lowers_acc [] (b_insts b) acc) bs [] = []).
  { induction bs; [reflexivity|]. cbn [fold_left]. now rewrite No. }
  cbn [map]. now rewrite Empty.
Qed.

Lemma leaf_ok rc : leaf_frame rc = true -> rc_framed rc = false /\ rc_saves rc = [] /\
  depth rc = 32 /\ slot (rc_cx rc) KThread = Some 8.
Proof.
  unfold leaf_frame. destruct (rc_saves rc); [|discriminate]. destruct (slot _ _) as [d|]; [|discriminate].
  rewrite !andb_true_iff, negb_true_iff, !Z.eqb_eq. intros [[F D] ->]. auto.
Qed.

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

Lemma install_thread rt c rc w pm st : leaf_frame rc = true -> free_homes rc pm = true ->
  seeded pm [] st (call_machine c) ->
  initial w = call_machine c -> caller (CallBounds 56 []) w ->
  forall u, opened rc (call_machine c) u ->
  installs rt rc c (fun v => frame rc (call_machine c) v /\
    homes pm rc (call_machine c) (objects w) (read_only w) st v) [save_thread] u.
Proof.
  intros Leaf Temps Seed Init (Layout & _) u Open. destruct (leaf_ok _ Leaf) as (_ & _ & Size & Slot).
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
    + intros n k h InT Occ. rewrite (Seed h) by reflexivity. rewrite <- Init.
      unfold free_homes in Temps. apply forallb_forall with (x:=(n,k)) in Temps; [|exact InT].
      apply andb_true_iff in Temps as [Primary Lower].
      assert (Free : free_home rc k h = true) by (destruct Occ as [->|[-> ->]]; assumption).
      destruct h as [r|d|]; [| |exact I]; cbn [free_home] in Free; apply andb_true_iff in Free as [Kind Place];
        split; try solve [destruct k; try discriminate; auto].
      * cbn [incoming_store encodes]. rewrite get_reg_set_bytes. apply Regs; destruct r; discriminate.
      * rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Place. destruct Place as [[Lo Hi] Align].
        split; [lia|]. split; [exact Align|]. cbn [incoming_store encodes]. unfold contents,at_slot.
        cbn [bytes set_bytes]. rewrite Bytes. unfold pushed,stack. fold (sp w).
        now repeat rewrite read_write_at_apart by (cbn; lia).
Qed.

Lemma enter ge lo f st b bs m xs rest : fn_blocks f = b :: bs -> b_phis b = [] -> local_objects f = [] ->
  b_insts b = xs ++ rest -> prepared_insts xs = [] ->
  lreachable ge lo (entry_state f st b [] m (-1)) (at_inst f st [] (b_label b) rest (b_jump b) m (-2)).
Proof.
  intros Blocks Phis Locals Insts Empty. eapply rt_trans; [apply rt_step|exact (skip_locations ge lo f st [] [] _ xs rest _ m (-2) Empty)].
  unfold entry_state. rewrite Locals. eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=config_of lo (at_inst f st [] (b_label b) (xs ++ rest) (b_jump b) m (-2)));
    try apply loses_same; try reflexivity.
  - apply step_next. cbn -[view name_eqb]. rewrite Blocks. cbn -[view name_eqb].
    rewrite Walk.name_eqb_refl,Phis,Insts. reflexivity.
  - cbn -[view name_eqb]. rewrite Blocks. cbn -[view name_eqb]. rewrite Walk.name_eqb_refl,Phis. apply writes_same.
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

Lemma fresh_cut x : In x (items md) -> ~ resume_suffix md os (start os x).
Proof.
  intros X (y & Y & Here & Bound). pose proof (resume_bound os _ _ Here) as Range.
  destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

Lemma straight x lines : In x (items md) -> emitted x = lines -> resumes os x = [] ->
  forall j, (start os x < j < start os x + List.length lines)%nat -> cuts os md j = false.
Proof.
  intros X <- Empty j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
  unfold window. rewrite Empty,Nat.sub_diag. exact Range.
Qed.

Lemma initial_item c pc : FileCall.ready md c -> label_pc (output_lines os) (call_label c) = Some pc ->
  exists i pl rc world, let f := call_function c in
    call_machine c = initial world /\ caller (CallBounds 56 []) world /\
    In (Item i f pl rc Entry) (items md) /\ listing os i f pl rc /\
    entry_ok f pl rc = true /\ pc = start os (Item i f pl rc Entry).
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
  set (f := call_function c) in *.
  assert (X : In (Item i f pl rc Entry) (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  assert (Ok : entry_ok f pl rc = true).
  { pose proof (checked _ _ _ All X) as H. change (entry_ok f pl rc || false = true) in H. now rewrite orb_false_r in H. }
  destruct (entry_spec _ _ _ Ok) as (b & bs & Params & Blocks & _ & _ & _ & Inputs & Public & _ & Leaf & _).
  destruct (emitted_listing _ _ _ _ Built Index Plain) as (p & r & Lower & Ctx & List).
  rewrite P in Lower. injection Lower as <-. rewrite R in Ctx. injection Ctx as <-.
  exists i,pl,rc,world. split; [exact Machine|]. split.
  - destruct (leaf_ok _ Leaf) as (_ & _ & Size & _). unfold depth in Size.
    change (caller (bounds (from_plan pl (rc_cx rc))) world) in Call.
    unfold from_plan,incoming_registers in Call. rewrite Size,Inputs,Ret in Call. exact Call.
  - split; [exact X|]. split; [exact List|]. split; [exact Ok|].
    set (sym := impl_symbol (pl_sig pl) (cx_name (rc_cx rc))).
    assert (Pre : exists before, output_lines (firstn i os) ++ symbol_lines pl (rc_cx rc) = before ++ [label sym]).
    { exists (output_lines (firstn i os) ++ [Dir (DSection SText); p2align 4] ++
        linkage_globl (pl_linkage pl) sym ++ [Dir (DType (LSym sym) (LSym "function"))]).
      unfold symbol_lines,sym. now rewrite <- !app_assoc. }
    destruct Pre as [before Pre]. destruct List as [tail File]. unfold head,allocated_head in File.
    rewrite (public_plan _ _ Params),(app_assoc _ (symbol_lines _ _) _),Pre in File.
    rewrite <- (app_assoc before), <- (app_assoc before) in File.
    pose proof (label_pc_at _ _ _ _ Unique File) as Label. rewrite Name in At.
    change (label_pc (output_lines os) sym = Some pc) in At. rewrite Label in At. injection At as <-.
    cbn [start index fn lowered context action]. rewrite (public_plan _ _ Params),Pre,length_app. cbn [List.length]. lia.
Qed.

Lemma call_start f pl rc args : entry_ok f pl rc = true ->
  exists b bs, fn_blocks f = b :: bs /\ call_frame f args =
    Some (Semantics.mkFrame f [] [] None (Enter (b_label b) None)).
Proof.
  intro Ok. destruct (entry_spec _ _ _ Ok) as (b & bs & Params & Blocks & _ & Locals & _ & _ & _ & Var & _).
  exists b,bs. split; [exact Blocks|]. unfold call_frame. rewrite Params,Blocks,Locals,Var. now destruct args.
Qed.

Theorem entry_run : run_family w md os a ge hs fam_entry.
Proof.
  intros [i f pl rc act] c l pc u Ok (X & Fn & List & Match) Cut _ Inv.
  destruct act; try discriminate. change (entry_ok f pl rc = true) in Ok.
  destruct (item_facts _ _ X) as (_ & Plain & P & R & _).
  cbn [index fn lowered context] in Fn,List,Plain,P,R.
  destruct Inv as [Ready Outside Origin Path Map Phase].
  destruct Phase as [fr st pc Fr Load Seed At|l pc u (_ & _ & _ & Block) State|l pc u r d Resume _].
  2: { destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. now elim (Block name eq_refl). }
  2: { destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _]. now elim (fresh_cut _ X). }
  assert (F : call_function c = f).
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _) as [|b bs]; [discriminate|].
    injection Fr as <-. exact Fn. }
  rewrite F in Fr,Seed. destruct (call_start _ _ _ (call_arguments c) Ok) as (b & bs & Blocks & Start).
  rewrite Start in Fr. injection Fr as <-. destruct Match as [-> _].
  destruct (entry_spec _ _ _ Ok) as (b' & bs' & Params & Blocks' & Phis & Locals & Ret & Inputs & Public & _ & Leaf & Temps).
  rewrite Blocks in Blocks'. injection Blocks' as <- <-.
  destruct (leaf_ok _ Leaf) as (Frame & Saves & Size & Slot).
  pose proof (SelectRuntime.ready_file _ _ _ Ready) as FileReady.
  assert (Spec : function_interface sy f = Some (from_plan pl (rc_cx rc))).
  { unfold function_interface,selected_emitter,sy. rewrite P,Ret,Plain,R. reflexivity. }
  assert (Bounds : bounds (from_plan pl (rc_cx rc)) = CallBounds 56 []).
  { unfold from_plan,incoming_registers. unfold depth in Size. now rewrite Size,Inputs,Ret. }
  assert (Saved : saved_layout rc (call_machine c)).
  { intros p x H. split; [|congruence]. rewrite Size. unfold at_slot.
    destruct (saved_words _ _ _ _ Leaf H) as [[-> _]|[[-> _]|[[-> _]|[-> _]]]]; auto; left; lia. }
  pose proof (public_plan f pl Params) as Ep.
  assert (Lines : rentry_lines rc (entry_plan f pl) = setup_lines rc ++ [save_thread]).
  { unfold rentry_lines,slot_store,with_slot. rewrite Ep,Ret,Inputs,Frame,Saves,Slot,Public. reflexivity. }
  set (x := Item i f pl rc Entry) in *.
  assert (Code : emitted x = setup_lines rc ++ [save_thread]).
  { cbn [x emitted fn action lowered context]. rewrite Ep,Public, <- Ep. exact Lines. }
  assert (NoCall : resumes os x = []) by (unfold resumes; rewrite Code; reflexivity).
  assert (Pm : lo_place lo f = allocated_placement f pl rc).
  { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite P,R. }
  change (seeded (lo_place lo f) [] st (call_machine c)) in Seed. rewrite Pm in Seed.
  destruct (prologue md c a ge i f pl rc b bs st [] (-1) (start os x) [save_thread]
    _ FileReady F Spec P R List Blocks ltac:(rewrite Bounds,Size; reflexivity) ltac:(lia)
    ltac:(rewrite Size; reflexivity) Saved Lines
    ltac:(intros world' _ _ _ d r v H; rewrite Params in H; contradiction)
    ltac:(intros world' u Init Mem Caller _ _ Open; rewrite Bounds in Caller;
      unfold lo,layout_of in Pm;
      rewrite Pm; exact (install_thread rt c rc world' _ st Leaf Temps Seed Init Caller u Open)))
    as (Label & _ & Steps). rewrite Lines in Steps.
  destruct (first_site os md i f pl rc b bs X List Blocks) as (End & locs & rest & Insts & Empty & Site).
  set (l := entry_state f st b [] (call_memory c) (-1)).
  set (next := at_inst f st [] (b_label b) rest (b_jump b) (call_memory c) (-2)).
  set (lines := setup_lines rc ++ [save_thread; label (target_name rc b)]).
  set (pre := output_lines (firstn i os) ++ symbol_lines (entry_plan f pl) (rc_cx rc)).
  assert (Head : head os i f pl rc = pre ++ setup_lines rc ++ [save_thread]).
  { unfold head,allocated_head,pre. rewrite Lines,Ep,Public. now rewrite app_assoc. }
  assert (Here : placed_at (output_lines os) (start os x) lines).
  { destruct List as [tail File]. rewrite File,nth_error_app2,Nat.sub_diag in Label by lia.
    destruct (reblocks_lines_acc _ _ [] ++ tail) as [|line more] eqn:E; [discriminate|].
    injection Label as ->. rewrite File,Head, <- app_assoc. exact (placed_in_piece pre lines more). }
  assert (Len : List.length (head os i f pl rc) = (start os x + 6)%nat) by (rewrite Head,length_app; reflexivity).
  set (post := fun (last : lconfig) v => last = l /\ mapped v = mapped (call_machine c) /\
    untouched (call_machine c) v /\ active md (call_machine c) l v).
  assert (Init : l = mkLConfig (placed (Semantics.mkFrame f [] [] None (Enter (b_label b) None)) st) [] (call_memory c) (-1))
    by (unfold l,entry_state; now rewrite Locals).
  rewrite <- Init in Path |- *.
  refine (placed_segment FileCall.owned FileCall.result a hs c ge lo (cuts os md) (rep os md rel)
    (fun dst last v => dst = None /\ last = next /\ exists prev, post prev v) (start os x + 7)%nat l _ lines
    (start os x) l (call_machine c) (rt_refl _ _ _) Here eq_refl _ _).
  - intros dst last v j Reach [-> [-> (prev & _ & M & _ & Active)]] Dst.
    change (j = start os x + 7)%nat in Dst. subst j.
    replace (start os x + 7)%nat with (S (List.length (head os i f pl rc))) by lia.
    split; [exact End|]. split; [now apply Site|]. constructor; try assumption.
    + destruct Path as (fuel & init & first & Neg & Starts & Prev). exists fuel,init,first.
      split; [exact Neg|]. split; [exact Starts|eapply rt_trans; eassumption].
    + intros p _. now rewrite M.
    + apply running; [repeat split; intros; discriminate|now split].
  - intros j Range. destruct (Nat.eq_dec j (List.length (head os i f pl rc))) as [->|Ne].
    + eapply public_label; [exact Built|exact X|exact Blocks|now rewrite Ep|exact NoCall].
    + apply (straight _ _ X Code NoCall). change (start os x < j < start os x + 6)%nat. lia.
  - apply (through_label a c ge lo post (setup_lines rc ++ [save_thread])); [discriminate|repeat constructor| |].
    + intros last v [-> _]. exact (enter ge lo f st b bs _ locs rest Blocks Phis Locals Insts Empty).
    + exact Steps.
Qed.

Lemma exit_spec x : fam_return x = true -> exists n eb p, action x = Terminator n eb /\
  eb_jump eb = EJumpPlain p /\ exit_ok x p = true /\ local_objects (fn x) = [] /\ leaf_frame (context x) = true.
Proof.
  unfold fam_return. repeat match goal with |- context [match ?t with _ => _ end] =>
    destruct t eqn:?; try discriminate end. rewrite andb_true_iff. intros [H K]. do 3 eexists. repeat split; eauto.
Qed.

Lemma exit_jump x r p j q : q = Abi.lower_jump r p j -> exit_ok x q = true ->
  (q = PReturnVoid Plan.Registers /\ j = JRetVoid) \/
  exists (half : bool) src, let k := if half then W else L in
    q = PReturnValue (RClass k) src Plan.Registers /\ j = JRet src /\ fn_ret (fn x) = RClass k /\
    register_input x k src = true.
Proof.
  intros ->. destruct j; try discriminate; destruct r,p; cbn [Abi.lower_jump];
    repeat match goal with |- context [if ?t then _ else _] => destruct t end; try discriminate;
    try solve [intros; now left].
  all: unfold exit_ok; destruct k; try discriminate; destruct (fn_ret _) as [t| | |]; try discriminate;
    destruct t; try discriminate; intro Ok; right;
    first [exists true; eexists; repeat split; exact Ok|exists false; eexists; repeat split; exact Ok].
Qed.

Lemma reg_at x n r : pm_home (placement_of x) n = HReg r -> nm_find n (rc_reg (context x)) = Some r.
Proof.
  cbn [placement_of allocated_placement pm_home]. unfold temp_home,key_pm_loc.
  destruct (has_home _ _ _); [|discriminate]. destruct (nm_find _ _); [congruence|].
  destruct (slot _ _); discriminate.
Qed.

Hypothesis Typed : forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l.

Lemma input_at x c st locals b rest j m fuel u (half : bool) src :
  let l := at_inst (fn x) st locals b rest j m fuel in let k := if half then W else L in
  In x (items md) -> register_input x k src = true ->
  (forall n, src = Tmp n -> In n (next_uses (lf_at (lc_frame l)))) ->
  represents md (call_machine c) l u -> located_operands lo l ->
  exists z, input_word (context x) (call_machine c) u (view (lo_place lo (fn x)) st) src z /\
    (forall n, src = Tmp n -> wrap (width half) z = z).
Proof.
  intros l k X Input Use (_ & pl & rc & ro & Plan & Ctx & Body) Reads.
  destruct src as [n|z|]; [|exists z; split; [reflexivity|intros; discriminate]|discriminate].
  destruct (item_facts _ _ X) as (_ & _ & P & R & _).
  change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in Plan. rewrite P in Plan. injection Plan as <-.
  change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc) in Ctx.
  rewrite R in Ctx. injection Ctx as <-.
  assert (Pm : function_placement (Abi.module_symbols md) (fn x) = placement_of x) by (unfold function_placement; now rewrite P,R).
  unfold register_input in Input. destruct (pm_home _ _) as [r| |] eqn:Home; try discriminate.
  apply existsb_exists in Input as ([t cls] & Member & Test). apply andb_true_iff in Test as [N K].
  cbn [fst snd] in N,K. apply name_eqb_true in N. subst t.
  assert (cls = k) by (destruct cls,k; discriminate || reflexivity). subst cls.
  change (located_operands lo (at_inst (fn x) st locals b rest j m fuel)) in Reads.
  assert (At : lo_place lo (fn x) = placement_of x) by exact Pm.
  specialize (Reads n k (Use n eq_refl)). cbn [at_inst lc_frame lf_fn lf_store] in Reads. rewrite At in Reads |- *.
  destruct (Reads Member) as (v & Lookup & Read & Canon).
  pose proof (body_homes _ _ _ _ _ _ _ _ Body) as Homes.
  cbn [l at_inst lc_frame lf_fn lf_store] in Homes. rewrite Pm in Homes.
  destruct (Homes n k (HReg r) Member (or_introl (eq_sym Home))) as [_ Bits].
  unfold read_temp in Read. destruct half; unfold k in *; rewrite Home in Read;
    destruct (st (HReg r)) as [[z| |]|]; try contradiction; try discriminate;
    injection Read as <-; exists z; split.
  all: first [split; [exact Lookup|rewrite (reg_at _ _ _ Home); symmetry; exact Bits]|intros; now injection Canon].
Qed.

Lemma stop_segment c l u x : In x (items md) -> resumes os x = [] -> emitted x <> [] ->
  placed_at (output_lines os) (start os x) (emitted x) -> backed c u -> represents md (call_machine c) l u ->
  implements md c a ge lo (emitted x) l u (fun _ _ => False) -> run c false l (start os x) u.
Proof.
  intros X NoCall Nonempty Here Map State Impl. specialize (Impl Map State).
  pose proof (straight _ _ X eq_refl NoCall) as Interior.
  destruct (emitted x) as [|line lines]; [contradiction|].
  refine (placed_segment FileCall.owned FileCall.result a hs c ge lo (cuts os md) (rep os md rel)
    (fun _ last v => False /\ represents md (call_machine c) last v)
    (start os x + List.length (line :: lines))%nat l _ (line :: lines) (start os x) l u (rt_refl _ _ _) Here eq_refl
    Interior (Impl _ Here)). intros dst last v j Reach [Bad _]. contradiction.
Qed.

(** A terminator can follow any number of erased source locations.
    The first result move takes those steps before the epilogue runs. *)
Theorem return_run : run_family w md os a ge hs fam_return.
Proof.
  intros x c l pc u Ok (X & Fn & List & Match) Cut _ [Ready Outside [entry At] Path Map Phase].
  destruct (exit_spec x Ok) as (n & eb & q & Act & Jump & Form & Local & Leaf).
  unfold matches in Match. rewrite Act in Match.
  destruct Phase as [fr st pc Fr Load Seed Label|l pc u Control State|l pc u r d Resume _].
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct (initial_item c entry (SelectRuntime.ready_file _ _ _ Ready) At)
      as (ii & pp & rr & world & Machine & (_ & _ & Room & _ & _ & Mapped) & _ & _ & Init & _).
    destruct (entry_spec _ _ _ Init) as (b0 & bs & Params & _).
    change (limit (initial world) < stack (initial world) - 56 + 16) in Room.
    assert (Access : forall d, -8 <= d <= 0 -> accessible S64 (stack (call_machine c) + d) u = true).
    { intros d D. apply all_mapped_spec. intros k K. change (0 <= k < 8) in K. rewrite Map.
      - rewrite Machine. apply Mapped. left. change (sp world - 56 <= sp world + d + k < sp world + 8). lia.
      - left. rewrite Machine,Params. change (limit (initial world) - 16 <= stack (initial world) + d + k <
          stack (initial world) + 8 + 8*0). lia. }
    destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Locals & Callers & _).
    cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals,Callers.
    subst f doom cs. specialize (Locals Local). subst locals. destruct pt as [|name [pred|]|]; try contradiction.
    destruct Match as (-> & b & pre & post & B & E & Aligned & Prefix & Empty & Point).
    injection Point as -> -> ->.
    destruct (item_facts _ _ X) as (_ & _ & P & R & _).
    pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
    unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
    apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
    assert (Erased : prepared_insts (flat_map source post ++ residual b (pre ++ post)) = []).
    { unfold prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
    pose proof (executing os (index x) (fn x) (lowered x) (context x) n b eb (pre ++ post) [] B E) as Pos.
    rewrite app_nil_r in Pos. specialize (Pos Aligned). cbn [flat_map app] in Pos.
    unfold group_lines,jump_lines in Pos. rewrite <- Body,Jump,length_app in Pos.
    cbn [List.length] in Pos. rewrite Nat.add_succ_r in Pos.
    assert (Here : placed_at (output_lines os) (start os x) (emitted x)).
    { unfold start,emitted. rewrite Act,Jump, <- Name. exact (position_lines _ _ _ _ _ List _ _ _ Pos). }
    destruct (leaf_ok _ Leaf) as (Frame & Saves & _).
    set (xs := flat_map source post ++ residual b (pre ++ post)) in *.
    pose proof (skip_locations ge lo (fn x) st [] [] (b_label b) xs [] (b_jump b) m fuel Erased) as Skip.
    rewrite app_nil_r in Skip. specialize (Access 0 ltac:(lia)) as RA. rewrite Z.add_0_r in RA.
    assert (Code : emitted x = rejump_lines (context x) (b_label b) None (EJumpPlain q)).
    { unfold emitted. rewrite Act,Jump, <- Name. destruct (exit_jump _ _ _ _ _ J Form) as [[-> _]|(half & src & -> & _)]; reflexivity. }
    assert (Lines : resumes os x = [] /\ emitted x <> []).
    { unfold resumes. rewrite Code. unfold rejump_lines,rpjump_lines,rframe_pop,rsuccess,rleave_ret.
      destruct (exit_jump _ _ _ _ _ J Form) as [[-> _]|(half & src & -> & _ & _ & Input)]; rewrite Frame,Saves.
      - split; [reflexivity|discriminate].
      - destruct src as [v|z|]; [| |discriminate].
        + unfold register_input in Input. destruct (pm_home _ _) eqn:H; try discriminate.
          destruct half; cbn [rret_value rload class_half]; rewrite (reg_at _ _ _ H); split; [reflexivity|discriminate|reflexivity|discriminate].
        + destruct half; cbn [rret_value rload class_half]; unfold load_const_reg;
            repeat match goal with |- context [if ?t then _ else _] => destruct t end; split; reflexivity || discriminate. }
    refine (stop_segment c _ u x X (proj1 Lines) (proj2 Lines) Here Map State _). rewrite Code.
    destruct (exit_jump _ _ _ _ _ J Form) as [[-> Void]|(half & src & -> & Ret & RetType & Input)].
    + rewrite Void in Skip |- *. exact (void_return md c a ge lo (context x) (fn x) st (b_label b) m fuel u xs
        (ex_intro _ _ (conj P R)) Frame Saves Outside ltac:(rewrite Machine; lia) (Access (-8) ltac:(lia)) RA Skip).
    + rewrite Ret in Path,Skip |- *.
      assert (Live : reached md ge c (at_inst (fn x) st [] (b_label b) [] (JRet src) m fuel)).
      { destruct Path as (t & init & first & Neg & Start & Reach). exists t,init,first.
        split; [exact Neg|]. split; [exact Start|eapply rt_trans; [exact Reach|exact Skip]]. }
      destruct (input_at x c st [] (b_label b) [] (JRet src) m fuel u half src X Input
        ltac:(intros v ->; now left) State (Typed _ _ Ready Live)) as (z & Value & _).
      exact (scalar_return md c a ge lo (context x) (fn x) st (b_label b) m fuel u src z half xs
        (ex_intro _ _ (conj P R)) Frame Saves RetType Outside ltac:(rewrite Machine; lia)
        (Access (-8) ltac:(lia)) RA Value Skip).
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _]. now elim (fresh_cut _ X).
Qed.

Theorem simulation : family_sound family (SelectRuntime.ready w) FileCall.owned FileCall.result md os a hs ge rel.
Proof.
  constructor.
  - intros c pc Ready Outside At.
    destruct (initial_item c pc (SelectRuntime.ready_file _ _ _ Ready) At)
      as (i & pl & rc & world & _ & _ & X & List & Ok & Start).
    destruct (call_start _ _ _ (call_arguments c) Ok) as (b & bs & Blocks & Frame).
    set (fr := Semantics.mkFrame (call_function c) [] [] None (Enter (b_label b) None)) in *.
    set (st := incoming_store (call_machine c)).
    assert (Load : loaded (lo_place lo (call_function c)) (fr_env fr) st) by (intros ? ? ? ? H; discriminate).
    exists fr,st,(-1). split; [exact Frame|]. split; [lia|]. split; [exact Load|].
    refine (seed_at w md os a ge c pc fr st _ Ready Outside At Frame Load (fun _ _ => eq_refl) Start _).
    split; [exact X|]. split; [reflexivity|]. split; [exact List|]. split; [exact Start|]. now exists b,bs.
  - intros x c l pc u H Site Cut Reach Inv. apply orb_true_iff in H as [H|H].
    + exact (entry_run x c l pc u H Site Cut Reach Inv).
    + exact (return_run x c l pc u H Site Cut Reach Inv).
Qed.
End Simulation.

(** A return reads only its live operand. The typing premise concerns
    the original IR run, so it imposes no condition on dead names
    that share a register with the result. *)
Definition typed_calls w md := forall ge c fuel init first,
  environment_of md ge -> SelectRuntime.ready w md c -> fuel < 0 ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first ->
  forall state, reachable ge init state -> typed_operands md (c_frame state).

Theorem sound w md : typed_calls w md -> SelectDriver.sound family (SelectRuntime.honest w) (SelectRuntime.ready w)
  FileCall.owned FileCall.result md.
Proof.
  intros Typing os rt a hs ge Valid (Plain & Reads & All) Built Unique Env _. exists (inv w md os a ge).
  apply simulation; try assumption. intros c l Ready (fuel & init & first & Neg & Start & Reach).
  exact (operand_canonical md ge _ _ _ _ _ _ Valid Plain Reads Env
    (proj1 (proj1 (SelectRuntime.ready_file _ _ _ Ready))) Start
    (Typing ge c fuel init first Env Ready Neg Start) l Reach).
Qed.

Definition supported w md := covered family md /\ typed_calls w md.

Theorem safe w md code : validated md -> supported w md -> compiles_to_amd64 md code ->
  memory_safe (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned md code.
Proof.
  exact (GIMSO (supported w) (SelectRuntime.honest w) (SelectRuntime.ready w)
    FileCall.owned FileCall.result (fun _ H => conj (proj1 (proj1 H)) (proj1 (proj2 (proj1 H))))
    (fun program code rt a hs ge V H => driver _ _ _ _ _ program (sound w program (proj2 H))
      code rt a hs ge V (proj1 H)) md code).
Qed.

Theorem outcomes w md code : validated md -> supported w md -> compiles_to_amd64 md code ->
  preserves_outcomes (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.result md code.
Proof.
  exact (partial_correctness (supported w) (SelectRuntime.honest w) (SelectRuntime.ready w)
    FileCall.owned FileCall.result (fun _ H => conj (proj1 (proj1 H)) (proj1 (proj2 (proj1 H))))
    (fun program code rt a hs ge V H => driver _ _ _ _ _ program (sound w program (proj2 H))
      code rt a hs ge V (proj1 H)) md code).
Qed.

Example gate_covered : covered family SelectGate.md.
Proof.
  destruct (SelectGate.covered_allocates _ eq_refl) as [Plain Reads].
  split; [exact Plain|]. split; [exact Reads|]. vm_compute. reflexivity.
Qed.

Example spin_entry : existsb fam_entry (items SelectSegmentsExample.program) = true.
Proof. vm_compute. reflexivity. Qed.

Example rejects_loop : all_in_family family SelectSegmentsExample.program = false.
Proof. vm_compute. reflexivity. Qed.

Import IRNotation.
Example void_covered : all_in_family family [IFunc ir_fn{ "export" "done"() -> RVoid {
  @"start": => ret void
} }] = true.
Proof. vm_compute. reflexivity. Qed.

Example register_return : existsb fam_return (items [IFunc ExampleCopy.cp]) = true.
Proof. vm_compute. reflexivity. Qed.
