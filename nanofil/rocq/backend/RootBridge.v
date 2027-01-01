(** A variadic adapter chooses its private [[frame]] after the helper
    copies the arguments. The driver uses the prologue proof from that
    call to reach the first block and the same frame to return. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Runtime Single Evidence Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64File
  Amd64Compiled Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectLayout SelectFragment
  SelectReturn SelectEntry SelectDriver SelectInstall SelectHomes SelectRetained Amd64Labels SelectInv SelectRuntime
  SelectRouting SelectVariadicStep SelectCopy PacketBodyCut OpenLocated SelectStack SelectSnapshotPacket Amd64LoopGuard SelectWindows.
From Backend Require PacketRoot ProviderRoot SelectFamilies SelectCall SelectMapActive SelectMapEntry
  SelectLocalStart Amd64EmitListing RootEntry RootInstall BufferEntry OpenIR SelectRun.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(** The prologue has no call that can leave the file. Its last line
    precedes the block label, and the first cut follows that label. *)
Lemma placement md os rt (a : addresses rt (output_lines os)) (mode : routing a) x b bs im :
  let f := fn x in let pl := lowered x in let rc := context x in
  let pc := (start os x + List.length (shim f pl rc))%nat in let lines := rentry_lines rc (entry_plan f pl) in
  let last := (pc + List.length lines)%nat in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) -> action x = Entry ->
  listing os (index x) f pl rc -> fn_blocks f = b::bs -> pl_return pl = Registers ->
  body_image f pl rc = Some im ->
  lines <> [] /\ placed_at (output_lines os) pc lines /\ stays_on mode lines /\
  (forall j, (pc < j <= last)%nat -> cuts os md j = false) /\
  nth_error (output_lines os) last = Some (label (target_name rc b)) /\
  List.length (head os (index x) f pl rc) = last.
Proof.
  destruct x as [i f pl rc act]. cbn [fn index lowered context action].
  intros Built X -> Listed Blocks Ret Image.
  set (x := Item i f pl rc Entry) in *.
  set (lines := rentry_lines rc (entry_plan f pl)) in *.
  set (pc := (start os x + List.length (shim f pl rc))%nat) in *.
  set (last := (pc + List.length lines)%nat) in *.
  set (y := Item i f pl rc (if has_private_entry (entry_plan f pl) then PrivateEntry else Entry)).
  assert (Y : In y (items md)).
  { unfold y. destruct (has_private_entry _) eqn:H; [|exact X].
    destruct (item_facts _ _ X) as (At & Plain & Plan & Ctx & _).
    apply item_origin. exists i,f,pl,rc. repeat split; try assumption. right. apply in_or_app. left. rewrite H. now left. }
  assert (Code : emitted y = lines) by (unfold y; destruct (has_private_entry _) eqn:H; cbn [emitted action fn lowered context]; now try rewrite H).
  assert (Pos : start os y = pc).
  { unfold y,pc,x,start; cbn [action index fn lowered context]. unfold shim. cbv zeta. destruct (has_private_entry _); rewrite !length_app; cbn [List.length]; lia. }
  assert (Kind : action y = Entry \/ action y = PrivateEntry) by (unfold y; cbn [action]; destruct (has_private_entry _);auto).
  pose proof (SelectFamilies.entry_nonempty y Kind) as Nonempty. rewrite Code in Nonempty.
  assert (Head : head os i f pl rc = ((output_lines (firstn i os) ++ symbol_lines (entry_plan f pl) (rc_cx rc)) ++ shim f pl rc) ++ lines).
  { unfold head,allocated_head. now rewrite !app_assoc. }
  assert (Len : List.length (head os i f pl rc) = last) by (rewrite Head,!length_app; unfold last,pc; unfold x,start; cbn [index fn lowered context action]; now rewrite length_app).
  unfold body_image in Image. destruct (shim_regs _ _ _) as [rs|]; [|discriminate].
  destruct (SelectFamilies.transfer_lines _ _ _ _ _ _ Image) as (Forms & _ & No).
  assert (Empty : resumes os md y = []).
  { unfold resumes. rewrite Code. unfold lines. rewrite (SelectFamilies.entry_lines _ _ _ Ret). apply No. }
  split; [intro Bad; rewrite Bad in Nonempty; inversion Nonempty|]. split.
  - destruct Listed as [tail File]. rewrite File,Head,<- app_assoc. unfold pc,x,start; cbn [index fn lowered context action]. rewrite <- length_app. apply placed_in_piece.
  - split.
    + unfold lines. rewrite (SelectFamilies.entry_lines _ _ _ Ret). intros op Here v.
      apply in_app_iff in Here as [Setup|Move].
      * cbn in Setup. repeat (destruct Setup as [<-|Setup]; [apply ordinary_here;discriminate|]). contradiction.
      * pose proof (SelectFamilies.local_transfers _ _ _ _ _ _ Image) as Local.
        apply Forall_forall with (x:=op) in Forms,Local; try assumption.
        destruct op; try contradiction. now apply ordinary_here.
    + split.
      * intros j Range. destruct (Nat.eq_dec j last) as [->|Different].
        -- rewrite <- Len. eapply prologue_label; [exact Built|exact X|exact Blocks|exact Empty].
        -- apply (SelectFamilies.straight md os Built y lines Y Code Empty). rewrite Pos. unfold last in *. lia.
      * split; [|exact Len]. destruct (item_facts _ _ X) as (_ & _ & Plan & _).
        rewrite <- Len. exact (proj1 (prologue_end os i f pl rc Listed (lower_aligned _ _ _ Plan) b bs Blocks)).
Qed.

(** The adapter calls the original body label. A local function can
    stop there and again after the argument moves. Each stop saves a
    proof up to the following cut, without changing the IR state. *)
Section Bridge.
Context (E : OpenIR.effect) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (result : FileCall.exit_contract).
Let cut := cuts os md.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) cut.
Definition save rep origin l p u := rep origin l p u \/ run rep c false l p u.
Definition initial rep origin l p u := rep origin l p u \/ run (save rep) c false l p u.

Lemma lift rep l p u : run rep c false l p u -> run (save rep) c false l p u.
Proof.
  intro Steps. apply as_tree in Steps. apply as_tree.
  exact (SelectRun.carry_path a E E _ _ result result ge _ c cut rep (save rep) l false l p u
    (fun _ _ _ _ _ H => H) (fun _ _ _ _ H => or_introl H) (fun _ _ _ _ _ H => H) Steps (rt_refl _ _ _)).
Qed.

(** A body step still uses the original invariant. At the private
    label the saved prologue can also stop at a body step. *)
Lemma promote rep l p u : run (save rep) c false l p u -> run (initial rep) c false l p u.
Proof.
  intro Steps. apply as_tree in Steps. apply as_tree.
  refine (SelectRun.carry_path a E E _ _ result result ge _ c cut (save rep) (initial rep) l false l p u
    (fun _ _ _ _ _ H => H) _ (fun _ _ _ _ _ H => H) Steps (rt_refl _ _ _)).
  intros origin here j v [Body|Segment]; [now left|right;now apply lift].
Qed.

Lemma restart rep :
  (forall l p u, reaches mode c p u -> rep c l p u -> run (initial rep) c false l p u) ->
  forall l p u, reaches mode c p u -> run (initial rep) c (cut p) l p u -> run (initial rep) c false l p u.
Proof.
  intros Again l p u Reach Step. destruct (cut p); [|exact Step]. apply as_tree in Step.
  inversion Step; subst. match goal with H : initial _ _ _ _ _ |- _ => destruct H end.
  - now apply Again.
  - now apply promote.
Qed.

(** The checked register image describes every argument move. The
    public stack loan covers the stack reads before frame setup. *)
Lemma enter w x im inner l rep :
  let f := call_function c in let pl := lowered x in let rc := context x in
  let t := call_machine inner in let pc := start os x in let moves := shim f pl rc in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) -> action x = Entry -> fn x = f ->
  listing os (index x) f pl rc -> body_image f pl rc = Some im ->
  RootInstall.public w md c -> ProviderRoot.root c inner -> PacketRoot.backed c t -> stack t mod 16 = 8 ->
  call_function inner = private_body f -> (forall i, In (LocStack i) (inputs (private_body f)) -> 0 <= i) ->
  0 <= depth rc ->
  (forall rs pre, shim_regs (private_body f) Original moves = Some rs -> before_setup rt inner rs pre ->
    run rep c false l (pc + List.length moves)%nat pre) -> run (initial rep) c (cut pc) l pc t.
Proof.
  intros f pl rc t pc moves Built X Act Fn Listed Image Ready Root Back Align Body Nonneg Pos Next.
  unfold body_image in Image. fold moves in Image. case_eq (shim_regs (private_body f) Original moves); [intros rs Shim|intro Shim;rewrite Shim in Image;discriminate].
  assert (Steps : run (save rep) c false l pc t).
  { destruct (has_private_entry (entry_plan f pl)) eqn:Private.
    2: { apply lift. assert (Empty : moves = []) by (unfold moves,shim;now rewrite Private).
         rewrite Empty,Nat.add_0_r in Next. exact (Next Original t eq_refl ltac:(repeat split;reflexivity)). }
    assert (Code : emitted x = moves) by (unfold emitted;rewrite Act,Fn;fold pl;now rewrite Private).
    pose proof (SelectFamilies.entry_nonempty x (or_introl Act)) as NE. rewrite Code in NE.
    assert (Here : placed_at (output_lines os) pc moves).
    { destruct Listed as [tail File]. unfold head in File. change (allocated_head f pl rc) with
        (symbol_lines (entry_plan f pl) (rc_cx rc) ++ moves ++ rentry_lines rc (entry_plan f pl)) in File.
      unfold pc,start. rewrite Act,Fn,File,<- !app_assoc,app_assoc. apply placed_in_piece. }
    assert (No : resumes os md x = []) by (unfold resumes;rewrite Code;exact (SelectFamilies.shim_no_calls _ _ _ _ Shim _ _ _)).
    destruct (RootEntry.stack_inputs w md c inner rc (fun _ => false) Ready Root Back Align ltac:(now rewrite Body) Pos) as [Stack _].
    pose proof Shim as S0. rewrite <- Body in S0 at 1.
    pose proof (shim_correct (result:=fun _ => result c) rt inner a ge (layout_of md) l moves Original rs pc t
      Stack ltac:(repeat split;reflexivity) S0) as Local.
    pose proof (RootEntry.transport a c inner ge _ result _ _ _ _ _ _ Root Local (fun _ _ _ H => H)) as Public.
    replace false with (match moves with [] => cut pc | _ => false end) by (destruct moves;[inversion NE|reflexivity]).
    refine (placed_by mode BufferEntry.owned result ge (layout_of md) cut (save rep) c
      (fun dst here v => dst = None /\ here = l /\ before_setup rt inner rs v) (pc + List.length moves)%nat l _ moves pc l t
      (rt_refl _ _ _) Here eq_refl (SelectFamilies.straight md os Built x moves X Code No) _).
    - intros dst here v j _ (-> & -> & Setup) Target. cbn [destination] in Target. subst j.
      specialize (Next rs v Shim Setup). destruct (cut _); [apply as_tree,SelectRun.leaf;now right|now apply lift].
    - apply SelectRun.instruction_fragment_lift; [|exact Public].
      eapply Forall_impl; [|exact (SelectFamilies.local_shim _ _ _ _ Shim)].
      intros [| |op suf args|] H; try exact I. intro state. now apply (ordinary_here mode). }
  destruct (cut pc); [apply as_tree,SelectRun.leaf;now right|now apply promote].
Qed.
End Bridge.
