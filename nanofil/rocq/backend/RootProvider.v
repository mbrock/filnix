(** The adapter chooses the private machine only after the runtime has
    copied its arguments. We run the prologue with that machine before
    asking the body proof to restart at the first block. The body can
    have more blocks, but a static variadic function with a private
    entry needs a different prologue. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler Amd64LoopGuard Amd64Survives Amd64Labels
  Amd64AuditInterface Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectLayout SelectDriver SelectInstall SelectHomes SelectInv
  SelectRetained SelectRuntime SelectRouting SelectVariadicStep SelectCopy PacketBodyCut OpenLocated SelectStack SelectWindows.
From Backend Require PacketRoot ProviderRoot SelectFamilies SelectMapEntry SelectLocalStart SelectSnapshotSeed
  SelectSnapshotLines SelectVariadicSave SelectVariadicRoute SelectFastCall BufferEntry RootPosition RootEntry
  RootBridge ProviderBody ProviderCursor ProviderDelivery SelectRun OpenIR ImageOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require RootPaths.
Section Provider.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (test : PacketRoot.adapter c = true) (allow_locals : bool) (sites : function_call -> Prop).
Let code := output_lines os.
Let f := call_function c.
Let result := ProviderDelivery.result E w ge.
Let cut := cuts os md.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) cut.
Let body := RootPosition.body E w md os a ge c test allow_locals sites [].

(** At the private entry we already have a proof of the first segment.
    Saving it at the cut avoids reconstructing the adapter's callback
    from the much smaller invariant for a running frame. *)
Definition initial rep origin l p u := rep origin l p u \/ run rep c false l p u.

Lemma lift rep l p u : run rep c false l p u -> run (initial rep) c false l p u.
Proof.
  intro Steps. apply as_tree in Steps. apply as_tree.
  exact (SelectRun.carry_path a E E _ _ result result ge _ c cut rep (initial rep) l false l p u
    (fun _ _ _ _ _ H => H) (fun _ _ _ _ H => or_introl H) (fun _ _ _ _ _ H => H) Steps (rt_refl _ _ _)).
Qed.

Lemma restart (rep : function_call -> lconfig -> nat -> machine -> Prop) :
  (forall l p u, reaches mode c p u -> rep c l p u -> run rep c false l p u) ->
  forall l p u, reaches mode c p u -> run (initial rep) c (cut p) l p u -> run (initial rep) c false l p u.
Proof.
  intros Again l p u Reach Step. destruct (cut p); [|exact Step]. apply as_tree in Step.
  inversion Step; subst. apply lift. match goal with H : initial _ _ _ _ _ |- _ => destruct H; auto end.
Qed.

(** The entry in the object file supplies the target of the indirect
    call. The loader must resolve that word to this function's prologue.
    The public caller supplies the stack separation and helper loans. *)
Definition rows dst x first bs im ws res address outside :=
  let name := call_label c in let need := 8 * Z.of_nat (List.length (fn_params f)) in
  let pc := (dst + List.length (SelectVariadicSave.check (name ++ ".short")%string need) + 1)%nat in
  let len := List.length (SelectVariadicRoute.rest name need ws res) in
  let pl := lowered x in let rc := context x in let target := start os x in
  honest w rt /\ program_ok md ge /\ force_pieces (module_code_allocated md) = Some os /\
  Amd64Labels.unique_labels code = true /\ label_pc code name = Some dst /\
  placed_at code dst (tl (tl (tl (variadic_adapter name (name ++ ".body")%string need ws res)))) /\
  returns_outside a c /\ sites_for_by (fun p u => SelectRouting.needs (code:=code) w p /\ reaches mode c p u /\
    forall line, nth_error code p = Some line -> stays mode line u) outside w md (ImageOrigin.lender c) a /\
  In x (items md) /\ fn x = f /\ action x = Entry /\ fn_blocks f = first::bs /\ b_phis first = [] /\
  Abi.public_object f = Some (GenericOnly need ws res) /\ pl_return pl = Registers /\
  has_private_entry (entry_plan f pl) = false /\ 0 <= depth rc /\ fits_signed S32 (depth rc) = true /\
  0 <= stack_words (private_body f) /\ free_homes rc (allocated_placement f pl rc) = true /\
  body_image f pl rc = Some im /\ saved_image rc im = true /\ origin_image f rc im = true /\
  parameters im (allocated_placement f pl rc) (body_sources f) (incoming_registers pl) = true /\
  SelectMapEntry.check_entry_slots rc pl im (body_sources f) = true /\
  linked_word rt (name ++ ".body")%string 0 = Some address /\ body_read rt code address 8 Read /\
  (forall h m, represents_memory w h m -> accessible S64 address h = true /\ line_at a (read_at S64 (bytes h) address) = Some target) /\
  (forall u, line_at a (word_at u (get_reg S64 RSI u)) = Some target -> stays mode SelectFastCall.indirect_line u) /\
  (target <= pc \/ pc + len <= target)%nat /\ (forall i, (pc <= i < pc + len)%nat -> cut i = false).

Definition ready dst x first bs im ws res address outside :=
  PacketRoot.Generic.ready w md c /\ PacketRoot.stack_space w c /\ sites c /\
  rows dst x first bs im ws res address outside.

(** The first block may start with copies that emit no machine code.
    The label lets the IR perform those copies before the next line
    checks which operands may access memory. *)
Theorem enter dst x first bs im ws res address outside (rep : function_call -> lconfig -> nat -> machine -> Prop) :
  ready dst x first bs im ws res address outside ->
  (forall l p u, RootPaths.executing l -> body c l p u ->
    exists next, lreachable ge (layout_of md) l next /\ rep c next p u) ->
  ProviderCursor.cursor a mode c (fun p u => reaches mode c p u /\
    exists l, open_reached E md ge c l /\ run (initial rep) c (cut p) l p u) dst (call_machine c).
Proof.
  intros (Ready & Space & Sites & Honest & Program & Built & Unique & Label & Placed & Out & Services & X & Fn & Act & Blocks & Phis & Object & Ret & Public & Pos & Fits & Words & Free & Image & Saves & Origin & Params & Slots & Link & Own & Read & Local & Apart & Open) Include.
  assert (Facts : ImageOrigin.facts w md c).
  { constructor; [unfold ImageOrigin.source;now rewrite test|exact Space|].
    intros v m Mem p. unfold PacketRoot.stack_end. rewrite test. lia. }
  destruct (item_facts _ _ X) as (At & Plain & Plan & Ctx & _).
  destruct (emitted_listing md os _ _ Built At Plain) as (pl & rc & P0 & C0 & Listed).
  rewrite Plan in P0. injection P0 as <-. rewrite Ctx in C0. injection C0 as <-.
  pose proof (linked_tail _ _ _ a _ _ _ Built (nth_error_In _ _ At) Plain Plan Ctx) as Names.
  pose proof (@SelectFamilies.origin_address md os rt a Built x "c" X (or_introl eq_refl)) as Symbol.
  pose proof (RootBridge.placement md os rt a mode x first bs im Built X Act Listed) as Place.
  assert (Item : In (Item (index x) (fn x) (lowered x) (context x) Entry) (items md)).
  { destruct x. cbn in Act. now subst. }
  pose proof (first_site os md _ _ _ _ first bs Item Listed) as First.
  rewrite Fn in Plan,Ctx,Listed,Names,Place,First.
  destruct (Place Blocks Ret Public Image) as (Nonempty & Here & Stay & Interior & AtLabel & Length).
  specialize (First Blocks). rewrite Length in First.
  destruct First as ([Cut Begin] & locs & rest & Split & Erased & Site).
  assert (Kind : Abi.adapter_return (fn_ret f) = Some res).
  { unfold Abi.public_object in Object. destruct (Abi.adapter_return _) eqn:K; [|discriminate].
    pose proof test as Var. unfold PacketRoot.adapter in Var. apply andb_prop in Var as [Var _]. fold f in Var.
    rewrite Var in Object. injection Object. intros. congruence. }
  refine (ProviderBody.enter (OutsideStep:=E) (result:=result) w md a mode ge cut (initial rep) c dst outside first bs
    (lowered x) (context x) im ws res address (start os x) Ready Honest (ex_intro _ os (conj Built (conj eq_refl Unique))) Label Placed Out Services
    Blocks Object Plan Ctx Params Link Own Read Local Apart Open _).
  intros ro base y resume more arr mem ys child t init l Empty Fresh End Path Heap Canon Load Args Roots Nonneg Root Resume Addr Back Align Residents Links Paid Account Tail.
  set (inner := mkFunctionCall (impl_symbol (pl_sig (lowered x)) (name_text (fn_name f))) (private_body f) ys mem t).
  assert (Private : ProviderRoot.root c inner).
  { pose proof (ProviderRoot.below _ _ Root) as Low. destruct Root as (A & B & [Same|Loan]); [rewrite Same in Low;lia|].
    exact (conj A (conj B (or_intror Loan))). }
  assert (Last : item_start os md (start os x + List.length (rentry_lines (context x) (entry_plan f (lowered x))) + 1)%nat)
    by now rewrite Nat.add_1_r.
  destruct (RootEntry.entry E w md os rt a allow_locals sites ge c x first bs im base t resume result test locs rest Split Erased
    Ready Facts Out Sites (ex_intro _ dst Label) Program Built X Fn Act Plan Ctx Listed Blocks Phis Last Ret Public Pos Fits Words Names Free Image Saves Origin
    (linked_origins _ _ Honest) Symbol Params Slots Empty Fresh End Path Canon Load Args Nonneg Private Resume Addr Back Align Residents Links Paid Account
    ltac:(intros r R;fold f in R;rewrite Kind in R;injection R as <-;exact Tail)) as [Start Segment].
  rewrite Nat.add_1_r in Segment.
  set (next := at_inst f init (SelectLocalStart.pending f) [] (b_label first) rest (b_jump first) mem (-2)).
  assert (Steps : run rep c false l (start os x) t).
  { eapply settle_by with (before:=RootPaths.restrict body).
    - intros last j v _ [Exec State]. exact (Include last j v Exec State).
    - exact (RootPosition.enter E w md os a mode ge c result inner test allow_locals sites [] (RootPaths.restrict body) _ _ l t next _
        Nonempty Here Stay Interior AtLabel Cut (Site next eq_refl eq_refl) (fun v H => conj (conj eq_refl I) H) Segment). }
  destruct (cut (start os x)); [apply as_tree,SelectRun.leaf;now right|now apply lift].
Qed.
End Provider.

(** The file packages its addresses with its code. This index lets us
    use exactly the addresses of the emitted listing, without requiring
    the linker to pick a particular proof of their equality. *)
Inductive selected E w md rt ge c (test : PacketRoot.adapter c = true) dst :
    forall code (a : addresses rt code), routing a -> Prop :=
| select os (a : addresses rt (output_lines os)) (mode : routing a) allow_locals sites x first bs im ws res address outside
    (rep : function_call -> lconfig -> nat -> machine -> Prop) :
    ready w md os a mode ge c sites dst x first bs im ws res address outside ->
    (forall l p u, RootPaths.executing l -> RootPosition.body E w md os a ge c test allow_locals sites [] c l p u ->
      exists next, lreachable ge (layout_of md) l next /\ rep c next p u) ->
    (forall l p u, reaches mode c p u -> rep c l p u ->
      run_by mode (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md)
        (cuts os md) rep c false l p u) ->
    selected E w md rt ge c test dst (output_lines os) a mode.

(** The image driver can restart any segment it receives, including
    the one whose private entry machine the adapter just constructed. *)
Lemma handoff E w md rt ge c test dst code (a : addresses rt code) (mode : routing a) :
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md) in
  selected E w md rt ge c test dst code a mode -> exists cut rep,
    (forall l p u, reaches mode c p u -> run cut rep c (cut p) l p u -> run cut rep c false l p u) /\
    ProviderCursor.cursor a mode c (fun p u => reaches mode c p u /\
      exists l, open_reached E md ge c l /\ run cut rep c (cut p) l p u) dst (call_machine c).
Proof.
  cbv zeta. intros [os addr route locals sites x first bs im ws res address outside rep Ready Include Again].
  exists (cuts os md),(initial E w md os addr route ge c rep). split.
  - exact (restart E w md os addr route ge c rep Again).
  - exact (enter E w md os addr route ge c test locals sites dst x first bs im ws res address outside rep Ready Include).
Qed.

From Backend Require Import SelectCrossEdge FunctionImage ImageViews.
From Backend Require PacketDriver NextChoice DirectManifest LinkedIR.

(** A packet enters the linked image at its public label. The adapter
    test selects the packet result contract in the driver. *)
Theorem cursor {count} (raw : Fin.t count -> file) locate units relocate V providers i D Linked services c test dst :
  let owner := DirectManifest.owner providers in let files := NextChoice.image raw owner V in
  let E := LinkedIR.E_link (NextChoice.links files owner) in let A := files i in
  let mode := PacketDriver.mode (extra:=nil) raw locate units relocate V providers i D Linked services in
  selected E (active_world V i D) (program A) (rt A) (env A) c test dst (code A) (addr A) mode ->
  PacketDriver.cursor (extra:=nil) raw locate units relocate V providers i D Linked services c dst (call_machine c).
Proof.
  intros owner files E A mode Selection.
  destruct (handoff _ _ _ _ _ _ _ _ _ _ _ Selection) as (cut & rep & Again & Start).
  refine (PacketDriver.enter raw locate units relocate V providers i D Linked services c cut rep dst (call_machine c) _ _);
    unfold PacketDriver.result,SharedExit.at_label,BufferedOrigin.fixed_buffer; rewrite test,Bool.andb_false_r; assumption.
Qed.
