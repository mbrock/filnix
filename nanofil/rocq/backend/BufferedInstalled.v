(** The fast prologue installs the arguments in the homes that the
    allocator chose. Its private frame borrows the stack below the
    packet, while the collector still scans the public caller's roots. *)
From Backend Require BufferedBase BufferedArrivalMap BufferedArrivalStack BufferedInitial BufferedLoan
  BufferedFrame BufferedOrigin FixedSender SelectLocalInit SelectLocalStart SelectMapEntry
  SelectAuxEntry SelectLocalState SelectForwardWindow.
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler
  Amd64Survives Amd64StaticUsesLines Amd64File Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectStack SelectReturn SelectDriver SelectInstall SelectHomes SelectRetained SelectInv SelectCopy
  SelectRuntime SelectMap SelectEntry SelectFamilies SelectInvoke SelectFile.
Import ListNotations.
Local Open Scope Z_scope.

Lemma after w md os rt (a:addresses rt (output_lines os)) how c inner K ro pl rc b bs st locs rest im v world regs :
  let f := call_function inner in let s := call_machine inner in let m := call_memory inner in
  let sy := Abi.module_symbols md in let pm := lo_place (layout_of md) f in
  let next := at_inst f st (SelectLocalStart.pending f) [] (b_label b) rest (b_jump b) m (-2) in
  validated md -> ready w md inner -> BufferedOrigin.fixed_ready w md c how -> BufferedBase.setup w md c inner ->
  BufferedInitial.packet w c inner K ro -> call_function c = f -> call_memory c = m ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  fn_blocks f = b::bs -> b_insts b = (locs ++ rest)%list -> Fuse.prepared_insts locs = [] ->
  (no_local_objects f || SelectLocalInit.locals_ok f pl rc) = true ->
  origin_links w rt -> 0 <= depth rc -> fits_signed S32 (depth rc) = true -> 0 <= stack_words f ->
  free_homes rc (allocated_placement f pl rc) = true -> saved_image rc im = true ->
  SelectMapEntry.check_entry_slots rc pl im (args_of f) = true ->
  s = initial world -> limit s - stack_slack + 8 <= stack s -> stack s mod 16 = 8 ->
  mapped v = mapped s -> untouched s v -> origin_set rt f rc s v -> SelectRep.active md s next v ->
  installed_bits (public_bits w inner) pm s st v -> agrees rt rc inner im v ->
  frame_space (function_lower w) (CallBounds (depth rc + 8 + 16) regs) world ->
  active_frame w md os a inner s next v /\ resident w md c next v /\ SelectLocalState.live w md c next v /\
  BufferedFrame.intact c inner v /\ FixedSender.backed c v.
Proof.
  intros f s m sy pm next Valid Ready Public Setup Packet Fn Mem Plan Ctx Blocks Split Empty Locals Origins
    Pos Fits Words Free Saves Test Machine Room Align Map Safe Installed Active Bits Agree Space.
  pose proof (proj1 (proj1 (ready_at _ _ _ Ready))) as Member. fold f in Member.
  pose proof (proj1 (proj2 (proj2 Packet))) as Args.
  destruct (BufferedInitial.initial _ _ _ _ _ _ next _ Public Setup Packet (eq_sym Mem)) as (Heap & Pages & Lock).
  rewrite Mem in Pages. pose proof (BufferedBase.private_root _ _ _ _ Setup) as Root.
  destruct (BufferedArrivalStack.setup_chain w md rt c inner [] s [] v Setup (chain_nil _ _ _) (Forall2_nil _)
    (outer_links _ _ _ Ready) Room Map Safe) as (Chain & Callers & Links & Private).
  pose proof (BufferedLoan.private _ _ _ _ Root Private) as Change.
  pose proof (BufferedBase.preserve _ _ _ (BufferedBase.public _ _ _ _ Setup)) as Preserve.
  pose proof (private_metadata_by _ _ _ _ _ Preserve Change) as Meta.
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Preserve Heap Map Change) as Kept.
  assert (Back : backed inner v) by (intros p _; now rewrite Map).
  pose proof (exit_image rc inner world regs v im Pos Fits Saves Words Machine Space Back) as Area.
  assert (Frame : frame rc s v).
  { destruct Active as (p & q & P & C & Body). change (Abi.lower_function sy f = Some p) in P.
    rewrite Plan in P. injection P as <-. change (allocated_context sy f pl = Some q) in C.
    rewrite Ctx in C. injection C as <-. exact (body_frame _ _ _ _ _ Body). }
  destruct (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Setup)) as (_ & Sep & _).
  pose proof Root as (Below & Floor & TLS & Lim & _). fold s in Below,Floor,TLS,Lim.
  split.
  - constructor.
    + exact Active.
    + intros Nested p q P C. change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context sy f pl = Some q) in C. rewrite Ctx in C. injection C as <-.
      unfold SelectLocalState.paid_end,local_credit,SelectLocalState.cost.
      cbn [next at_inst lc_frame lf_fn lc_callers SelectLocalState.local_cursor]. fold s f. lia.
    + intros p q P C. change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context sy f pl = Some q) in C. rewrite Ctx in C. injection C as <-. exact Area.
    + intros p q n k d func place P C Member' Home. change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context sy f pl = Some q) in C. rewrite Ctx in C. injection C as <-.
      pose proof (free_at _ _ _ _ _ Free Member' Home) as T. apply andb_true_iff in T as [_ Spare].
      exact (spare_ok _ _ world regs _ _ Spare Words Machine Space Back).
    + now exists [].
    + exact Links.
    + reflexivity.
    + exact Align.
    + apply read_at_agree. intros i I. cbn in I. apply Safe;lia.
    + intros p q func P C Framed. change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context sy f pl = Some q) in C. rewrite Ctx in C. injection C as <-.
      exists "c"%string. split; [right;now left|now apply Installed].
  - split.
    + exists K,ro,(arrays_of (call_machine c)). split; [exact Kept|]. split.
      { split; [intros x n base Decl Eq|intros pl' rc' P C F x n base obj root Decl Eq];
          change (lookup x (SelectLocalStart.pending f) = Some (Some base)) in Eq;
          rewrite (SelectLocalStart.undeclared f x n Decl) in Eq; discriminate. }
      split.
      * apply at_cut.
        { intros pm' i j Win. apply (SelectForwardWindow.arrival f b bs None Blocks pm' i j).
          eapply (SelectForwardWindow.block_start f (b_label b) b locs rest);
            [rewrite Blocks; cbn [find_block]; now rewrite Walk.name_eqb_refl|exact Split|exact Empty|exact Win]. }
        exact (installed_roots w md inner st K ro v (Exec (b_label b) rest (b_jump b)) Args Meta Bits (proj1 Frame)).
      * split; [exists []; split; [constructor|contradiction]|]. split.
        -- exact (BufferedArrivalMap.install_map w md rt c inner inner [] [] f pl rc im v K ro (args_of f)
             (bindings f (call_arguments inner)) Valid Setup Origins (BufferedBase.loan _ _ _ _ Setup)
             (BufferedBase.prior _ _ _ _ Setup) (BufferedBase.tables _ _ _ _ Setup) (chain_nil _ _ _) (Forall2_nil _)
             ltac:(fold s;lia) Pages Meta Map Safe Member Plan Frame Area Align Installed Args Agree Test).
        -- exact (eq_trans (proj2 (entry_stable _ _ _ Preserve _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Lock).
    + split.
      * eapply SelectLocalStart.start_live; [exact Active|exact Blocks|exact Split|exact Empty|].
        intro Has. apply orb_true_iff in Locals as [No|Layout].
        { unfold no_local_objects in No. destruct (local_objects f); congruence. }
        split; [contradiction|]. split; [left;exact (eq_sym Fn)|]. split.
        { pose proof (local_room _ _ _ (initial_locals _ _ _ Ready) Has) as Paid. now destruct (local_space w). }
        split; [now apply andb_true_iff in Layout as [Once _]|].
        intros p q P C. fold sy in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
        split; [exact Layout|]. intros x n Decl. exact (SelectAuxEntry.fresh_name _ _ _ _ _ _ _ _ _ _ _ Valid Member Plan Ctx Agree Test Decl).
      * split.
        -- intros x X. unfold BufferedFrame.window in X. fold s in X. apply Safe;lia.
        -- intros x X. rewrite Map. exact (BufferedBase.loan _ _ _ _ Setup x X).
Qed.
