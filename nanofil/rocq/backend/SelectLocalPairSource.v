(** A pointer store reads the address after writing the [[lower]]. If the
    address spilled, its slot must lie outside the local's shadow. *)
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  LocatedLive LocatedTyped LocatedNeed SelectRep SelectFile Gimso SelectFragment SelectCompare
  SelectDriver SelectSpill SelectLiteral SelectScalar SelectInv SelectMoves SelectLayout
  SelectLocalInit SelectLocalForm SelectLocalPrivate SelectLoadForm SelectLoad SelectLet
  SelectLiveness SelectRetained SelectReturn SelectTerms.
From Backend Require SelectRuntime SelectAllocForm SelectLocalApart.
Import ListNotations.
Local Open Scope Z_scope.

Lemma pair_source w md ge c x st locals b rest j m fuel u v src q K ro id n obj root off :
  let rc := context x in let f := fn x in let pl := lowered x in let s := call_machine c in
  let pm := lo_place (layout_of md) f in let h := at_slot s (ls_aux obj)+8+off in
  let l := cursor f st locals [] b (RawStorePointer 0 src (Tmp q) [LowerWrite;AddressWrite] :: rest) j m fuel in
  pm = allocated_placement f pl rc -> layout_ok f pl rc id n = true -> storage rc id = Some (obj,root) ->
  0 <= off -> off+8 <= n -> slot_ok rc s u (ls_aux obj-8-off) -> exit_area rc s u -> body pm rc s st u -> SelectALU.unchanged u v RAX ->
  (match src with Tmp d => pointer_home x d = true | Const 0 => True | _ => False end) ->
  located_operands (layout_of md) l -> body_demands w md l u K ro ->
  exists addr lw tag, pair_input rc s v src addr lw /\
    value_x ge (view pm st) P src = Some (WPtr (mkPtr (wrap S64 addr) tag)) /\ wrap S64 lw = lw /\
    SelectRuntime.home_lower w K m ro u lw tag /\
    forall name d, src = Tmp name -> nm_find name (rc_reg rc) = None -> slot (rc_cx rc) (KTmp name) = Some d ->
      at_slot s d + 8 <= h \/ h + 8 <= at_slot s d.
Proof.
  intros rc f pl s pm h l Pm Test X Low High Shadow Area Body [Bytes [Map Reg]] Home Typed [Roots _].
  destruct src as [name|[]|]; try contradiction.
  2: { exists 0,0,CNone. split; [now split|]. split; [reflexivity|]. split; [reflexivity|]. split; [|intros; discriminate].
       left. left. split; [constructor|now left]. }
  unfold pointer_home in Home. fold rc in Home. cbn zeta in Home.
  destruct (slot (rc_cx rc) (KLower (KTmp name))) as [dest|] eqn:Dest; [|discriminate].
  rewrite !andb_true_iff in Home. destruct Home as [[[Member Kept] _] Place]. apply temp_member in Member.
  assert (DI : In (name,P) (pm_temps pm)) by now rewrite Pm.
  assert (LD : pm_lower pm name = HSlot dest).
  { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,f,pl,rc. unfold kept in Kept. unfold rc in Dest. now rewrite Kept,Dest. }
  assert (Use : In name (next_uses (lf_at (lc_frame l)))) by now left.
  destruct (Typed name P Use DI) as (value & Lookup & Read & _).
  change (read_temp pm st name P = Some value) in Read. change (lookup name (view pm st) = Some value) in Lookup.
  pose proof Read as Exact. unfold read_temp in Read. rewrite LD in Read.
  destruct (st (pm_home _ _)) as [[addr| |]| |] eqn:Word; try discriminate.
  destruct (st (HSlot dest)) as [| |tag] eqn:Cell; try discriminate. injection Read as <-.
  pose proof (body_homes _ _ _ _ _ Body) as Homes.
  destruct (Homes name P _ DI (or_intror (conj eq_refl (eq_sym LD)))) as (_ & Range & _ & Bits).
  specialize (Homes name P _ DI (or_introl eq_refl)).
  assert (At : match nm_find name (rc_reg rc) with
    | Some r => pm_home pm name = HReg r
    | None => exists d, slot (rc_cx rc) (KTmp name) = Some d /\ pm_home pm name = HSlot d end).
  { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home,key_pm_loc. unfold kept in Kept. unfold f,pl. rewrite Kept.
    unfold SelectAllocForm.address_ok in Place. fold rc in Place. destruct (nm_find name (rc_reg rc)); [reflexivity|].
    destruct (slot (rc_cx rc) (KTmp name)) as [d|]; [exists d; now split|discriminate]. }
  assert (Input : pair_input rc s v (Tmp name) addr (contents s u dest) /\ wrap S64 addr = addr).
  { split.
    - split; [|exists dest; split; [exact Dest|]; split; [exact Range|unfold contents; now rewrite Bytes]].
      destruct (nm_find _ _) as [r|].
      + rewrite At in Homes,Word. rewrite Word in Homes. rewrite Reg; [exact (eq_sym (proj2 Homes))|right; right; now exists r|destruct r; discriminate].
      + destruct At as (d & Slot & Loc). rewrite Loc in Homes,Word. rewrite Word in Homes. destruct Homes as (_ & Size & _ & Eq).
        exists d. split; [exact Slot|]. split; [exact Size|unfold contents; rewrite Bytes; exact (eq_sym Eq)].
    - destruct (nm_find name (rc_reg rc)) as [r|].
      + rewrite At in Homes,Word. rewrite Word in Homes. destruct Homes as [_ Eq]. cbn [encodes] in Eq. rewrite <- Eq. unfold get_reg. apply wrap_wrap.
      + destruct At as (d & Slot & Loc). rewrite Loc in Homes,Word. rewrite Word in Homes. destruct Homes as (_ & _ & _ & Eq).
        cbn [encodes] in Eq. rewrite <- Eq. apply wrap_small,read_at_range. }
  exists addr,(contents s u dest),tag. split; [exact (proj1 Input)|]. split; [unfold value_x; now rewrite Lookup,(proj2 Input)|].
  split; [apply wrap_small,read_at_range|]. split.
  - pose proof (Roots name (mkPtr addr tag) Member (LocatedNeed.operand _ _ _ Use) ltac:(simpl; tauto) Exact dest LD) as Root.
    rewrite (proj1 (body_frame _ _ _ _ _ Body)) in Root. exact Root.
  - intros name' d E No Slot. injection E as <-. rewrite No in At. destruct At as (e & Key & Loc). rewrite Slot in Key. injection Key as <-.
    rewrite Loc in Homes. destruct Homes as (_ & _ & Align & _).
    destruct (local_byte _ _ _ _ _ _ _ s h Test X ltac:(left; unfold h; unfold layout_ok in Test; rewrite X in Test; rewrite !andb_true_iff,!Z.leb_le in Test; lia)) as (e & Good & Inside).
    destruct (local_slot_ok _ _ _ _ _ Good Area) as [Safe [Free _]].
    assert (Ne : d <> e) by (intro E; subst e; apply (Free name P); rewrite <- Pm; [exact DI|now left]).
    pose proof (slot_align _ _ _ _ Safe). pose proof (Z.div_mod d 8 ltac:(lia)). pose proof (Z.div_mod e 8 ltac:(lia)).
    pose proof (slot_align _ _ _ _ Shadow). pose proof (Z.div_mod (ls_aux obj-8-off) 8 ltac:(lia)).
    unfold h,at_slot in *. lia.
Qed.
