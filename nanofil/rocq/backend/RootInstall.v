(** A variadic adapter saves the caller's arguments before the private
    body builds its [[frame]]. The collector must still find the caller's
    roots when the prologue adds the body's slots to the stack map. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64File
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectReturn SelectDriver SelectInstall
  SelectHomes SelectRetained SelectInv SelectCopy SelectRuntime SelectMap SelectMapChain SelectMapOuter
  SelectMapKeep SelectMapLocal SelectMapMove SelectMapStack SelectEntry.
From Backend Require PacketRoot ProviderRoot ColdOrigin SelectMapActive SelectMapEntry SelectAuxRow SelectAuxLayout
  SelectLocalStart SelectLocalState SelectForwardWindow LocatedNeed LocatedLive SelectCall.
Import ListNotations.
Local Open Scope Z_scope.

(** Each link that the collector follows now was present at public entry. *)
Lemma reverse s u : surviving s u -> forall p o,
  frame_chain u (top s) (word_at u (top s+8)) p o -> linked_frame s (saved_origin s) p o.
Proof.
  intros Keep p o H. induction H as [NZ|p o Link Old NZ].
  - rewrite (proj1 (proj2 (Keep _ _ (current _ _ _ NZ)))). unfold saved_origin.
    rewrite (proj2 (Z.eqb_neq _ _) NZ). now constructor.
  - rewrite (proj1 (Keep _ _ Old)) in NZ |- *.
    pose proof (parent _ _ _ _ _ Old NZ) as Next.
    now rewrite (proj1 (proj2 (Keep _ _ Next))).
Qed.

(** The prologue needs the private stack bound. The return needs the public one. *)
Lemma links_from w c K u v : let s := call_machine c in
  caller_roots w K s (call_memory c) -> stack u <= stack s -> tls u = tls s -> top u = top s ->
  surviving s u -> surviving s v -> metadata_kept w s v ->
  SelectInv.callers_linked w s s v /\ SelectInv.callers_linked w u u v.
Proof.
  intros s (_ & Outer & _) High Thread Head AtEntry Now Meta.
  assert (Copy : forall p o, linked_frame s (saved_origin s) p o -> linked_frame u (saved_origin u) p o).
  { intros p o L. unfold linked_frame,saved_origin. rewrite Head. induction L as [NZ|p o L IH NZ].
    - unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) NZ),(proj1 (proj2 (AtEntry _ _ (current _ _ _ NZ)))). constructor; exact NZ.
    - pose proof (parent _ _ _ _ _ IH ltac:(now rewrite (proj1 (AtEntry _ _ L)))) as Next.
      rewrite (proj1 (AtEntry _ _ L)),(proj1 (proj2 (AtEntry _ _ (parent _ _ _ _ _ L NZ)))) in Next. exact Next. }
  split; intros p o L.
  1: change (frame_chain v (top s) (word_at v (top s+8)) p o) in L.
  2: change (frame_chain v (top u) (word_at v (top u+8)) p o) in L; rewrite Head in L.
  all:
    pose proof (reverse _ _ Now _ _ L) as Old;
    destruct (Outer _ _ Old) as (_ & _ & _ & _ & Listed & Above & [[Away _] _] & _);
    pose proof (proj1 (counts_kept _ _ _ _ Meta Listed)) as Eq;
    split; [lia|]; split; [lia|]; split; [now rewrite Eq|]; split;
    [right;auto|rewrite (proj1 (Now _ _ Old)); intro NZ; right;
      destruct (Outer _ _ (parent _ _ _ _ _ Old NZ)) as (_ & _ & _ & _ & _ & Bound & _);lia].
Qed.

Lemma links w md c u v : let s := call_machine c in
  PacketRoot.Generic.ready w md c -> stack u <= stack s -> tls u = tls s -> top u = top s ->
  surviving s u -> surviving s v -> metadata_kept w s v ->
  SelectInv.callers_linked w s s v /\ SelectInv.callers_linked w u u v.
Proof.
  intros s Ready. destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & _ & _ & _ & Roots & _).
  exact (links_from w c K u v Roots).
Qed.

(** The private prologue sees the stack and roots of the public call.
    It does not need the caller's words to match the parameter classes. *)
Definition public w md c := let s := call_machine c in let f := call_function c in
  In (IFunc f) md /\ PacketRoot.adapter c = true /\ local_objects f = [] /\
  preservation w md c /\ inline_space c /\ stack s mod 16 = 8 /\ stack s + 8 <= size_modulus S64 /\
  exists pl rc K ro, Abi.lower_function (Abi.module_symbols md) f = Some pl /\
    allocated_context (Abi.module_symbols md) f pl = Some rc /\
    limit s - stack_slack + 40 + PacketRoot.drop f + Z.max 0 (depth rc) <= stack s /\
    backing (limit s - stack_slack) (Amd64AuditWorld.World s (call_memory c) ro (fun _ => CNone)) /\
    caller_roots w K s (call_memory c).

Lemma ordinary_public w md c : PacketRoot.Generic.ready w md c -> public w md c.
Proof.
  intro Ready. destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (M & Adapter & No & _ & _ & _ & _ & _ & Align & Top & _ & args & pl & rc & K & ro & P & C & Low & Depth & Back & _ & _ & Roots & _).
  refine (conj M (conj Adapter (conj No (conj (ColdOrigin.source_preservation w md c
    (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) (conj (PacketRoot.Generic.initial_cc _ _ _ Ready)
    (conj Align (conj Top _))))))). exists pl,rc,K,ro. split; [exact P|]. split; [exact C|]. split; [lia|now split].
Qed.

(** The [[origin]] that the prologue writes names the public plan's counts. *)
Lemma counts w md rt c v f pl o :
  preservation w md c -> origin_links w rt -> metadata_kept w (call_machine c) v ->
  In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  symbol_address rt (origin_label (name_text (fn_name f)) "c"%string) = Some o ->
  origin_counts v (word_at v o) (entry_plan f pl).
Proof.
  intros Preserve Honest Meta Fn Plan Symbol.
  destruct (entry_origins _ _ _ Preserve) as (Origins & Records & _).
  destruct (Origins _ Fn "c"%string (or_introl eq_refl)) as (addr & info & Entry & Counts).
  destruct (Honest _ _ _ _ Entry) as [Addr _]. rewrite Symbol in Addr. injection Addr as <-.
  assert (Listed : listed w o info) by (eexists; exact Entry).
  destruct (Records _ _ Listed) as [_ Value]. specialize (Counts _ Plan).
  rewrite <- Value in Listed,Counts. destruct (counts_kept _ _ _ _ Meta Listed) as (Eq & _ & Keep).
  unfold origin_counts. rewrite Eq,(proj1 (Keep 16 ltac:(auto))),(proj1 (Keep 36 ltac:(auto))),(proj1 (Keep 40 ltac:(auto))).
  unfold entry_plan,share_param_lowers in *. destruct (setjmp_func f),(shared_flights f); exact Counts.
Qed.

(** The private body adds ordinary roots but no local arrays. The old
    map still describes every slot above the saved return address. *)
Lemma install_map w md rt c inner pl rc im v K ro src e :
  let base := call_machine c in let s := call_machine inner in let m := call_memory inner in
  let f := call_function c in let env := Amd64AuditWorld.World s m ro (fun _ => CNone) in
  public w md c -> origin_links w rt -> ProviderRoot.root c inner ->
  surviving base s -> metadata_kept w base s ->
  mapped_slots w base K m s -> metadata_kept w s v -> mapped v = mapped s -> SelectEntry.untouched s v ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  frame rc s v -> exit_area rc s v -> SelectEntry.origin_set rt f rc s v ->
  paired env (fun low cap => exists lw, incoming env low = Some lw /\ home_lower w K m ro s lw cap) src e ->
  SelectInstall.agrees rt rc inner im v -> SelectMapEntry.check_entry_slots rc pl im src = true -> mapped_slots w base K m v.
Proof.
  intros base s m f env Ready Origins Root Links Init (Pages & Words & Arrays) Meta Map Safe Plan Frame Area Origin Args Image Test.
  destruct Ready as (Fn & _ & No & Preserve & _ & _ & _ & pl0 & rc0 & K0 & ro0 & _ & _ & _ & _ & Roots).
  pose proof (ProviderRoot.below _ _ Root) as High. fold s base in High.
  destruct Root as (_ & (_ & _ & _ & _ & TLS & _ & Top & _) & _). fold s base in TLS,Top.
  assert (Head : top_link s s = top base) by (unfold top_link at 1; rewrite TLS;exact Top).
  pose proof (proj1 (outer_shape _ _ _ (proj1 (proj1 (proj1 (import_map _ _ _ _) Roots))) Links Pages Init)) as Shape.
  assert (Scan : scan_shape w s (tls s) (stack s+8) (top_link s s) (word_at s (top_link s s+8))).
  { rewrite Head,TLS. apply (lower_floor _ _ _ (stack base+8)); [lia|exact Shape]. }
  assert (NZ : rc_framed rc = true -> frame_link rc s <> 0).
  { intro H. pose proof (proj1 (exit_link _ _ _ Area H)). pose proof (exit_low _ _ _ Area). unfold frame_link,at_slot. lia. }
  assert (Full : metadata_kept w base v).
  { intros x X. destruct (Init x X) as [A B], (Meta x X) as [C D]. now rewrite C,D,A,B. }
  split; [unfold outer_mapped; now rewrite Map|]. split.
  2: { apply (SelectAuxRow.frame_arrays _ _ _ _ _ _ _ _ TLS Frame eq_refl NZ). split.
       - intro Framed. destruct (counts _ _ _ _ v _ _ _ Preserve Origins Full Fn Plan (Origin Framed)) as (_ & _ & Locals).
         destruct (SelectAuxLayout.suffix_layout _ _ _ Plan) as (pre & post & _ & _ & Count & _).
         unfold SelectAuxRow.array_row,aux_index. unfold word_at in Locals |- *.
         fold f in No,Locals. rewrite No in Count. rewrite Locals,<- Count,Zlength_correct. cbn [List.length Z.of_nat].
         split; [contradiction|intros i (_ & _ & Range);lia].
       - eapply private_aux with (low:=stack s+8) (u:=s); [lia| | |exact Meta|exact Map|].
         + now rewrite <- TLS.
         + unfold top_link in *. now rewrite TLS.
         + intros x X Away _. apply Safe; [right; lia|now rewrite TLS]. }
  apply (frame_words _ _ _ _ _ _ _ _ TLS Frame eq_refl NZ). split.
  - intros Framed i I.
    destruct (counts _ _ _ _ v _ _ _ Preserve Origins Full Fn Plan (Origin Framed)) as (Total & _).
    eapply classified_more; [exact Meta| |intros k d H; exact H|eapply SelectMapEntry.entry_words; [exact Args|exact Image|exact Test|exact Framed|]].
    + intros x obj Live At. split; [exact Live|now exists obj].
    + unfold ordinary,word_at in I. fold f in Total. unfold word_at,entry_plan,share_param_lowers in Total.
      pose proof (read_at_range S32 (bytes v) (word_at v (word_at v (frame_link rc s+8))+36)) as A.
      pose proof (read_at_range S32 (bytes v) (word_at v (word_at v (frame_link rc s+8))+40)) as B.
      unfold word_at in A,B. destruct (shared_flights f); cbn [pl_frame fr_roots] in Total; lia.
  - eapply saved_map; [split|exact Meta|intros; apply Safe; [right; lia|assumption]].
    + exact Scan.
    + unfold top_link in *. now rewrite TLS.
Qed.

(** At the first block the private frame holds the incoming roots.
    The adapter still owns the bytes it will restore on return. *)
Lemma after w md c inner os rt (a : addresses rt (output_lines os)) pl rc b im K ro arr v rest :
  let sy := Abi.module_symbols md in let f := call_function c in let g := private_body f in
  let base := call_machine c in let s := call_machine inner in let m := call_memory inner in let xs := call_arguments inner in
  let pm := lo_place (layout_of md) f in let src := body_sources f in
  let st := seed rt inner im pm src (bindings g xs) in let l := entry_state f st b [] m (-1) in
  let next := at_inst f st (SelectLocalStart.pending f) [] (b_label b) rest (b_jump b) m (-2) in
  let env := Amd64AuditWorld.World s m ro (fun _ => CNone) in
  let bound := CallBounds (depth rc + 8 + 16) [] in
  let R := fun cap lw => home_lower w K m ro s lw cap in
  public w md c -> ProviderRoot.root c inner -> stack s mod 16 = 8 ->
  call_function inner = g -> loaded pm (bindings g xs) st -> SelectCall.packet g xs s ->
  retained_on w md c l s K ro arr -> incoming_roots w md K m ro s (lc_frame l) ->
  SelectMap.mapped_slots w base K m s -> lock_state w (bytes s) (tls base) = released ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> origin_links w rt ->
  0 <= depth rc -> fits_signed S32 (depth rc) = true -> 0 <= stack_words g ->
  free_homes rc (allocated_placement f pl rc) = true -> saved_image rc im = true ->
  SelectMapEntry.check_entry_slots rc pl im src = true ->
  SelectForwardWindow.vacant f (lf_at (lc_frame next)) ->
  mapped v = mapped s -> untouched s v -> origin_set rt f rc s v -> SelectRep.active md s l v ->
  installed_bits R pm s st v -> agrees rt rc inner im v -> frame_space (function_lower w) bound env ->
  active_frame w md os a inner s next v /\ resident w md c next v /\
  (forall x, stack s <= x < stack base + 8 -> bytes v x = bytes s x).
Proof.
  intros sy f g base s m xs pm src st l next env bound R Ready Root Align Fn Load Args Heap Roots Pages Lock
    Plan Ctx Origins Pos Fits Words Free Saves Test Vacant Map Safe Installed Active Bits Agree Space.
  pose proof Ready as (_ & Adapter & No & Preserve & _ & _ & _ & pl0 & rc0 & K0 & ro0 & _ & _ & _ & (_ & Apart & _) & Outer).
  fold f in No. change (tls base + 24 <= limit base - stack_slack \/ stack base + 8 <= tls base) in Apart.
  pose proof (proj1 (Bool.andb_true_iff _ _ ) Adapter) as [Var _]. fold f in Var.
  pose proof Root as (_ & (_ & _ & _ & Low & TLS & Limit & Top & _) & _). fold s base in Low,TLS,Limit,Top.
  pose proof (ProviderRoot.below _ _ Root) as High. fold s base in High.
  assert (Head : top s = top base) by (change (top_link s s = top base);unfold top_link at 1; rewrite TLS;exact Top).
  assert (Private : private_change base s v).
  { apply (ProviderRoot.private _ _ _ _ Root). intros x X. fold s in X. split; [apply Safe;lia|now rewrite Map]. }
  pose proof (private_metadata_by _ _ _ _ _ Preserve Private) as Meta.
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Preserve Heap Map Private) as Kept.
  pose proof (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap)) as Prior.
  pose proof (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Kept)) as Survive.
  assert (Back : backed inner v) by (intros x _;now rewrite Map).
  rewrite <- Fn in Words.
  pose proof (exit_image rc inner env [] v im Pos Fits Saves Words eq_refl Space Back) as Area.
  destruct Active as (p & q & P & C & Body). change (Abi.lower_function sy f = Some p) in P.
  rewrite Plan in P. injection P as <-. change (allocated_context sy f pl = Some q) in C. rewrite Ctx in C. injection C as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  split.
  - constructor.
    + exists pl,rc. exact (conj Plan (conj Ctx Body)).
    + intros Nested p q P C. change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context sy f pl = Some q) in C. rewrite Ctx in C. injection C as <-.
      change (fst (local_space w) + SelectLocalState.cost f + Z.max 0 (stack s - 8 - depth rc - (limit s - stack_slack)) <= SelectLocalState.paid_end w inner).
      unfold SelectLocalState.paid_end,local_credit,SelectLocalState.cost. fold s. rewrite No. cbn [SelectLocalSpace.budget].
      pose proof (SelectLocalSpace.budget_nonnegative (local_objects (call_function inner))). lia.
    + intros p q P C. change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context sy f pl = Some q) in C. rewrite Ctx in C. injection C as <-. exact Area.
    + intros p q n k d func place P C Member Home. change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context sy f pl = Some q) in C. rewrite Ctx in C. injection C as <-.
      pose proof (free_at _ _ _ _ _ Free Member Home) as T. apply andb_true_iff in T as [_ Spare].
      exact (spare_ok _ _ env [] _ _ Spare Words eq_refl Space Back).
    + exists []. split;constructor.
    + exact (proj2 (links_from w c K0 s v Outer (Z.lt_le_incl _ _ High) TLS Head Prior Survive (metadata_at _ _ _ _ _ _ _ _ Kept))).
    + reflexivity.
    + exact Align.
    + apply read_at_agree. intros i I. cbn in I. apply Safe;lia.
    + intros p q func P C Framed. change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context sy f pl = Some q) in C. rewrite Ctx in C. injection C as <-. exists "c"%string. split; [right;now left|now apply Installed].
  - split; [|intros x X;apply Safe;lia].
    exists K,ro,arr. split; [destruct Kept;constructor;assumption|]. split; [now apply empty_locals|]. split.
    + apply at_cut; [exact Vacant|]. change (demands w md K m ro v (lc_frame next) (get_reg S64 RBP v) []).
      intros n [addr cap] Class _ _ Read d Slot. rewrite (proj1 Frame).
      assert (Temp : In (n,P) (pm_temps pm)) by (unfold pm,layout_of;now rewrite LocatedNeed.allocated_inventory).
      specialize (Bits n d Temp Slot). pose proof (LocatedLive.lower_read pm st n addr cap Read) as Cell.
      change (pm_lower pm n = HSlot d) in Slot. rewrite Slot in Cell. rewrite Cell in Bits.
      eapply home_change; [exact Bits|reflexivity|auto|auto|auto|exact Meta].
    + split; [exists [];split; [constructor|contradiction]|]. split.
      * refine (install_map w md rt c inner pl rc im v K ro src (bindings g xs) Ready Origins Root Prior
          (metadata_at _ _ _ _ _ _ _ _ Heap) Pages Meta Map Safe Plan Frame Area Installed _ Agree Test).
        exact (SelectMapActive.body_values w md K ro s m f g xs st (SelectLocalStart.pending f) (Enter (b_label b) None)
          src eq_refl ltac:(now rewrite Var) Args Load Roots).
      * exact (eq_trans (proj2 (entry_stable _ _ _ Preserve _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Private)) Lock).
Qed.
