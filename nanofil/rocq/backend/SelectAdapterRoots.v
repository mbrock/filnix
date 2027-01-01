(** The adapter has already stored the result when the caller reads it.
    We can therefore reason about the [[lower]] as if the caller still
    held it in RCX. This intermediate machine never executes a step. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Steps.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop Amd64StaticUsesLines Amd64File Located LocatedAllocation
  Amd64AuditCompiler Gimso SelectRep SelectStack SelectCall SelectReturn SelectDriver SelectInv SelectAdapterCopy SelectImportLane.
From Backend Require SelectResult SelectForwardWindow SelectForwardTrace SelectRetained SelectRuntime LocatedLive LocatedNeed LocatedCuts.
Import ListNotations.
Local Open Scope Z_scope.

Section Roots.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (addr : addresses rt (output_lines os)) (ge : genv) (c : function_call)
  (s parent u v : machine) (caller : rctx) (pl : plan) (lf : lframe) (cs : list (lframe * pending))
  (m : Memory.mem) (fuel : Z) (fr : lframe) (dest : output) (links : list Z).
Let lo := layout_of md.
Let pm := lo_place lo (lf_fn lf).

Lemma copy_cases x cap lw out t : validated md -> In (IFunc (lf_fn lf)) md -> dynamic_home pm caller dest ->
  installed pm caller parent v dest x cap lw out t ->
  ((forall n, In (n,P) (function_temps (lf_fn lf)) -> ~ In n (Single.result_names (binding_of caller dest))) /\
    preserved_lowers parent v t out /\ outside_data caller parent v t /\ SelectLocalKeep.local_words caller pm parent v t) \/
  exists d, dest = General (SelectResult.Pair d).
Proof.
  intros Valid Member Home (_ & _ & _ & Writes).
  destruct dest as [[[d|]|d]|[|] d|]; try contradiction; [|left; split; [intros ? ? []|exact Writes]|right; now exists d|].
  all: left; split; [|exact Writes]; intros n C [Eq|[]]; subst n.
  - assert (Class : In (d,if temp_is_w caller d then W else L) (pm_temps pm)).
    { destruct Home as [(r & _ & _ & H)|(e & _ & _ & _ & H)]; exact H. }
    unfold pm,lo,layout_of in Class. rewrite LocatedNeed.allocated_inventory in Class.
    pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid Member) Class C).
    destruct (temp_is_w caller d); discriminate.
  - destruct Home as [Class _]. unfold pm,lo,layout_of in Class. rewrite LocatedNeed.allocated_inventory in Class.
    discriminate (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid Member) Class C).
Qed.

Let pd := converted_pending (binding_of caller dest) (fn_ret (lf_fn fr)).
Let l := mkLConfig fr ((lf,pd)::cs) m fuel.

(** A scalar result may overwrite a spill slot. The copy preserves
    every slot that still holds a pointer lower in the new store. *)
Lemma scalar_copy_roots out t :
  let next := mkLConfig (with_store lf out) cs m fuel in
  SelectLocalState.live w md c next v -> program_ok md ge -> SelectRuntime.ready w md c -> SelectRuntime.origin_links w rt ->
  In (IFunc (lf_fn lf)) md -> Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller -> frame_ready next ->
  SelectForwardWindow.vacant (lf_fn lf) (lf_at lf) -> SelectRetained.resident w md c next v ->
  frame caller parent v -> active_frame w md os addr c parent next t ->
  body pm caller parent out t /\ SelectFragment.local_bytes parent v t /\ mapped t = mapped v /\
  preserved_lowers parent v t out /\ outside_data caller parent v t /\ SelectLocalKeep.local_words caller pm parent v t ->
  SelectRetained.resident w md c next t /\ SelectLocalState.live w md c next t.
Proof.
  intros next Live Program Ready Origins Member Plan Ctx Control Empty Prior Frame State (Body & Local & Map' & Writes & Payload & Cells).
  pose proof (proj2 (proj2 (proj2 Control))) as Point.
  unfold pm,lo,layout_of,allocated_layout in Cells. cbn [lo_place] in Cells. unfold function_placement in Cells. rewrite Plan,Ctx in Cells.
  refine (result_roots w md os addr ge [] c next v t parent pl caller v Live eq_refl Cells Ready Control Empty Prior Plan Ctx State Frame eq_refl Local Map'
    Origins Program Member _ _).
  { intros K' ro' Meta _ e Al Away Old. rewrite (Payload e Al (fun n => Away (KTmp n) (or_intror (ex_intro _ n eq_refl)))).
    eapply SelectMapKeep.classified_more; [exact Meta| |intros k0 i0 h0; exact h0|exact Old]. intros y obj Held At. split; [exact Held|now exists obj]. }
  intros K' ro' Meta [Old _] n [a k] Class Need Not Read off Low.
  apply (proj1 (proj1 (in_body w md c next v K' ro' (fun n => Point n None)))) in Old.
  specialize (Old n (mkPtr a k) Class Need Not Read off Low).
  assert (Temp : In (n,P) (pm_temps pm)) by (unfold pm,lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
  destruct (body_homes _ _ _ _ _ Body n P (HSlot off) Temp (or_intror (conj eq_refl (eq_sym Low)))) as (_ & _ & Al & _).
  rewrite (proj1 Frame) in Old. rewrite (proj1 (body_frame _ _ _ _ _ Body)). unfold SelectRuntime.word_at.
  assert (Cell : out (HSlot off) = CCap k) by (rewrite <- Low; now apply (LocatedLive.lower_read _ _ _ a)).
  pose proof (Writes off k Cell Al) as Eq. unfold contents,at_slot in Eq. rewrite Eq.
  eapply SelectRetained.home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta].
Qed.

Lemma installed_roots prior K ro arrays x cap lw out t {allow_locals : bool} :
  let next := mkLConfig (with_store lf out) cs m fuel in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c (mkLConfig fr ((lf,pd)::cs) prior fuel) -> lstep ge lo (mkLConfig fr ((lf,pd)::cs) prior fuel) next ->
  chain md (call_machine c) ((lf,pd)::cs) s u links ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRuntime.origin_links w rt ->
  (top_link (call_machine c) v = top_link s s -> SelectRuntime.metadata_kept w u v ->
    SelectMap.mapped_slots w (call_machine c) K m v) ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  In (IFunc (lf_fn lf)) md -> saved_locals md c lf cs -> balance w allow_locals c lf cs m -> dynamic_home pm caller dest ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller -> rc_framed caller = true ->
  frame_ready next -> top_link s s = frame_link caller parent -> tls parent = tls (call_machine c) ->
  (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s) ->
  mapped v = mapped u -> private_change (call_machine c) u v ->
  (forall p, stack s + 8 <= p < stack (call_machine c) + 8 -> bytes v p = bytes u p) ->
  frame caller parent v -> active_frame w md os addr c parent next t ->
  SelectRuntime.home_lower w K m ro u lw cap -> wrap S64 lw = lw ->
  installed pm caller parent v dest x cap lw out t -> SelectRetained.resident w md c next t /\ SelectLocalState.live w md c next t.
Proof.
  intros next Valid Plain Keep Env Ready Path Step Chain Waiting Roots Origins Slots Free Member Saved Bank Home Plan Ctx Framed
    Control Head TLS Apart Map Private Same Frame State Root LW (Body & Local & Map' & Writes).
  pose proof (proj2 (proj2 (proj2 Control))) as Point.
  pose proof (SelectForwardTrace.caller_cut _ _ _ _ _ _ _ _ _ _ Valid Plain Keep Env Ready Path) as Empty.
  assert (Keeps : forall mid, preserved_lowers parent v mid out -> forall n a k e,
    read_temp pm out n P = Some (WPtr (mkPtr a k)) -> pm_lower pm n = HSlot e ->
    e mod 8 = 0 -> contents parent mid e = contents parent v e).
  { intros mid Old n a k e Read Low. apply (Old e k). rewrite <- Low. now apply (LocatedLive.lower_read _ _ _ a). }
  destruct (copy_cases x cap lw out t Valid Member Home (conj Body (conj Local (conj Map' Writes)))) as [[Unique Scalar]|[d Eq]].
  - rewrite <- LocatedNeed.allocated_inventory with (sy:=Abi.module_symbols md) in Unique.
    assert (Prior : SelectRetained.resident w md c next v /\ SelectLocalState.live w md c next v).
    { refine (return_roots w md ge allow_locals c s parent u v caller pl pd [] lf cs m fuel out fr K ro arrays links
        Valid Plain Keep Env Ready Path Step Chain Waiting Roots Slots Free Saved Bank Plan Ctx Framed (fun n C _ => Unique n C)
        Point Head TLS Apart Map Private Same (ex_intro _ v (conj Frame (conj eq_refl eq_refl))) _).
      intros _ Active. apply SelectRetained.at_cut; [exact Empty|].
      apply (in_body w md c next v K ro (fun n => Point n None)). exact Active. }
    exact (scalar_copy_roots out t (proj2 Prior) (conj Valid (conj Plain (conj Keep Env))) Ready Origins Member Plan Ctx
      Control Empty (proj1 Prior) Frame State (conj Body (conj Local (conj Map' Scalar)))).
  - subst dest. destruct Writes as (off & mid & Low & Good & Read & Bytes & Old & Temp & Payload & Away).
    set (z := set_reg S64 RCX lw v).
    assert (Word : get_reg S64 RCX z = lw) by (unfold z; rewrite get_set_reg_same by easy; exact LW).
    assert (Prior : SelectRetained.resident_with [d] w md c next z /\ SelectLocalState.live w md c next z).
    { refine (return_roots w md ge allow_locals c s parent u z caller pl pd [d] lf cs m fuel out fr K ro arrays links
        Valid Plain Keep Env Ready Path Step Chain Waiting Roots
        (fun Head Meta => SelectMapLocal.same_words _ _ _ _ v z eq_refl eq_refl (Slots Head Meta)) Free Saved Bank Plan Ctx Framed (fun _ _ N => N)
        Point Head TLS Apart Map Private Same (ex_intro _ v (conj Frame (conj eq_refl eq_refl))) _).
      intros Meta Active. split; [exact Active|]. eexists. split; [exact Read|]. rewrite Word.
      eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta]. }
    refine (pointer_roots w md os addr ge c next z t d parent off pl caller v mid (proj2 Prior) Temp Ready Control Empty (proj1 Prior) Plan Ctx State Low
      Frame Good eq_refl eq_refl Local _ Map' Origins (conj Valid (conj Plain (conj Keep Env))) Member Away Payload (Keeps mid Old)). now rewrite Word.
Qed.
End Roots.
