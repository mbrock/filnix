(** An atomic pointer update must leave the caller's locals intact.
    The old pointer may still name a freed object. We can keep its
    [[lower]] without confusing that object with a live local. *)
From Backend Require SelectPointerDemand.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64File Amd64Checks Amd64StaticUsesLines Amd64NativeHeap Amd64AuditCompiler
  Amd64Published Located LocatedAllocation SelectRep SelectFile SelectFragment SelectRetained SelectInv
  SelectAccessStep SelectCompare SelectDriver SelectRuntimePoll Gimso SelectMap SelectCopy SelectAuxCut.
From Backend Require SelectLocalHeapWrite SelectLocalHomes SelectLocalState SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

Lemma atomic_after w md os {rt} (a : addresses rt (output_lines os)) x c inner s st locals cs b ins rest j m fuel
    t K ro J arr last addr value tag base obj :
  let f := fn x in let pm := lo_place (layout_of md) f in let rc := context x in
  let l := cursor f st locals cs b ins j m fuel in
  let cur := cursor f (after_poll st t) locals cs b ins j m fuel in
  let next := cursor f (after_poll last t) locals cs b rest j (store_atomic m addr (mkPtr value tag)) fuel in
  Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) ->
  allocated_context (Abi.module_symbols md) f (lowered x) = Some rc ->
  active_frame w md os a inner s cur t -> only_ghosts st last ->
  retained_on w md c next t J ro arr -> suspended_demands w md c cur t K ro ->
  mapped_slots w (call_machine c) K m t ->
  SelectRuntime.lock_state w (bytes t) (tls (call_machine c)) = SelectRuntime.released ->
  K base -> object_region base (m_regions m) = Some obj -> pointer_position (Values.addr base) obj addr ->
  (forall h, K h -> J h) -> (forall k i, handles K k i -> handles J k i) -> (forall h r, object_region h (m_regions m) = Some r -> r_life r = Live -> J h -> K h) ->
  body_demands w md next t J ro -> local_roots w md c l t K ro -> SelectLocalState.live w md c l t ->
  active_frame w md os a inner s next t /\ resident w md c next t.
Proof.
  intros f pm rc l cur next Plan Ctx State (_ & Reg & Slot) New Parents Rows Free Kept Found Pos Grow Handles Old Roots Local Installed.
  destruct (here _ _ _ _ _ _ _ _ State) as (pl & r & P & C & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some pl) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context (Abi.module_symbols md) f (lowered x) = Some r) in C. rewrite Ctx in C. injection C as <-.
  assert (Final : body pm rc s (after_poll last t) t).
  { change (body pm rc s (after_poll st t) t) in Body. destruct Body as [Homes Frame]. constructor; [|exact Frame].
    intros name k h Member Occ. specialize (Homes _ _ _ Member Occ).
    destruct h as [r|d|]; [destruct r; cbn [after_poll] in *; now rewrite ?Reg|cbn [after_poll]; now rewrite Slot|exact I]. }
  assert (Active : active_frame w md os a inner s next t).
  { destruct State. constructor; try assumption. exists (lowered x),rc. auto. }
  split; [exact Active|]. exists J,ro,arr. split; [exact New|]. split.
  - split; [exact (SelectLocalHeapWrite.exclude_live w md c f (lowered x) rc st locals cs b ins j m fuel t K J Installed Plan Ctx (proj1 Local) Old)|].
    destruct (local_objects f) as [|decl ds] eqn:E; [apply SelectLocalHomes.absent; exact E|].
    pose proof (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State)) as BP.
    refine (SelectLocalHomes.keep_homes w md c l t K ro next t J ro s BP BP (proj2 Local) eq_refl eq_refl _ _ _).
    + intros p r P C _. split; [exact (area _ _ _ _ _ _ _ _ State _ _ P C)|intros d _ _ _; reflexivity].
    + intros y n d Y D i I Fit. cbn [next cursor lc_mem store_atomic m_aux].
      destruct (Z.eqb_spec (Values.addr d+8*i) addr) as [Eq|]; [|reflexivity].
      destruct (Installed ltac:(change (local_objects f <> []); rewrite E; discriminate)) as (_ & _ & _ & _ & _ & _ & _ & _ & All).
      change (lookup y locals = Some (Some d)) in D.
      destruct (All _ _ Plan Ctx y n Y) as [_ Data]. destruct (existsb _ _) in Data.
      * destruct Data as [Empty _]. change (lookup y locals = Some None) in Empty. congruence.
      * destruct Data as (d' & At & _ & _ & _ & _ & Own & _). change (lookup y locals = Some (Some d')) in At.
        rewrite D in At. injection At as <-. exfalso. apply (proj1 Local y n d Y D).
        unfold pointer_position in Pos. rewrite <- (proj2 (Own (8*i) ltac:(lia)) base obj Found ltac:(lia)). exact Kept.
    + intros lw cap Home. eapply home_change; [exact Home|reflexivity|auto|exact Handles|auto|intros; now split].
  - split; [exact Roots|]. split.
    + destruct Parents as (ls & Wait & Links). exists ls. split; [|exact Links].
      destruct (suspended_at _ _ _ _ _ _ _ _ State) as (links & Chain & _).
      eapply SelectPointerDemand.waiting_move; [exact Chain| | |intros h e Row; exact (Old h _ Row eq_refl)|exact Wait].
      * eapply SelectPointerDemand.written_rows; [exact Kept|exact Found|reflexivity|].
        intros pos Away. cbn [next cursor lc_mem store_atomic store_bytes m_bytes m_aux]. unfold pointer_position in Pos.
        destruct (_ && _)%bool eqn:E; [rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in E; lia|].
        destruct (Z.eqb_spec pos addr); [lia|auto].
      * intros lw cap Home. eapply home_change; [exact Home|reflexivity|auto|exact Handles|auto|intros; now split].
    + split; [|exact Free]. eapply SelectAuxCut.grow; [exact Rows| |exact Handles]. intros h r Keep R. split; [auto|now exists r].
Qed.
