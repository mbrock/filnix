(** A heap grant must leave space for the locals that each caller
    still needs. The active [[frame]] gives us its installation map.
    The suspended frames supply their own maps through the stack chain. *)
From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Regs Amd64Machine Amd64Procedure Amd64StaticUsesLines Gimso SelectRuntime
  Located LocatedAllocation SelectDriver SelectInv SelectLifetime SelectReserved.
From Backend Require SelectLocalState SelectRetained SelectLiveness LiveRows SelectRep.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Lemma rows w md ge c inner l u s ls K ro pl rc label ins j :
  program_ok md ge -> In (IFunc (call_function c)) md -> SelectLiveness.reached md ge c l ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  lf_at (lc_frame l) = Exec label ins j -> SelectLocalState.live w md c l u ->
  SelectRep.chain md inner (lc_callers l) s u ls -> SelectRetained.suspended_demands w md c l u K ro ->
  local_rows w (lc_mem l) (lf_locals (lc_frame l) ++ flat_map (fun p => lf_locals (fst p)) (lc_callers l)).
Proof.
    intros (Valid & Plain & Reads & Env) Member Path Plan Context Call Live Chain (links0 & Waiting & _).
    destruct (SelectLiveness.reached_live_member _ _ _ _ Valid Plain Reads Env Member Path)
      as (d & Link & _ & fuel & init & first & (fr & st' & Frame & _ & -> & _) & Run).
    assert (Start : stack_ok (mkConfig fr [] (call_memory c) fuel)).
    { unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
      injection Frame as <-. split; [apply bindings_start|constructor]. }
    destruct (names_run _ _ _ Run Start) as [[Current _] Prior].
    assert (Names : named (lf_fn (lc_frame l)) (lf_locals (lc_frame l))) by (destruct Link; exact Current).
    assert (Old : Forall (fun p => named (lf_fn (fst p)) (lf_locals (fst p))) (lc_callers l)).
    { destruct Link as [f e st locals why pt cs ds m ticks defs M Stack].
      pose proof (LocatedLive.callers_match _ _ _ _ _ Stack) as Match.
      cbn [c_callers lc_callers] in Prior |- *. clear -Match Prior.
      induction Match as [|a b cs ds [[F [Eq _]] _] More IH]; constructor.
      - inversion Prior; subst. rewrite <- F,<- Eq. unfold bindings_ok in *; tauto.
      - apply IH. now inversion Prior. }
    intros b Hit. rewrite map_app,in_app_iff in Hit. destruct Hit as [Here|There].
    + refine (LiveRows.installed _ _ _ _ Names _ b Here). intros x n obj Decl Read.
      destruct (Live ltac:(intro Nil; rewrite Nil in Decl; contradiction)) as (_ & _ & Body).
      rewrite Call in Body. destruct Body as (_ & _ & Low & [_ Bound] & High & _ & Get).
      destruct (Get pl rc Plan Context x n Decl) as [Layout Data].
      destruct (existsb _ _) in Data; [rewrite Read in Data; destruct Data as [Bad _]; discriminate|].
      destruct Data as (base & Read' & Data). rewrite Read in Read'. injection Read' as <-.
      do 4 eexists. split; [exact Layout|]. exact (SelectLocalState.widen _ _ _ _ _ _ _ _ _ _ Low (Z.le_trans _ _ _ Bound High) Data).
    + exact (waiting_rows _ _ _ _ _ _ _ _ _ _ _ Chain Waiting Old b There).
Qed.
