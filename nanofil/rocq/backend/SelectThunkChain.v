(** The thunk and adapter each save registers. Neither adds a link
    to the collector's list. We connect the body directly to its IR
    caller and remember both machine frames for the return. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectStack
  SelectCall SelectAdapterFrame SelectImportFrame SelectVariadicSave SelectThunkExit.
Import ListNotations.
Local Open Scope Z_scope.

Lemma link md outer cs parent before ls rc entry mid u t outgoing alloc drop :
  suspended md outer cs parent before ls rc entry entry -> stack entry <= stack outer ->
  stack entry + 8 + outgoing = stack before -> stack mid + 32 + alloc = stack entry ->
  0 <= outgoing -> 0 <= alloc -> outgoing + alloc + 64 <= 1072 -> (0 <= drop <= 496 /\ drop mod 16 = 0) ->
  thunk_saves entry mid -> protected mid u -> get_reg S64 RBX mid = tls parent ->
  stack t + 8 + drop = stack u -> top_link parent t = top_link parent entry ->
  get_reg S64 RBX t = tls parent -> (forall r, In r [RBP;R14;R15] -> get_reg S64 r t = get_reg S64 r u) ->
  (forall p, stack u <= p < stack outer+8 -> bytes t p = bytes u p /\ mapped t p = mapped u p) ->
  (forall p, stack entry <= p < stack outer+8 -> bytes u p = bytes entry p) ->
  thunk_link md outer cs parent before ls rc entry mid t outgoing alloc drop.
Proof.
  intros (Chain & Intact & Order & Same & Bounds & TLS & Head & BP & Registers) High Send Call
    Out Size Room Drop Saved (SP & Map & Bytes & R13' & R12' & BX & Reg) Thread Stack Top RB Keep Above At.
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as Parent.
  assert (Old : forall p, stack entry <= p < stack outer+8 -> bytes t p = bytes entry p).
  { intros p P. rewrite (proj1 (Above p ltac:(lia))). now apply At. }
  assert (Word : forall p, stack u <= p <= stack mid -> read_at S64 (bytes t) p = read_at S64 (bytes u) p).
  { intros p P. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Above; lia. }
  assert (Prev : forall r, In r [RBP;R14;R15] -> get_reg S64 r t = get_reg S64 r mid).
  { intros r R. rewrite Keep,Reg by exact R. reflexivity. }
  split.
  - split; [eapply chain_above; [exact Chain|intros; apply Old; lia]|]. split.
    + intros p P i I. rewrite Old by (specialize (Bounds p P); lia). now apply Intact.
    + exact (conj Order (conj Same (conj Bounds (conj TLS (conj Head (conj BP Registers)))))).
  - split; [congruence|]. split; [intros; rewrite Old,Same by lia; reflexivity|].
    split; [exact Send|]. split; [exact Call|]. split; [lia|]. split; [exact Drop|].
    split; [exact Out|]. split; [exact Size|]. split; [exact Room|]. split; [exact RB|]. split; [exact Thread|].
    split; [apply Prev; now left|]. split; [intros; apply Prev; now right|].
    split; [rewrite Word by lia; now replace (stack t+drop+8) with (stack mid-24) by lia|].
    split; [rewrite Word by lia; now replace (stack t+drop+16) with (stack mid-16) by lia|].
    split; [rewrite Word by lia; now replace (stack t+drop+24) with (stack mid-8) by lia|].
    split; [rewrite Word by lia; apply read_at_agree; intros i I; apply Bytes; lia|].
    split; [|exact (proj2 (proj2 Saved))].
    apply (saved_after _ _ _ Saved (Prev _ (or_introl eq_refl))). intros p P.
    destruct (Above p ltac:(lia)) as [B M]. rewrite B,M,Map,Bytes by lia. now split.
Qed.

Lemma chain_body md outer cs parent before ls lf pd pl rc entry mid v addr outgoing alloc drop :
  let t := push_address v addr in let sy := Abi.module_symbols md in let f := lf_fn lf in
  thunk_link md outer cs parent before ls rc entry mid t outgoing alloc drop ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (function_placement sy f) rc parent (lf_store lf) before -> rc_framed rc = true ->
  frame_link rc parent <> 0 -> frame_link rc parent <> tls parent+16 ->
  8 <= stack v -> tls v = tls parent -> limit t = limit parent ->
  chain md outer ((lf,pd)::cs) t t (frame_link rc parent::ls).
Proof.
  intros t sy f ((Parents & Intact & Order & _ & Bounds & _ & _ & BP & Reg) & Top & _ & Send & Call & SP & Drop &
    Out & Size & Room & BX & _ & Frame & High & R13' & _ & _ & _ & Saves & Prev) Plan Ctx Body Framed NZ Apart Low TLS Limit.
  pose proof (pushed_stack v addr Low) as Pos. fold t in Pos.
  pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ Body) Bounds) as Range.
  replace (frame_link rc parent::ls) with (if rc_framed rc then frame_link rc parent::ls else ls) by now rewrite Framed.
  eapply chain_cons with (before:=before) (pl:=pl) (parent:=parent); try eassumption; try lia; try solve [intros; reflexivity].
  - right. left. exists outgoing,alloc,drop. replace (stack before-outgoing-8) with (stack entry) by lia.
    destruct Saves as (Base & _ & A & B & C & _).
    split; [exact Out|]. split; [exact Size|]. split; [exact Room|]. split; [exact Drop|]. split; [lia|].
    split; [change (get_reg S64 RBP t = stack entry-8); congruence|]. split; [exact BX|].
    assert (Word : forall p, stack v <= p -> read_at S64 (bytes v) p = read_at S64 (bytes t) p).
    { intros p P. unfold t,push_address. rewrite wrap_small by (pose proof (get_reg_range S64 RSP v); unfold stack in *; lia).
      symmetry. apply read_write_at_apart. cbn; lia. }
    split; [rewrite Word,C,BP by lia; reflexivity|].
    split; [rewrite Word,B by lia; apply (Reg HRbx); now left|].
    split; [rewrite Word,A by lia; apply (Reg HR12); cbn; auto|].
    split.
    + rewrite Word by lia. replace (stack v+drop) with (stack t+drop+8) by lia. rewrite R13',Prev by (cbn; auto).
      apply (Reg HR13); cbn; auto.
    + intros r R. assert (Eq : get_reg S64 r v = get_reg S64 r t) by (destruct R as [<-|[<-|[]]]; reflexivity).
      rewrite Eq,High,Prev by (cbn in *; tauto).
      destruct R as [<-|[<-|[]]]; [apply (Reg HR14)|apply (Reg HR15)]; cbn; auto 6.
Qed.
