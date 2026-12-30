(** The caller cannot jump straight to the function body because the
    arguments are still in a buffer. We check that the linker sends it
    to the code that unpacks them first. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime PacketPlacement PacketSpace.
From Backend Require PacketRoot SelectLibrary SelectFree SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition args := repeat (Arg P (Tmp (TAtom "p"))) 9.
Definition name := TAtom "leaf".
Lemma outside : outside_name md name.
Proof.
  split; [|repeat split; intros lk a items [Bad|[]]; discriminate].
  exists sender,(mkBlock (TAtom "entry") [] [Call CVoid (Global name) args] JRetVoid),CVoid,args.
  repeat split; now left.
Qed.
Lemma external i n : outside_name (program (pair i)) n -> i = src /\ n = name.
Proof.
  destruct (either_file i) as [->| ->]; intros [(f & b & d & xs & [E|[]] & Block & Inst) _];
    injection E as <-; destruct Block as [<-|[]]; destruct Inst as [Eq|[]]; [injection Eq as <- <- <-; now split|discriminate].
Qed.
Lemma row i n b : table (pair i) n = Some b -> i = src /\ n = name /\ b = binding.
Proof.
  destruct (either_file i) as [->| ->]; [|discriminate]. change (imports n = Some b -> src = src /\ n = name /\ b = binding).
  unfold imports. destruct (name_eqb n _) eqn:E; [|discriminate]. apply term_eqb_eq in E. intros [= <-]. subst n. now repeat split.
Qed.
Lemma rows D i : SelectLibrary.linked_imports (rebind shared D) (program (pair i)) (addr (pair i)) (env (pair i)) (table (pair i)).
Proof.
  split.
  - intros n b R. destruct (row _ _ _ R) as [-> [-> ->]]. cbn zeta. split; [exact outside|].
    split; [reflexivity|]. split; [reflexivity|]. split; [intro Bad; exact (False_rect _ (nocopy _ _ Bad))|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|].
    exists 41040,36224. split; [reflexivity|]. split; [apply generic|]. split; [reflexivity|].
    exists "pizlonatedFIP0_leaf". repeat split; discriminate.
  - intros n f b d xs Out Member Block Inst. destruct (external _ _ Out) as [-> ->].
    destruct Member as [E|[]]. injection E as <-. destruct Block as [<-|[]]. destruct Inst as [Eq|[]].
    injection Eq as <- <-. exists binding,250885634217. repeat split; vm_compute; lia.
Qed.
Lemma records D i s : fixed s -> forall f, In (IFunc f) (program (pair i)) -> forall which, In which ["c";"n"] ->
    exists o info, In (Some (name_text (fn_name f),which),o,info) (origin_table (rebind shared D)) /\
      forall pl, lower_function (module_symbols (program (pair i))) f = Some pl ->
        origin_counts s info (if setjmp_func f then pl else share_param_lowers f pl).
Proof.
  intro Fix. assert (Read : forall a, 2048 <= a -> a+4 <= 45000 -> read_at S32 (bytes s) a = read_at S32 image a).
  { intros a L H. apply read_at_agree. intros j I. change (0 <= j < 4) in I. apply Fix. lia. }
  destruct (either_file i) as [->| ->]; intros f [E|[]] which Kind; injection E as <-;
    destruct Kind as [<-|[<-|[]]]; [exists 12672,11968|exists 13632,12928|exists 42624,41920|exists 43584,42880];
    split; [repeat first [left; reflexivity|right]| |repeat first [left; reflexivity|right]| |repeat first [left; reflexivity|right]| |repeat first [left; reflexivity|right]|];
    intros pl Lower; vm_compute in Lower; injection Lower as <-; unfold origin_counts; cbn zeta; rewrite !Read by lia; repeat split.
Qed.
Lemma listed_ok D s : fixed s -> forall o info, listed (rebind shared D) o info -> o <> 0 /\ word_at s o = info.
Proof.
  intros Fix o info (key & [E|[E|[E|[E|[]]]]]); injection E as X Y Z; subst; split; [discriminate| |discriminate| |discriminate| |discriminate|];
    match goal with |- word_at s ?a = _ => exact (proj2 (read_fixed s a Fix ltac:(lia) ltac:(lia))) end.
Qed.
Lemma adapter D : adapter_link (rebind shared D) B leaf.
Proof.
  exists 41472. split; [reflexivity|]. split.
  - split; [reflexivity|]. split; [reflexivity|]. exists "leaf",1557697,(firstn 125 right_code),(skipn 137 right_code). now split.
  - intros v t (_ & Fix & _). destruct (read_fixed v 41472 Fix ltac:(lia) ltac:(lia)) as [M H]. split; [exact M|].
    intros pl pc Lower At. vm_compute in Lower. injection Lower as <-. vm_compute in At. injection At as <-. exact H.
Qed.
Lemma static D D' origin child : ready (rebind shared D) md origin -> call_function child = leaf ->
  generic_static (rebind shared D') B origin child.
Proof.
  intros R Fn. unfold generic_static. cbn zeta. rewrite Fn.
  destruct (initial_history _ _ _ R) as (_ & Fix & _). pose proof (fixed_floor _ _ _ R) as [Lo _].
  split.
  { constructor.
    - intros n [Bad _]; contradiction (nocopy dst n).
    - intros n lk a items linkage flags [Bad|[]]; discriminate.
    - apply (records D' dst _ Fix).
    - exact (listed_ok D' _ Fix).
    - intros f spec [E|[]] Spec. injection E as <-. vm_compute in Spec. injection Spec as <-.
      eapply Z.le_trans; [|exact Lo]. vm_compute; easy. }
  split; [intros n lk a items [Bad|[]]; discriminate|]. split; [intros n [Bad _]; contradiction (nocopy dst n)|].
  - split; [apply adapter|]. split; [apply flat_locals; [rewrite Fn; reflexivity|intros g [E|[]]; injection E as <-; reflexivity]|].
    split; [intros n g sig [[Bad _] _]; contradiction (nocopy dst n)|].
    intros n Out. destruct (external dst n Out) as [Bad _]. discriminate.
Qed.
Lemma only_pc p : nth_error left_code p = Some SelectIndirectLink.generic_line -> p = 296%nat.
Proof.
  intro Here. assert (All : forallb (fun i => match nth_error left_code i with
    | Some (Ins "call" _ [OInd (OMem (LInt 8) "rsi")]) => Nat.eqb i 296 | _ => true end)
    (seq 0 (List.length left_code)) = true) by (vm_compute; reflexivity).
  apply forallb_forall with (x:=p) in All; [rewrite Here in All; now apply Nat.eqb_eq|].
  rewrite in_seq. split; [lia|]. apply nth_error_Some. congruence.
Qed.
Lemma packet D i origin : packet_links pair locate relocate lookup (ImageViews.at_file (ImageViews.constant shared)) i (rebind shared D) origin.
Proof.
  unfold packet_links. cbn zeta. intros site b vs t p u F thread D' j r Ask Route Def.
  destruct Ask as (Row & _ & (f & block & Member & Block & Inst) & Pin & Hist & _ & _ & Here & _ & _ & _ & _ & _ &
    (_ & R & Base & _) & (_ & Room & _ & _ & Lim & TLS & _) & [[Conf _] _]).
  destruct (row _ _ _ Row) as [-> [N ->]]. destruct (either_file j) as [->| ->]; [contradiction (proj1 Route eq_refl)|].
  destruct Member as [E|[]]. injection E as <-. destruct Block as [<-|[]]. destruct Inst as [Eq|[]].
  injection Eq as Result Name Args. apply only_pc in Here. subst p.
  destruct (pin _ _ _ Pin) as [_ BaseAddr].
  assert (Target : SelectLibrary.target u = 36224).
  { unfold SelectLibrary.target. rewrite BaseAddr. exact (proj2 (proj2 (proj2 (proj2 (generic D) u t Hist)))). }
  pose proof (fixed_floor _ _ _ R) as [L [T S]]. rewrite Base in Lim,TLS.
  assert (Above : above (call_machine (invoke binding vs t u (address_of (addr (pair src)) 297)))).
  { unfold above. rewrite Lim,TLS. lia. }
  exists 54%nat. split; [rewrite Target; reflexivity|]. split; [unfold generic_route; cbn zeta; rewrite N; repeat split|].
  split; [exact unique|]. split; [eapply (static D D'); [exact R|reflexivity]|]. split.
  - apply runtime_ok. intros x Priv. specialize (Conf x Priv). unfold above in Above. lia.
  - apply sites; exact Above.
Qed.
Lemma image : image_links pair locate units relocate (ImageViews.constant shared) lookup.
Proof.
  intros i D origin. cbn zeta. intros (_ & R & _). destruct (stack_laws D i origin R) as [Space Back].
  split.
  - split; [apply rows|]. split; [apply packet|].
    intros site b vs t p u F thread D' [Row _] Miss. destruct (row _ _ _ Row) as [-> [N _]].
    rewrite N in Miss. specialize (Miss 35840 eq_refl). discriminate.
  - split.
    + intros (_ & _ & _ & _ & f & block & a & Member & Block & Inst & _).
      destruct (either_file i) as [->| ->]; destruct Member as [E|[]]; injection E as <-;
        destruct Block as [<-|[]]; destruct Inst as [Bad|[]]; discriminate.
    + split; [exact Space|]. split; [exact Back|]. split.
      * intros site b vs t p u F thread D' n j q _ Bad. contradiction (no_override _ _ _ _ Bad).
      * split; [|split].
        -- intros site b vs t p u F thread D' n x _ (r & key & (_ & _ & Lab) & _ & Link & Diff & _).
           unfold relocate in Link. rewrite (@Amd64File.linked _ _ (addr (pair i)) n r Lab) in Link.
           injection Link as Eq. contradiction (Diff (eq_sym Eq)).
        -- split; [|apply separate_returns; exact local_line]. intros j q n _ _. split.
           ++ apply runtime_ok. exact (proj1 (proj2 (PacketSpace.bounds _ _ _ R))).
           ++ split; [intros g flag _ Import|intros p u g flag _ _ _ Import]; discriminate.
        -- split.
           { intros site b vs t p u F thread D' _ [Row _] Miss. destruct (row _ _ _ Row) as [-> [N _]].
             rewrite N in Miss. specialize (Miss 35840 eq_refl). discriminate. }
           split.
           { intros site b vs t p u F thread D' _ [(Row & _ & _ & _ & _ & _ & Fixed & _) _].
             destruct (row _ _ _ Row) as [_ [_ ->]]. discriminate. }
           intros site b vs t p u F thread D' [ [(Row & _ & _ & _ & _ & _ & Fixed & _) _] _].
           destruct (row _ _ _ Row) as [_ [_ ->]]. discriminate.
Qed.
