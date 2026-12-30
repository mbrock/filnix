(** A direct call pushes just the caller's return address. We prove
    that this leaves the leaf enough stack space, even though the
    caller never builds the thunk's frame. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require ImageViews ImagePoint.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64ProcedureLoop
  Gimso SelectRuntime SelectRep SelectRebind SelectRetained SelectContext SelectFramed SelectFramedSafety
  SelectImportPacket SelectImport SelectCrossEntry SelectCrossProtect SelectCrossEdge SelectCrossLinks
  SelectNine SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossCut SelectCrossExample
  SelectCrossPair FunctionImage OverrideExample OverrideSites.
From Backend Require SelectInv SelectStack SelectFree SelectCrossMap SelectLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma room D origin xs m u k F : let c := invoke binding xs m u k in
  ready (rebind shared D) md origin -> outer F = call_machine origin ->
  entered F (rebind shared D) c ->
  (limit u <= stack u \/ limit (call_machine c) <= stack (call_machine c) + 56) ->
  64 <= stack (call_machine c).
Proof.
  intros c Ready Base (Ret & Low & _ & _ & _ & Limit & Thread & High & _) Space.
  rewrite Base in Limit, Thread, High.
  destruct (initial_call _ _ _ Ready) as [[_ (spec & state & _ & _ & _ & Init & (_ & _ & _ & Bound & _) & _)] _].
  rewrite <- Init in Bound. unfold stack_slack in Bound,Low.
  destruct Space as [Space|Space]; [|lia].
  pose proof (SelectInv.limit_apart _ _ _ _ u _ _ Ready (chain_nil _ _ _)) as Apart.
  unfold stack_slack in Apart.
  assert (Same : limit (call_machine c) = limit u).
  { change (limit (push_address u k) = limit u). unfold limit. rewrite SelectStack.pushed_tls.
    change (read_at S64 (write_at S64 (bytes u) (wrap S64 (stack u - 8)) k) (tls u) = read_at S64 (bytes u) (tls u)).
    apply read_write_at_apart. change (tls u + 8 <= wrap S64 (stack u - 8) \/ wrap S64 (stack u - 8) + 8 <= tls u).
    change (tls (push_address u k) = tls (call_machine origin)) in Thread. rewrite SelectStack.pushed_tls in Thread.
    assert (SP : stack (call_machine c) = wrap S64 (stack u - 8)).
    { unfold c, invoke, stack, push_address. cbn [call_machine]. rewrite get_set_reg_same by easy. apply wrap_wrap. }
    lia. }
  assert (Size : stack (call_machine c) = stack u - 8) by (apply SelectStack.pushed_stack; lia).
  lia.
Qed.

Lemma honest_at D i : honest (rebind shared D) (SelectCrossEdge.rt (pair i)).
Proof.
  apply honest_rebind; [constructor; intros; contradiction|].
  apply runtime_ok. destruct (either_file i) as [->| ->]; [now left|now right].
Qed.

Lemma arrive D origin xs m u k D' : let w := rebind shared D in let c := invoke binding xs m u k in
  ready w md origin -> 64 <= stack (call_machine c) ->
  cross_file_entry w dst origin c /\ honest (rebind w D') callee_rt /\
  image_sites pair locate relocate (rebind w D') leaf_id c.
Proof.
  intros w c Ready Low. split; [exact (leaf_entry D origin xs m u k Ready Low)|].
  split; [apply honest_rebind; [constructor; intros; contradiction|exact (honest_at D leaf_id)]|].
  apply child_sites; [reflexivity|lia].
Qed.

Lemma fixed_files i : ImagePoint.fixed_file (pair i).
Proof. intros f In0. destruct (either_file i) as [->| ->]; destruct In0 as [Eq|[]]; injection Eq as <-; reflexivity. Qed.

(** The caller contains two ways to reach the same function. The
    processor takes the direct call, but the linker must also account
    for the return address that the indirect call would push. *)
Lemma linked : image_links pair locate units relocate (ImageViews.constant shared) SelectCrossPair.lookup.
Proof.
  intros i D origin A w (_ & Either & _). pose proof (ImagePoint.fixed_ready _ _ _ (fixed_files i) Either) as Ready.
  destruct (stack_laws i D origin Ready) as [Space Overflow].
  assert (Fast : linked_imports w (program A) (SelectCrossEdge.addr A) (SelectCrossEdge.env A) (SelectCrossEdge.table A)).
  { unfold A. destruct (either_file i) as [->| ->]; [exact (rows D)|]. split; [intros; discriminate|].
    intros n f b d args H. contradiction (closed_leaf _ H). }
  split.
  - split; [now apply SelectLibrary.fast_table|].
    split; [apply ImagePoint.fixed_packet_links; exact fixed_files|].
    intros site b xs m p u F thread D' (Row & No & _) _ _.
    destruct (proj1 Fast _ _ Row) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & tag & dest & Object & _);
    congruence.
  - split.
    { intros Need. contradiction (no_free i Need). }
    split; [unfold PacketRoot.stack_space,PacketRoot.stack_end; rewrite (ImagePoint.fixed_not_adapter _ _ _ Ready); exact Space|].
    split; [unfold PacketRoot.overflow_backed,PacketRoot.stack_end; rewrite (ImagePoint.fixed_not_adapter _ _ _ Ready); exact Overflow|]. split.
    { intros site b xs m p u F thread D' name j q B c Ask Over. unfold c,B,A,w in *.
      destruct (only_override _ _ _ _ Over) as [-> [-> [-> ->]]].
      destruct Ask as (Row & _ & _ & _ & Args & _ & _ & _ & _ & _ & _ & Room & _ & Enter & (_ & _ & Base & _) & _).
      change (imports (site_name site) = Some b) in Row. unfold imports in Row.
      destruct (name_eqb (site_name site) inner) eqn:Name; [|discriminate]. injection Row as <-.
      split.
      { split; [split; [unfold SelectCrossPair.lookup; rewrite Name; reflexivity|now split]|].
        apply term_eqb_eq in Name. rewrite Name. reflexivity. }
      refine (arrive D origin xs m u (address_of caller (S p)) D' Ready _).
      eapply room; [exact Ready|exact Base|exact Enter|]. left.
      destruct (site_args site) as [|[cl val] [|arg rest]]; try discriminate. injection Args as Eq. subst cl.
      change (limit u <= stack u + 0) in Room. lia. }
    split.
    { intros site b xs m p u F thread D' n x _ Bad.
      destruct (ImageBinding.reroutes _ _ _ _ _ _ _ Bad) as (key & Call & _).
      rewrite (ImageBinding.silent _ _ _ _ _ _ original_pair) in Call. discriminate. }
    split.
    { split; [|apply separate_returns; exact local_line]. intros j q n Route _. split; [apply honest_at|].
      split; [exact (external_owner pair locate i j q n w _ (no_external_data i) Route)|].
      intros pc v g flag _ _ _ Import. discriminate. }
    rewrite (ImagePoint.fixed_not_adapter _ _ _ Ready).
    split; [intros; discriminate|]. split; [intros; discriminate|].
    intros site b xs m p u F thread D' c x [[Resolved [Here [[out Jump] [_ [Room [_ [_ [Enter Source]]]]]]]] Reg].
    destruct Resolved as (Row & _ & _ & _ & _ & _ & _ & _ & Args & _ & _ & _ & _ & (_ & key & Target & _) & _).
    unfold c,w,A in *. destruct (either_file i) as [->| ->]; [|discriminate].
    change (imports (site_name site) = Some b) in Row. unfold imports in Row.
    destruct (name_eqb (site_name site) inner) eqn:Name; [|discriminate]. injection Row as <-.
    change (external_at caller x = Some key) in Target. cbn [caller link exact_addresses external_at] in Target.
    destruct (Z.eqb_spec x 8193) as [Read|Bad]; [|discriminate].
    left. exists leaf_id,5%nat. split; [discriminate|]. split; [rewrite Read; reflexivity|]. split; [reflexivity|].
    split; [exists SelectNine.Body.nine; split; [now left|symmetry; now apply term_eqb_eq]|].
    split.
    + split; [unfold SelectCrossPair.lookup; rewrite Name; reflexivity|]. split; [reflexivity|]. exists 5%nat.
      split; [reflexivity|]. split; [reflexivity|]. symmetry. exact Read.
    + assert (Low : 64 <= stack (push_address u (address_of caller (S p)))).
      { destruct Source as (_ & _ & Base & _).
        refine (room D origin xs m u (address_of caller (S p)) F Ready Base Enter _). right.
        destruct (site_args site) as [|[cl val] [|arg rest]]; try discriminate. injection Args as Eq. subst cl.
        set (s := push_address u (address_of caller (S p))).
        change (limit s <= stack s + 2 * 0 + 16 + 40) in Room. change (limit s <= stack s + 56). lia. }
      destruct (arrive D origin xs m u (address_of caller (S p)) D' Ready Low) as (Start & Honest & Sites).
      split; [exact Start|]. split; [exact Honest|]. split; [exact Sites|].
      assert (Hit : line_at caller (address_of caller (S p)) = Some (S p)).
      { change (SelectCrossEdge.code (pair source_id)) with code in Jump.
        apply (Amd64File.returns_to _ _ caller _ _ _ Here). apply nth_error_Some. rewrite Jump. discriminate. }
      split.
      * split; [exact (local_line source_id _ _ Hit)|]. intros j Other. exact (disjoint source_id j Other _ _ Hit).
      * apply term_eqb_eq in Name. rewrite Name. exists 28%nat. split; [discriminate|]. split; [reflexivity|].
        exists (SelectCrossRun.addr 28). now split.
Qed.
