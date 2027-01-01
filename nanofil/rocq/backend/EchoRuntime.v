(** The two files share a runtime that never allocates. We show that
    the runtime respects private stack bytes and that its deallocation
    service meets the contract for the heaps it represents. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64AuditDecode Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld
  Amd64AuditTransfer Amd64AuditRegisters Amd64Checks Amd64Poll Amd64Published
  Gimso SelectRuntime Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory
  Amd64Procedure SelectRep SelectFootprint SelectTerms SelectFree SelectCrossEdge FunctionImage ImageViews.
From Backend Require Ownership ImageEnvironment ImageGraft DirectBuild DirectGrants SelectFreeExample.
From Backend Require Import EchoFiles EchoLinks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma indices i : i = root \/ i = li.
Proof. pose proof (Ownership.full 2 i) as H. change (In i [root;li]) in H. cbn [In] in H. intuition. Qed.
Section Reply.
Variable count : option Z.
Local Abbreviation runtime := (EchoFiles.runtime count).
Local Abbreviation files := (EchoFiles.files count).
Lemma honest_at i D : honest (active_world V i D) (EchoFiles.rt count i).
Proof.
  constructor; try (unfold contract; intros; contradiction); try (intros; contradiction);
    try (try unfold contract; try unfold atomic_update; intros; match goal with H : checked_input _ _ _ |- _ => apply checked_valid in H; contradiction end).
  - intros; discriminate.
  - intros n which o info E. change (In (Some (n,which),o,info) origins) in E.
    repeat destruct E as [E|E]; try contradiction; injection E as A B C F; subst; split; reflexivity.
  - reflexivity.
  - exact (functions count D i).
  - exact (fast_links count D i).
  - exact (getters count D i).
  - intros v m [_ Keep]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros k K. change (0 <= k < 4) in K. apply Keep. unfold fixed. lia.
  - reflexivity.
Qed.
Lemma sound : ImageEnvironment.library_sound T runtime.
Proof.
  intros r i b f [<-|[<-|[<-|[]]]] _ P; try discriminate;
    intros (u & t & o & Call & X & _ & Header & _).
  - change ((if word_at u 4088 =? 4096+131*2^48 then Some (ImageEnvironment.pair_result 4096 u) else None) = Some t) in Call.
    destruct (_ =? _) eqn:Word; [|discriminate]. injection Call as <-. subst b.
    apply Z.eqb_eq in Word. exact (ImageGraft.function_tag 4096 u o f ltac:(lia) Word Header).
  - change ((if word_at u 5112 =? 5120+131*2^48 then Some (ImageEnvironment.pair_result 5120 u) else None) = Some t) in Call.
    destruct (_ =? _) eqn:Word; [|discriminate]. injection Call as <-. subst b.
    apply Z.eqb_eq in Word. exact (ImageGraft.function_tag 5120 u o f ltac:(lia) Word Header).
Qed.
Lemma maps : DirectBuild.stack_contract T runtime first.
Proof.
  intros n u t _ E. change (answer count n u = Some t) in E. unfold answer,SelectFreeExample.fallback in E.
  cbn [ImageEnvironment.fake ImageEnvironment.value] in E.
  repeat match type of E with context [if ?k then _ else _] => destruct k end;
    try destruct count; try discriminate; injection E as <-; auto.
Qed.
Definition scan (fs : Fin.t 2 -> file) (loc : Z -> option (Fin.t 2 * nat)) i := let A := fs i in
  forallb (fun x => match local_call (code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym k)] => match symbol_address (SelectCrossEdge.rt A) k with
      | Some y => match loc y with None => true | Some _ => Fin.eqb i root && String.eqb k "pizlonated_leaf" end
      | None => true end
    | _,_ => true end) (code A).
Lemma scanned i : scan files locate i = true.
Proof. destruct (indices i) as [->| ->]; vm_compute; reflexivity. Qed.
Lemma classified fs loc (view : @views 2) : (forall i, scan fs loc i = true) ->
  (getter_route fs loc root li 26 (TAtom "leaf") /\ getter_binding fs (at_file view root) root li (TAtom "leaf")) -> direct_services fs loc view.
Proof.
  intros S G i l name A Member Local Form. pose proof (S i) as Scan. unfold scan in Scan. cbn zeta in Scan. fold A in Scan.
  apply forallb_forall with (x:=l) in Scan; [|exact Member]. rewrite Local,Form in Scan.
  cbn [ins0 plt] in Scan. destruct (symbol_address _ name) as [y|] eqn:E; [|left; intros x Bad; discriminate].
  destruct (loc y) as [hit|] eqn:At; [|left; intros x Eq; injection Eq as <-; exact At].
  apply andb_true_iff in Scan as [I N]. apply String.eqb_eq in N. subst name.
  destruct (indices i) as [->| ->]; [|discriminate]. right. exists li,26%nat,(TAtom "leaf").
  split; [reflexivity|exact G].
Qed.
Lemma services : direct_services files locate V.
Proof.
  apply classified; [exact scanned|]. split; [split; [discriminate|split; [reflexivity|exists 33120; split; reflexivity]]|left].
  exists leafbase. split; [right|repeat split; reflexivity]. split; [|reflexivity]. split; [|repeat split; reflexivity].
  do 3 eexists. split; [now left|split; [now left|now left]].
Qed.
Lemma free D i : free_links (active_world V i D) (SelectCrossEdge.addr (files i)) (program (files i)) (env (files i)).
Proof.
  intro Site. destruct (indices i) as [->| ->].
  2: { destruct Site as (_ & _ & _ & _ & f & b & src & [E|[]] & B & I & _). injection E as <-. destruct B as [<-|[]]. contradiction. }
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [now exists 5120|]. split; [exists 8201; repeat split|].
  intros c K m ro arrays v p (_ & _ & _ & _ & _ & _ & Addr & Home & Hist & Heap & Auth & _).
  change (match (if (reg64_at v RDX =? 0) && (Z.land (get_reg S8 RAX v) 1 =? 0)
      then Some v else None) with
    | Some t => SelectFree.returns (active_world V root D) c K m ro arrays v p t
    | None => exists stop, Some Exhausted = Some stop /\ stops_at m v p stop end).
  destruct (_ && _) eqn:Test; [|exists Exhausted; split; [reflexivity|now left]].
  rewrite andb_true_iff,!Z.eqb_eq,Addr in Test. destruct Test as [Zero Bit].
  exists m. split.
  - cbn [free_res]. rewrite Zero. destruct Home as [[[Root _]|(b & obj & _ & _ & _ & E & _)]|[(n & E & _)|[(d & _ & _ & Bad & _)|(k & i & E & _)]]].
    + inversion Root; [reflexivity|apply null_free].
    + rewrite E. apply null_free.
    + now rewrite E.
    + contradiction.
    + now rewrite E.
  - split; [repeat split; reflexivity|]. split; [exact Bit|]. split; [reflexivity|].
    split; [rewrite Zero; split; [unfold header_write; contradiction|reflexivity]|]. split.
    + unfold borrowed_storage. cbn zeta. split; [reflexivity|]. split; [reflexivity|].
      split; [auto|]. split; [reflexivity|]. split; [intros; now split|].
      split; [unfold frame_storage,same_word; intros; repeat split; reflexivity|].
      split; [reflexivity|]. unfold cache_effect. change (may_publish (active_world V root D) implementation) with false.
      intros; now split.
    + split; [intros; now split|]. split; [exact Hist|]. split; [exact Heap|].
      split; [exact Auth|]. split; [intros; now split|].
      split; [auto|]. split; [auto|]. split; auto.
Qed.
End Reply.
