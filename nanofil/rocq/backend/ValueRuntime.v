(** The library getter returns the address and lower bound of the same
    global. It leaves the caller's stack and the published cache intact. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64AuditDecode Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld
  Amd64AuditTransfer Amd64AuditRegisters Amd64Checks Amd64Poll Amd64Published
  Gimso SelectRuntime Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory
  Amd64Procedure SelectRep SelectFootprint SelectTerms SelectFree SelectCrossEdge FunctionImage ImageViews.
From Backend Require Ownership ImageEnvironment ImageGraft DirectBuild DirectGrants SelectFreeExample.
From Backend Require Import ValueFiles ValueLinks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma indices i : i = root \/ i = li.
Proof. pose proof (Ownership.full 2 i) as H. change (In i [root;li]) in H. cbn [In] in H. intuition. Qed.
Lemma honest_at i D : honest (active_world V i D) (ValueFiles.rt i).
Proof.
  constructor; try (unfold contract; intros; match goal with H : valid_call _ _ _ |- _ => destruct H as [Bad _]; discriminate end);
    try (try unfold contract; try unfold atomic_update; intros; match goal with H : checked_input _ _ _ |- _ => apply checked_valid in H; destruct H as [Bad _]; discriminate end).
  - intros n g flag Found. destruct (published_entry _ _ _ Found) as (-> & -> & ->).
    split; [vm_compute; easy|]. split; [reflexivity|]. split; [reflexivity|].
    exists s,(ImageEnvironment.pair_result 64 s),PublishedData.obj. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [constructor; vm_compute; easy|easy].
  - intros n which o info E. change (In (Some (n,which),o,info) origins) in E.
    repeat destruct E as [E|E]; try contradiction; injection E as A B C F; subst; split; reflexivity.
  - reflexivity.
  - intros b Bad. contradiction.
  - exact (functions D i).
  - exact (fast_links D i).
  - exact (getters D i).
  - intros n g flag Row. unfold imported_data in Row. destruct (existsb _ _); [|discriminate].
    destruct (published_entry _ _ _ Row) as (-> & -> & ->).
    intros name v t [_ Pub] Call. change ((if Z.testbit (read_at S8 (bytes v) 62) 1 then None else Some (ImageEnvironment.pair_result 64 v)) = Some t) in Call.
    destruct (Z.testbit _ _); [discriminate|]. injection Call as <-.
    split; [split; [constructor|reflexivity]|].
    + intros r Not. unfold ImageEnvironment.pair_result. rewrite !get_set_reg_other; try reflexivity; intro E; subst r; apply Not; cbn; auto.
    + intros; now split.
    + split; [auto|]. split.
      * intros K m ro arrays Hist [Auth _] Heap. split; [exact Hist|]. split.
        -- exact (ValueLinks.move _ _ (ImageEnvironment.pair_result 64 v) _ _ _ Hist Heap Auth eq_refl (fun _ _ => eq_refl)).
        -- split; [exact Auth|]. split; [intros k j Held; now split|].
           split; [intros c _ Rules; eapply no_shadow; [exact Hist|exact Heap|exact Auth]|]. split.
           ++ intros c _ Apart. eapply apart_move; [exact Hist|exact Heap|reflexivity|exact Apart].
           ++ split; intros c _ H; exact H.
      * split; [intros; exact Pub|]. repeat split.
  - intros v m [_ Keep]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros k K. change (0 <= k < 4) in K. apply Keep. unfold fixed. lia.
  - intros name Report v t [-> _]. unfold reporter in Report. repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - intros name Partial v t [-> _]. unfold partial in Partial. repeat destruct Partial as [Bad|Partial]; try discriminate. contradiction.
  - intros c name v t Input _ Call. apply checked_valid in Input as [-> _].
    change ((if Z.testbit (read_at S8 (bytes v) 62) 1 then None else Some (ImageEnvironment.pair_result 64 v)) = Some t) in Call.
    destruct (Z.testbit _ _); [discriminate|]. injection Call as <-.
    split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|]. split; [intros x Meta; auto|].
    split; [unfold frame_storage; repeat split|]. split; [reflexivity|].
    intros K m ro arrays Hist Next Cache Heap Meta Shadows. exists K,ro,arrays.
    split; [intros; now split|]. split; [auto|]. split; [exact Cache|]. split; [auto|].
    pose proof (Heap _ eq_refl ltac:(intros; now split)) as Real.
    split; [eapply no_shadow; [exact Next|exact Real|exact (proj1 (proj2 (proj2 (proj2 Shadows))))]|]. split; [exact Heap|]. split.
    + eapply apart_move; [exact Hist| |reflexivity|exact Meta].
      exact (Heap v eq_refl ltac:(intros; now split)).
    + split; [intros H; exact H|auto].
  - intros c name v t Input _ Call _ x X. apply checked_valid in Input as [-> _].
    change ((if Z.testbit (read_at S8 (bytes v) 62) 1 then None else Some (ImageEnvironment.pair_result 64 v)) = Some t) in Call.
    destruct (Z.testbit _ _); [discriminate|]. injection Call as <-. now split.
  - intros name v Input _ _. apply checked_valid in Input as [-> _]. exists Exhausted. reflexivity.
  - intros name v why Input _ Stop. apply checked_valid in Input as [-> _]. injection Stop as <-. now right.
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
  - change ((if Z.testbit (read_at S8 (bytes u) 62) 1 then None else Some (ImageEnvironment.pair_result 64 u)) = Some t) in Call.
    destruct (Z.testbit _ _) eqn:Bit; [discriminate|]. injection Call as <-. subst b. split; [reflexivity|].
    exact (eq_trans (eq_sym (readonly_flag _ _ _ _ Header)) Bit).
Qed.
Lemma maps : DirectBuild.stack_contract T runtime first.
Proof.
  intros n u t _ E. change (answer n u = Some t) in E. unfold answer,SelectFreeExample.fallback in E.
  cbn [ImageEnvironment.fake ImageEnvironment.value] in E.
  repeat match type of E with context [if ?k then _ else _] => destruct k end; try discriminate; injection E as <-; auto.
Qed.
Definition scan (fs : Fin.t 2 -> file) (loc : Z -> option (Fin.t 2 * nat)) i := let A := fs i in
  forallb (fun x => match local_call (code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym k)] => match symbol_address (SelectCrossEdge.rt A) k with
      | Some y => match loc y with None => true | Some _ => false end
      | None => true end
    | _,_ => true end) (code A).
Lemma scanned i : scan files locate i = true.
Proof. destruct (indices i) as [->| ->]; vm_compute; reflexivity. Qed.
Lemma classified fs loc (view : @views 2) : (forall i, scan fs loc i = true) -> direct_services fs loc view.
Proof.
  intros S i l name A Member Local Form. pose proof (S i) as Scan. unfold scan in Scan. cbn zeta in Scan. fold A in Scan.
  apply forallb_forall with (x:=l) in Scan; [|exact Member]. rewrite Local,Form in Scan.
  cbn [ins0 plt] in Scan. destruct (symbol_address _ name) as [y|] eqn:E; [|left; intros x Bad; discriminate].
  destruct (loc y) as [hit|] eqn:At; [|left; intros x Eq; injection Eq as <-; exact At].
  discriminate.
Qed.
Lemma services : direct_services files locate V.
Proof.
  apply classified; exact scanned.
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
  - cbn [free_res]. rewrite Zero. destruct Home as [[[Root _]|(b & obj & _ & _ & _ & E & _)]|[(n & E & _)|[(b & E & _)|(k & j & _ & _ & Held)]]].
    + inversion Root; [reflexivity|apply null_free].
    + rewrite E. apply null_free.
    + now rewrite E.
    + now rewrite E.
    + contradiction (Auth k j Held).
  - split; [repeat split; reflexivity|]. split; [exact Bit|]. split; [reflexivity|].
    split; [rewrite Zero; split; [unfold header_write; contradiction|reflexivity]|]. split.
    + unfold borrowed_storage. cbn zeta. split; [reflexivity|]. split; [reflexivity|].
      split; [auto|]. split; [reflexivity|]. split; [intros; now split|].
      split; [unfold frame_storage,same_word; intros; repeat split; reflexivity|].
      split; [reflexivity|]. unfold cache_effect. change (may_publish (active_world V root D) implementation) with false.
      intros; now split.
    + split; [intros; now split|]. split; [exact Hist|]. split; [exact Heap|].
      split; [exact Auth|]. split; [intros k j Held; now split|].
      split; [auto|]. split; [auto|]. split; auto.
Qed.
