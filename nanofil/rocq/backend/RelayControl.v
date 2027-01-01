(** A function pointer sends a 64-bit integer to a variadic function
    whose first parameter takes 32 bits. The adapter binds seven to
    the parameter and preserves the original word for the variadic [[snapshot]].
    The callee then calls a function in the first file.

    [pushed_twice] explains both calls in one history.
    The example models one promotion and checks the two stack maps.
    It does not prove [ImageExtended.safe_extended] for this program. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks Gimso Amd64NativeHeap
  Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectFootprint SelectRuntime SelectTerms
  SelectContext SelectMap SelectFramedSafety SelectCrossMap SelectImport SelectCrossEdge FunctionImage.
From Backend Require SelectFreeLink ImageViews.
From Backend Require Import SelectRebind SelectRetained SelectMapStack SelectMapOrigin SelectStack SelectFramed OpenIR Amd64Survives Amd64StaticUsesLines.
From Backend Require SelectInv LinkedIR SelectCrossCut.
Import ListNotations SelectContext SelectCrossMap.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectIndirectLink FileCuts.
From Backend Require ImageOrigin SelectGenericSend Receipt History.
From Backend Require Import GenericMiss ImageExtended.
From Backend Require BufferedOrigin.
From Backend Require BufferBody BufferEntry.
From Backend Require MachineReplay FastPair ImageFold BufferedEvent SelectVariadicStep.
From Backend Require Import SelectHeap LocatedMemory.
From Nanofil Require IRNotation.

From Backend Require Import RelayFirst.
Import RelayFirst.Pair.

(** The adapter promotes the original packet before it calls the private
    body. The next stack map must describe that heap object as well as
    the function pointer in the older frame. *)
Definition origin := Pair.child.
Definition input := Pair.sent.
Definition body := match run 69 with Some (_,_,_,v) => v | _ => input end.
Definition u := match calls with Some (into _ _ v _ _ :: _,_,_,_) => v | _ => input end.
Definition p := 31%nat.
Definition k := address_of (SelectCrossEdge.addr B) (S p).
Definition site := mkCallSite (TAtom "entry") CVoid (fn_name sink) [] [] JRetVoid.
Definition child := invoke out [] promoted u k.
Definition sent := call_machine child.
Definition w := mw.
Definition local_bytes := Footprint (fun x => 131216 <= x < 131328) (fun _ _ => False).
Definition total := SelectRuntime.capture (fun x => 131216 <= x < 131408) (fun _ _ => False) (fun _ => False) child (plain (fun _ => True)).
Definition frame := Context input (BufferedOrigin.lent origin) k [131216] local_bytes (plain (fun _ => True))
  (fun _ => true) (fun _ => 0) (args_of sink).
Definition snapshot_id := Oid 81920 O.
Definition snapshot_region := mkRegion snapshot_id 81936 Heap Live.
Lemma only_snapshot b r : object_region b (m_regions promoted) = Some r -> b = snapshot_id /\ r = snapshot_region.
Proof.
  change (object_region b [snapshot_region] = Some r -> b = snapshot_id /\ r = snapshot_region).
  cbn [object_region snapshot_region r_id]. destruct (oid_eqb snapshot_id b) eqn:E; [apply oid_eqb_eq in E; unfold snapshot_region; intuition congruence|discriminate].
Qed.
Lemma canon : canonical_memory promoted.
Proof.
  unfold promoted,SelectVariadicStep.promoted. apply snapshot_bound. intro x. cbn [allocated m_bytes].
  destruct (_ && _)%bool; change (0 <= 0 < 256); lia.
Qed.
Lemma snapshot_heap : private_heap input (plain (fun _ => True)) promoted (fun _ => true) (fun _ => 0) sent.
Proof.
  intros t Map Change. apply heap_on_all. eapply heap_outside; [|exact Map|].
  - constructor.
    + intros b r Found. destruct (only_snapshot _ _ Found) as [-> ->]. constructor.
      all: vm_compute.
      all: clear; easy.
    + intros b r d other A B Ne. destruct (only_snapshot _ _ A),(only_snapshot _ _ B). congruence.
    + intros b r Found x Range. destruct (only_snapshot _ _ Found) as [-> ->]. split; [|apply canon].
      assert (All : forallb (fun y => (bytes sent y =? m_bytes promoted y))
        (SelectCrossCut.region 81920 16) = true) by (vm_compute;reflexivity).
      apply forallb_forall with (x:=x) in All; [|apply SelectCrossCut.within;exact Range].
      rewrite Z.eqb_eq in All. tauto.
    + intros b r Found x Range. vm_compute; reflexivity.
    + intros b r Found. destruct (only_snapshot _ _ Found) as [-> ->]. clear; vm_compute;easy.
    + intros b r Found x [Bad _]. contradiction.
    + intros b r Found a Pos. destruct (only_snapshot _ _ Found) as [-> ->]. change (81920 <= a /\ a + 8 <= 81936 /\ a mod 8 = 0) in Pos. assert (a=81920 \/ a=81928) by (pose proof (Z.div_mod a 8 ltac:(lia)); lia). destruct H as [->| ->]; vm_compute;reflexivity.
    + intros b r Found. destruct (only_snapshot _ _ Found) as [-> ->]. reflexivity.
    + intros b r Found a Pos. destruct (only_snapshot _ _ Found) as [-> ->]. change (81920 <= a /\ a + 8 <= 81936 /\ a mod 8 = 0) in Pos. assert (a=81920 \/ a=81928) by (pose proof (Z.div_mod a 8 ltac:(lia)); lia). destruct H as [->| ->]; vm_compute;reflexivity.
  - intros x Inside. apply Change. intro Range. apply Inside. intros b r Found.
    destruct (only_snapshot _ _ Found) as [-> ->]. split; [|intros [Bad _]; contradiction].
    change (98304 <= x < 131320 \/ 144 <= x < 152 \/ 256 <= x < 768) in Range. change (x < 81904 \/ 81936 <= x). lia.
Qed.
Lemma snapshot_apart v : SelectRuntime.separated local_bytes (kept frame) promoted (arrays frame) v.
Proof.
  apply PlainHandles.plain_separated.
  intros x X b obj _ Found. destruct (only_snapshot _ _ Found) as [-> ->].
  split; [|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction].
  change (131216 <= x < 131328) in X. right. change (81936 <= x). lia.
Qed.
Lemma retained_image :
  SelectContext.retained w input promoted sent (kept frame) (readonly frame) (arrays frame).
Proof.
  constructor.
  - right;reflexivity.
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros g Bad. contradiction.
  - exact snapshot_heap.
  - intros n g flag. discriminate.
  - intros x P b obj _ Found. destruct (only_snapshot _ _ Found) as [-> ->].
    split; [|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction].
    change (x < 81904 \/ 81936 <= x). destruct P as [R|Meta|Frame|n g flag Entry R|g Bad|u d r a lw C D G P Bad].
    + change (98304 <= x < 131328 \/ 128 <= x < 152 \/ 256 <= x < 768) in R. lia.
    + pose proof (meta _ Meta). lia.
    + destruct Frame as (p & o & _ & High & [[Range|(i & [Lo _] & Range)]|(q & Aux & Range)]);
        change (131328 <= p) in High; try lia.
      pose proof (storage_floor _ 131328 p o q 131328 (Z.le_refl _) ltac:(lia) Aux). lia.
    + discriminate.
    + contradiction.
    + contradiction.
  - apply PlainHandles.plain_shadow. split; [intros lw b flag|split; intros lw n]; intros (d & r & a & _ & _ & _ & Bad & _); contradiction.
  - intros x X. pose proof (meta _ X) as Range.
    assert (All : forallb (fun y => (bytes sent y =? bytes input y))
      (SelectCrossCut.region 2560 16 ++ SelectCrossCut.region 4080 136 ++
       flat_map (fun row => SelectCrossCut.region (snd (fst row)) 8 ++ SelectCrossCut.region (snd row) 44)%list origins) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=x) in All.
    + rewrite Z.eqb_eq in All. split;
        [exact All|reflexivity].
    + rewrite !in_app_iff. destruct X as [Free|[(o & info & (key & E) & R)|[(n & lo & Found & R)|(? & BadOpaque & _)]]]; try contradiction.
      * left. apply SelectCrossCut.within. exact Free.
      * right; right. apply in_flat_map. exists (key,o,info). split; [exact E|]. apply in_app_iff. destruct R; [left|right]; apply SelectCrossCut.within; cbn; lia.
      * right; left. pose proof (pin _ _ Found). unfold function_bytes in R. apply SelectCrossCut.within; cbn; lia.
Qed.
Lemma pushed : entered frame w child.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; reflexivity|].
  split; [reflexivity|]. split; [right; intros i Bad;contradiction|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; easy|].
  split; [exact retained_image|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split; [intros p cap Bad; contradiction|].
  split; [apply snapshot_apart|]. split; [apply canon|].
  split; [intros b r Found; destruct (only_snapshot _ _ Found) as [-> ->];vm_compute;easy|]. split; [intros b r Found; destruct (only_snapshot _ _ Found) as [-> ->];discriminate|].
  split; [constructor|]. intro n. exact I.
Qed.
Lemma one_row : rows w dst input sent (top sent).
Proof.
  assert (Plan : exists pl rc, lower_function (module_symbols dst) narrow = Some pl /\
    allocated_context (module_symbols dst) narrow pl = Some rc /\
    frame_link rc body = 131216 /\ at_slot body (SelectRep.depth rc) = 131216).
  { eexists. eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. repeat split. }
  destruct Plan as (pl & rc & Lower & Ctx & Link & Floor).
  replace (top sent) with (frame_link rc body) by (rewrite Link; vm_compute; reflexivity).
  refine (local w dst input sent narrow pl rc body (or_introl eq_refl) Lower Ctx _ _ _ _ _).
  - rewrite Link. discriminate.
  - rewrite Link. vm_compute in Lower. injection Lower as Eq; subst pl.
    split; [vm_compute;discriminate|]. split; [reflexivity|]. split; [eexists;do 4 right;left;reflexivity|].
    split; [intros;reflexivity|repeat split].
  - rewrite Floor. clear. vm_compute; discriminate.
  - clear. vm_compute; discriminate.
  - rewrite Link. replace (word_at sent 131216) with (top input) by (vm_compute; reflexivity). constructor.
Qed.
Lemma older : linked_frame input (saved_origin input) 131336 16543.
Proof. apply current. vm_compute; discriminate. Qed.
Lemma survived : surviving input sent.
Proof.
  intros ptr o Link. assert (Only : ptr = 131336 /\ o = 16543).
  { induction Link as [NZ|ptr o Path [-> _] NZ]; [split|exfalso;apply NZ]; vm_compute;reflexivity. }
  destruct Only as [-> ->]. split; [reflexivity|]. split; [reflexivity|].
  intros q (ix & (_ & _ & I) & _). change (1 <= ix < 1) in I. lia.
Qed.
Lemma registered2 : registered_at w Pair.input child frame total.
Proof.
  split.
  - split.
    + intros x X. change (131216 <= x < 131408) in X. split; [exact X|].
      change (~ (98304 <= x < 131216 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
    + split; [intros p cap Bad;contradiction|]. split; [intros x X n g flag;discriminate|].
      split; [intros p cap Bad;contradiction|]. split; [|split;intros b Bad;contradiction].
      apply PlainHandles.plain_separated.
      intros x X b obj _ Found. destruct (only_snapshot _ _ Found) as [-> ->].
      split; [|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction].
      change (131216 <= x < 131408) in X. right. change (81936 <= x). lia.
  - split.
    + intro x. change (131216 <= x < 131408 <-> 131328 <= x < 131408 \/
        (131216 <= x < 131328 /\ ~ (98304 <= x < 131216 \/ 128 <= x < 152 \/ 256 <= x < 768))). lia.
    + split; [intros x cap; change (False <-> False \/ False);tauto|].
      split; [intros b;change (False <-> False \/ False);tauto|split; intros; reflexivity].
Qed.
Lemma both ptr o : frame_chain sent (top sent) (word_at sent (top sent+8)) ptr o ->
  (ptr = 131216 /\ o = 8321) \/ (ptr = 131336 /\ o = 16543).
Proof.
  induction 1 as [NZ|ptr o Path [[-> _]|[-> _]] NZ]; [left;split|right;split|exfalso;apply NZ];vm_compute;reflexivity.
Qed.
Lemma caller_link : SelectInv.callers_linked w input sent sent.
Proof.
  intros ptr o Path. destruct (both _ _ Path) as [[-> ->]|[-> ->]];clear Path.
  - split;[vm_compute;congruence|]. split;[right;vm_compute;congruence|]. split;[eexists;do 4 right;left;reflexivity|].
    split;[left;vm_compute;congruence|intros;left;vm_compute;congruence].
  - split;[vm_compute;congruence|]. split;[right;vm_compute;congruence|]. split;[eexists;left;reflexivity|].
    split;[right;exact older|intros Bad;exfalso;apply Bad;reflexivity].
Qed.
Lemma scan : context_slots w input (kept frame) promoted sent 131216.
Proof.
  split.
  - split;[exists [131216;131336]; vm_compute;easy|].
    intros ptr o Path. destruct (both _ _ Path) as [[-> ->]|[-> ->]];clear Path.
    all: split;[lia|];split;[reflexivity|];split;[reflexivity|];split.
    all: try (unfold frame_apart_at,cc_at; change (tls input) with 128; split; [split;[right;lia|intros;lia]|];
      intros ix I; first [change (0 <= ix < 2) in I|change (0 <= ix < 1) in I];split;[right;lia|intros;lia]).
    all: split;[discriminate|];split;[reflexivity|];split;[eexists;first [left;reflexivity|do 4 right;left;reflexivity]|];vm_compute;repeat split;intros;easy.
  - split;[|split];intros ptr o Path;destruct (both _ _ Path) as [[-> ->]|[-> ->]];clear Path.
    + intros ix I. change (0 <= ix < 2) in I. assert (ix = 0 \/ ix = 1) by lia. destruct H as [->| ->];right;left;exists snapshot_id,snapshot_region;vm_compute;repeat split.
    + intros ix I. change (0 <= ix < 1) in I. assert (ix=0) by lia. subst ix. right;right;left;exists (fn_name narrow);reflexivity.
    + split;[vm_compute;congruence|]. intros ix (_ & _ & I). change (2 <= ix < 2) in I;lia.
    + split;[vm_compute;congruence|]. intros ix (_ & _ & I). change (1 <= ix < 1) in I;lia.
    + intros ix (_ & _ & I). change (2 <= ix < 2) in I;lia.
    + intros ix (_ & _ & I). change (1 <= ix < 1) in I;lia.
Qed.
Definition name0 := entry_symbol (Plan.SigNumber 1) "sink".
Definition receipt := receives link B A w total frame child k site [] promoted.
Lemma actual_origin : BufferedEvent.buffered_call files locate units0 V link j p u i 182 saved_bytes origin mode total child receipt.
Proof.
  refine (BufferedEvent.public files locate units0 V link j p u i 182 saved_bytes origin mode site out [] promoted frame Pair.input total name0 eq_refl _ _ _).
  - split; [discriminate|]. split; [reflexivity|]. split.
    + exists 153%nat. split; [apply ImageFold.member;vm_compute;reflexivity|]. split; [apply ImageFold.member;vm_compute;reflexivity|reflexivity].
    + split; [apply ImageFold.member;vm_compute;reflexivity|]. exists (impl_symbol 1 "sink"). split; [apply ImageFold.member;vm_compute;reflexivity|reflexivity].
  - split; [reflexivity|]. split.
    { split; [exists narrow; eexists; exists CVoid,[];split; [now left|split; [now left|right;now left]]|].
      repeat split. intros lk align items [Bad|[]]. discriminate. }
    do 3 (split; [reflexivity|]). split; [exists 1; repeat split|].
    split; [reflexivity|]. split; [vm_compute;lia|]. split; [vm_compute;reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute;easy|].
    split; [|split;[exact pushed|split;[|exact registered2]]].
    + split; [exact caller_link|]. split; [intros x cap Bad; contradiction|].
      split; [intros x X;exact X|exact scan].
    + split; [|split; [intros n a b Bad|intros n a h b Bad]; discriminate]. split; [vm_compute;reflexivity|]. split; [exact RelayFirst.packet_ready|].
      split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute;easy|].
      split; [exact survived|]. split; [exact one_row|]. intros x X;reflexivity.
  - repeat split;reflexivity.
Qed.
Definition log2 := into j p u i 182 :: log1.
Definition stack2 := (Suspend j (S p) saved_bytes origin receipt,mode) :: stack1.
Theorem pushed_twice : explains_extended files locate units0 no_reloc V link i first log2 stack2 i i total child BufferedOrigin.ordinary.
Proof.
  eapply ImageExtended.buffered_call;[exact RelayFirst.pushed|exact actual_origin|].
  cbn [ImageExtended.child_account]. rewrite (ImageExtended.flat_specialization files V link first RelayFirst.no_locals). split.
  - apply room_of_requirements with (D:=total). apply flat_locals;[reflexivity|].
    intros g [Eq|[Eq|[]]];injection Eq as <-;reflexivity.
  - intros z n g flag w0 _ _ Row. discriminate.
Qed.

Lemma replayed log z q v : calls = Some (log,z,q,v) -> reaches files locate no_reloc i first log z q v.
Proof. unfold calls,run. apply MachineReplay.sound. apply begin_at. reflexivity. Qed.

(** The two call records come from one replay of the compiled files.
    The heap still contains the full argument when the sink starts. *)
Example actual : validated src /\ validated dst /\ compiles_to_amd64 src a /\ compiles_to_amd64 dst b /\
  exists v, reaches files locate no_reloc i first log2 i 182 v /\ word_at v 81920 = wide.
Proof.
  split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
  split;[apply MachineReplay.compiled;vm_compute;discriminate || reflexivity|].
  split;[apply MachineReplay.compiled;vm_compute;discriminate || reflexivity|].
  assert (Seen : match calls with
    | Some ([into z pc _ y q;into t r _ s l],f,n,v) =>
        z = j /\ pc = p /\ y = i /\ q = 182%nat /\ t = i /\ r = Pair.p /\ s = j /\
        l = 60%nat /\ f = i /\ n = 182%nat /\ word_at v 81920 = wide
    | _ => False end) by (vm_compute;repeat split).
  unfold log2,log1,u,Pair.u.
  destruct calls as [[[[[|[z pc v1 y q|] [|[t r v2 s l|] [|e rest]]] f] n] v]|] eqn:E;try contradiction.
  destruct Seen as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & Word).
  exists v. split;[|exact Word].
  exact (replayed _ _ _ _ E).
Qed.
