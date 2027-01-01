(** We replay the private prologue of the single-block fixture to reach the running cut. *)
From Stdlib Require Import String List ZArith Lia Relations Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Runtime Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64File
  Amd64Compiled Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectLayout SelectFragment
  SelectReturn SelectEntry SelectDriver SelectInstall SelectHomes SelectRetained Amd64Labels SelectInv SelectRuntime
  SelectRouting SelectVariadicStep SelectCopy PacketBodyCut OpenLocated SelectStack SelectWindows.
From Backend Require PacketRoot ProviderRoot SelectFamilies SelectMapEntry RootCut RootKind SelectLocalStart
  SelectCall SelectSnapshotLines History Ledger BufferEntry RootEntry.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Module Replay.
Fixpoint walk {rt code} (a : addresses rt code) lines pc v := match lines with
  | [] => Some v
  | (Ins _ _ _ as op)::rest => match file_step a (fun _ => false) pc op v with
    | Some (Go j,u) => walk a rest j u | _ => None end
  | Label (LSym _)::rest => walk a rest (S pc) v
  | _ => None end.

Lemma finish {rt code} (a : addresses rt code) lines result c ge lo post pc l t u :
  fragment_with BufferEntry.owned result a c ge lo post lines pc l t -> walk a lines pc t = Some u ->
  (forall dst here v, post dst here v -> dst = None) -> exists here, post None here u.
Proof.
  revert pc l t. induction lines as [|op rest IH]; intros pc l t Run Steps Straight.
  - injection Steps as <-. now exists l.
  - destruct op as [[|sym]| |op suf args|]; try contradiction; [eapply IH;eassumption|].
    destruct Run as [_ Run]. specialize (Run (fun _ => false)). cbn [walk] in Steps.
    destruct (file_step a _ _ _ _) as [[[j|why] v]|]; try discriminate.
    destruct Run as (here & _ & [[_ More]|(dst & _ & End)]); [eapply IH;eassumption|discriminate (Straight _ _ _ End)].
Qed.

Definition checked os md x b im pc last := let f := fn x in let pl := lowered x in let rc := context x in
  In x (items md) /\ action x = Entry /\ start os x = pc /\ fn_blocks f = [b] /\ b_phis b = [] /\
  item_start os md last /\ (pc + List.length (emitted x) + 1)%nat = last /\ pl_return pl = Registers /\
  has_private_entry (entry_plan f pl) = false /\ 0 <= depth rc /\ fits_signed S32 (depth rc) = true /\
  0 <= stack_words (private_body f) /\ free_homes rc (allocated_placement f pl rc) = true /\
  body_image f pl rc = Some im /\ saved_image rc im = true /\ origin_image f rc im = true /\
  parameters im (allocated_placement f pl rc) (body_sources f) (incoming_registers pl) = true /\
  SelectMapEntry.check_entry_slots rc pl im (body_sources f) = true.

Definition instance os md x b im pc last :=
  forall E w rt (a : addresses rt (output_lines os)) (mode : routing a) ge c base t u resume (test : PacketRoot.adapter c = true),
  let f := fn x in let g := private_body f in let pl := lowered x in let xs := call_arguments c in let m := call_memory c in
  let ys := firstn (List.length (fn_params f)) xs ++ [hidden m xs base] in let mem := promoted m xs base in
  let inner := mkFunctionCall (impl_symbol (pl_sig pl) (name_text (fn_name f))) g ys mem t in
  let st := seed rt inner im (lo_place (layout_of md) f) (body_sources f) (bindings g ys) in
  let l := entry_state f st b [] mem (-1) in
  let next := at_inst f st (SelectLocalStart.pending f) [] (b_label b) (b_insts b) (b_jump b) mem (-2) in
  let inv := RootCut.at_root E w md os a ge (o:=c) (RootKind.Adapter inner test) false (RootKind.support w md os a mode) [] in
  call_function c = f -> ImageOrigin.facts w md c -> returns_outside a c -> RootKind.support w md os a mode c ->
  (exists p, label_pc (output_lines os) (call_label c) = Some p) -> program_ok md ge -> origin_links w rt ->
  (xs = [] -> base = 0) -> (xs <> [] -> fresh m (packet_request xs) base) ->
  (xs <> [] -> base + req_extent (packet_request xs) <= 2^48) -> open_reached E md ge c l ->
  Forall2 (fun p z => word_at_class (fst p) z = Some z) (fn_params g) ys ->
  loaded (lo_place (layout_of md) f) (bindings g ys) st -> SelectCall.packet g ys t ->
  (forall i, In (LocStack i) (inputs g) -> 0 <= i) -> ProviderRoot.root c inner ->
  resume_at a c t resume -> line_at a (address_of a resume) = Some resume -> PacketRoot.backed c t -> stack t mod 16 = 8 ->
  body_resident w md c l t -> callers_linked w (call_machine c) t t -> History.paid w m mem -> Ledger.account w m mem ->
  (forall res, Abi.adapter_return (fn_ret f) = Some res -> forall j,
    (resume <= j < resume + List.length (SelectSnapshotLines.finish (call_label c) res (PacketRoot.drop f)))%nat -> cuts os md j = false) ->
  inv l pc t /\ (walk a (emitted x) pc t = Some u -> inv next last u /\ open_reached E md ge c next /\ Ledger.account w m mem).

Theorem specialize_entry os md x b im pc last : force_pieces (module_code_allocated md) = Some os ->
  checked os md x b im pc last -> instance os md x b im pc last.
Proof.
  intros Built (X & Act & <- & Blocks & Phis & Last & <- & Ret & Public & Pos & Fits & Words & Free & Run & Saves & Origin & Params & Test)
    E w rt a mode ge c base t u resume test f g pl xs m ys mem inner st l next inv Fn Facts Out Sites Label Program Origins
    Empty Fresh End Path Canon Load Args Nonneg Root Resume Addr Back Align Residents Links Paid Account Tail.
  pose proof (ImageOrigin.initial _ _ _ Facts) as Ready. unfold ImageOrigin.source in Ready. rewrite (proj1 Resume) in Ready.
  pose proof (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & No & _). rewrite Fn in No.
  destruct (item_facts _ _ X) as (At & Plain & Plan & Ctx & _).
  destruct (emitted_listing md os _ _ Built At Plain) as (p & r & P & C & List). rewrite Plan in P. injection P as <-.
  rewrite Ctx in C. injection C as <-.
  pose proof (linked_tail _ _ _ a _ _ _ Built (nth_error_In _ _ At) Plain Plan Ctx) as Names.
  pose proof (@SelectFamilies.origin_address md os rt a Built x "c"%string X (or_introl eq_refl)) as Symbol.
  unfold emitted in Last |- *. rewrite Act,Public in Last |- *.
  pose proof (RootEntry.entry E w md os rt a false (RootKind.support w md os a mode) ge c x b [] im base t resume (fun _ _ _ _ _ => False) test [] (b_insts b) eq_refl eq_refl) as Entry.
  rewrite Fn in Entry. cbv zeta in Entry. unfold shim in Entry. unfold f in Entry. rewrite Public in Entry. cbn [List.length] in Entry. rewrite Nat.add_0_r in Entry. unfold f in *. destruct (Entry Ready Facts Out Sites Label Program Built X eq_refl Act Plan Ctx List Blocks Phis Last Ret
    Pos Fits Words Names Free Run Saves Origin Origins Symbol Params Test
    ltac:(unfold SelectInvoke.no_local_objects; now rewrite No) ltac:(contradiction) Empty Fresh End Path Canon Load Args Nonneg Root Resume Addr Back
    Align Residents Links Paid Account Tail) as [Start Segment].
  specialize (Segment Original t eq_refl ltac:(repeat split; reflexivity)).
  split; [exact Start|]. intro Steps. destruct (finish _ _ _ _ _ _ _ _ _ _ _ Segment Steps (fun _ _ _ H => proj1 H)) as (here & _ & _ & _ & Good). exact Good.
Qed.
End Replay.
Include Replay.
From Backend Require Import RootFixture RootLast.
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Maps Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled Amd64AuditCompiler
  Located LocatedAllocation SelectDriver SelectStack SelectReturn SelectInv SelectLiveness PacketBodyCut
  SelectFootprint SelectRouting Amd64Published Amd64Step SelectFragment OpenLocated Amd64NativeHeap SelectRetained SelectHeap.
From Backend Require SelectMap.
Import ListNotations.
Local Open Scope Z_scope.
Definition idx := Oid 4096 O.
Definition K := plain (fun i => i = idx).
Definition ro := fun _ : oid => true.
Definition zero := fun _ : oid => 0.

Lemma live_heap : private_heap s K t ro zero b.
Proof.
  intros q Map Change.
  assert (Bytes : forall x, 4080 <= x < 4112 -> bytes q x = bytes b x).
  { intros x X. apply Change. change (~ (98304 <= x < 132424 \/ 144 <= x < 152 \/ 256 <= x < 768)). lia. }
  constructor.
  - intros i r Hi F. change (i = idx) in Hi. subst i. change (Some (mkRegion idx 4112 Heap Live) = Some r) in F. injection F as <-.
    refine (header_unchanged b q 4096 _ _ Map (fun x X => Bytes x ltac:(lia)) _).
    clear. constructor. all: vm_compute. all: easy.
  - intros i r j r' -> -> _ _ Bad. contradiction.
  - intros i r Hi F x X. change (i = idx) in Hi. subst i. destruct (one_region _ _ F) as [_ [End _]]. rewrite End in X. change (4096 <= x < 4112) in X.
    rewrite Bytes by lia. assert (Test : forallb (fun k => (bytes b k =? m_bytes t k) && (0 <=? m_bytes t k) && (m_bytes t k <? 256)) (span 4096 16) = true) by (vm_compute;reflexivity).
    rewrite forallb_forall in Test. specialize (Test x ltac:(apply inside;lia)). rewrite !andb_true_iff,Z.eqb_eq,Z.leb_le,Z.ltb_lt in Test. tauto.
  - intros i r _ _ x _. rewrite Map. vm_compute;reflexivity.
  - intros i r Hi _. change (i = idx) in Hi. subst i. split.
    + unfold accessible. rewrite Map. vm_compute;reflexivity.
    + unfold Amd64Aux.aux_address. erewrite read_at_agree with (b':=bytes b); [vm_compute;reflexivity|]. intros i I. apply Bytes. change (0 <= i < 8) in I. change (4080 <= 4088+i < 4112). lia.
  - intros i r _ _ x [Bad _]. contradiction.
  - intros i r Hi F a [A [B C]]. change (i = idx) in Hi. subst i. destruct (one_region _ _ F) as [_ [End _]]. rewrite End in B. change (4096 <= a) in A.
    pose proof (Z.div_mod a 8 ltac:(lia)). assert (H0 : a = 4096 \/ a = 4104) by lia. destruct H0 as [-> | ->];split;vm_compute;reflexivity.
  - intros i r _ F _. now rewrite (proj1 (proj2 (one_region _ _ F))).
  - intros i a p _ (r & _ & _ & Bad & _). contradiction.
  - intros k i Bad. contradiction.
  - intros k i h j Bad. contradiction.
  - intros x (k & i & Bad & _). contradiction.
Qed.

Lemma protected : protected_apart W0 s K t zero b.
Proof.
  intros x H i r Hi F. change (i = idx) in Hi. subst i. split; [|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)];contradiction].
  rewrite (proj1 (proj2 (one_region _ _ F))). change (x < 4080 \/ 4112 <= x).
  destruct H as [Res|Meta|[p [o [Link _]]]|n g flag Bad|g Bad|u j obj a lw _ _ _ _ Bad];try contradiction;try discriminate.
  - change (98304 <= x < 132432 \/ 128 <= x < 152 \/ 256 <= x < 768) in Res. lia.
  - apply metadata_in in Meta. unfold meta in Meta. apply in_flat_map in Meta as (p & P & X). apply in_map_iff in X as (k & <- & I).
    rewrite in_seq in I. destruct P as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]];lia.
  - exfalso. change (frame_chain s 0 0 p o) in Link. induction Link; [contradiction|assumption].
Qed.
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Maps Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled Amd64AuditCompiler
  Located LocatedAllocation SelectDriver SelectStack SelectReturn SelectInv SelectLiveness PacketBodyCut
  SelectFootprint SelectRouting Amd64Published Amd64Step SelectFragment OpenLocated Amd64NativeHeap SelectRetained SelectHeap.
From Backend Require SelectCall SelectHomes.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require SelectForwardWindow SelectPacket ProviderRoot SelectVariadicStep PlainHandles.
Import RootFixture RootLast.
Definition head0 := hd (mkBlock (TAtom ""%string) [] [] (JRet (Const 0))) (fn_blocks take).
Lemma hold : retained_on W0 md c entered b K ro zero.
Proof.
  constructor.
  - intros i r H. destruct (one_region _ _ H) as [-> [End _]]. split; [reflexivity|]. split; [exact End|vm_compute;reflexivity].
  - repeat split;try constructor;intros x Bad;contradiction.
  - intros x Bad;contradiction.
  - exact live_heap.
  - intros n g flag Bad. discriminate.
  - exact protected.
  - apply PlainHandles.plain_shadow. split; [intros lw i flag|split; intros lw n];
      intros (d & r & a & _ & _ & _ & Bad & _);contradiction.
  - exact (proj1 unchanged).
  - constructor; [intros x Bad|intros p cap Bad|intros x Bad| |intros i Bad|intros i Bad|intros k i Bad];try contradiction.
    intros p o H. exfalso. change (frame_chain s 0 0 p o) in H. induction H; [contradiction|assumption].
  - intros i Bad; contradiction.
Qed.
Lemma roots : incoming_roots W0 md K t ro b (lc_frame entered).
Proof.
  intros n [Bad | [Eq|[]]];[discriminate|]. injection Eq as <-.
  eexists. eexists. exists (mkPtr 4096 (Ro idx)),4096. split; [reflexivity|]. split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
  left. left. split; [exact (RegionRoot t ro idx (mkRegion idx 4112 Heap Live) eq_refl)|]. right. exists idx. now split.
Qed.
Lemma residents : body_resident W0 md c entered b.
Proof.
  exists K,ro,zero. split; [exact hold|]. split; [exact (proj1 (empty_locals W0 md c entered b K ro eq_refl))|].
  split; [exact roots|]. pose proof (SelectForwardWindow.arrival take head0 [] None eq_refl) as No.
  split; [intros p q ptr [Bad _];exact (False_rect _ (No pm p q Bad))|].
  split; [intros p q ptr [Bad _];exact (False_rect _ (No pm p q Bad))|].
  split; [exists [];split;[constructor|vm_compute;reflexivity]|]. split; [|reflexivity].
  assert (T : top_link s b = 0) by (vm_compute;reflexivity).
  unfold SelectMap.mapped_slots. cbv zeta. change (call_machine c) with s. rewrite T.
  split; [intros x _;reflexivity|]. split; [|split];intros p o H;exfalso;induction H;auto;contradiction.
Qed.
From Backend Require Import Amd64AuditWorld.
Lemma sent : SelectCall.packet (call_function inner) ys b.
Proof.
  intros w I n. unfold SelectCall.packet_at,paired in *.
  change (args_of (call_function inner)) with ([(va_snapshot,Pointer (LocReg "c"%string) (LocReg "r8"%string));(TAtom "x"%string,Integer L (LocReg "d"%string))]).
  change (bindings (call_function inner) ys) with ([(va_snapshot,WPtr (mkPtr 4096 (Ro idx)));(TAtom "x"%string,WInt 4294967303)]).
  cbn [lookup]. destruct (name_eqb n va_snapshot).
  - split; [unfold incoming,root_word; rewrite I;vm_compute;reflexivity|].
    exists va_snapshot,(LocReg "c"%string),(mkPtr 4096 (Ro idx)). split; [right;now left|]. repeat split.
  - destruct (name_eqb n (TAtom "x"%string));[cbn [describes];unfold incoming,root_word;rewrite I;vm_compute;reflexivity|exact Logic.I].
Qed.
Lemma load0 : loaded pm (bindings (call_function inner) ys) st.
Proof. intros n k x H;Actual.temps H;vm_compute;intros E;congruence. Qed.
Lemma checked0 : Replay.checked parts md first head0 im 5 15.
Proof.
  split;[vm_compute;left;reflexivity|]. do 4 (split; [vm_compute;reflexivity|]). split; [exists (nth 1 (items md) first);split;[apply nth_In;vm_compute;lia|vm_compute;reflexivity]|].
  vm_compute;repeat split;easy.
Qed.
Definition finish0 := match Replay.walk place (emitted first) 5 b with Some z => z | None => s end.
Lemma steps : Replay.walk place (emitted first) 5 b = Some finish0.
Proof.
  assert (Pass : match Replay.walk place (emitted first) 5 b with Some _ => true | None => false end = true) by (vm_compute;reflexivity).
  unfold finish0. destruct (Replay.walk _ _ _ _);[reflexivity|discriminate].
Qed.
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Maps Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled Amd64AuditCompiler
  Located LocatedAllocation SelectDriver SelectStack SelectReturn SelectInv SelectLiveness PacketBodyCut
  SelectFootprint SelectRouting Amd64Published Amd64Step SelectFragment OpenLocated SelectRetained.
From Backend Require RootCut RootKind Ledger History ProviderRoot SelectVariadicStep.
Import RootFixture RootLast.
Import ListNotations.
Local Open Scope Z_scope.
Lemma reached0 E : open_reached E md ge c entered.
Proof. exists (-1),begin,pre. split; [lia|]. split; [exact start0|]. apply lift_run,rt_step. exact snap. Qed.
Lemma fresh0 : fresh m (SelectVariadicStep.packet_request xs) 4096.
Proof. repeat split;try (vm_compute;easy);intros i r Bad;discriminate. Qed.
Lemma ret0 : forall res, Abi.adapter_return (fn_ret take) = Some res -> forall j,
    (67 <= j < 67 + List.length (SelectSnapshotLines.finish entry_name res (PacketRoot.drop take)))%nat -> cuts parts md j = false.
Proof.
  intros res R j J. vm_compute in R. injection R as <-. change (67 <= j < 77)%nat in J.
  assert (C : forallb (fun k => negb (cuts parts md k)) (seq 67 10) = true) by (vm_compute;reflexivity).
  rewrite forallb_forall in C. exact (proj1 (negb_true_iff _) (C j ltac:(rewrite in_seq;lia))).
Qed.
Lemma built : force_pieces (module_code_allocated md) = Some parts.
Proof. vm_compute;reflexivity. Qed.
Theorem both E : let inv := RootCut.at_root E W0 md parts place ge (o:=c) (RootKind.Adapter inner (proj1 resume)) false
    (RootKind.support W0 md parts place mode) [] in
  inv entered 5%nat b /\ inv (at0 body0 st) 15%nat finish0.
Proof.
  intros inv. destruct unified as [Facts [Out Sites] Label Program _ _ _ _ _ _ _ _ _].
  assert (Root : ProviderRoot.root c inner).
  { split; [reflexivity|]. split;[exact (proj1 (proj2 resume))|]. right. intros i H. exfalso. vm_compute in H. intuition discriminate. }
  assert (Links : callers_linked W0 s b b).
  { intros p o H. exfalso. assert (T : top_link b b = 0) by (vm_compute;reflexivity).
    rewrite T in H. induction H;[contradiction|assumption]. }
  assert (Canon : Forall2 (fun p z => word_at_class (fst p) z = Some z) (fn_params (call_function inner)) ys).
  { do 2 (constructor; [vm_compute;reflexivity|]). constructor. }
  assert (Nonneg : forall i, In (LocStack i) (inputs (call_function inner)) -> 0 <= i) by (clear;intros i H;vm_compute in H;intuition discriminate).
  pose proof (Replay.specialize_entry _ _ _ _ _ _ _ built checked0 E W0 link place mode ge c 4096 b finish0 67%nat (proj1 resume)) as H.
  specialize (H eq_refl Facts Out Sites Label Program (proj2 (proj2 (proj2 (proj2 replayed))))).
  specialize (H ltac:(discriminate) (fun _ => fresh0) ltac:(clear;intro;vm_compute;easy)).
  assert (Fn : fn first = take) by reflexivity.
  cbv zeta in H. rewrite Fn in H. change (call_arguments c) with xs in H. change (call_memory c) with m in H.
  rewrite <- (same_call b) in H.
  specialize (H (reached0 E)).
  specialize (H Canon load0 sent Nonneg Root resume).
  specialize (H ltac:(vm_compute;reflexivity) private_map ltac:(vm_compute;reflexivity)).
  specialize (H residents Links paid0 budget ret0).
  exact (conj (proj1 H) (proj1 (proj2 H steps))).
Qed.
