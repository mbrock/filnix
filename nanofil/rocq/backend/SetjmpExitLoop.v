(** SetjmpExit.v uses two promises of the runtime. One is [chain_law] from
    SetjmpSites.v. The other is [search_law], which says what bytes the
    runtime reads when it looks for a buffer. In this file we check that one
    runtime can meet both together with the contract, and that the second
    promise is needed.

    We then run the exits of a real compiled function in that runtime. The
    function calls [setjmp] and returns two pointers, so it stores its result
    in the caller's memory. It leaves by an exception or by a normal return.
    A last run aims the exception flag at a hidden cell of the caller. It
    shows what goes wrong without the condition on the caller's space. *)
From Stdlib Require Import List String ZArith Bool Lia Sorting.Sorted.
From Nanofil Require Import Term Syntax Values Memory Semantics Jumps IRNotation.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine SetjmpContract SetjmpLoop SetjmpSites SetjmpSitesLoop.
From Backend Require Amd64Procedure Amd64StaticUsesLines SelectRuntime SelectRep SelectReturn Plan Abi Layout Asm Regs.
From Backend Require Import Amd64SetjmpRestore SetjmpReturn SetjmpExit SetjmpResult.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## A registry that reads the frame's description

    The world [chained] of SetjmpSitesLoop.v looks for its buffers in fixed
    cells. The real runtime first reads the number of hidden cells from the
    frame's description. The world [sighted] also asks for the right
    description, at the address that the small program uses. *)
Definition labelled v := rd v 896 = 1024 /\ read_at S32 (bytes v) 1040 = 5 /\ read_at S32 (bytes v) 1060 = 2 /\ read_at S32 (bytes v) 1064 = 0.
Definition sight v z := walked v z /\ labelled v.
Definition sighted := swap loop_world sight.
(** The world [wary] also wants the byte at 2900 to be zero. No part of the
    contract forbids this strange wish. *)
Definition wary := swap loop_world (fun v z => sight v z /\ bytes v 2900 = 0).

Definition labels v := ((rd v 896 =? 1024) && (read_at S32 (bytes v) 1040 =? 5) && (read_at S32 (bytes v) 1060 =? 2) && (read_at S32 (bytes v) 1064 =? 0))%bool.
Definition sound v := (settled v && labels v && (bytes v 2900 =? 0))%bool.
Lemma sound_same v : sound v = true -> same_at loop_world sight v /\ same_at loop_world (fun v z => sight v z /\ bytes v 2900 = 0) v.
Proof.
  unfold sound,labels. rewrite !andb_true_iff,!Z.eqb_eq. intros [[S L] Zero]. destruct (settled_same v S) as [_ W].
  assert (Lab : labelled v) by (unfold labelled; tauto). split; intro z; rewrite <- (W z); unfold sight; tauto.
Qed.
Definition then_sound (o : option machine) := match o with Some t => sound t | None => true end.
Lemma makes_sound v L m z : makes v L m z -> sound v = true /\ then_sound (back strict remake v) = true.
Proof. intros [v' L' m' z' [i| | |]|]; [destruct i|..]; split; vm_compute; reflexivity. Qed.
Lemma captures_sound v z : captures v z -> sound v = true /\ then_sound (back strict native v) = true.
Proof. intros [i| |]; [destruct i|..]; split; vm_compute; reflexivity. Qed.
Lemma jumps_sound v : jumps v -> sound v = true /\ then_sound (option_map snd (F.helper_resume strict jump v)) = true.
Proof. intros [v' []|]; split; vm_compute; reflexivity. Qed.

(** Every registry that agrees with the small runtime at the machines of the
    program, and that reads only bytes from address 16 on, meets the
    contract. *)
Lemma sound_honest Rg : (forall v, sound v = true -> same_at loop_world Rg v) -> (forall v z, Rg v z -> spotted v z) ->
  (forall v t, (forall x, 16 <= x -> bytes t x = bytes v x) -> forall z, Rg v z -> Rg t z) -> honest (swap loop_world Rg) strict.
Proof.
  intros Same Spot Move. pose proof (fun v z H => spotted_candidate v z (Spot v z H)) as Cand. constructor.
  - exact loop_base.
  - intros f v t No V Call. destruct (helper_bytes f v t No Call) as [_ B].
    destruct (keeps _ _ loop_honest f v t No V Call) as (_ & _ & Draft). split; [|split; [|exact Draft]].
    + intro z. split; apply Move; [intros x X; symmetry; now apply B|exact B].
    + intros z [Z Good]. exact (proj2 (Draft z (conj (Cand v z Z) Good))).
  - intros f v t No V Call z Reg x X. destruct (helper_bytes f v t No Call) as [_ B]. apply B.
    assert (C : candidate v z) by (destruct Reg as [H|[H _]]; [exact (Cand v z H)|exact H]). destruct C as [[_ [_ [Base _]]] _].
    change (buffer_area arena_words z x) in X. unfold buffer_area in X. lia.
  - intros v L m z C _. destruct (makes_sound v L m z C) as [Sv After]. destruct (remade v L m z C) as [[B [S|[S (y & Y & Out)]]]|(t & B & Reply)].
    + left. split; [exact B|now left].
    + left. split; [exact B|right]. split; [exact S|]. exists y. split; [exact (proj2 (Same v Sv y) Y)|exact Out].
    + right. exists t,z. split; [exact B|]. split; [apply same_refl|]. rewrite B in After.
      exact (swap_create _ _ _ _ _ _ _ (Same v Sv) (Same t After) Reply).
  - intros v z C I. destruct (captures_sound v z C) as [Sv After].
    destruct (initial _ _ loop_honest v z C (proj1 (swap_capture_input _ _ _ _ (Same v Sv)) I)) as (t & B & Reply).
    exists t. split; [exact B|]. rewrite B in After. exact (swap_capture _ _ _ _ _ (Same v Sv) (Same t After) Reply).
  - intros v T _. destruct (jumps_sound v T) as [Sv After]. apply swap_transfer; [exact (Same v Sv)| |exact (sent v T)].
    intros k t (_ & _ & Go). apply Same. rewrite Go in After. exact After.
Qed.
Lemma labelled_moves v t : (forall x, 896 <= x < 904 \/ 1040 <= x < 1044 \/ 1060 <= x < 1068 -> bytes t x = bytes v x) -> labelled v -> labelled t.
Proof.
  intros Same (A & B & C & D). unfold labelled.
  replace (rd t 896) with (rd v 896) by (symmetry; apply read_at_agree; intros i I; change (0 <= i < 8) in I; apply Same; lia).
  assert (W : forall a, a = 1040 \/ a = 1060 \/ a = 1064 -> read_at S32 (bytes t) a = read_at S32 (bytes v) a).
  { intros a E. apply read_at_agree. intros i I. change (0 <= i < 4) in I. apply Same. lia. }
  rewrite !W by auto. auto.
Qed.
Lemma sight_moves v t : (forall x, 16 <= x -> bytes t x = bytes v x) -> forall z, sight v z -> sight t z.
Proof.
  intros Same z [W L]. split; [|apply (labelled_moves v); [intros; apply Same; lia|exact L]].
  apply (walked_moves v); [|exact W]. intros x X. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. lia.
Qed.
Theorem sighted_honest : honest sighted strict /\ honest wary strict.
Proof.
  split; apply sound_honest.
  - intros v S. exact (proj1 (sound_same v S)).
  - intros v z [[S _] _]. exact S.
  - exact sight_moves.
  - intros v S. exact (proj2 (sound_same v S)).
  - intros v z [[[S _] _] _]. exact S.
  - intros v t Same z [S Zero]. split; [exact (sight_moves v t Same z S)|now rewrite Same by lia].
Qed.
Theorem sighted_laws : registry_law sighted /\ registry_law wary /\ chain_law sighted 128 16 /\ chain_law wary 128 16.
Proof.
  split; [apply spotted_registry; intros v z [[S _] _]; exact S|]. split; [apply spotted_registry; intros v z [[[S _] _] _]; exact S|].
  destruct chained_lawful as [On Dec].
  assert (Lab : forall v t, only_top 128 v t -> labelled t <-> labelled v).
  { intros v t Only. unfold only_top,top_word in Only. split; apply labelled_moves; intros x X; [symmetry|]; apply Only; lia. }
  split; constructor.
  - intros v z [W _]. exact (On v z W).
  - intros v t z Only Gv Gt Lv Lt. pose proof (Dec v t z Only Gv Gt Lv Lt) as D. change (walked v z <-> walked t z) in D.
    change (sight v z <-> sight t z). unfold sight. rewrite D,(Lab v t Only). reflexivity.
  - intros v z [[W _] _]. exact (On v z W).
  - intros v t z Only Gv Gt Lv Lt. pose proof (Dec v t z Only Gv Gt Lv Lt) as D. change (walked v z <-> walked t z) in D.
    change ((sight v z /\ bytes v 2900 = 0) <-> (sight t z /\ bytes t 2900 = 0)). unfold sight.
    rewrite D,(Lab v t Only),(Only 2900) by (unfold top_word; lia). reflexivity.
Qed.

(** ## The search reads only the named bytes

    We prove [search_law] for the first world. The list of frames comes out
    the same, because the links belong to the set. Each frame then leads to
    the same cells, and each cell to the same buffer. *)
Lemma same_list w v t : (forall x, watched w 128 v x -> bytes t x = bytes v x) -> forall q, on_list v 128 q <-> on_list t 128 q.
Proof.
  intros Same q. unfold on_list. replace (rd t (top_word 128)) with (rd v (top_word 128)).
  2: { symmetry. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. left. unfold inside. lia. }
  apply linked_moves. intros a A. split; apply read_at_agree; intros i I; change (0 <= i < 8) in I; apply Same;
    right; right; left; exists a; (split; [exact A|left; lia]).
Qed.
Lemma labelled_layout v i : labelled v -> rd v (block i+8) = 896 -> layout_ok v (decode v i).
Proof.
  intros (A & B & C & D) O. assert (N : List.length (lowers (decode v i)) = 5%nat /\ site_count (decode v i) = 2)
    by (destruct i; cbn [decode]; try destruct (rd v (buf SetjmpLoop.A + 8) =? 96); split; reflexivity). destruct N as [N K].
  unfold layout_ok,count. rewrite decoded_owner,O,A,N,K. change (1024+16) with 1040. change (1024+36) with 1060. change (1024+40) with 1064.
  rewrite B,C,D. do 6 (split; [lia|]). destruct i; cbn [decode]; try destruct (rd v (buf SetjmpLoop.A + 8) =? 96); vm_compute; tauto.
Qed.
Lemma same_spot v t i : rd t (block i+8) = rd v (block i+8) -> rd t (home i) = rd v (home i) ->
  (rd v (home i) = buf i -> forall a, buf i <= a < buf i + 48 -> bytes t a = bytes v a) -> spot v i = true -> spot t i = true /\ decode t i = decode v i.
Proof.
  intros O H In0 S. unfold spot in *. rewrite !andb_true_iff in S. destruct S as [[[S1 S2] S3] S4]. apply Z.eqb_eq in S2. specialize (In0 S2).
  assert (W : forall a, buf i <= a -> a+8 <= buf i + 48 -> rd t a = rd v a).
  { intros a Lo Hi. apply read_at_agree. intros n N. change (0 <= n < 8) in N. apply In0. lia. }
  assert (D : decode t i = decode v i) by (destruct i; cbn [decode]; try reflexivity; rewrite (W (buf SetjmpLoop.A + 8)) by lia; reflexivity).
  split; [|exact D]. rewrite D,O,H,!andb_true_iff. split; [split; [split; [exact S1|now apply Z.eqb_eq]|]|].
  - rewrite (W (buf i)) by lia. exact S3.
  - unfold holds in *.
    assert (N : addr (ident (decode v i)) = buf i /\ List.length (lowers (decode v i)) = 5%nat)
      by (destruct i; cbn [decode]; try destruct (rd v (buf SetjmpLoop.A + 8) =? 96); split; reflexivity). destruct N as [Ad Len].
    rewrite Ad,Len in *. replace (map (fun n => rd t (buf i + 8 + 8*Z.of_nat n)) (seq 0 5)) with (map (fun n => rd v (buf i + 8 + 8*Z.of_nat n)) (seq 0 5)); [exact S4|].
    apply map_ext_in. intros n N. apply in_seq in N. symmetry. apply W; lia.
Qed.
Theorem sighted_searches : search_law sighted 128.
Proof.
  intros v t _ Same. pose proof (same_list _ _ _ Same) as List.
  assert (Gr : grounded 16 v 128 <-> grounded 16 t 128) by (split; intros G q Q; apply G; now apply List).
  assert (Hd : forall i, on_list v 128 (block i) -> rd t (block i+8) = rd v (block i+8)).
  { intros i L. apply read_at_agree. intros n N. change (0 <= n < 8) in N. apply Same. right. right. left. exists (block i). split; [exact L|left; lia]. }
  assert (Lb : forall i, on_list v 128 (block i) -> rd v (block i+8) = 896 -> labelled v \/ labelled t -> labelled t /\ labelled v).
  { intros i L O Lab.
    assert (Info : rd t 896 = rd v 896).
    { apply read_at_agree. intros n N. change (0 <= n < 8) in N. apply Same. right. right. left. exists (block i). split; [exact L|right; left].
      unfold described_at. change (read_at S64 (bytes v) (block i+8)) with (rd v (block i+8)). rewrite O. left. lia. }
    assert (Base : rd v 896 = 1024) by (destruct Lab as [(E & _)|(E & _)]; congruence).
    assert (B : forall x, 896 <= x < 904 \/ 1040 <= x < 1044 \/ 1060 <= x < 1068 -> bytes t x = bytes v x).
    { intros x X. apply Same. right. right. left. exists (block i). split; [exact L|right; left]. unfold described_at.
      change (read_at S64 (bytes v) (block i+8)) with (rd v (block i+8)). rewrite O. change (read_at S64 (bytes v) 896) with (rd v 896). rewrite Base. lia. }
    destruct Lab as [Lab|Lab]; split; try exact Lab; [apply (labelled_moves v)|apply (labelled_moves t)]; try exact Lab; intros x X; [|symmetry]; now apply B. }
  assert (Hm : forall i, on_list v 128 (block i) -> rd v (block i+8) = 896 -> labelled v -> rd t (home i) = rd v (home i)).
  { intros i L O (A & B & C & _). apply read_at_agree. intros n N. change (0 <= n < 8) in N. apply Same. right. right. left. exists (block i). split; [exact L|right; right].
    exists (3 + offset i / 8). unfold counted. change (read_at S64 (bytes v) (block i+8)) with (rd v (block i+8)). rewrite O. change (read_at S64 (bytes v) 896) with (rd v 896). rewrite A.
    change (1024+16) with 1040. change (1024+36) with 1060. rewrite B,C. unfold home. destruct i; cbn [block offset]; change (0/8) with 0; change (8/8) with 1; lia. }
  assert (Area : forall i z, on_list v 128 (block i) -> rd v (home i) = buf i -> layout_ok v z -> owner z = block i -> slot z = home i -> addr (ident z) = buf i ->
    List.length (lowers z) = 5%nat -> forall a, buf i <= a < buf i + 48 -> bytes t a = bytes v a).
  { intros i z L Hi Lay Ow Sl Ad Len a R. apply Same. right. right. right. left. exists z. split.
    - right. split; [now rewrite Ow|]. split; [exact Lay|]. rewrite Sl,Ad. split; [exact Hi|]. change (rd v (home i) <> 0). rewrite Hi. destruct i; discriminate.
    - change (buffer_area arena_words z a). unfold buffer_area. rewrite Ad,Len. change (copies_at arena_words) with 8. lia. }
  assert (Shape : forall u i, owner (decode u i) = block i /\ slot (decode u i) = home i /\ addr (ident (decode u i)) = buf i /\ List.length (lowers (decode u i)) = 5%nat).
  { intros u i. destruct i; cbn [decode]; try destruct (rd u (buf SetjmpLoop.A + 8) =? 96); repeat split; reflexivity. }
  intro z. change (sight t z <-> sight v z). split.
  - intros [(S & L & G) Lab]. apply spotted_as in S as (i & <- & S). destruct (Shape t i) as (Ow & Sl & Ad & Len). rewrite Ow in L.
    assert (Lv : on_list v 128 (block i)) by now apply List.
    pose proof S as S'. unfold spot in S'. rewrite !andb_true_iff,!Z.eqb_eq in S'. destruct S' as [[[O H] _] _].
    pose proof (Hd i Lv) as Hdi. assert (Ov : rd v (block i+8) = 896) by congruence.
    destruct (Lb i Lv Ov (or_intror Lab)) as [_ Lab']. pose proof (Hm i Lv Ov Lab') as Hmi. assert (Hv : rd v (home i) = buf i) by congruence.
    assert (Lay : layout_ok v (decode t i)).
    { pose proof (labelled_layout v i Lab' Ov) as Q. destruct (Shape v i) as (O1 & S1 & A1 & L1). unfold layout_ok,count,ordinary_cells,cells in *.
      rewrite O1,S1,L1 in Q. rewrite Ow,Sl,Len. replace (site_count (decode t i)) with (site_count (decode v i)); [exact Q|].
      destruct i; cbn [decode]; try destruct (rd v (buf SetjmpLoop.A + 8) =? 96); try destruct (rd t (buf SetjmpLoop.A + 8) =? 96); reflexivity. }
    pose proof (Area i (decode t i) Lv Hv Lay Ow Sl Ad Len) as Bytes.
    destruct (same_spot t v i (eq_sym Hdi) (eq_sym Hmi) ltac:(intros _ a R; symmetry; now apply Bytes) S) as [Sv Dv].
    split; [|exact Lab']. split; [apply spotted_as; exists i; split; [exact Dv|exact Sv]|]. split; [rewrite Ow; exact Lv|now apply Gr].
  - intros [(S & L & G) Lab]. apply spotted_as in S as (i & <- & S). destruct (Shape v i) as (Ow & Sl & Ad & Len). rewrite Ow in L.
    pose proof S as S'. unfold spot in S'. rewrite !andb_true_iff,!Z.eqb_eq in S'. destruct S' as [[[O H] _] _].
    destruct (Lb i L O (or_introl Lab)) as [Lab' _].
    destruct (same_spot v t i (Hd i L) (Hm i L O Lab) ltac:(intros H' a R; exact (Area i (decode v i) L H' (labelled_layout v i Lab O) Ow Sl Ad Len a R)) S) as [St Dt].
    split; [|exact Lab']. split; [apply spotted_as; exists i; split; [exact Dt|exact St]|]. split; [rewrite Ow; now apply List|now apply Gr].
Qed.

(** ## A compiled function in the inner frame

    We compile a function that calls [setjmp] and returns both of its
    pointers. Its caller reserves forty bytes for the result. We put its frame
    record at 2048, where the small program of SetjmpLoop.v has its inner
    frame, and the four buffers stay registered. The caller's space starts at
    2900, above the return address and below the outer frame. *)
Definition both_held := ir_fn{ "export" "both_held"(P %"a", P %"p") -> (RTuple [P;P]) {
  @"start": %"r" : W = (Setjmp SjSetjmp) %"a", #0 => (JRets [Tmp (TAtom "a");Tmp (TAtom "p")]) } }.
Definition held_module := [IFunc both_held].
Definition held_plan := Abi.lower_function (Abi.module_symbols held_module) both_held.
Definition held_context := match held_plan with
  | Some p => Amd64StaticUsesLines.allocated_context (Abi.module_symbols held_module) both_held p | None => None end.
Definition held_words := [Plan.Wf L (Plan.SrcAddr (Tmp (TAtom "a")));Plan.Wf L (Plan.SrcLower (Tmp (TAtom "a")));
  Plan.Wf L (Plan.SrcAddr (Tmp (TAtom "p")));Plan.Wf L (Plan.SrcLower (Tmp (TAtom "p")))].
Example held_shape : option_map (fun p => (Plan.pl_return p,Plan.pl_sites p,map Plan.pb_jump (Plan.pl_blocks p))) held_plan =
    Some (Plan.Buffer 4,[TAtom "r"],[Plan.PReturnBuffer held_words]) /\
  option_map (fun rc => (Layout.slot (Regs.rc_cx rc) Plan.KThread,Layout.slot (Regs.rc_cx rc) Plan.KRetbuf,Layout.cx_base (Regs.rc_cx rc),
    Layout.cx_size (Regs.rc_cx rc),Regs.rc_framed rc,Regs.rc_saves rc)) held_context = Some (Some 32,Some 48,104,112,true,[]).
Proof. split; vm_compute; reflexivity. Qed.

(** The machine [came_in] is the entry, and [going b] is the exit when the
    caller's space lies at b. *)
Definition entry_regs r := match r with RSP => 2160 | RDI => 128 | RBP => 3200 | _ => 0 end.
Definition came_in := mkMachine entry_regs (fun _ => false) (bytes (scatter blank [(128,96);(144,3072);(2160,5000)])) (fun _ => true).
Definition exit_regs r := match r with RBP => 2152 | RSP => 2040 | _ => 0 end.
Definition going b := mkMachine exit_regs (fun _ => false) (bytes (scatter full [(2120,128);(2104,b);(2152,3200);(2160,5000)])) (fun _ => true).

Lemma going_list u : rd u 144 = 2048 -> rd u 2048 = 3072 -> rd u 3072 = 0 -> forall q, on_list u 128 q <-> q = 2048 \/ q = 3072.
Proof.
  intros Top Mid End q. unfold on_list. change (top_word 128) with 144. rewrite Top,(linked_head u 2048) by lia. rewrite Mid,(linked_head u 3072) by lia. rewrite End.
  split; [intros [E|[E|N]]; [now left|now right|now apply nowhere in N]|tauto].
Qed.
Lemma held_exit rc b : held_context = Some rc -> b = 2900 \/ b = home A -> at_exit rc came_in (going b) /\
  Regs.rc_framed rc = true /\ Regs.rc_saves rc = [] /\ returns_at rc came_in (going b) b /\ SelectRep.frame_link rc came_in = 2048.
Proof.
  intros Is Where. pose proof (proj2 held_shape) as Shape. rewrite Is in Shape. cbn [option_map] in Shape. injection Shape as Th Rb Ba Sz Fr Sa.
  assert (Lk : SelectRep.frame_link rc came_in = 2048) by (unfold SelectRep.frame_link; rewrite Ba; reflexivity).
  assert (Dp : SelectRep.depth rc = 112) by exact Sz.
  split; [|split; [exact Fr|split; [exact Sa|split; [|exact Lk]]]].
  2: { exists 48. split; [exact Rb|]. rewrite Dp. split; [lia|]. destruct Where as [->| ->]; vm_compute; reflexivity. }
  constructor.
  - destruct Where as [->| ->]; reflexivity.
  - exists 32. split; [exact Th|]. rewrite Dp. split; [lia|]. destruct Where as [->| ->]; vm_compute; reflexivity.
  - rewrite Ba,Dp. lia.
  - rewrite Lk. destruct Where as [->| ->]; vm_compute; reflexivity.
  - rewrite Lk. destruct Where as [->| ->]; vm_compute; reflexivity.
  - destruct Where as [->| ->]; split; vm_compute; reflexivity.
  - constructor; rewrite ?Dp; change (SelectRep.stack came_in) with 2160; change (SelectRep.tls came_in) with 128; try lia.
    + vm_compute. discriminate.
    + vm_compute. discriminate.
    + left. vm_compute. discriminate.
    + reflexivity.
    + intros p _. unfold Amd64Step.accessible. apply all_mapped_spec. destruct Where as [->| ->]; reflexivity.
    + rewrite Sa. intros r d [].
    + intros _. rewrite Ba. split; [lia|]. exists 32. split; [exact Th|lia].
  - intros q Q. replace (SelectRep.top_link came_in came_in) with 3072 in Q by (vm_compute; reflexivity). apply linked_head in Q; [|discriminate].
    destruct Q as [->|Q]; [vm_compute; split; [discriminate|right; discriminate]|].
    replace (rd (going b) 3072) with 0 in Q by (destruct Where as [->| ->]; vm_compute; reflexivity). contradiction (nowhere _ _ Q).
Qed.
Lemma going_sound b : b = 2900 \/ b = home A -> sound (going b) = true /\ forall i, spot (going b) i = true /\ decode (going b) i = dst i.
Proof. intros [->| ->]; (split; [vm_compute; reflexivity|intro i; destruct i; split; vm_compute; reflexivity]). Qed.
Lemma going_registered Rg b : b = 2900 \/ b = home A -> same_at loop_world Rg (going b) -> forall z, Rg (going b) z <-> exists i, dst i = z.
Proof.
  intros Where S z. destruct (going_sound b Where) as [So Sp]. apply andb_prop in So as [So _]. apply andb_prop in So as [So _].
  destruct (settled_same _ So) as [S' _]. rewrite (S z),<- (S' z),spotted_as. split; intros (i & E); exists i; destruct (Sp i) as [A D]; [rewrite <- D; tauto|rewrite D; auto].
Qed.
Lemma going_mirrors Rg b : b = 2900 \/ b = home A -> same_at loop_world Rg (going b) ->
  mirrors (swap loop_world Rg) 128 none [row_of C D;row_of A B] (going b).
Proof.
  intros Where S. pose proof (going_registered Rg b Where S) as All. destruct (full_mirrors sight) as [X1 X2 X3 X4 X5 X6 X7].
  { intro z. rewrite <- (spotted_full full (or_introl eq_refl)). destruct (sound_same full ltac:(vm_compute; reflexivity)) as [W _]. destruct (settled_same _ full_settled) as [S' _]. now rewrite (W z),(S' z). }
  assert (Full : forall z, sight full z <-> exists i, dst i = z).
  { intro z. rewrite <- (spotted_full full (or_introl eq_refl)). destruct (sound_same full ltac:(vm_compute; reflexivity)) as [W _]. destruct (settled_same _ full_settled) as [S' _]. now rewrite (W z),(S' z). }
  assert (Eq : preserved (swap loop_world Rg) (going b) (going b)) by (intro; reflexivity).
  constructor; try assumption.
  - intros z [].
  - intros a p d h R I. destruct (X5 a p d h R I) as (z & Z & Q). exists z. split; [exact (proj2 (All z) (proj1 (Full z) Z))|exact Q].
  - intros z Z. exact (X6 z (proj2 (Full z) (proj1 (All z) Z))).
  - intros y z Y Z. exact (X7 y z (proj2 (Full y) (proj1 (All y) Y)) (proj2 (Full z) (proj1 (All z) Z))).
Qed.

(** ## The caller's space at 2900

    The forty bytes from 2900 on meet every condition of [caller_space]. They
    lie between the two frames. The runtime's tables lie elsewhere, and the
    buffers lie far above. *)
Lemma tables_far x : 2900 <= x < 2940 -> ~ SelectRuntime.metadata issuing x.
Proof.
  intros R [Free|[(o & info & (key & Entry) & Range)|Other]]; [change (2048 <= x < 2064) in Free; lia| |firstorder discriminate].
  change (In (key,o,info) SelectRuntime.arena_origins) in Entry.
  destruct Entry as [E|[E|[E|[E|[E|[]]]]]]; injection E as <- <- <-; unfold SelectRuntime.sample_address in *; lia.
Qed.
Record prepared v : Prop := {
  ready_labels : labelled v;
  ready_list : forall q, on_list v 128 q -> q = 2048 \/ q = 3072;
  ready_origin : rd v 2056 = 896 /\ rd v 3080 = 896;
  ready_cells : forall i, rd v (home i) = buf i
}.
Lemma gap_space Rg v (W : Z -> Prop) : (forall v z, Rg v z -> spotted v z) -> prepared v -> (forall x, W x -> 2900 <= x < 2940) ->
  caller_space (swap loop_world Rg) came_in v W.
Proof.
  intros Sub [(A1 & A2 & A3 & A4) List [O1 O2] Cells] In0.
  assert (Org : forall q, on_list v 128 q -> rd v (q+8) = 896) by (intros q Q; destruct (List q Q) as [->| ->]; assumption).
  assert (Cnt : forall q off, on_list v 128 q -> counted v q off = read_at S32 (bytes v) (1024+off)).
  { intros q off Q. unfold counted. change (read_at S64 (bytes v) (q+8)) with (rd v (q+8)). rewrite (Org q Q). change (read_at S64 (bytes v) 896) with (rd v 896). now rewrite A1. }
  change (SelectRep.tls came_in) with 128 in *.
  constructor; change (SelectRep.tls came_in) with 128; change (SelectRep.stack came_in) with 2160.
  - intros x X. specialize (In0 x X). lia.
  - intros x X. specialize (In0 x X). lia.
  - intros x X. exact (tables_far x (In0 x X)).
  - intros x q X Q. specialize (In0 x X). rewrite (Cnt q 16 Q). change (1024+16) with 1040. rewrite A2. destruct (List q Q) as [->| ->]; lia.
  - intros q Q. change (SelectRuntime.listed issuing (rd v (q+8)) (rd v (rd v (q+8)))). rewrite (Org q Q),A1. exists (Some ("f","c")). cbn. tauto.
  - intros x z X Z P. specialize (In0 x X). change (buffer_area arena_words z x) in P. unfold buffer_area in P.
    assert (Far : 131072 <= addr (ident z)); [|lia].
    destruct Z as [Z|(Q & Lay & Word & _)].
    + apply Sub,spotted_as in Z as (i & <- & _). destruct i; cbn [decode]; try destruct (rd v (buf SetjmpLoop.A + 8) =? 96); vm_compute; discriminate.
    + destruct Lay as (_ & N & K & _ & _ & _ & In1). unfold count in N,K. rewrite (Org _ Q),A1 in N,K. change (1024+16) with 1040 in N. change (1024+36) with 1060 in K.
      rewrite A2 in N. rewrite A3 in K. assert (Len : List.length (lowers z) = 5%nat) by lia.
      unfold ordinary_cells,cells in In1. rewrite <- K,Len in In1. change (Z.to_nat 2) with 2%nat in In1. cbn [seq map List.length firstn skipn Nat.sub] in In1.
      assert (At : exists i, slot z = home i).
      { destruct (List _ Q) as [E|E]; rewrite E in In1; destruct In1 as [S|[S|[]]]; [exists C|exists D|exists SetjmpLoop.A|exists SetjmpLoop.B]; rewrite <- S; reflexivity. }
      destruct At as [i S]. rewrite S in Word. change (rd v (home i) = addr (ident z)) in Word. rewrite Cells in Word. rewrite <- Word. destruct i; vm_compute; discriminate.
  - intros x z X Z (n & N & I). specialize (In0 x X). apply Sub,spotted_as in Z as (i & <- & _). unfold inside in I.
    assert (Sn : (snap (decode v i) + 8 <= 2900 \/ 2940 <= snap (decode v i)) /\ List.length (payload (decode v i)) = 1%nat).
    { destruct i; cbn [decode]; try destruct (rd v (buf SetjmpLoop.A + 8) =? 96); (split; [|reflexivity]); first [left; vm_compute; discriminate|right; vm_compute; discriminate]. }
    destruct Sn as [Sn Len]. rewrite Len in N. lia.
Qed.
Lemma going_prepared : prepared (going 2900) /\ prepared (unlinked came_in (going 2900)).
Proof.
  split; constructor.
  - vm_compute. auto.
  - intro q. apply (going_list (going 2900)); vm_compute; reflexivity.
  - split; vm_compute; reflexivity.
  - intros []; vm_compute; reflexivity.
  - vm_compute. auto.
  - intros q Q. right. unfold on_list in Q. replace (rd (unlinked came_in (going 2900)) (top_word 128)) with 3072 in Q by (vm_compute; reflexivity).
    apply linked_head in Q; [|discriminate]. destruct Q as [Q|Q]; [exact Q|].
    replace (rd (unlinked came_in (going 2900)) 3072) with 0 in Q by (vm_compute; reflexivity). contradiction (nowhere _ _ Q).
  - split; vm_compute; reflexivity.
  - intros []; vm_compute; reflexivity.
Qed.

(** ## Both exits run

    The function leaves by an exception, or it returns its two pointers. In
    both cases the outer frame keeps its two buffers, the buffers of the
    function are gone, and control is at the caller's return address. *)
Lemma held_found : exists rc, held_context = Some rc.
Proof. destruct held_context as [rc|] eqn:E; [now exists rc|]. pose proof (proj2 held_shape) as S. rewrite E in S. discriminate. Qed.
Lemma sight_spotted v z : sight v z -> spotted v z.
Proof. intros [[S _] _]. exact S. Qed.
Theorem held_exception rt hs : exists rc t events, held_context = Some rc /\
  Amd64Procedure.run_from rt hs (Regs.rexc_exit_lines rc (Plan.Buffer 4)) 0 None (going 2900) = Some (Amd64Procedure.Returned 5000,t,events) /\
  bytes t 2900 = 1 /\ mirrors sighted 128 none [row_of C D;row_of A B] (going 2900) /\ mirrors sighted 128 none [row_of A B] t.
Proof.
  destruct held_found as [rc Is]. destruct (held_exit rc 2900 Is (or_introl eq_refl)) as (Exit & Fr & Sa & At & Lk).
  destruct (going_sound 2900 (or_introl eq_refl)) as [So _]. pose proof (going_mirrors sight 2900 (or_introl eq_refl) (proj1 (sound_same _ So))) as M.
  destruct (exception_exit sighted 16 none _ (place_of C D) _ rt hs rc (Plan.Buffer 4) came_in (going 2900) 2900 (proj1 (proj2 (proj2 sighted_laws))) ltac:(vm_compute; discriminate)
    Fr Sa Exit (eq_sym Lk) M) as (t & ev & Run & _ & _ & Flag & _ & N).
  { split; [exact sighted_searches|]. split; [exact At|]. split; [vm_compute; reflexivity|].
    apply (gap_space sight); [exact sight_spotted|exact (proj2 going_prepared)|]. intros x <-. lia. }
  exists rc,t,ev. split; [exact Is|]. split; [exact Run|]. split; [exact Flag|]. split; [exact M|exact N].
Qed.
Theorem held_result : exists rc t events, held_context = Some rc /\
  Amd64Procedure.run_from quiet_runtime no_havoc (Regs.rpjump_lines rc (TAtom "start") None (Plan.PReturnBuffer held_words)) 0 None (going 2900) =
    Some (Amd64Procedure.Returned 5000,t,events) /\
  mirrors sighted 128 none [row_of A B] t.
Proof.
  destruct held_found as [rc Is]. destruct (held_exit rc 2900 Is (or_introl eq_refl)) as (Exit & Fr & Sa & At & Lk).
  destruct (going_sound 2900 (or_introl eq_refl)) as [So _]. pose proof (going_mirrors sight 2900 (or_introl eq_refl) (proj1 (sound_same _ So))) as M.
  pose (code := fun rc => Layout.slot_load (Regs.rc_cx rc) Plan.KRetbuf "rax" ++ Regs.rbuffer_words_acc rc held_words Layout.eight [] ++ [Layout.ins "mov" "b" [Layout.imm 0; Layout.mem 0 "rax"]]).
  assert (Ends : match held_context with Some rc => match F.forward quiet_runtime no_havoc (code rc) None (going 2900) with Some _ => true | None => false end | None => false end = true)
    by (vm_compute; reflexivity).
  rewrite Is in Ends. destruct (F.forward quiet_runtime no_havoc (code rc) None (going 2900)) as [[[dst t0] tr]|] eqn:Stores; [|discriminate].
  destruct (result_exit sighted 16 none _ (place_of C D) _ quiet_runtime no_havoc rc (TAtom "start") None held_words came_in (going 2900) 2900 dst t0 tr
    (proj1 (proj2 (proj2 sighted_laws))) sighted_searches ltac:(vm_compute; discriminate) Fr Sa Exit (eq_sym Lk) M At ltac:(vm_compute; discriminate)) as (_ & t & ev & Run & _ & _ & _ & N).
  - apply (gap_space sight); [exact sight_spotted|exact (proj1 going_prepared)|]. intros x X. unfold space in X. cbn [held_words List.length] in X. lia.
  - exact Stores.
  - exists rc,t,ev. split; [exact Is|]. split; [exact Run|exact N].
Qed.

(** ## Two ways to lose a buffer

    We aim the flag at the outer frame's first hidden cell. Every other
    premise still holds. The exit runs, and the cell no longer names its
    buffer. So the condition on the caller's space is needed. *)
Definition flag_run b := match held_context with
  | Some rc => option_map (fun '(why,t,_) => (why,t)) (Amd64Procedure.run_from quiet_runtime no_havoc (Regs.rexc_exit_lines rc (Plan.Buffer 4)) 0 None (going b))
  | None => None end.
Lemma outer_lost w Rg v : w = swap loop_world Rg -> (forall v z, Rg v z -> spotted v z) -> mirrors w 128 none [row_of A B] v ->
  exists z, Rg v z /\ rd v (home A) = buf A.
Proof.
  intros -> Sub M. destruct (served _ _ _ _ _ M _ _ one (entry A) (or_introl eq_refl) (or_introl eq_refl)) as (z & Z & (_ & _ & _ & Sl & _)).
  exists z. split; [exact Z|]. apply Sub,spotted_as in Z as (i & <- & S). rewrite decoded_slot in Sl. change (cell (place_of A B) one) with (home A) in Sl. apply home_one in Sl as ->.
  unfold spot in S. rewrite !andb_true_iff,!Z.eqb_eq in S. tauto.
Qed.
Theorem stray_flag : exists rc t, held_context = Some rc /\ flag_run (home A) = Some (Amd64Procedure.Returned 5000,t) /\
  at_exit rc came_in (going (home A)) /\ returns_at rc came_in (going (home A)) (home A) /\
  mirrors sighted 128 none [row_of C D;row_of A B] (going (home A)) /\ ~ mirrors sighted 128 none [row_of A B] t.
Proof.
  destruct held_found as [rc Is]. destruct (held_exit rc (home A) Is (or_intror eq_refl)) as (Exit & _ & _ & At & _).
  destruct (going_sound (home A) (or_intror eq_refl)) as [So _].
  assert (Out : option_map (fun '(why,t) => (why,rd t (home A))) (flag_run (home A)) = Some (Amd64Procedure.Returned 5000,131073)) by (vm_compute; reflexivity).
  destruct (flag_run (home A)) as [[why t]|]; [|discriminate]. cbn [option_map] in Out. injection Out as -> Word.
  exists rc,t. split; [exact Is|]. split; [reflexivity|]. split; [exact Exit|]. split; [exact At|].
  split; [exact (going_mirrors sight (home A) (or_intror eq_refl) (proj1 (sound_same _ So)))|].
  intro M. destruct (outer_lost sighted sight t eq_refl sight_spotted M) as (_ & _ & E). rewrite Word in E. discriminate.
Qed.

(** The world [wary] meets the contract, [registry_law] and [chain_law]. The
    flag goes to the caller's space at 2900, as it should, and the buffers
    of the outer frame are lost all the same. So the earlier promises do not
    cover the flag, and [search_law] is a promise of its own. *)
Theorem earlier_laws_miss_the_flag : honest wary strict /\ registry_law wary /\ chain_law wary 128 16 /\ ~ search_law wary 128 /\
  exists rc t, held_context = Some rc /\ flag_run 2900 = Some (Amd64Procedure.Returned 5000,t) /\ at_exit rc came_in (going 2900) /\
    caller_space wary came_in (unlinked came_in (going 2900)) (eq 2900) /\
    mirrors wary 128 none [row_of C D;row_of A B] (going 2900) /\ ~ mirrors wary 128 none [row_of A B] t.
Proof.
  destruct sighted_laws as (_ & L1 & _ & L2). destruct held_found as [rc Is]. destruct (held_exit rc 2900 Is (or_introl eq_refl)) as (Exit & Fr & Sa & At & Lk).
  destruct (going_sound 2900 (or_introl eq_refl)) as [So _]. pose proof (going_mirrors _ 2900 (or_introl eq_refl) (proj2 (sound_same _ So))) as M.
  assert (Sub : forall v z, sight v z /\ bytes v 2900 = 0 -> spotted v z) by (intros v z [S _]; now apply sight_spotted).
  assert (Sp : caller_space wary came_in (unlinked came_in (going 2900)) (eq 2900)).
  { apply (gap_space _ _ _ Sub (proj2 going_prepared)). intros x <-. lia. }
  assert (Out : option_map (fun '(why,t) => (why,bytes t 2900)) (flag_run 2900) = Some (Amd64Procedure.Returned 5000,1)) by (vm_compute; reflexivity).
  assert (No : forall t, bytes t 2900 = 1 -> ~ mirrors wary 128 none [row_of A B] t).
  { intros t Byte N. destruct (outer_lost wary _ t eq_refl Sub N) as (z & [_ Zero] & _). congruence. }
  split; [exact (proj2 sighted_honest)|]. split; [exact L1|]. split; [exact L2|]. split.
  - intro Search. destruct (exception_exit wary 16 none _ (place_of C D) _ quiet_runtime no_havoc rc (Plan.Buffer 4) came_in (going 2900) 2900 L2 ltac:(vm_compute; discriminate)
      Fr Sa Exit (eq_sym Lk) M) as (t & ev & _ & _ & _ & Flag & _ & N); [|exact (No t Flag N)].
    split; [exact Search|]. split; [exact At|]. split; [vm_compute; reflexivity|exact Sp].
  - destruct (flag_run 2900) as [[why t]|]; [|discriminate]. cbn [option_map] in Out. injection Out as -> Byte.
    exists rc,t. split; [exact Is|]. split; [reflexivity|]. split; [exact Exit|]. split; [exact Sp|]. split; [exact M|exact (No t Byte)].
Qed.
