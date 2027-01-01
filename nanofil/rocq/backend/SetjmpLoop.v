(** A contract is worthless if no runtime can meet it. This file builds a
    small runtime that meets the contract of SetjmpContract.v, and a world in
    which a program reaches the same [setjmp] twice and then jumps back.

    The second visit is the hard case. The runtime gives the same buffer
    again, but the compiled code has already written its new values over the
    snapshot that the buffer describes. The contract must accept that
    request, and the jump must bring back the second set of values. Both
    visits resume at the same address, so the address alone would not show
    which visit came back. We show the restored words instead.

    We also show three replies that the contract refuses. One puts
    the new buffer over an object of the program, and one over the frame of
    the running call. The third names a generation that was never issued.

    The states are written by hand. They do not come from running the
    compiler, and the runtime here is a model, not the real one. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Values Memory Jumps.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine SetjmpContract.
From Backend Require Amd64Step Amd64Flow SelectRuntime Amd64Poll SelectRep SelectTerms SelectHeap SelectFootprint Amd64Checks.
Import (coercions) SelectFootprint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition put64 v a x := set_bytes (write_at S64 (bytes v) a x) v.
Fixpoint scatter v (ws : list (Z * Z)) := match ws with
 | [] => v | (a,x)::tail => scatter (put64 v a x) tail end.

(** ## Four buffers in two frames

    Two activations share the same pair of native return addresses.
    The four buffers occupy distinct addresses. The fixture records the
    return PC in each buffer and looks up the active frame in memory. *)
Inductive index := A | B | C | D.
Definition indices := [A;B;C;D].
Definition block i := match i with A | B => 3072 | C | D => 2048 end.
Definition offset i := match i with A | C => 0 | B | D => 8 end.
Definition buf i := match i with A => arena_base | B => 132096 | C => 133120 | D => 134144 end.
Definition num i := match i with A => 0 | B => 1 | C => 2 | D => 3 end%nat.
Definition nv i r := match r with RSP => block i-64 | RBP => block i+128 | RBX => 123 | _ => 0 end.
Definition home i := block i+40+offset i.
Definition data i := if offset i =? 0 then 64 else 96.
Definition dst i := Dest (Oid (buf i) (num i)) 128 (block i) (home i) (4200+offset i) (nv i)
  [data i;block i+256;block i+264;if block i =? 3072 then buf A else buf C;if offset i =? 0 then 0 else buf i]
  2 (block i+256+offset i) [data i] (block i+512) 2 1 1.
Definition live v i := (rd v 144 <=? block i) && (0 <? rd v 144) &&
  (rd v (block i+8) =? 896) && (rd v (home i) =? buf i) && (rd v (buf i) =? pc (dst i)).
Definition newer := Dest (ident (dst A)) 128 3072 (home A) 4200 (nv A)
  [96;3328;3336;buf A;0] 2 3328 [99] 3584 2 1 1.
Definition decode v i := match i with
  | A => if rd v (buf A+8) =? 96 then newer else dst A
  | _ => dst i end.
(** The buffer still holds the cells that its description names. *)
Definition holds v z := if list_eq_dec Z.eq_dec
  (map (fun n => rd v (addr (ident z) + 8 + 8*Z.of_nat n)) (seq 0 (List.length (lowers z)))) (lowers z) then true else false.
Definition directory v := filter (fun i => live v i && holds v (decode v i)) indices.
Definition member v z := In z (map (decode v) (directory v)).
Definition blank := mkMachine (fun _ => 0) (fun _ => false)
  (fun x => if x =? 8 then 64 else R.arena_byte x) (fun _ => true).
Definition clobber (rs : gpr -> Z) a v := mkMachineState
  (fun r => if nonvolatile r then rs r else match r with RAX => a | _ => 777 end)
  (fun _ => true) (fun x => if x =? reg v RSP-24 then 173 else bytes v x) (mapped v) [37] (fun _ => 999).
Definition setargs v a b n := set_reg S64 RDX n (set_reg S64 RSI b (set_reg S64 RDI a v)).
Definition frame_words p := [(p+8,896);(p+16,64);(p+24,p+256);(p+32,p+264);(p+256,64);(p+264,96)].
Definition root := scatter blank ([(128,96);(144,3072);(152,3584);(160,2);(168,1);(896,1024);
  (1040,5);(1060,2)] ++ frame_words 3072).
Definition prepare i u := setargs (mkMachine (nv i) (fun _ => false)
  (bytes (put64 u (block i+16) (data i))) (mapped u)) 128 (home i) 1.
(** Like the runtime, the model fills the slot before it copies the cells. *)
Definition make v i := let b := buf i in let cell a := rd (put64 v (home i) b) a in clobber (regs v) b
  (scatter v [(120,1);(b-16,b);(b-8,b+7*2^55);(home i,b);(b+8,cell (block i+16));
    (b+16,cell (block i+24));(b+24,cell (block i+32));(b+32,cell (block i+40));(b+40,cell (block i+48))]).
Definition publish v i := set_reg S64 RDI (reg v RAX) (scatter v
  [(256+8*Z.of_nat (num i),reg v RAX);(384+8*Z.of_nat (num i),reg v RAX);(reg v RSP-8,pc (dst i))]).
Definition capture v := clobber (regs v) 0 (put64 v (reg v RDI) (rd v (reg v RSP-8))).
Definition complete i u := capture (publish (make (prepare i u) i) i).
Definition both := complete B (complete A root).
Definition nested := scatter both ([(144,2048);(152,2560);(2048,3072)] ++ frame_words 2048).
Definition before i := prepare i (match i with A => root | B => complete A root | C => nested | D => complete C nested end).
Definition stage i := publish (make (before i) i) i.
Definition invoke_jump v i n := set_reg S32 RCX n (setargs (set_reg S64 RBX 987 v) 128 (buf i) (buf i)).
Definition unwind_hw v i := let p := block i in let b := buf i in
  clobber (nv i) (returned (jump_value v)) (scatter v [(144,p);(152,p+512);(160,2);(168,1);
    (p+16,rd v (b+8));(p+24,rd v (b+16));(p+32,rd v (b+24))]).
Definition pick v := find (fun i => buf i =? target_word v) (directory v).
Definition deep v i := deferred (dst i) <=? read_at S32 (bytes v) 168.
Definition dispatch v := if correct_tag v then match pick v with
  | Some i => if deep v i then Some (rd v (buf i),unwind_hw v i) else None | None => None end else None.
Definition loop_start := setargs (set_reg S64 RSP 3008 root) 128 16 16.
Definition alloc1 := R.bump loop_start 64.
Definition loop_save := capture (publish (make (prepare A alloc1) A) A).
Definition loop_again := setargs loop_save 128 16 16.
Definition alloc2 := R.bump loop_again 96.
Definition poll_input := setargs (put64 alloc2 3088 96) 128 896 0.
Definition loop_jump := invoke_jump poll_input A 5.
Definition revisit := setargs (set_reg S32 RCX 0 (put64 poll_input 3328 99)) 128 (home A) 1.
Definition pending_save := make revisit A.
Definition second_stage := publish (setargs pending_save 128 896 0) A.
Definition second := capture second_stage.
Definition changed := scatter second [(3088,64);(3184,64);(64,42);(2984,0)].
Definition second_poll := setargs changed 128 896 0.
Definition second_jump := invoke_jump second_poll A 0.
Definition exhausted := set_reg S64 R8 1 (before A).
Definition candidates v := find (fun i => home i =? reg v RSI) indices.
(** The model names the reason of each stop as the runtime does. *)
Definition refusal v := if correct_tag v then match pick v with Some _ => mismatch | None => bad v end else bad v.
Definition create_result v := if reg v R8 =? 1 then None else option_map (make v) (candidates v).
Definition model := F.mkResumingLinkage (F.symbol_address R.arena_link)
  (fun f v => if String.eqb f remake then create_result v else if String.eqb f native then Some (capture v)
              else F.call_helper R.arena_link f v)
  (fun f v => if String.eqb f remake then Some F.Exhausted else if String.eqb f jump then
     match dispatch v with Some _ => None | _ => Some (refusal v) end else F.helper_stop R.arena_link f v)
  (fun f v => if String.eqb f jump then dispatch v else None).
(** The first allocation of the loop has put an object of sixteen bytes at
    address 64, and the second has put one at 96. *)
Definition request16 := heap_req 8 16.
Definition no_memory := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None).
Definition one_object := allocated no_memory request16 64.
Definition first_store := Store one_object 0.
Definition second_store := Store (allocated one_object request16 96) 1.
Definition history i := Store (heap Examples.seed) (num i).
Inductive creates : machine -> (oid -> Prop) -> store -> destination -> Prop :=
| fresh_site i : creates (before i) Examples.none (history i) (dst i)
| first_alloc : creates (prepare A alloc1) Examples.none first_store (dst A)
| repeat_save : creates revisit Examples.none second_store newer
| no_space : creates exhausted Examples.none (history A) (dst A).
Inductive captures : machine -> destination -> Prop :=
| save_site i : captures (stage i) (dst i)
| recapture : captures second_stage newer
| first_capture : captures (publish (make (prepare A alloc1) A) A) (dst A).
Inductive sends : machine -> Prop :=
| in_loop : sends loop_jump
| new_jump : sends second_jump.

Definition arena_words := PrivateWords 24 32 40 48 8.
Definition site_range z := 16 <= owner z /\ 16 <= slot z /\ 32 <= addr (ident z) /\ 16 <= snap z.
(** A buffer occupies its header, the saved registers and one copy for
    each root of the frame. *)
Definition buffer_area l z x := addr (ident z)-16 <= x < addr (ident z) + copies_at l + 8*Z.of_nat (List.length (lowers z)).
Definition candidate v z := site_range z /\ rd v (owner z+8) = 896.
Definition resources v x := 0 <= x < 112 \/ 128 <= x < 1100 \/ (1900 <= x /\ reg v RSP <= x).
(** The four buffers lie in [pool]. The world lends the frames of calls that
    lie apart from it. *)
Definition pool x := 131056 <= x < 134192.
Definition lends (_ : machine) c := let s := SelectTerms.call_machine c in
  R.above_arena s /\ forall x, pool x -> ~ SelectRep.reserved s x /\ ~ R.outer_word s x.

(** ## A base world that issues the four handles

    The sample world of SelectRuntime.v issues no handles, so its runtime
    never has to keep one. We change two fields of that world. The runtime
    may issue four handles, each with its own generation. And the world
    lends only the frames that lie apart from [pool].

    We then show that the small runtime of SelectRuntime.v meets the base
    contract in the new world too. The heap part of the contract now ranges
    over tracked sets that hold handles, so this needs a new proof. The
    runtime never writes near the buffers, and every object of its heap lies
    below address 112. *)
Definition issues k i := k = JumpBuffer /\ exists j, i = Oid (buf j) (num j).
Definition issuing := let a := R.arena_world in R.World (R.valid_call a) (fun c _ _ => lends blank c) (R.represents_memory a)
  (R.lock_state a) (R.getter_pair a) (R.data_cache a) (R.origin_table a) (R.singleton a) (R.function_lower a)
  (R.outside_function a) issues (R.fast_object a) (R.imported a) (R.imported_data_names a) (R.registered_frame a) (R.local_space a).
Definition bare (K : H.tracked) := H.plain (H.members K).
Definition slotted (K : H.tracked) m (ro : oid -> bool) (arrays : oid -> Z) := forall b obj, K b -> object_region b (m_regions m) = Some obj ->
  R.slot_base (addr b) /\ ro b = false /\ arrays b = 0.
Definition headed (K : H.tracked) v := forall k i, H.handles K k i -> H.handle_header v k (addr i).
Lemma issues_far k i : issues k i -> k = JumpBuffer /\ exists j, addr i = buf j /\ forall x, addr i-16 <= x < addr i -> pool x.
Proof.
  intros [-> [j ->]]. split; [reflexivity|]. exists j. split; [reflexivity|]. intros x X. unfold pool.
  destruct j; cbn [addr buf] in X; unfold arena_base in X; lia.
Qed.
Lemma issues_once k i h j : issues k i -> issues h j -> addr i = addr j -> k = h /\ i = j.
Proof. intros [-> [a ->]] [-> [b ->]] E. split; [reflexivity|]. destruct a,b; try reflexivity; discriminate E. Qed.
Lemma bare_plain K : R.authorized R.arena_world (bare K).
Proof. intros k i []. Qed.
Lemma slots_of v m K ro arrays : R.arena_history v m -> H.heap_on K m ro arrays v -> slotted K m ro arrays.
Proof.
  intros Hist Old b obj Keep F. destruct (R.arena_retained _ _ _ _ _ Hist Old _ _ Keep F) as (Slot & _ & ->). split; [exact Slot|].
  destruct (R.arena_slot _ _ _ Hist Slot) as [Header _].
  split; [|exact (R.arena_no_array _ _ _ _ _ _ _ Hist Old Keep F)].
  rewrite <- (Amd64Checks.readonly_flag _ _ _ _ (H.headers_on _ _ _ _ _ Old _ _ Keep F)). exact (Amd64Checks.readonly_flag _ _ _ _ Header).
Qed.
Lemma bare_heap u m K ro arrays : R.arena_history u m -> slotted K m ro arrays -> H.heap_on (bare K) m ro arrays u.
Proof. intros Hist Slots. exact (R.arena_heap _ _ _ _ _ Hist (bare_plain K) Slots). Qed.
Lemma issuing_heap u m K ro arrays : R.arena_history u m -> R.authorized issuing K -> slotted K m ro arrays -> headed K u ->
  H.heap_on K m ro arrays u.
Proof.
  intros Hist Auth Slots Heads. destruct (bare_heap _ _ _ _ _ Hist Slots) as [A1 A2 A3 A4 A5 A6 A7 A8 A9 _ _ _].
  constructor; try assumption.
  - intros b obj In F a P. destruct (Slots b obj In F) as (_ & _ & Z0). specialize (A7 b obj In F a P).
    unfold H.shadow_on in *. rewrite Z0 in *. exact A7.
  - intros k i h j X Y. exact (issues_once _ _ _ _ (Auth _ _ X) (Auth _ _ Y)).
  - intros x (k & i & Held & X) b obj In F. destruct (issues_far _ _ (Auth _ _ Held)) as (_ & j & _ & Far).
    specialize (Far x X). unfold pool in Far. destruct (Slots b obj In F) as (Slot & _ & Z0).
    destruct (R.arena_used _ _ Hist _ _ F) as [[E _]|(_ & _ & ->)]; [destruct Slot; lia|].
    split; [right; cbn [R.slot_object r_end]; destruct Slot; lia|]. split; [intros [Bad _]; exact (Bad Z0)|].
    intros a q (r & _ & _ & Bad & _). contradiction (Bad Z0).
Qed.
(** No word that a lent call protects lies in [pool]. *)
Lemma pool_free c (K : H.tracked) m ro arrays t x : lends blank c -> slotted K m ro arrays -> pool x ->
  ~ R.protected_word issuing (SelectTerms.call_machine c) K m arrays t x.
Proof.
  intros [_ Away] Slots P. destruct (Away x P) as [NoR NoO].
  intros [W|W|W|n g flag E W|g E W|u b obj a lw _ In F _ NZ _ _ _].
  - exact (NoR W).
  - apply R.arena_meta in W. unfold pool in P. lia.
  - exact (NoO W).
  - discriminate E.
  - contradiction E.
  - exact (NZ (proj2 (proj2 (Slots b obj In F)))).
Qed.
Lemma issuing_shadows c v m K ro arrays : lends blank c -> R.authorized issuing K -> slotted K m ro arrays ->
  R.shadow_rules issuing (SelectTerms.call_machine c) K m arrays v.
Proof.
  intros Lent Auth Slots. split; [|split; [|split]].
  4: { split; [exact Auth|]. intros x (k & i & Held & X). destruct (issues_far _ _ (Auth _ _ Held)) as (_ & j & _ & Far).
       apply (pool_free c (H.plain (fun _ => False)) m ro arrays v x Lent); [intros b obj []|exact (Far x X)]. }
  3: intros lw b.
  1: intros lw b flag.
  2: intros lw n.
  all: intros (d & r & a & D & F & _ & NZ & _); exfalso; exact (NZ (proj2 (proj2 (Slots d r D F)))).
Qed.
Lemma issuing_apart c v m K ro arrays : lends blank c -> R.arena_history v m -> slotted K m ro arrays ->
  R.protected_apart issuing (SelectTerms.call_machine c) K m arrays v.
Proof.
  intros [Above _] Hist Slots x W. apply (R.arena_apart _ _ _ (bare K) ro arrays Above Hist (bare_heap _ _ _ _ _ Hist Slots) x).
  destruct W as [W|W|W|n g flag E W|g E W|u b obj a lw C In F P NZ Rd Out W];
    [now apply R.protect_reserved|now apply R.protect_metadata|now apply R.protect_frame|
     discriminate E|contradiction E|
     exact (R.protect_shadow R.arena_world _ (bare K) m arrays v x u b obj a lw C In F P NZ Rd Out W)].
Qed.
Lemma header_same v t k b : (forall x, b-16 <= x < b -> bytes t x = bytes v x /\ mapped t x = mapped v x) ->
  H.handle_header v k b -> H.handle_header t k b.
Proof.
  intros Same ((Rg & O1 & W1 & O2) & Al & Tg & Ty).
  assert (Word : forall a, b-16 <= a -> a+8 <= b -> rd t a = rd v a).
  { intros a A1 A2. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. lia. }
  assert (Open : forall a, b-16 <= a -> a+8 <= b -> Amd64Step.accessible S64 a v = true -> Amd64Step.accessible S64 a t = true).
  { intros a A1 A2. unfold Amd64Step.accessible. rewrite !Amd64Memory.all_mapped_spec. intros All i I. rewrite <- (All i I).
    change (0 <= i < 8) in I. apply Same. lia. }
  change (rd v (b-16) = b) in W1. change (k <> DlHandle -> rd v (b-8) mod 2^48 = b) in Tg.
  change (Z.land (rd v (b-8)) EmitInst.special_type_mask = special_type k * 2^55) in Ty.
  split; [split; [exact Rg|split; [apply Open; [lia|lia|exact O1]|split; [|apply Open; [lia|lia|exact O2]]]]|].
  - change (rd t (b-16) = b). rewrite Word by lia. exact W1.
  - split; [exact Al|]. split.
    + change (k <> DlHandle -> rd t (b-8) mod 2^48 = b). rewrite Word by lia. exact Tg.
    + change (Z.land (rd t (b-8)) EmitInst.special_type_mask = special_type k * 2^55). rewrite Word by lia. exact Ty.
Qed.
Lemma issuing_keeps (loan : SelectTerms.function_call -> Prop) v t m ro arrays m' ro' arrays' (K K' : H.tracked) :
  (forall c, loan c -> lends blank c) -> R.arena_history t m' -> R.authorized issuing K' ->
  (forall k i, H.handles K k i -> H.handles K' k i) -> headed K v -> slotted K' m' ro' arrays' -> headed K' t ->
  R.keeps_heap issuing K loan v t m ro arrays K' m' ro' arrays'.
Proof.
  intros Narrow Hist Auth More Old Slots New. split; [exact (issuing_heap _ _ _ _ _ Hist Auth Slots New)|].
  split; [exact Auth|]. split.
  { intros k i Held. split; [exact (More k i Held)|].
    destruct (Auth _ _ (More k i Held)) as [-> _].
    destruct (Old _ _ Held) as (_ & _ & T1 & _), (New _ _ (More _ _ Held)) as (_ & _ & T2 & _).
    rewrite T1,T2 by discriminate. reflexivity. }
  split; [intros c Lent _; exact (issuing_shadows c t m' K' ro' arrays' (Narrow c Lent) Auth Slots)|].
  split; [intros c Lent _; exact (issuing_apart c t m' K' ro' arrays' (Narrow c Lent) Hist Slots)|].
  split; [intros c _ _ x []|]. intros c Lent _ u Map Change. destruct (Narrow c Lent) as [Above Away].
  apply issuing_heap; [exact (R.arena_private _ _ _ _ Above Hist Change)|exact Auth|exact Slots|].
  intros k i Held. apply (header_same t); [|exact (New k i Held)]. intros x X. apply Change. intro Bad.
  destruct (issues_far _ _ (Auth _ _ Held)) as (_ & j & _ & Far). apply (proj1 (Away x (Far x X))).
  unfold SelectRep.reserved,SelectRep.cc,SelectRep.cc_at in *. lia.
Qed.
Lemma bare_rooted K v o m : R.rooted issuing K v o m -> R.rooted R.arena_world (bare K) v o m.
Proof.
  intros (_ & _ & Live). split; [exact (bare_plain K)|]. split; [intros k i []|]. intros b obj In F.
  specialize (Live b obj In F). clear In F. induction Live as [b S|b S|n g flag E|b obj' a d target _ IH In F P E Fd L].
  - exact (R.direct R.arena_world _ _ _ _ _ S).
  - exact (R.auxiliary R.arena_world _ _ _ _ _ S).
  - discriminate E.
  - exact (R.through_shadow R.arena_world (bare K) v o m b obj' a d target IH In F P E Fd L).
Qed.
Lemma issuing_reserve K name aligned v t : (aligned = true -> R.reg64_at v RDX = 16) -> R.reserve v = Some t ->
  R.allocation_effect issuing K R.arena_history (fun c => R.borrows issuing c name v) aligned v t.
Proof.
  intros Al Run. destruct (R.arena_reserve (bare K) aligned v t Al Run) as [Call Grow]. split; [exact Call|].
  intros m ro arrays Hist Roots Heap. pose proof (proj1 Roots) as Auth.
  destruct (Grow m ro arrays Hist (bare_rooted _ _ _ _ Roots) (bare_heap _ _ _ _ _ Hist (slots_of _ _ _ _ _ Hist Heap)))
    as (Size & Fresh & Top & Spare & Next & New & _).
  split; [exact Size|]. split; [exact Fresh|]. split; [exact Top|]. split; [exact Spare|]. split; [exact Next|].
  apply issuing_keeps; [intros c L; exact L|exact Next|exact Auth|intros k i Held; exact Held|exact (H.special_headers _ _ _ _ _ Heap)|
    exact (slots_of _ _ _ _ _ Next New)|].
  intros k i Held. apply (header_same v); [|exact (H.special_headers _ _ _ _ _ Heap k i Held)].
  destruct (issues_far _ _ (Auth _ _ Held)) as (_ & j & _ & Far). intros x X. specialize (Far x X). unfold pool in Far.
  unfold R.reserve in Run. destruct (_ && _)%bool; [|discriminate]. injection Run as <-.
  cbn [R.bump set_reg set_bytes bytes mapped]. destruct (Z.eqb_spec x 8); [lia|split; reflexivity].
Qed.
Theorem issuing_honest : R.honest issuing R.arena_link.
Proof.
  pose proof R.arena_honest as Ha. constructor; try (unfold R.contract; intros; discriminate).
  - exact (R.linked_origins _ _ Ha).
  - exact (R.linked_singleton _ _ Ha).
  - exact (R.linked_marking _ _ Ha).
  - intros K v t _ E. change (Some v = Some t) in E. injection E as <-.
    destruct (R.poll_ok _ _ Ha (bare K) v v (or_introl eq_refl) eq_refl) as [Call _]. split; [exact Call|].
    intros m ro arrays Hist [Auth _] Heap. split; [exact Hist|].
    apply issuing_keeps; [intros c L; exact L|exact Hist|exact Auth|intros k i Held; exact Held|exact (H.special_headers _ _ _ _ _ Heap)|
      exact (slots_of _ _ _ _ _ Hist Heap)|exact (H.special_headers _ _ _ _ _ Heap)].
  - intros K v t _ Call. apply issuing_reserve; [discriminate|exact Call].
  - intros K v t _ Call. change ((if R.reg64_at v RDX =? 16 then R.reserve v else None) = Some t) in Call.
    destruct (Z.eqb_spec (R.reg64_at v RDX) 16); [now apply issuing_reserve|discriminate].
  - exact (R.stops _ _ Ha).
  - exact (R.partial_ok _ _ Ha).
  - intros c name v t V [Above _] Call. pose proof (R.borrowed_ok _ _ Ha c name v t V Above Call) as Old.
    destruct (R.checked_valid _ _ _ V) as [->|[->|[->|Report]]]; [exact Old|exact Old|exact Old|].
    unfold R.reporter in Report. repeat destruct Report as [<-|Report]; try contradiction; discriminate Call.
  - intros c name v t _ _ _ _ x [].
  - exact (R.total _ _ Ha).
  - intros name v why V None_back Stop. pose proof (R.stop_ok _ _ Ha name v why V None_back Stop) as Old.
    destruct (R.checked_valid _ _ _ V) as [->|[->|[->|Report]]]; [exact Old|exact Old|exact Old|].
    unfold R.reporter in Report. repeat destruct Report as [<-|Report]; try contradiction; discriminate Stop.
  - exact (R.helpers_stay _ _ Ha).
  - intros c v K m ro arrays b p V. destruct (R.checked_valid _ _ _ V) as [Bad|[Bad|[Bad|Report]]]; try discriminate.
    repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - intros c v K m ro arrays b p V. destruct (R.checked_valid _ _ _ V) as [Bad|[Bad|[Bad|Report]]]; try discriminate.
    repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - intros name c v K m ro arrays [Bad|[Bad|[Bad|Report]]]; try discriminate.
    repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
Qed.

(** ## The world of the fixture

    Here the registry, the buffer calls and the base world come together.
    The world describes the registered buffers by what memory holds, and it
    accepts only the calls that the fixture makes. *)
Definition atlas := World issuing lends member candidate resources creates captures sends (fun b x => b+16 <= x < b+48)
  arena_words (buffer_area arena_words).

Lemma writes v ws (P : Z -> Prop) : (forall a n, In (a,n) ws -> forall x, inside a x -> protected atlas v x -> P x) ->
  frame_law atlas v (scatter v ws) P.
Proof.
  revert v. induction ws as [|[a n] tail IH]; intros v Allowed x Guard; [split; auto|].
  destruct (IH (put64 v a n) ltac:(intros; eapply Allowed; [right; eassumption|assumption|eassumption]) x Guard) as [M B].
  split; [exact M|]. intro X. etransitivity; [exact (B X)|]. apply write_bytes_outside.
  change (x < a \/ a+8 <= x). assert (~ inside a x) by (intro H; apply X; eapply Allowed; [left; reflexivity|exact H|exact Guard]).
  unfold inside in *. lia.
Qed.

Lemma registered_range v z : registered atlas v z -> candidate v z.
Proof.
  intro Reg. change (member v z) in Reg. apply in_map_iff in Reg as (i & <- & I). apply filter_In in I as [_ I].
  unfold live in I. rewrite !andb_true_iff in I. destruct I as [[[[[_ _] Origin] _] _] _]. apply Z.eqb_eq in Origin.
  destruct i; cbn [decode]; try destruct (rd v (buf A+8) =? 96).
  all: split; [vm_compute; easy|exact Origin].
Qed.
Lemma scratch_keeps v t : mapped t = mapped v -> (forall x, 16 <= x -> bytes t x = bytes v x) -> stable atlas v t.
Proof.
  intros M B.
  assert (Rd : forall x, 16 <= x -> rd t x = rd v x).
  { intros x X. apply read_at_agree. intros; apply B; lia. }
  assert (Eq : directory t = directory v).
  { unfold directory. apply filter_ext. intros i. f_equal; [unfold live; destruct i; repeat rewrite Rd by (vm_compute; easy); reflexivity|].
    replace (decode t i) with (decode v i) by (destruct i; cbn [decode]; try reflexivity; now rewrite Rd by (vm_compute;easy)).
    unfold holds. replace (map (fun n => rd t _) _) with (map (fun n => rd v (addr (ident (decode v i)) + 8 + 8*Z.of_nat n))
      (seq 0 (List.length (lowers (decode v i))))); [reflexivity|]. apply map_ext. intro n. symmetry. apply Rd.
    assert (16 <= addr (ident (decode v i))) by (destruct i; cbn [decode]; try destruct (rd v (buf A+8) =? 96); vm_compute; discriminate). lia. }
  assert (Dec : map (decode t) (directory v) = map (decode v) (directory v)).
  { apply map_ext. intros []; cbn [decode]; try reflexivity. now rewrite Rd by (vm_compute;easy). }
  split; [unfold preserved; cbn [atlas registered]; unfold member; now rewrite Eq,Dec|].
  assert (Kept : forall z, candidate v z -> intact v z -> intact t z).
  { intros z [[P [Q [A D]]] Origin] [Layout [Slot [Head Snap]]].
    assert (Cnt : forall off, 16 <= off -> count t z off = count v z off).
    { intros off Off. unfold count. rewrite (Rd (owner z+8)) by lia. rewrite Origin,Rd by lia. apply read_at_agree.
      pose proof (read_at_range S64 (bytes v) 896). unfold rd,SelectRuntime.word_at. intros; apply B; lia. }
    split.
    - unfold layout_ok. rewrite Rd by lia. repeat rewrite Cnt by lia. exact Layout.
    - split; [rewrite Rd by lia; assumption|]. split.
      + unfold jmp_header,Amd64Step.accessible. rewrite M. repeat rewrite Rd by lia. exact Head.
      + intros n x H. unfold Amd64Step.accessible. rewrite M,Rd by lia. exact (Snap n x H). }
  split; [intros z [Reg H]; exact (Kept z (registered_range _ _ Reg) H)|].
  intros z [C I]. split; [|exact (Kept _ C I)]. destruct C as [[P [Q [A D]]] O].
  change (candidate t z). unfold candidate,site_range. rewrite Rd by lia. auto 8.
Qed.

Lemma arena_plain f v : SelectRuntime.valid_call R.arena_world f v -> ~ buffer_call f.
Proof.
  intros V [->|[->| ->]]; destruct V as [E|[E|[E|V]]]; try discriminate;
    unfold SelectRuntime.reporter in V; repeat destruct V as [E|V]; try discriminate; contradiction.
Qed.
(** The model leaves every other function as it was. *)
Lemma ordinary_back f v : ~ buffer_call f -> back model f v = back R.arena_link f v /\
  stopped model f v = stopped R.arena_link f v.
Proof.
  intro No. unfold buffer_call in No. unfold back,stopped,model. cbn [F.call_helper F.helper_stop].
  destruct (String.eqb_spec f remake) as [E|_]; [contradiction No; now left|].
  destruct (String.eqb_spec f native) as [E|_]; [contradiction No; right; now left|].
  destruct (String.eqb_spec f jump) as [E|_]; [contradiction No; right; now right|]. split; reflexivity.
Qed.
(** The fixtures keep the private words at 24, 32 and 40 in the thread
    record. Every world with these two areas meets the third law. *)
Lemma arena_footprint B Le Rg Bu Pr C K T : footprint_law (World B Le Rg Bu Pr C K T (fun b x => b+16 <= x < b+48)
  arena_words (buffer_area arena_words)).
Proof.
  constructor; cbn [thread_field private_buffer private_at]; unfold buffer_area,thread_word;
    unfold buffer_span; cbn [arena_words native_at roots_at depth_at record_size copies_at]; intros; lia.
Qed.
Lemma ordinary_stable f v t : R.checked_input R.arena_world f v -> back model f v = Some t -> stable atlas v t.
Proof.
  intro V. rewrite (proj1 (ordinary_back f v (arena_plain _ _ (R.checked_valid _ _ _ V)))).
  unfold back,R.arena_link,R.arena_runtime. cbn [F.call_helper]. unfold R.reserve.
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end;
    try discriminate; intro H; injection H as <-; apply scratch_keeps; try reflexivity.
  all: intros x X; cbn [R.bump set_reg set_bytes bytes]; destruct (Z.eqb_spec x 8); [lia|reflexivity].
Qed.

(** ## The heap survives

    The arena of the base runtime keeps its state below address 112, and the
    headers of the buffers lie in [pool]. None of the three buffer functions
    writes to the first place. Only creation writes a header, and it writes
    the header of the buffer that it returns. So each call leaves the heap of
    the program and the tracked handles as they were. *)
Definition agree_at v t x := bytes t x = bytes v x /\ mapped t x = mapped v x.
Definition heads_kept v t := forall j, H.handle_header v JumpBuffer (buf j) -> H.handle_header t JumpBuffer (buf j).
Lemma arena_keep v t m : R.arena_history v m -> (forall x, 0 <= x < 112 -> agree_at v t x) -> R.arena_history t m.
Proof.
  intros [Sto Byt Used Zero Plain] Same.
  assert (Cur : R.cursor t = R.cursor v) by (apply Same; lia).
  constructor; try assumption.
  - intros x X. destruct (Same x ltac:(lia)) as [-> ->]. now apply Sto.
  - rewrite Cur. exact Byt.
  - rewrite Cur. exact Used.
  - transitivity (R.word_at v 0); [|exact Zero]. apply read_at_agree. intros k K. change (0 <= k < 8) in K. apply Same. lia.
Qed.
Lemma low_unchanged v t : (forall x, 0 <= x < 112 -> agree_at v t x) -> heads_kept v t -> heap_unchanged atlas v t.
Proof.
  intros Low Heads K m ro arrays Hist Auth Heap. pose proof (arena_keep _ _ _ Hist Low) as Next. split; [exact Next|].
  apply issuing_keeps; [intros c L; exact L|exact Next|exact Auth|intros k i Held; exact Held|exact (H.special_headers _ _ _ _ _ Heap)|
    exact (slots_of _ _ _ _ _ Hist Heap)|].
  intros k i Held. destruct (Auth _ _ Held) as [-> [j ->]]. exact (Heads j (H.special_headers _ _ _ _ _ Heap _ _ Held)).
Qed.
Lemma scatter_off v ws x : (forall a n, In (a,n) ws -> x < a \/ a+8 <= x) -> agree_at v (scatter v ws) x.
Proof.
  revert v. induction ws as [|[a n] tail IH]; intros v Off; [split; reflexivity|]. cbn [scatter].
  destruct (IH (put64 v a n) (fun b k I => Off b k (or_intror I))) as [B M]. split; [rewrite B|rewrite M; reflexivity].
  apply write_bytes_outside. exact (Off a n (or_introl eq_refl)).
Qed.
Lemma clobber_off v rs a u x : x <> reg u RSP-24 -> agree_at v u x -> agree_at v (clobber rs a u) x.
Proof. intros Ne Same. unfold agree_at. cbn [clobber bytes mapped]. destruct (Z.eqb_spec x (reg u RSP-24)); [contradiction|exact Same]. Qed.
Lemma scatter_regs v ws r : reg (scatter v ws) r = reg v r.
Proof. revert v. induction ws as [|[a n] tail IH]; intro v; [reflexivity|]. cbn [scatter]. now rewrite IH. Qed.
Lemma heads_off v t j : (forall x, buf j-16 <= x < buf j -> agree_at v t x) -> H.handle_header v JumpBuffer (buf j) -> H.handle_header t JumpBuffer (buf j).
Proof. apply header_same. Qed.
Lemma buf_range i : 131072 <= buf i <= 134144.
Proof. destruct i; cbn [buf]; unfold arena_base; lia. Qed.
Lemma buf_far i j : i <> j -> buf i + 1024 <= buf j \/ buf j + 1024 <= buf i.
Proof. destruct i,j; intro Ne; try (now contradiction Ne); cbn [buf]; unfold arena_base; lia. Qed.
Lemma home_range i : 2088 <= home i <= 3120.
Proof. destruct i; vm_compute; split; discriminate. Qed.
Lemma block_range i : 2048 <= block i <= 3072.
Proof. destruct i; vm_compute; split; discriminate. Qed.
Lemma make_kept v i : 1200 <= reg v RSP <= 4096 -> jmp_header (make v i) (buf i) -> heap_kept atlas v (make v i).
Proof.
  intros High Own. pose proof (buf_range i) as Br. pose proof (home_range i) as Hr. apply unchanged_kept, low_unchanged.
  - intros x X. unfold make. cbv zeta. apply clobber_off; [rewrite scatter_regs; lia|]. apply scatter_off.
    intros a n I. cbn [In] in I. repeat destruct I as [I|I]; try contradiction; injection I as <- _; lia.
  - intro j. destruct (Z.eq_dec (buf i) (buf j)) as [E|Ne]; [intros _; rewrite <- E; now apply header_handle|].
    assert (D : i <> j) by congruence. pose proof (buf_far i j D). pose proof (buf_range j). apply heads_off.
    intros x X. unfold make. cbv zeta. apply clobber_off; [rewrite scatter_regs; lia|]. apply scatter_off.
    intros a n I. cbn [In] in I. repeat destruct I as [I|I]; try contradiction; injection I as <- _; lia.
Qed.
Lemma capture_unchanged v i : 1200 <= reg v RSP <= 4096 -> reg v RDI = buf i -> heap_unchanged atlas v (capture v).
Proof.
  intros High At. pose proof (buf_range i) as Br.
  assert (Off : forall x, x <> reg v RSP-24 -> x < buf i \/ buf i+8 <= x -> agree_at v (capture v) x).
  { intros x Ne Far. unfold capture. apply clobber_off; [exact Ne|].
    apply (scatter_off v [(reg v RDI,rd v (reg v RSP-8))]). intros a n [I|[]]. injection I as <- _. now rewrite At. }
  apply low_unchanged; [intros x X; apply Off; lia|]. intro j. pose proof (buf_range j). apply heads_off. intros x X. apply Off; [lia|].
  destruct i,j; cbn [buf] in *; unfold arena_base in *; lia.
Qed.
Lemma unwind_kept v i : 1200 <= reg v RSP <= 4096 -> heap_kept atlas v (unwind_hw v i).
Proof.
  intro High. pose proof (block_range i) as Br.
  assert (Off : forall x, x < 112 \/ 131056 <= x -> agree_at v (unwind_hw v i) x).
  { intros x X. unfold unwind_hw. cbv zeta. apply clobber_off; [rewrite scatter_regs; lia|]. apply scatter_off.
    intros a n I. cbn [In] in I. repeat destruct I as [I|I]; try contradiction; injection I as <- _; lia. }
  apply unchanged_kept, low_unchanged; [intros x X; apply Off; lia|]. intro j. pose proof (buf_range j). apply heads_off. intros x X. apply Off. lia.
Qed.

(** ## New storage is free

    A new buffer goes to a place of its own in [pool]. Every object of the
    arena lies below it, and so does every frame that the world lends.

    The place must also lie apart from every handle that the program still
    holds. The model always gives the same place to the same site. That is
    right only if the program holds no older handle for the place, so we
    check which pointers the collector can find. It follows the chain of
    frames and reads the ordinary cells of each. *)
Definition quiet v (fs : list (Z*Z)) := In (R.top v,origin_now v) fs /\ forall p o, In (p,o) fs ->
  (rd v p = 0 \/ In (rd v p,rd v (rd v p+8)) fs) /\ read_at S32 (bytes v) (rd v o+16) = 5 /\
  read_at S32 (bytes v) (rd v o+36) = 2 /\ read_at S32 (bytes v) (rd v o+40) = 0 /\
  rd v (p+16) < 131072 /\ rd v (p+24) < 131072 /\ rd v (p+32) < 131072.
Lemma chain_in v h o0 fs : In (h,o0) fs -> (forall p o, In (p,o) fs -> rd v p = 0 \/ In (rd v p,rd v (rd v p+8)) fs) ->
  forall p o, R.frame_chain v h o0 p o -> In (p,o) fs.
Proof.
  intros First Next p o C. induction C as [_|p o C IH Ne]; [exact First|]. destruct (Next p o IH) as [Bad|Yes]; [contradiction|exact Yes].
Qed.
Lemma unheld v fs K m ro arrays : quiet v fs -> R.arena_history v m -> slotted K m ro arrays ->
  R.rooted issuing K v (origin_now v) m -> forall k i, ~ H.handles K k i.
Proof.
  intros [First Rows] Hist Slots (Auth & Marks & _) k i Held.
  destruct (issues_far _ _ (Auth _ _ Held)) as (_ & j & Base & _). pose proof (buf_range j) as Br.
  assert (Chain := chain_in v _ _ fs First (fun p o I => proj1 (Rows p o I))).
  destruct (Marks k i Held) as [(p & o & C & _ & _ & n & N & _ & W)|[(p & o & C & _ & _ & n & N & _)|(b & obj & a & _ & In & F & _ & P & Bad)]].
  - destruct (Rows p o (Chain p o C)) as (_ & C1 & C2 & C3 & W0 & W1 & W2).
    unfold R.ordinary in N. cbv zeta in N. change (R.word_at v o) with (rd v o) in N. rewrite C1,C2,C3 in N.
    change (rd v (p+16+8*n) = addr i) in W.
    assert (n = 0 \/ n = 1 \/ n = 2) as [->|[->| ->]] by lia; [replace (p+16+8*0) with (p+16) in W by lia|
      replace (p+16+8*1) with (p+24) in W by lia|replace (p+16+8*2) with (p+32) in W by lia]; lia.
  - destruct (Rows p o (Chain p o C)) as (_ & C1 & C2 & C3 & _).
    unfold R.aux_index in N. cbv zeta in N. change (R.word_at v o) with (rd v o) in N. rewrite C1,C2,C3 in N. lia.
  - destruct (Slots b obj In F) as (Slot & _). destruct P as [Low _].
    destruct (R.arena_bytes _ _ Hist a ltac:(destruct Slot; lia)) as (_ & None_there & _). unfold aux_at in Bad. rewrite None_there in Bad. discriminate Bad.
Qed.
Lemma pooled z i x : addr (ident z) = buf i -> List.length (lowers z) = 5%nat -> private_buffer atlas z x ->
  buf i - 16 <= x < buf i + 48 /\ pool x.
Proof.
  intros Base Count X. cbn [atlas private_buffer] in X. unfold buffer_area in X. rewrite Base,Count in X.
  cbn [arena_words copies_at] in X. assert (buf i - 16 <= x < buf i + 48) by lia. split; [assumption|].
  unfold pool. destruct i; cbn [buf] in *; unfold arena_base in *; lia.
Qed.
Lemma member_shape v z : member v z -> exists i, addr (ident z) = buf i /\ slot z = home i /\
  List.length (lowers z) = 5%nat /\ rd v (home i) = buf i.
Proof.
  intro M. apply in_map_iff in M as (i & <- & I). apply filter_In in I as [_ I]. apply andb_prop in I as [I _].
  unfold live in I. rewrite !andb_true_iff in I. destruct I as [[_ S] _]. apply Z.eqb_eq in S.
  exists i. split; [|split; [|split; [|exact S]]]; destruct i; cbn [decode]; try destruct (rd v (buf A+8) =? 96); reflexivity.
Qed.
Lemma model_storage v t m z i fs : slot z = home i -> addr (ident z) = buf i -> List.length (lowers z) = 5%nat ->
  rd v (slot z) = 0 -> quiet v fs -> new_storage atlas v t m z.
Proof.
  intros Slot Base Count Empty Quiet. split; [|split].
  - intros x X. destruct (pooled _ _ _ Base Count X) as [_ P]. unfold pool in P. lia.
  - intros y x Y X X'. destruct (member_shape v y Y) as (j & Bj & _ & Cj & Full).
    destruct (pooled _ _ _ Base Count X) as [Xi _], (pooled _ _ _ Bj Cj X') as [Xj _].
    assert (D : i <> j). { intros <-. rewrite Slot,Full in Empty. destruct i; discriminate Empty. }
    pose proof (buf_far i j D). lia.
  - intros K ro arrays Hist Roots Heap. change (R.arena_history v m) in Hist.
    pose proof (slots_of _ _ _ _ _ Hist Heap) as Slots. split.
    + intros x X. destruct (pooled _ _ _ Base Count X) as [_ P]. unfold pool in P.
      split; [intros (k & j & Held & _); exact (unheld _ _ _ _ _ _ Quiet Hist Slots Roots k j Held)|]. intros b obj In F.
      destruct (Slots b obj In F) as (_ & _ & Z0).
      destruct (R.arena_retained _ _ _ _ _ Hist Heap b obj In F) as ([Low|Low] & _ & ->);
        (split; [right; cbn [R.slot_object r_end]; lia|]); (split; [intros [Bad _]; exact (Bad Z0)|]);
        intros a q (r & _ & _ & Bad & _); contradiction (Bad Z0).
    + intros c Lent x X. destruct (pooled _ _ _ Base Count X) as [_ P].
      split; [exact (pool_free c K m ro arrays t x Lent Slots P)|intros []].
Qed.

Ltac listing := cbn [atlas registered]; unfold member;
  repeat match goal with |- context [directory ?v] => let l := eval vm_compute in (directory v) in
    let E := fresh in assert (E : directory v = l) by (vm_compute; reflexivity); rewrite E; clear E end; cbn [map In decode];
  repeat match goal with |- context [if ?b then newer else _] => let d := eval vm_compute in b in
    let E := fresh in assert (E : b = d) by (vm_compute; reflexivity); rewrite E; clear E end.
Ltac unpack := repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] | H : False |- _ => contradiction
  | H : dst _ = ?x |- _ => is_var x; subst x | H : newer = ?x |- _ => is_var x; subst x end.
Ltac image_ok := unfold intact; split; [unfold layout_ok; vm_compute; intuition discriminate|];
  split; [vm_compute; reflexivity|]; split; [unfold jmp_header; vm_compute; easy|];
  intros [|[|n]] x E; cbn [newer dst payload nth_error] in E; try discriminate; injection E as <-; vm_compute; easy.
Ltac hidden_ok := let i := fresh in let Low := fresh in let High := fresh in
  intros i [Low High]; vm_compute in Low, High;
  do 12 (destruct i as [|i]; [try lia; first [left; vm_compute; reflexivity|right; vm_compute; reflexivity]|]); lia.
Ltac saved_others := intros y [M _]; revert M; listing; intro M; unpack; intros Different; try solve [exfalso; apply Different; reflexivity]; image_ok.
Ltac draft_ok := split; [vm_compute;easy|]; image_ok.
Ltac scratch_regs := intros r H; destruct r; try discriminate; vm_compute; reflexivity.
Lemma clobber_law v rs a u P : 1200 <= reg v RSP -> reg u RSP = reg v RSP ->
  frame_law atlas v u P -> frame_law atlas v (clobber rs a u) P.
Proof.
  intros High Same F x G. destruct (F _ G) as [M B]. split; [exact M|].
  cbn [clobber bytes]. rewrite Same. destruct (Z.eqb_spec x (reg v RSP-24)); [|exact B].
  change (resources v x) in G. unfold resources in G. lia.
Qed.
Lemma make_bytes v i z : 1200 <= reg v RSP -> List.length (lowers z) = 5%nat -> slot z = home i -> addr (ident z) = buf i ->
  frame_law atlas v (make v i) (fun x => inside (slot z) x \/ private_buffer atlas z x \/ thread_field atlas (th z) x).
Proof.
  intros High Count Slot Base. unfold make. cbv zeta. apply clobber_law; [assumption|reflexivity|].
  apply writes. intros a n H x X G. change (resources v x) in G. unfold resources in G.
  cbn [In] in H. unpack; injection H as <- <-; unfold inside in *; cbn [atlas private_buffer]; unfold buffer_area; rewrite ?Count; cbn [arena_words copies_at];
    first [left; lia|right;left;lia|exfalso;lia].
Qed.
Ltac fresh_ok := unfold fresh; listing; intros y Y Same; unpack; try reflexivity; try contradiction; exfalso; vm_compute in Same; discriminate.
Lemma first_unshadowed j : ~ shadow (heap first_store) j.
Proof.
  intros (a & r & _ & _ & _ & _ & _ & Bad). revert Bad.
  change (m_aux (heap first_store) a) with (if ((64 <=? a) && (a <? 64+16))%bool then CNone else CNone).
  destruct (_ && _)%bool; discriminate.
Qed.
Ltac make_ok i :=
  match goal with |- _ \/ (exists t, back _ _ ?v = Some _ /\ _) => right; exists (make v i) end;
  split; [reflexivity|]; unfold recreated;
  split; [unfold save_input,layout_ok; vm_compute; intuition discriminate|]; split;
  [first [solve [right; exists (dst A); split; [listing; intuition|repeat split; reflexivity]] | left; split; [vm_compute; reflexivity|]; split; [reflexivity|]; split;
   [unfold vacant; split; [vm_compute;easy|]; split; [reflexivity|]; split;
    [intros r [<-|[]] _; vm_compute; intuition discriminate|intros j [[]|Sh]; first [contradiction (first_unshadowed j Sh)|destruct Sh as (a&r&_&_&_&_&_&Sh); discriminate]]|
    listing; intros y M; unpack; discriminate]]|];
  split; [vm_compute; reflexivity|]; split; [scratch_regs|]; split; [split; [draft_ok|vm_compute; easy]|]; split;
  [apply make_bytes; vm_compute;easy|];
  split; [listing; intros y Other; split; intro M; unpack; intuition discriminate|]; split; [saved_others|]; split; [fresh_ok|split; vm_compute; reflexivity].
Lemma model_recreate v L m z : creating atlas v L m z ->
  (back model remake v = None /\ stopped model remake v = Some F.Exhausted) \/
  exists t, back model remake v = Some t /\ recreated atlas v t L m z.
Proof.
  intro H. change (creates v L m z) in H. destruct H as [i| | |].
  - destruct i.
    + make_ok A.
    + make_ok B.
    + make_ok C.
    + make_ok D.
  - make_ok A.
  - make_ok A.
  - left; split; reflexivity.
Qed.
Lemma eq_sym_iff (a b : destination) : a = b <-> b = a. Proof. intuition. Qed.
Lemma captured_bytes v z : 1200 <= reg v RSP -> reg v RDI = addr (ident z) -> frame_law atlas v (capture v) (private_buffer atlas z).
Proof.
  intros High E. apply clobber_law; [assumption|reflexivity|]. intros x G. split; [reflexivity|]. intro N. apply write_bytes_outside.
  change (x < reg v RDI \/ reg v RDI+8 <= x). rewrite E.
  cbn [atlas private_buffer] in N. unfold buffer_area in N. cbn [arena_words copies_at] in N. lia.
Qed.
Ltac init_ok :=
  match goal with |- exists t, back _ _ ?v = Some _ /\ _ => exists (capture v) end;
  split; [reflexivity|]; unfold captured; do 3 (split; [vm_compute; reflexivity|]);
  split; [scratch_regs|]; split; [scratch_regs|]; split; [draft_ok|]; split; [apply captured_bytes; vm_compute;easy|];
  split; [split; [listing; intuition|image_ok]|]; split;
  [listing; intro y; split; [intro M|intros [M|[M Other]]]; unpack; subst; intuition discriminate|saved_others].
Lemma model_initial v z : capturing atlas v z -> exists t, back model native v = Some t /\ captured atlas v t z.
Proof.
  intro H. change (captures v z) in H. destruct H as [i| |].
  - destruct i. all: init_ok.
  - init_ok.
  - init_ok.
Qed.
Lemma dispatches v i : correct_tag v = true -> pick v = Some i -> rd v (buf i) = pc (dst i) -> deep v i = true ->
  resumes model jump v (pc (dst i)) (unwind_hw v i).
Proof.
  intros Tag Pick PC Deep. assert (E : dispatch v = Some (pc (dst i),unwind_hw v i)).
  { unfold dispatch. now rewrite Tag,Pick,Deep,PC. }
  split; [reflexivity|]. split; [|exact E].
  change (match dispatch v with Some _ => None | None => Some (refusal v) end = None).
  now rewrite E.
Qed.
Lemma restore_bytes v i : 1200 <= reg v RSP -> frame_law atlas v (unwind_hw v i)
  (fun x => thread_field atlas (th (dst i)) x \/ exists a, In a (ordinary_cells (dst i)) /\ inside a x).
Proof.
  intro High. unfold unwind_hw. cbv zeta. apply clobber_law; [exact High|reflexivity|]. apply writes. intros a n H x X G. cbn [In] in H.
  destruct H as [H|[H|[H|[H|[H|[H|[H|[]]]]]]]]; injection H as <- <-.
  all: try (left; change (128+16 <= x < 128+48); unfold inside in X; lia).
  all: right; eexists; split; [|exact X]; destruct i; vm_compute; intuition.
Qed.
Ltac deliver_hit v i z := split; [reflexivity|]; right; right; split; [vm_compute; reflexivity|];
  exists z,(unwind_hw v i); split; [split; [listing; intuition|vm_compute; reflexivity]|];
  split; [intros Bad; vm_compute in Bad; discriminate|];
  split; [apply (dispatches v i); vm_compute; reflexivity|]; apply jump_part; [|apply unwind_kept; vm_compute; split; discriminate]; unfold restored;
  do 2 (split; [split; [listing; intuition|image_ok]|]);
  split; [vm_compute; easy|];
  split; [vm_compute; reflexivity|]; split; [scratch_regs|]; do 4 (split; [vm_compute; reflexivity|]);
  split; [apply (restore_bytes v i); vm_compute; easy|]; split;
  [listing; intro y; split; [intro M|intros [M Bound]]; unpack;
   cbv [newer dst nv saved_regs block] in *; intuition (try congruence; lia)|
   listing; intros y M; unpack; image_ok].
Ltac hit v i := deliver_hit v i constr:(dst i).
Lemma model_nonlocal v : transferring atlas v -> transfer_reply atlas model v.
Proof.
  intro H. change (sends v) in H. destruct H.
  - hit loop_jump A.
  - deliver_hit second_jump A newer.
Qed.

Lemma reads_first v x : rd v 3080 = 896 -> rd v 896 = 1024 -> reads v (dst A) x ->
  3080 <= x < 3088 \/ 896 <= x < 904 \/ 1040 <= x < 1068 \/ 3328 <= x < 3336.
Proof.
  intros Origin Info R. apply (reads_bounds v (dst A) x _ _ Origin Info) in R.
  change (3080 <= x < 3088 \/ 896 <= x < 904 \/ 1040 <= x < 1068 \/
    exists n, (n < 1)%nat /\ 3328 + 8*Z.of_nat n <= x < 3328 + 8*Z.of_nat n + 8) in R.
  destruct R as [R|[R|[R|(n & Lt & R)]]]; lia.
Qed.

(** ## The second visit *)
(** The second visit in the fixture. *)
Example old_registered : registered atlas revisit (dst A).
Proof. listing. now left. Qed.
Example old_not_intact : ~ intact revisit (dst A).
Proof. intros (_ & _ & _ & S). destruct (S O 64 eq_refl) as [_ Bad]. vm_compute in Bad. discriminate. Qed.
Example only_old y : registered atlas revisit y -> y = dst A.
Proof. listing. intuition. Qed.
Example context_there : context_at atlas revisit (dst A).
Proof. vm_compute. easy. Qed.
Example snapshot_words : rd revisit 3328 = 99 /\ payload (dst A) = [64] /\ snap (dst A) = 3328 /\
  rd revisit (buf A+8) = 64 /\ rd pending_save (buf A+8) = 96.
Proof. vm_compute. easy. Qed.

Ltac spread := repeat match goal with
  | H : _ \/ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end.
Ltac apart := intros ? Kept Writes; spread; cbv [inside atlas thread_field private_buffer] in *; lia.

Lemma reads_newer v x : rd v 3080 = 896 -> rd v 896 = 1024 -> reads v newer x -> 3080 <= x < 3088 \/ 896 <= x < 904 \/ 1040 <= x < 1068 \/ 3328 <= x < 3336.
Proof. exact (reads_first v x). Qed.
Lemma cells_newer x : cell_bytes newer x -> 3088 <= x < 3112.
Proof.
  intros (a & I & R). change (In a [3088;3096;3104]) in I. unfold inside in R. cbn [In] in I. intuition lia.
Qed.

(** The program meets every input on the second visit. *)
Theorem second_create : creating atlas revisit Examples.none second_store newer /\ create_input atlas revisit newer.
Proof.
  split; [exact repeat_save|]. unfold create_input.
  split; [unfold save_input,layout_ok; vm_compute; intuition discriminate|].
  split; [intros [|[|n]] x E; cbn [newer payload nth_error] in E; try discriminate; injection E as <-; vm_compute; easy|].
  split.
  { right. exists (dst A). split; [exact old_registered|]. do 3 (split; [reflexivity|]).
    split; [split; [unfold layout_ok; vm_compute; intuition discriminate|split; [vm_compute; reflexivity|unfold jmp_header; vm_compute; easy]]|].
    reflexivity. }
  split.
  - intros x R W. assert (Far : 3080 <= x < 3112 \/ 896 <= x < 1068 \/ 3328 <= x < 3336).
    { destruct R as [R|R]; [apply reads_newer in R; [|vm_compute; reflexivity..]|apply cells_newer in R]; lia. }
    destruct W as [W|[W|(y & Reg & _ & W)]].
    + change (3112 <= x < 3112+8) in W. lia.
    + change (128+16 <= x < 128+48) in W. lia.
    + rewrite (only_old _ Reg) in W. change (131072-16 <= x < 131072+48) in W. lia.
  - intros y Reg Ne. rewrite (only_old _ Reg) in Ne. contradiction (Ne eq_refl).
Qed.
Lemma only_newer y : registered atlas second_stage y -> y = newer.
Proof. listing. intuition. Qed.
Theorem second_capture : capturing atlas second_stage newer /\ capture_input atlas second_stage newer.
Proof.
  split; [exact recapture|]. unfold capture_input.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [scratch_regs|]. split; [draft_ok|].
  split.
  - intros x [R|R] W; change (131072-16 <= x < 131072+48) in W;
      [apply reads_newer in R; [|vm_compute; reflexivity..]; lia|change (3112 <= x < 3112+8) in R; lia].
  - intros y Reg Ne. rewrite (only_newer _ Reg) in Ne. contradiction (Ne eq_refl).
Qed.
Lemma only_target y : registered atlas second_jump y -> y = newer.
Proof. listing. intuition. Qed.
Theorem second_transfer : transferring atlas second_jump /\ jump_input atlas second_jump.
Proof.
  split; [exact new_jump|]. intros _ z [Reg _]. rewrite (only_target _ Reg). clear Reg z.
  split; [image_ok|]. split; [hidden_ok|]. split; [vm_compute; reflexivity|]. split.
  - intros x C W. apply cells_newer in C. change (128+16 <= x < 128+48) in W. lia.
  - intros y RegY x D W. rewrite (only_target _ RegY) in D.
    assert (Far : 144 <= x < 176 \/ 3088 <= x < 3112).
    { destruct W as [W|C]; [left; change (128+16 <= x < 128+48) in W; lia|right; exact (cells_newer _ C)]. }
    destruct D as [R|[R|R]].
    + apply reads_newer in R; [|vm_compute; reflexivity..]. lia.
    + change (3112 <= x < 3112+8) in R. lia.
    + change (131072-16 <= x < 131072+48) in R. lia.
Qed.
(** ## The two visits

    The loop asks for its buffer twice, and the runtime captures twice. *)
Definition first_ask := prepare A alloc1.
Definition first_made := make first_ask A.
Definition first_native := publish first_made A.
(** In [drifted] a private word of the thread has changed since the first
    visit. In [lowered] the thread defers signals less deeply than when
    it made the buffer. *)
Definition drifted := put64 revisit (128 + native_at arena_words) 0.
Definition lowered := put64 second_jump (128 + depth_at arena_words) 0.
Inductive makes : machine -> (oid -> Prop) -> store -> destination -> Prop :=
| old_make v L m z : creates v L m z -> makes v L m z
| drifted_make : makes drifted Examples.none second_store newer.
Inductive jumps : machine -> Prop := old_jump v : sends v -> jumps v | shallow_jump : jumps lowered.

(** On a later visit the runtime compares the thread's two private words
    with the ones in the buffer that the slot holds. It finds the words at
    the offsets that the world states. *)
Definition agrees v z := (rd v (reg v RDI + native_at arena_words) =? native_top z) &&
  (read_at S32 (bytes v) (reg v RDI + roots_at arena_words) =? roots_size z).
Definition moved v := existsb (fun z => (slot z =? reg v RSI) && negb (agrees v z)) (map (decode v) (directory v)).
Definition refuses f v := (String.eqb f remake && moved v)%bool.
Definition strict : F.linkage := F.mkResumingLinkage (F.symbol_address model)
  (fun f v => if refuses f v then None else F.call_helper model f v)
  (fun f v => if refuses f v then Some mismatch else F.helper_stop model f v)
  (F.helper_resume model).
Definition loop_world := World issuing lends member candidate resources makes captures jumps (fun b x => b+16 <= x < b+48)
  arena_words (buffer_area arena_words).
(** The runtime refuses a creation exactly when the contract lets it. *)
Lemma moved_outdated v : moved v = true <-> outdated loop_world v.
Proof.
  unfold moved,outdated. rewrite existsb_exists. unfold agrees. split.
  - intros (z & Z & Bad). apply andb_prop in Bad as [At No]. apply Z.eqb_eq in At. exists z.
    split; [exact Z|]. split; [exact At|]. intros [A B].
    change (rd v (reg v RDI + native_at arena_words) = native_top z) in A.
    change (read_at S32 (bytes v) (reg v RDI + roots_at arena_words) = roots_size z) in B.
    rewrite A,B,!Z.eqb_refl in No. discriminate.
  - intros (z & Z & At & No). exists z. split; [exact Z|]. rewrite At,Z.eqb_refl. cbn [andb].
    apply negb_true_iff. apply not_true_iff_false. intro Good. apply No. apply andb_prop in Good as [A B].
    apply Z.eqb_eq in A,B. split; [exact A|exact B].
Qed.

Lemma strict_plain f v : f <> remake -> back strict f v = back model f v /\ stopped strict f v = stopped model f v.
Proof.
  intro No. unfold back,stopped,strict. cbn [F.call_helper F.helper_stop].
  assert (R : refuses f v = false) by (unfold refuses; now rewrite (proj2 (String.eqb_neq _ _) No)). now rewrite R.
Qed.
Lemma strict_same f v : ~ buffer_call f -> back strict f v = back R.arena_link f v /\ stopped strict f v = stopped R.arena_link f v.
Proof.
  intro No. destruct (strict_plain f v) as [-> ->]; [intro E; apply No; now left|]. now apply ordinary_back.
Qed.
(** The compiler's own helpers never jump. *)
Lemma model_stays f v : R.compiler_call f -> F.helper_resume model f v = None.
Proof.
  intro C. cbn [model F.helper_resume]. destruct (String.eqb_spec f jump) as [->|]; [|reflexivity].
  exfalso. revert C. vm_compute. intuition discriminate.
Qed.
(** We reuse [issuing_honest], and exchange only the three buffer functions. *)
Lemma loop_base : R.honest issuing strict.
Proof.
  apply (base_extends issuing R.arena_link strict); [exact arena_plain|reflexivity|exact strict_same|exact model_stays|exact issuing_honest].
Qed.

(** ## The contract holds *)
Lemma loop_registered v z : registered loop_world v z <-> registered atlas v z.
Proof. reflexivity. Qed.
Lemma stays v L m z : creates v L m z -> moved v = false.
Proof. intros [i| | |]; [destruct i|..]; vm_compute; reflexivity. Qed.
Lemma create_shape v L m z : creates v L m z -> 1200 <= reg v RSP <= 4096 /\ List.length (lowers z) = 5%nat /\
  (exists j, ident z = Oid (buf j) (num j)) /\ (rd v (slot z) = 0 -> exists fs, quiet v fs).
Proof.
  intros C. split; [destruct C as [i| | |]; [destruct i|..]; vm_compute; split; discriminate|].
  split; [destruct C as [i| | |]; reflexivity|]. split; [destruct C as [i| | |]; [now exists i|now exists A..]|].
  destruct C as [i| | |]; intro Empty.
  - destruct i; [exists [(3072,896)]|exists [(3072,896)]|exists [(2048,896);(3072,896)]|exists [(2048,896);(3072,896)]];
      (split; [left; vm_compute; reflexivity|]); intros p o I; cbn [In] in I; repeat destruct I as [I|I]; try contradiction; injection I as <- <-;
      (split; [first [left; vm_compute; reflexivity|right; right; left; vm_compute; reflexivity]|]); vm_compute; repeat split; reflexivity.
  - exists [(3072,896)]. split; [left; vm_compute; reflexivity|]. intros p o [I|[]]. injection I as <- <-.
    split; [left; vm_compute; reflexivity|]. vm_compute; repeat split; reflexivity.
  - exfalso. vm_compute in Empty. discriminate.
  - exists [(3072,896)]. split; [left; vm_compute; reflexivity|]. intros p o [I|[]]. injection I as <- <-.
    split; [left; vm_compute; reflexivity|]. vm_compute; repeat split; reflexivity.
Qed.
Lemma made_by v t : create_result v = Some t -> exists i, home i = reg v RSI /\ t = make v i.
Proof.
  unfold create_result. destruct (reg v R8 =? 1); [discriminate|]. destruct (candidates v) as [i|] eqn:E; [|discriminate].
  intro X. injection X as <-. apply find_some in E as [_ E]. apply Z.eqb_eq in E. now exists i.
Qed.
(** The two worlds differ only in the calls that they accept. *)
Lemma same_core v t L m z : create_core atlas v t L m z -> create_core loop_world v t L m z.
Proof. exact (fun X => X). Qed.
Lemma same_kept v t : heap_kept atlas v t -> heap_kept loop_world v t.
Proof. exact (fun X => X). Qed.
Lemma same_unchanged v t : heap_unchanged atlas v t -> heap_unchanged loop_world v t.
Proof. exact (fun X => X). Qed.
Lemma same_storage v t m z : new_storage atlas v t m z -> new_storage loop_world v t m z.
Proof. exact (fun X => X). Qed.
Lemma made_reply v L m z t : creates v L m z -> back model remake v = Some t -> recreated atlas v t L m z ->
  create_reply loop_world v t L m z.
Proof.
  intros C B Rec. destruct (create_shape _ _ _ _ C) as (High & Count & Name & Frames). destruct (made_by v t B) as (i & At & Eq).
  split; [exact (create_part atlas _ _ _ _ _ Rec)|]. destruct Rec as ((_ & _ & Sl & _) & _ & Ax & _ & [[_ (_ & _ & Hd & _)] _] & _).
  assert (Here : addr (ident z) = buf i) by (rewrite <- Ax,Eq; destruct i; reflexivity). split.
  - apply same_kept. rewrite Here in Hd. rewrite Eq in Hd |- *. exact (make_kept v i High Hd).
  - intro Empty. split; [|split; [reflexivity|exact Name]]. destruct (Frames Empty) as [fs Quiet]. apply same_storage.
    apply (model_storage v _ _ z i fs); [congruence|exact Here|exact Count|exact Empty|exact Quiet].
Qed.
Lemma remade v L m z : creating loop_world v L m z ->
  (back strict remake v = None /\ (stopped strict remake v = Some F.Exhausted \/
    (stopped strict remake v = Some mismatch /\ outdated loop_world v))) \/
  exists t, back strict remake v = Some t /\ create_reply loop_world v t L m z.
Proof.
  intro C. change (makes v L m z) in C. destruct C as [v L m z C|].
  - pose proof (stays _ _ _ _ C) as Same.
    assert (E : back strict remake v = back model remake v /\ stopped strict remake v = stopped model remake v).
    { unfold back,stopped,strict,refuses. cbn [F.call_helper F.helper_stop]. rewrite Same, andb_false_r. split; reflexivity. }
    destruct E as [-> ->]. destruct (model_recreate v L m z C) as [[B Out]|(t & B & Rec)]; [left; auto|].
    right. exists t. split; [exact B|exact (made_reply _ _ _ _ _ C B Rec)].
  - left. assert (M : moved drifted = true) by (vm_compute; reflexivity).
    split; [change ((if moved drifted then None else create_result drifted) = None); now rewrite M|]. right. split.
    + change ((if moved drifted then Some mismatch else stopped model remake drifted) = Some mismatch). now rewrite M.
    + now apply moved_outdated.
Qed.
Lemma sent v : transferring loop_world v -> transfer_reply loop_world strict v.
Proof.
  intro T. change (jumps v) in T. destruct T as [v T|].
  - exact (model_nonlocal v T).
  - split; [reflexivity|]. right. left. split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|]. exists newer.
    split; [split; [change (registered atlas lowered newer); listing; now left|vm_compute; reflexivity]|vm_compute; reflexivity].
Qed.
Lemma capture_shape v z : captures v z -> 1200 <= reg v RSP <= 4096 /\ exists i, reg v RDI = buf i.
Proof.
  intro C. split; [destruct C as [i| |]; [destruct i|..]; vm_compute; split; discriminate|].
  destruct C as [i| |]; [exists i; destruct i|exists A..]; vm_compute; reflexivity.
Qed.
Theorem loop_honest : honest loop_world strict.
Proof.
  constructor.
  - exact loop_base.
  - intros f v t No V Back. rewrite (proj1 (strict_same f v No)), <- (proj1 (ordinary_back f v No)) in Back.
    exact (ordinary_stable f v t V Back).
  - intros f v t No V Call z Reg x X. rewrite (proj1 (strict_same f v No)) in Call.
    assert (C : candidate v z) by (destruct Reg as [H|[H _]]; [exact (registered_range v z H)|exact H]).
    destruct C as [[_ [_ [Base _]]] _].
    assert (Big : 16 <= x) by (cbn [loop_world private_buffer] in X; unfold buffer_area in X; lia).
    unfold back,R.arena_link,R.arena_runtime in Call. cbn [F.call_helper] in Call. unfold R.reserve in Call.
    repeat match type of Call with context [if ?b then _ else _] => destruct b eqn:? end;
      try discriminate; injection Call as <-; try reflexivity.
    all: cbn [R.bump set_reg set_bytes bytes]; destruct (Z.eqb_spec x 8); [lia|reflexivity].
  - intros v L m z C _. destruct (remade v L m z C) as [Stop|(t & B & Reply)]; [now left|].
    right. exists t,z. split; [exact B|]. split; [apply same_refl|exact Reply].
  - intros v z C _. destruct (model_initial v z C) as (t & B & R). exists t. split; [exact B|]. apply (capture_part atlas); [exact R|].
    change (Some (capture v) = Some t) in B. injection B as <-. destruct (capture_shape v z C) as [High [i At]]. apply same_unchanged. exact (capture_unchanged v i High At).
  - intros v T _. exact (sent v T).
Qed.

(** ## The first visit

    The slot is empty and no buffer is registered. The program still has to
    show that its own words lie outside what the runtime writes. *)
Example none_yet y : ~ registered atlas first_ask y.
Proof. listing. intuition. Qed.
Theorem first_create : creating atlas first_ask Examples.none first_store (dst A) /\ create_input atlas first_ask (dst A).
Proof.
  split; [exact first_alloc|]. unfold create_input.
  split; [unfold save_input,layout_ok; vm_compute; intuition discriminate|].
  split; [intros [|[|n]] x E; cbn [dst payload nth_error] in E; try discriminate; injection E as <-; vm_compute; easy|].
  split; [left; vm_compute; reflexivity|].
  split.
  - intros x R W. assert (Far : 3080 <= x < 3112 \/ 896 <= x < 1068 \/ 3328 <= x < 3336).
    { destruct R as [R|(a & I & R)]; [apply reads_first in R; [|vm_compute; reflexivity..]; lia|].
      change (In a [3088;3096;3104]) in I. unfold inside in R. cbn [In] in I. intuition lia. }
    destruct W as [W|[W|(y & Reg & _)]].
    + change (3112 <= x < 3112+8) in W. lia.
    + change (128+16 <= x < 128+48) in W. lia.
    + exact (none_yet y Reg).
  - intros y Reg. contradiction (none_yet y Reg).
Qed.
Lemma only_first y : registered atlas first_native y -> y = dst A.
Proof. listing. intuition. Qed.
Theorem first_captures : capturing atlas first_native (dst A) /\ capture_input atlas first_native (dst A).
Proof.
  split; [exact first_capture|]. unfold capture_input.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [scratch_regs|]. split; [draft_ok|].
  split.
  - intros x [R|R] W; change (131072-16 <= x < 131072+48) in W;
      [apply reads_first in R; [|vm_compute; reflexivity..]; lia|change (3112 <= x < 3112+8) in R; lia].
  - intros y Reg Ne. rewrite (only_first _ Reg) in Ne. contradiction (Ne eq_refl).
Qed.

(** ## The loop as a whole

    One world grants both visits and the jump, and supplies every input
    that the contract asks for. One runtime meets the contract there.

    The first visit saves the root 64 and the word 64. The second saves the
    root 96 and the word 99 at the same address. Before the jump the program
    changes its root to 64 again, and it asks for the result zero. The jump
    resumes with the root 96, the word 99 and the result one. *)
Definition visited v z L m := creating loop_world v L m z /\ create_input loop_world v z /\
  exists t, back strict remake v = Some t.
Definition returned_once v z := capturing loop_world v z /\ capture_input loop_world v z /\
  exists t, back strict native v = Some t.
Lemma kept_inputs v z : (create_input atlas v z -> create_input loop_world v z) /\
  (capture_input atlas v z -> capture_input loop_world v z).
Proof. split; exact (fun H => H). Qed.
Lemma makes_at v t : moved v = false -> create_result v = Some t -> back strict remake v = Some t.
Proof. intros M E. change ((if moved v then None else create_result v) = Some t). now rewrite M. Qed.
Theorem loop_twice : honest loop_world strict /\
  rd first_ask (slot (dst A)) = 0 /\ visited first_ask (dst A) Examples.none first_store /\ returned_once first_native (dst A) /\
  rd revisit (slot newer) = addr (ident (dst A)) /\ registered loop_world revisit (dst A) /\ ~ intact revisit (dst A) /\
  visited revisit newer Examples.none second_store /\ returned_once second_stage newer /\
  transferring loop_world second_jump /\ jump_input loop_world second_jump /\
  pc newer = pc (dst A) /\ ordinary_lowers (dst A) = [64;3328;3336] /\ payload (dst A) = [64] /\
  rd second_jump 3088 = 64 /\ jump_value second_jump = 0 /\
  (exists t, resumes strict jump second_jump (pc newer) t /\ rd t 3088 = 96 /\ rd t 3328 = 99 /\ get_reg S32 RAX t = 1).
Proof.
  destruct first_create as [C1 I1], first_captures as [C2 I2], second_create as [C3 I3],
    second_capture as [C4 I4], second_transfer as [C5 I5].
  split; [exact loop_honest|]. split; [vm_compute; reflexivity|].
  split; [split; [exact (old_make _ _ _ _ C1)|split; [exact I1|]]|].
  { eexists. apply makes_at; [vm_compute; reflexivity|reflexivity]. }
  split; [split; [exact C2|split; [exact I2|eexists; reflexivity]]|].
  split; [vm_compute; reflexivity|]. split; [exact old_registered|]. split; [exact old_not_intact|].
  split; [split; [exact (old_make _ _ _ _ C3)|split; [exact I3|]]|].
  { eexists. apply makes_at; [vm_compute; reflexivity|reflexivity]. }
  split; [split; [exact C4|split; [exact I4|eexists; reflexivity]]|].
  split; [exact (old_jump _ C5)|]. split; [exact I5|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  destruct (nonlocal _ _ loop_honest _ (old_jump _ C5) I5) as [_ [[Stop _]|[[Stop _]|(_ & z & t & [Reg _] & _ & Go & Re)]]].
  - exfalso. vm_compute in Stop. discriminate.
  - exfalso. vm_compute in Stop. discriminate.
  - pose proof (only_target z Reg) as E. subst z. exists t. split; [exact Go|].
    destruct Re as ([_ (_ & _ & _ & Snap)] & _ & Res & _ & _ & _ & _ & Roots & _).
    split; [exact (f_equal (hd 0) Roots)|]. split; [exact (proj2 (Snap O 99 eq_refl))|]. exact Res.
Qed.

(** ## Ordinary helpers between the visits

    The loop allocates and polls before it reaches the setjmp again. The
    contract, and not the fixture, keeps the first buffer through both
    calls. Then the code copies a new snapshot, and the second visit finds
    the same buffer in the slot. *)
Lemma images_there : intact loop_save (dst A) /\ intact loop_again (dst A) /\ intact poll_input (dst A).
Proof. split; [image_ok|split; image_ok]. Qed.
Lemma buffers_there : registered atlas loop_save (dst A) /\ registered atlas loop_again (dst A) /\ registered atlas poll_input (dst A).
Proof. split; [listing; left; reflexivity|]. split; listing; left; reflexivity. Qed.
Lemma alloc_back : back strict "filc_allocate" loop_again = Some alloc2.
Proof. rewrite (proj1 (strict_plain "filc_allocate" _ ltac:(discriminate))). reflexivity. Qed.
Lemma poll_back : back strict Amd64Poll.poll_helper poll_input = Some poll_input.
Proof. rewrite (proj1 (strict_plain Amd64Poll.poll_helper _ ltac:(discriminate))). reflexivity. Qed.
Lemma copy_keeps : preserved atlas poll_input revisit.
Proof. intro y. listing. reflexivity. Qed.
Theorem helpers_between : exists u,
  registered loop_world loop_save (dst A) /\ intact loop_save (dst A) /\
  R.checked_input (base loop_world) "filc_allocate" loop_again /\
  back strict "filc_allocate" loop_again = Some alloc2 /\ stable loop_world loop_again alloc2 /\
  R.checked_input (base loop_world) Amd64Poll.poll_helper poll_input /\
  back strict Amd64Poll.poll_helper poll_input = Some u /\ stable loop_world poll_input u /\
  registered loop_world alloc2 (dst A) /\ intact alloc2 (dst A) /\
  registered loop_world u (dst A) /\ intact u (dst A) /\
  resaved loop_world (slot newer) u revisit /\ visited revisit newer Examples.none second_store.
Proof.
  destruct images_there as (Good1 & Good0 & Good2), buffers_there as (Reg1 & Reg0 & Reg2).
  assert (Al : R.checked_input (base loop_world) "filc_allocate" loop_again) by (right; left; reflexivity).
  assert (Po : R.checked_input (base loop_world) Amd64Poll.poll_helper poll_input) by (left; reflexivity).
  assert (S1 : stable loop_world loop_again alloc2).
  { exact (keeps _ _ loop_honest _ _ _ (arena_plain "filc_allocate" loop_again (R.checked_valid issuing "filc_allocate" loop_again Al)) Al alloc_back). }
  assert (S2 : stable loop_world poll_input poll_input).
  { exact (keeps _ _ loop_honest _ _ _ (arena_plain Amd64Poll.poll_helper poll_input (R.checked_valid issuing Amd64Poll.poll_helper poll_input Po)) Po poll_back). }
  exists poll_input.
  split; [exact Reg1|]. split; [exact Good1|].
  split; [exact Al|]. split; [exact alloc_back|]. split; [exact S1|].
  split; [exact Po|]. split; [exact poll_back|]. split; [exact S2|].
  split; [exact (proj2 (proj1 S1 (dst A)) Reg0)|]. split; [exact (proj1 (proj2 S1) (dst A) (conj Reg0 Good0))|].
  split; [exact (proj2 (proj1 S2 (dst A)) Reg2)|]. split; [exact (proj1 (proj2 S2) (dst A) (conj Reg2 Good2))|].
  split.
  - apply preserved_resaved. exact copy_keeps.
  - destruct second_create as [C I]. split; [exact (old_make _ _ _ _ C)|]. split; [exact I|].
    eexists. apply makes_at; [vm_compute; reflexivity|reflexivity].
Qed.

(** ## The two assertions

    The program supplies its whole input at [drifted] too, and the runtime
    stops there. At [lowered] the token is good and its buffer is
    registered, and the runtime stops as well. *)
Theorem drifted_stops : creating loop_world drifted Examples.none second_store newer /\
  create_input loop_world drifted newer /\ outdated loop_world drifted /\
  back strict remake drifted = None /\ stopped strict remake drifted = Some mismatch.
Proof.
  destruct (remade drifted _ _ _ drifted_make) as [[B [S|[S Out]]]|(t & B & _)].
  - exfalso. vm_compute in S. discriminate.
  - split; [exact drifted_make|]. split; [|exact (conj Out (conj B S))]. clear B S Out.
    assert (Only : forall y, registered atlas drifted y -> y = dst A) by (listing; intuition).
    apply (proj1 (kept_inputs drifted newer)). unfold create_input.
    split; [unfold save_input,layout_ok; vm_compute; intuition discriminate|].
    split.
    { intros i x E. change (nth_error [99] i = Some x) in E. destruct i as [|i]; [|destruct i; discriminate E].
      injection E as <-. split; vm_compute; reflexivity. }
    split.
    { right. exists (dst A). split; [change (registered atlas drifted (dst A)); listing; left; reflexivity|]. do 3 (split; [reflexivity|]).
      split; [split; [unfold layout_ok; vm_compute; intuition discriminate|split; [vm_compute; reflexivity|unfold jmp_header; vm_compute; repeat split; discriminate]]|reflexivity]. }
    split.
    + intros x R W. assert (Far : 3080 <= x < 3112 \/ 896 <= x < 1068 \/ 3328 <= x < 3336).
      { destruct R as [R|R]; [apply reads_newer in R; [|vm_compute; reflexivity..]|apply cells_newer in R]; lia. }
      destruct W as [W|[W|(y & Reg & _ & W)]].
      * change (3112 <= x < 3112+8) in W. lia.
      * change (128+16 <= x < 128+48) in W. lia.
      * rewrite (Only _ Reg) in W. change (131072-16 <= x < 131072+48) in W. lia.
    + intros y Reg Ne. rewrite (Only _ Reg) in Ne. contradiction (Ne eq_refl).
  - exfalso. change ((if moved drifted then None else create_result drifted) = Some t) in B.
    replace (moved drifted) with true in B by (vm_compute; reflexivity). discriminate.
Qed.
Lemma only_shallow y : registered atlas lowered y -> y = newer.
Proof. listing. intuition. Qed.
Lemma shallow_input : jump_input loop_world lowered.
Proof.
  intros _ z [Reg _]. change (registered atlas lowered z) in Reg. rewrite (only_shallow _ Reg). clear Reg z.
  split; [image_ok|]. split; [hidden_ok|]. split; [vm_compute; reflexivity|]. split.
  - intros x C W. apply cells_newer in C. change (128+16 <= x < 128+48) in W. lia.
  - intros y RegY x D W. change (registered atlas lowered y) in RegY. rewrite (only_shallow _ RegY) in D.
    assert (Far : 144 <= x < 176 \/ 3088 <= x < 3112).
    { destruct W as [W|C]; [left; change (128+16 <= x < 128+48) in W; lia|right; exact (cells_newer _ C)]. }
    destruct D as [R|[R|R]].
    + apply reads_newer in R; [|vm_compute; reflexivity..]. lia.
    + change (3112 <= x < 3112+8) in R. lia.
    + change (131072-16 <= x < 131072+48) in R. lia.
Qed.
Theorem shallow_stops : transferring loop_world lowered /\ jump_input loop_world lowered /\ correct_tag lowered = true /\
  resolve loop_world lowered (target_word lowered) newer /\ shallow loop_world lowered newer /\
  stopped strict jump lowered = Some mismatch /\ forall k t, ~ resumes strict jump lowered k t.
Proof.
  assert (Res : resolve loop_world lowered (target_word lowered) newer).
  { split; [change (registered atlas lowered newer); listing; left; reflexivity|vm_compute; reflexivity]. }
  assert (Low : shallow loop_world lowered newer) by (vm_compute; reflexivity).
  assert (Tag : correct_tag lowered = true) by (vm_compute; reflexivity).
  split; [exact shallow_jump|]. split; [exact shallow_input|]. split; [exact Tag|]. split; [exact Res|]. split; [exact Low|].
  assert (Stop : stopped strict jump lowered = Some mismatch) by (vm_compute; reflexivity).
  split; [exact Stop|]. intros k t (_ & No & _). congruence.
Qed.

(** ## The laws *)
Lemma decoded_slot v i : slot (decode v i) = home i.
Proof. destruct i; cbn [decode]; try destruct (rd v (buf A+8) =? 96); reflexivity. Qed.
Lemma decoded_ident v i : addr (ident (decode v i)) = buf i.
Proof. destruct i; cbn [decode]; try destruct (rd v (buf A+8) =? 96); reflexivity. Qed.
Lemma home_one i j : home i = home j -> i = j.
Proof. destruct i,j; intro E; try reflexivity; exfalso; vm_compute in E; discriminate. Qed.
(** The arguments and one snapshot word identify each call. *)
Definition named v := match find (fun i => buf i =? reg v RDI) indices with
  | Some A => if rd v 3328 =? 99 then newer else dst A | Some i => dst i | None => newer end.
Definition made_for v := match find (fun i => home i =? reg v RSI) indices with
  | Some A => if rd v 3328 =? 99 then newer else dst A | Some i => dst i | None => newer end.
Ltac by_words f := unfold f; match goal with |- _ = match ?x with _ => _ end =>
    let r := eval vm_compute in x in replace x with r by (vm_compute; reflexivity) end;
  try reflexivity; match goal with |- _ = (if ?b then _ else _) =>
    let r := eval vm_compute in b in replace b with r by (vm_compute; reflexivity) end; reflexivity.
Lemma capture_named v z : captures v z -> z = named v.
Proof. intros [i| |]; [destruct i|..]; by_words named. Qed.
Lemma make_named v L m z : makes v L m z -> z = made_for v.
Proof. intros [v' L' m' z' [i| | |]|]; [destruct i|..]; by_words made_for. Qed.
Theorem loop_registry : registry_law loop_world.
Proof.
  constructor.
  - intros v y z Y Z Same. change (member v y) in Y. change (member v z) in Z.
    apply in_map_iff in Y as (i & <- & _), Z as (j & <- & _).
    rewrite !decoded_slot in Same. now rewrite (home_one _ _ Same).
  - intros v z Z. change (member v z) in Z. apply in_map_iff in Z as (i & <- & Live).
    apply filter_In in Live as [_ Live]. apply andb_prop in Live as [Live _]. unfold live in Live.
    repeat (apply andb_prop in Live as [Live ?]).
    rewrite decoded_slot,decoded_ident. lia.
  - intros v z Z. change (member v z) in Z. apply in_map_iff in Z as (i & <- & Live).
    apply filter_In in Live as [_ Live]. apply andb_prop in Live as [_ Held]. unfold holds in Held.
    destruct (list_eq_dec _ _ _) as [E|]; [exact E|discriminate Held].
Qed.
Theorem loop_grants : grant_law loop_world.
Proof.
  constructor.
  - exact arena_plain.
  - intros v L m y L' m' z Y Z. now rewrite (make_named _ _ _ _ Y),(make_named _ _ _ _ Z).
  - intros v y z Y Z. now rewrite (capture_named _ _ Y),(capture_named _ _ Z).
Qed.
Theorem loop_footprint : footprint_law loop_world.
Proof. apply arena_footprint. Qed.

(** ## Storage that the contract refuses

    At the first visit the program holds the object at 64, and its frame
    holds the pointer to it. We write down that heap and the running call.
    Then we let a runtime put the new buffer in the wrong place. *)
Definition object64 := Oid 64 0.
Definition tracked64 := H.plain (fun b => b = object64).
Definition nothing := H.plain (fun _ => False).
Lemma empty_history : R.arena_history loop_start no_memory.
Proof.
  constructor; [|intros x _; split; [change (0 <= 0 < 256); lia|split; [reflexivity|now left]]|discriminate|vm_compute; reflexivity|reflexivity].
  intros x X. split; [|reflexivity]. change (m_bytes no_memory x) with 0. rewrite Z.add_0_r.
  transitivity (bytes blank x).
  - change (bytes loop_start x) with (bytes root x). apply scatter_off.
    intros a n I. cbn [In app frame_words] in I. repeat destruct I as [I|I]; try contradiction; injection I as <- _; lia.
  - cbn [blank mkMachine bytes]. destruct (Z.eqb_spec x 8); [lia|reflexivity].
Qed.
Lemma grown v b m : R.arena_history v m -> R.cursor v = b -> R.slot_base b ->
  ((R.reg64_at v RSI =? 16) && (128 <=? R.reg64_at v RSP) && (128 <=? R.reg64_at v RDI))%bool = true ->
  R.arena_history (R.bump v b) (allocated m request16 b).
Proof.
  intros Hist Cur Slot Args.
  assert (Run : R.reserve v = Some (R.bump v b)).
  { unfold R.reserve. rewrite Cur. apply andb_prop in Args as [Args A3]. apply andb_prop in Args as [A1 A2].
    replace ((b =? 64) || (b =? 96))%bool with true by (destruct Slot as [->| ->]; reflexivity). now rewrite A1,A2,A3. }
  destruct (R.arena_reserve nothing false v _ ltac:(discriminate) Run) as [_ Grow].
  assert (Base : R.reg64_at (R.bump v b) RAX + 16 = b) by (destruct Slot as [->| ->]; reflexivity).
  destruct (Grow m (fun _ => false) (fun _ => 0) Hist) as (_ & _ & _ & _ & Next & _).
  - split; [intros k i []|]. split; [intros k i []|intros b' obj []].
  - apply R.arena_heap; [exact Hist|intros k i []|intros b' obj []].
  - rewrite Base in Next. apply andb_prop in Args as [Args _]. apply andb_prop in Args as [Size _]. apply Z.eqb_eq in Size.
    rewrite Size in Next. exact Next.
Qed.
(** The heap state lies in 112 bytes, so we can compare two states there by
    computation. *)
Lemma low_check v t : forallb (fun n => (bytes t (Z.of_nat n) =? bytes v (Z.of_nat n)) && Bool.eqb (mapped t (Z.of_nat n)) (mapped v (Z.of_nat n)))%bool
  (seq 0 112) = true -> forall x, 0 <= x < 112 -> agree_at v t x.
Proof.
  rewrite forallb_forall. intros All x X. specialize (All (Z.to_nat x) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in All by lia. apply andb_prop in All as [B M]. split; [now apply Z.eqb_eq|now apply Bool.eqb_prop].
Qed.
Lemma alloc1_history : R.arena_history alloc1 one_object.
Proof. apply grown; [exact empty_history|vm_compute; reflexivity|now left|vm_compute; reflexivity]. Qed.
Lemma first_history : R.arena_history first_ask one_object.
Proof. apply (arena_keep alloc1); [exact alloc1_history|]. apply low_check. vm_compute. reflexivity. Qed.
Lemma top_root v m : R.top v = 3072 -> origin_now v = 896 -> R.ordinary v 1024 0 -> rd v 896 = 1024 ->
  Amd64Step.accessible S64 3088 v = true -> rd v 3088 = 64 -> R.rooted issuing tracked64 v (origin_now v) m.
Proof.
  intros Top Or Ord Info Open Word. split; [intros k i []|]. split; [intros k i []|]. intros b obj -> _. apply R.direct.
  exists 3072,896. split; [unfold R.linked_frame; rewrite Top,Or; apply R.current; discriminate|].
  split; [discriminate|]. change (R.word_at v 896) with (rd v 896). rewrite Info.
  split; [exists (Some ("f","c")); right; now left|]. exists 0. split; [exact Ord|]. split; [exact Open|exact Word].
Qed.
Lemma first_rooted : R.rooted issuing tracked64 first_ask (origin_now first_ask) one_object.
Proof. apply top_root; vm_compute; easy. Qed.
Lemma slots64 m : slotted tracked64 m (fun _ => false) (fun _ => 0).
Proof. intros b obj -> _. split; [now left|split; reflexivity]. Qed.
Lemma first_heap : H.heap_on tracked64 one_object (fun _ => false) (fun _ => 0) first_ask.
Proof. apply issuing_heap; [exact first_history|intros k i []|apply slots64|intros k i []]. Qed.
(** The running call entered with its stack pointer at 4000. Its frame lies
    below that address. *)
Definition entry_machine := mkMachine (fun r => match r with RSP => 4000 | RDI => 128 | _ => 0 end)
  (fun _ => false) (fun x => if x =? 128 then 112 else if x =? 129 then 128 else 0) (fun _ => true).
Definition running_call := SelectTerms.mkFunctionCall "f" R.ArenaEntry.f [] one_object entry_machine.
Lemma no_frames p o : ~ R.linked_frame entry_machine (R.saved_origin entry_machine) p o.
Proof.
  unfold R.linked_frame. replace (R.top entry_machine) with 0 by (vm_compute; reflexivity).
  intro C. remember 0 as h eqn:E. induction C as [Bad|]; [contradiction|now apply IHC].
Qed.
Lemma running_lent : lending loop_world first_ask running_call.
Proof.
  split; [vm_compute; easy|]. intros x P. unfold pool in P. split; [|intros (p & o & L & _); exact (no_frames p o L)].
  change (~ (112 <= x < 4008 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
Qed.
(** The bad runtime puts the buffer at [b] and otherwise does all that the
    good one does. Its reply passes every clause of [create_core]. *)
Definition bad_site b := Dest (Oid b 0) 128 3072 (home A) 4200 (nv A) [64;3328;3336;b;0] 2 3328 [64] 3584 2 1 1.
Definition bad_make b := let v := first_ask in clobber (regs v) b (scatter v [(120,1);(b-16,b);(b-8,b+7*2^55);(home A,b);
  (b+8,64);(b+16,3328);(b+24,3336);(b+32,b);(b+40,0)]).
(** [aged] names the same address as the good buffer, with a later
    generation. *)
Definition aged := Dest (Oid (buf A) 1) 128 3072 (home A) 4200 (nv A) [64;3328;3336;buf A;0] 2 3328 [64] 3584 2 1 1.
Ltac core_with law := unfold create_core;
  split; [left; split; [vm_compute; reflexivity|]; split; [reflexivity|]; split;
    [unfold vacant; split; [vm_compute; easy|]; split; [reflexivity|]; split;
      [intros r [<-|[]] _; vm_compute; intuition discriminate|
       intros j [[]|Sh]; contradiction (first_unshadowed j Sh)]|
     intros y Y; contradiction (none_yet y Y)]|];
  split; [vm_compute; reflexivity|]; split; [scratch_regs|];
  split; [split; [split; [vm_compute; easy|]; unfold intact; split; [unfold layout_ok; vm_compute; intuition discriminate|];
     split; [vm_compute; reflexivity|]; split; [unfold jmp_header; vm_compute; easy|];
     intros [|[|n]] x E; cbn [bad_site aged dst payload nth_error] in E; try discriminate; injection E as <-; vm_compute; easy|vm_compute; easy]|];
  split; [law|];
  split; [listing; intros y Other; split; intro M; unpack; intuition discriminate|];
  split; [intros y [Y _]; contradiction (none_yet y Y)|];
  split; [unfold fresh; listing; intros y Y; contradiction|split; vm_compute; reflexivity].
Ltac bad_law := unfold bad_make; cbv zeta; apply clobber_law; [vm_compute; discriminate|reflexivity|]; apply writes;
    intros a n I x X G; change (resources first_ask x) in G; unfold resources in G; change (reg first_ask RSP) with 3008 in G;
    cbn [In] in I; repeat destruct I as [I|I]; try contradiction; injection I as <- <-; unfold inside in X;
    cbn [atlas private_buffer thread_field]; unfold buffer_area; cbn [bad_site ident addr lowers List.length arena_words copies_at slot];
    change (home A) with 3112 in *; unfold inside;
    first [left; lia|right; left; lia|exfalso; lia].
Ltac bad_core := core_with bad_law.
(** Both bad identities are also unknown to the base world. We therefore
    refuse [new_storage] itself, which says nothing about issuance. *)
Theorem object_overlap : same_site (bad_site 48) (dst A) /\
  create_core loop_world first_ask (bad_make 48) Examples.none first_store (bad_site 48) /\
  object_region object64 (m_regions (heap first_store)) = Some (mkRegion object64 80 Heap Live) /\
  (forall x, 64 <= x < 80 -> private_buffer loop_world (bad_site 48) x) /\
  ~ new_storage loop_world first_ask (bad_make 48) one_object (bad_site 48) /\
  ~ create_reply loop_world first_ask (bad_make 48) Examples.none first_store (bad_site 48).
Proof.
  split; [repeat split|]. split; [apply same_core; bad_core|].
  split; [reflexivity|]. split; [intros x X; change (48-16 <= x < 48+8+8*5); lia|].
  assert (No : ~ new_storage loop_world first_ask (bad_make 48) one_object (bad_site 48)).
  { intros (_ & _ & Sep). destruct (Sep tracked64 _ _ first_history first_rooted first_heap) as [Obj _].
    destruct (Obj 64 ltac:(change (48-16 <= 64 < 48+8+8*5); lia)) as [_ Away].
    destruct (Away object64 _ eq_refl eq_refl) as [Out _]. change (64 < 64-16 \/ 80 <= 64) in Out. lia. }
  split; [exact No|]. intros (_ & _ & New). exact (No (proj1 (New ltac:(vm_compute; reflexivity)))).
Qed.
Theorem frame_overlap : same_site (bad_site 3216) (dst A) /\
  create_core loop_world first_ask (bad_make 3216) Examples.none first_store (bad_site 3216) /\
  lending loop_world first_ask running_call /\ SelectRep.reserved (SelectTerms.call_machine running_call) 3216 /\
  ~ new_storage loop_world first_ask (bad_make 3216) one_object (bad_site 3216) /\
  ~ create_reply loop_world first_ask (bad_make 3216) Examples.none first_store (bad_site 3216).
Proof.
  split; [repeat split|]. split; [apply same_core; bad_core|].
  assert (Res : SelectRep.reserved (SelectTerms.call_machine running_call) 3216) by (left; vm_compute; easy).
  split; [exact running_lent|]. split; [exact Res|].
  assert (No : ~ new_storage loop_world first_ask (bad_make 3216) one_object (bad_site 3216)).
  { intros (_ & _ & Sep). destruct (Sep tracked64 _ _ first_history first_rooted first_heap) as [_ Fr].
    apply (proj1 (Fr running_call running_lent 3216 ltac:(change (3216-16 <= 3216 < 3216+8+8*5); lia))).
    now apply R.protect_reserved. }
  split; [exact No|]. intros (_ & _ & New). exact (No (proj1 (New ltac:(vm_compute; reflexivity)))).
Qed.
(** A handle is an address with a generation. The good machine state, read
    as the buffer [aged], passes the core and the clause about storage. The
    base world has issued this address only with generation zero, so the
    contract refuses the reply. *)
Theorem generation_refused : addr (ident aged) = addr (ident (dst A)) /\ ident aged <> ident (dst A) /\
  create_core loop_world first_ask (make first_ask A) Examples.none (Store one_object 1) aged /\
  new_storage loop_world first_ask (make first_ask A) one_object aged /\
  R.issued issuing JumpBuffer (ident (dst A)) /\ ~ R.issued issuing JumpBuffer (ident aged) /\
  ~ create_reply loop_world first_ask (make first_ask A) Examples.none (Store one_object 1) aged.
Proof.
  split; [reflexivity|]. split; [discriminate|].
  split; [apply same_core; core_with ltac:(apply make_bytes; [vm_compute; discriminate|reflexivity..])|].
  split.
  { apply same_storage. apply (model_storage _ _ _ aged A [(3072,896)]); [reflexivity|reflexivity|reflexivity|vm_compute; reflexivity|].
    split; [left; vm_compute; reflexivity|]. intros p o [I|[]]. injection I as <- <-.
    split; [left; vm_compute; reflexivity|]. vm_compute; repeat split; reflexivity. }
  split; [split; [reflexivity|now exists A]|].
  assert (No : ~ R.issued issuing JumpBuffer (ident aged)) by (intros [_ [[] E]]; discriminate E).
  split; [exact No|]. intros (_ & _ & New). exact (No (proj2 (New ltac:(vm_compute; reflexivity)))).
Qed.
(** The model always reuses the same place for a site, so the check on old
    handles matters. The good runtime passes at the first visit, and [held]
    applies there. The program then tracks its object and the new handle. *)
Definition with_handle := hold tracked64 (ident (dst A)).
Theorem held_applies : exists t, back strict remake first_ask = Some t /\
  new_storage loop_world first_ask t one_object (dst A) /\ lending loop_world first_ask running_call /\
  H.handles with_handle JumpBuffer (Oid 131072 0) /\ R.represents_memory issuing t one_object /\
  R.keeps_heap issuing tracked64 (lending loop_world first_ask) first_ask t one_object (fun _ => false) (fun _ => 0)
    with_handle one_object (fun _ => false) (fun _ => 0).
Proof.
  destruct first_create as [C I].
  destruct (remade _ _ _ _ (old_make _ _ _ _ C)) as [[No _]|(t & B & Re)].
  - exfalso. rewrite (makes_at first_ask (make first_ask A)) in No; [discriminate|vm_compute; reflexivity|reflexivity].
  - assert (Empty : rd first_ask (slot (dst A)) = 0) by (vm_compute; reflexivity).
    exists t. split; [exact B|]. split; [exact (proj1 (proj2 (proj2 Re) Empty))|]. split; [exact running_lent|].
    split; [right; split; reflexivity|].
    apply (held loop_world first_ask t _ _ _ tracked64 _ _ loop_footprint Re Empty first_history first_rooted first_heap).
    intros c L. exact (issuing_apart c _ _ _ _ _ L first_history (slots64 one_object)).
Qed.

(** ## The first argument of [_setjmp]

    Native code gets the buffer as its first argument. A reader that takes
    it for the thread finds the word behind the saved return address, and
    takes that word for the top frame. At the first visit it reads 3328, but
    the running frame is at 3072. No root is reachable from there, so a
    promise that starts from such roots would say nothing about the object
    at 64. [heap_unchanged] does not look for roots. It keeps the object and
    the handle of the buffer. *)
Theorem capture_register : R.top first_native = 3328 /\ rd first_native (128+16) = 3072 /\
  ~ R.rooted issuing tracked64 first_native (origin_now first_native) one_object.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. intros (_ & _ & Live).
  specialize (Live object64 _ eq_refl eq_refl).
  assert (Chain := chain_in first_native (R.top first_native) (origin_now first_native) [(3328,96);(64,0)]
    ltac:(left; vm_compute; reflexivity)
    ltac:(intros p o [I|[I|[]]]; injection I as <- <-; [right; right; left; vm_compute; reflexivity|left; vm_compute; reflexivity])).
  assert (NoList : forall p o i, R.linked_frame first_native (origin_now first_native) p o -> o <> 0 -> ~ R.listed issuing o i).
  { intros p o i C NZ [key L]. destruct (Chain p o C) as [E|[E|[]]]; injection E as <- <-; [|now apply NZ].
    change (In (key,96,i) R.arena_origins) in L. cbv [R.arena_origins R.sample_origins R.sample_address In app] in L.
    repeat destruct L as [L|L]; try contradiction; injection L; intros; discriminate. }
  remember object64 as b eqn:Eb. clear Eb.
  induction Live as [b (p & o & C & NZ & L & _)|b (p & o & C & NZ & L & _)|n g flag E|b obj a d target _ IH _ _ _ _ _ _].
  - exact (NoList p o _ C NZ L).
  - exact (NoList p o _ C NZ L).
  - discriminate E.
  - exact IH.
Qed.
Lemma handle_there : R.authorized issuing with_handle.
Proof. intros k i [[]|[-> ->]]. split; [reflexivity|now exists A]. Qed.
Theorem capture_keeps : exists t, back strict native first_native = Some t /\ R.arena_history t one_object /\
  R.keeps_heap issuing with_handle (lending loop_world first_native) first_native t one_object (fun _ => false) (fun _ => 0)
    with_handle one_object (fun _ => false) (fun _ => 0).
Proof.
  destruct first_captures as [C I]. destruct (initial _ _ loop_honest _ _ C I) as (t & B & _ & _ & _ & _ & _ & _ & Kept).
  exists t. split; [exact B|].
  assert (Hist : R.arena_history first_native one_object).
  { apply (arena_keep first_ask); [exact first_history|]. apply low_check. vm_compute. reflexivity. }
  apply (Kept with_handle); [exact Hist|exact handle_there|].
  apply issuing_heap; [exact Hist|exact handle_there|exact (slots64 one_object)|].
  intros k i [[]|[-> ->]]. vm_compute. intuition discriminate.
Qed.

(** ## The first argument of the jump

    The jump gets the thread first and the buffer second. So the collector's
    roots come from the running frame, and the promise about the heap applies
    as it stands. We check it at the jump of the loop. By then the program
    has allocated twice and has stored 42 in its first object. *)
Definition two_objects := allocated one_object request16 96.
Definition jump_memory := store_bytes two_objects 64 8 42.
Lemma jump_history : R.arena_history second_jump jump_memory.
Proof.
  assert (Two : R.arena_history alloc2 two_objects).
  { apply grown; [|vm_compute; reflexivity|now right|vm_compute; reflexivity].
    apply (arena_keep alloc1); [exact alloc1_history|]. apply low_check. vm_compute. reflexivity. }
  apply (arena_keep (put64 alloc2 64 42)); [|apply low_check; vm_compute; reflexivity].
  change jump_memory with (store_bytes two_objects 64 (Z.of_nat (size_bytes S64)) 42).
  assert (There : object_region object64 (m_regions two_objects) = Some (R.slot_object 64)) by (vm_compute; reflexivity).
  generalize dependent alloc2. intros v Two.
  apply (R.arena_store v (put64 v 64 42) two_objects object64 (R.slot_object 64) 64 S64 42 Two); [now left|exact There|..];
    [vm_compute; discriminate|vm_compute; discriminate|reflexivity|reflexivity].
Qed.
Theorem jump_keeps : R.top second_jump = rd second_jump (128+16) /\ R.top second_jump = 3072 /\
  R.rooted issuing tracked64 second_jump (origin_now second_jump) jump_memory /\
  exists t, resumes strict jump second_jump (pc newer) t /\ R.arena_history t jump_memory /\
    R.keeps_heap issuing tracked64 (lending loop_world second_jump) second_jump t jump_memory (fun _ => false) (fun _ => 0)
      tracked64 jump_memory (fun _ => false) (fun _ => 0).
Proof.
  assert (Roots : R.rooted issuing tracked64 second_jump (origin_now second_jump) jump_memory) by (apply top_root; vm_compute; easy).
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [exact Roots|].
  destruct second_transfer as [C I].
  destruct (nonlocal _ _ loop_honest _ (old_jump _ C) I) as [_ [[Stop _]|[[Stop _]|(_ & z & t & [Reg _] & _ & Go & Re)]]].
  - exfalso. vm_compute in Stop. discriminate.
  - exfalso. vm_compute in Stop. discriminate.
  - pose proof (only_target z Reg) as E. subst z. exists t. split; [exact Go|].
    destruct Re as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Kept). apply (Kept tracked64); [exact jump_history|exact Roots|].
    apply issuing_heap; [exact jump_history|intros k i []|exact (slots64 jump_memory)|intros k i []].
Qed.

(** ## A hole in the description of a buffer

    Suppose a world says that a buffer occupies its header and the copies of
    the roots, and leaves out the registers in between. Let the registers
    take 64 bytes. A buffer at 48 then covers the program's object at 64, and
    the clause about objects does not notice. [footprint_law] refuses this
    world, because it demands the whole interval. *)
Definition wide_words := PrivateWords 24 32 40 48 64.
Definition holey := World issuing lends member candidate resources makes captures jumps (fun b x => b+16 <= x < b+48) wide_words
  (fun z x => addr (ident z)-16 <= x < addr (ident z) \/
    addr (ident z)+64 <= x < addr (ident z)+64+8*Z.of_nat (List.length (lowers z))).
Theorem hole_hides_object :
  (forall z x, private_buffer holey z x -> buffer_span wide_words z x) /\
  (forall z x, addr (ident z)-16 <= x < addr (ident z) -> private_buffer holey z x) /\
  (forall z x, 0 <= x < 8*Z.of_nat (List.length (lowers z)) -> private_buffer holey z (addr (ident z)+64+x)) /\
  objects_apart holey tracked64 one_object (fun _ => 0) first_ask (bad_site 48) /\
  (forall x, 64 <= x < 80 -> buffer_span wide_words (bad_site 48) x /\ ~ private_buffer holey (bad_site 48) x) /\
  ~ footprint_law holey.
Proof.
  split; [intros z x X; cbn [holey private_buffer] in X; unfold buffer_span; cbn [wide_words copies_at]; lia|].
  split; [intros z x X; now left|]. split; [intros z x X; right; lia|].
  assert (Out : forall x, private_buffer holey (bad_site 48) x -> 32 <= x < 48 \/ 112 <= x < 152).
  { intros x [X|X]; [change (48-16 <= x < 48) in X; lia|change (48+64 <= x < 48+64+8*5) in X; lia]. }
  split.
  { intros x X. specialize (Out x X). split; [intros (k & i & [] & _)|]. intros b obj -> F.
    vm_compute in F. injection F as <-. split; [change (x < 64-16 \/ 80 <= x); lia|].
    split; [intros [Bad _]; now apply Bad|intros a q (r & _ & _ & Bad & _); now contradiction Bad]. }
  assert (Hidden : forall x, 64 <= x < 80 -> buffer_span wide_words (bad_site 48) x /\ ~ private_buffer holey (bad_site 48) x).
  { intros x X. split; [change (48-16 <= x < 48+64+8*5); lia|intro P; specialize (Out x P); lia]. }
  split; [exact Hidden|]. intro L. destruct (Hidden 64 ltac:(lia)) as [Span No]. apply No. now apply (buffer_whole _ L).
Qed.

(** ## A runtime that unmaps the frame

    SetjmpContract.v says that the contract does not keep the frame of the
    jump's target mapped. We prove that here. The runtime below behaves like
    the one above, and its jump also unmaps eight bytes inside the target's
    frame. It meets the contract in a world that does not protect these
    bytes. A proof about a whole run must therefore show that the world
    protects the frame. *)
Definition hole x := (3040 <=? x) && (x <? 3048).
Definition punch v := mkMachineState (regs v) (flags v) (bytes v) (fun x => mapped v x && negb (hole x)) (x87 v) (xmm_bits v).
Definition unmapping : F.linkage := F.mkResumingLinkage (F.symbol_address strict)
  (F.call_helper strict) (F.helper_stop strict)
  (fun f v => match F.helper_resume strict f v with Some (k,t) => Some (k,punch t) | None => None end).
Definition careless := World issuing lends member candidate (fun v x => resources v x /\ hole x = false)
  makes captures jumps (fun b x => b+16 <= x < b+48) arena_words (buffer_area arena_words).
Lemma unmapping_base : R.honest issuing unmapping.
Proof.
  apply (base_extends issuing strict unmapping); [exact arena_plain|reflexivity|split; reflexivity| |exact loop_base].
  intros f v C. cbn [unmapping F.helper_resume]. now rewrite (R.helpers_stay _ _ loop_base f v C).
Qed.
Lemma punch_open v a : a+8 <= 3040 \/ 3048 <= a -> Amd64Step.accessible S64 a v = true ->
  Amd64Step.accessible S64 a (punch v) = true.
Proof.
  intros Far. unfold Amd64Step.accessible. rewrite !Amd64Memory.all_mapped_spec. intros Open i I.
  cbn [punch mapped]. rewrite (Open i I). change (0 <= i < 8) in I. unfold hole. cbn [andb].
  destruct (Z.leb_spec 3040 (a+i)), (Z.ltb_spec (a+i) 3048); cbn; try reflexivity; lia.
Qed.
Lemma buffers_apart v z : member v z -> 3064 <= addr (ident z) /\ List.length (payload z) = 1%nat /\
  (snap z + 8 <= 3040 \/ 3048 <= snap z).
Proof.
  intro M. apply in_map_iff in M as (i & <- & _). destruct i; cbn [decode]; try destruct (rd v (buf A+8) =? 96);
    (split; [vm_compute; discriminate|split; [reflexivity|]]); first [left; vm_compute; discriminate|right; vm_compute; discriminate].
Qed.
Lemma punch_intact v z : member v z -> intact v z -> intact (punch v) z.
Proof.
  intros M (Lay & Slot & (R1 & R2 & O1 & W1 & O2 & W2 & W3) & Snap). destruct (buffers_apart v z M) as (Far & Len & Away).
  split; [exact Lay|]. split; [exact Slot|]. split.
  - split; [exact R1|]. split; [exact R2|]. split; [apply punch_open; [lia|exact O1]|]. split; [exact W1|].
    split; [apply punch_open; [lia|exact O2]|]. exact (conj W2 W3).
  - intros i x E. destruct (Snap i x E) as [O W]. split; [|exact W]. apply punch_open; [|exact O].
    assert (i < 1)%nat by (rewrite <- Len; apply nth_error_Some; congruence). assert (i = 0)%nat as -> by lia. lia.
Qed.
Lemma punch_kept v t : heap_kept atlas v t -> heap_kept atlas v (punch t).
Proof.
  intros Kept K m ro arrays Hist Roots Heap. destruct (Kept K m ro arrays Hist Roots Heap) as (Next & New & _).
  assert (Off : forall x, x < 3040 \/ 3048 <= x -> agree_at t (punch t) x).
  { intros x X. split; [reflexivity|]. cbn [punch mapped]. unfold hole.
    destruct (Z.leb_spec 3040 x), (Z.ltb_spec x 3048); cbn; rewrite ?andb_true_r; try reflexivity; lia. }
  assert (Hist' : R.arena_history (punch t) m) by (apply (arena_keep t); [exact Next|intros x X; apply Off; lia]).
  split; [exact Hist'|]. pose proof (proj1 Roots) as Auth.
  apply issuing_keeps; [intros c L; exact L|exact Hist'|exact Auth|intros k i Held; exact Held|exact (H.special_headers _ _ _ _ _ Heap)|
    exact (slots_of _ _ _ _ _ Hist Heap)|].
  intros k i Held. apply (header_same t); [|exact (H.special_headers _ _ _ _ _ New k i Held)]. intros x X. apply Off.
  destruct (issues_far _ _ (Auth _ _ Held)) as (_ & j & _ & Far). specialize (Far x X). unfold pool in Far. lia.
Qed.
Lemma careless_kept v t : heap_kept atlas v t -> heap_kept careless v t.
Proof. exact (fun X => X). Qed.
Lemma relaxed v t P : frame_law loop_world v t P -> frame_law careless v t P.
Proof. intros Law x [G _]. exact (Law x G). Qed.
(** The registered buffers depend only on the bytes of memory. *)
Lemma punch_member t : member (punch t) = member t.
Proof. reflexivity. Qed.
Lemma member_world v y : registered careless v y = member v y.
Proof. reflexivity. Qed.
Lemma punched_reply v t z n : jump_reply loop_world v t z n -> jump_reply careless v (punch t) z n.
Proof.
  intros ([Reg Good] & Con & Res & Regs & O1 & O2 & O3 & Roots & Law & Trim & Keep & Kept).
  change (member t z) in Reg. split; [split; [rewrite member_world,punch_member; exact Reg|exact (punch_intact t z Reg Good)]|]. split; [exact Con|]. split; [exact Res|]. split; [exact Regs|].
  split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact Roots|]. split.
  - intros x [G Out]. destruct (Law x G) as [M B]. split; [|exact B]. cbn [punch mapped]. now rewrite Out,M,andb_true_r.
  - split; [intro y; rewrite !member_world,punch_member; exact (Trim y)|].
    split; [intros y Y I; rewrite member_world,punch_member in Y; exact (punch_intact t y Y (Keep y Y I))|exact (careless_kept v (punch t) (punch_kept v t Kept))].
Qed.
Lemma unmapping_resumes v k t : resumes strict jump v k t -> resumes unmapping jump v k (punch t).
Proof.
  intros (R & S & E). split; [exact R|]. split; [exact S|]. unfold unmapping. cbn [F.helper_resume]. now rewrite E.
Qed.
Lemma unmapping_honest : honest careless unmapping.
Proof.
  constructor.
  - exact unmapping_base.
  - exact (keeps _ _ loop_honest).
  - exact (buffers _ _ loop_honest).
  - intros v L m z C I. destruct (recreate _ _ loop_honest v L m z C I) as [Stop|(t & y & B & Same & R)]; [left; exact Stop|].
    right. exists t,y. split; [exact B|]. split; [exact Same|].
    destruct R as ((G & Ax & Cv & Dr & Law & Rest) & Kept & New). split; [|exact (conj Kept New)].
    exact (conj G (conj Ax (conj Cv (conj Dr (conj (relaxed _ _ _ Law) Rest))))).
  - intros v z C I. destruct (initial _ _ loop_honest v z C I) as (t & B & Ax & Cv & Law & Rest). exists t.
    split; [exact B|]. exact (conj Ax (conj Cv (conj (relaxed _ _ _ Law) Rest))).
  - intros v T I. destruct (nonlocal _ _ loop_honest v T I) as [B [Stop|[Stop|(Tag & z & t & Res & Deep & Go & R)]]].
    + split; [exact B|left; exact Stop].
    + split; [exact B|right; left; exact Stop].
    + split; [exact B|]. right. right. split; [exact Tag|]. exists z,(punch t). split; [exact Res|]. split; [exact Deep|].
      split; [exact (unmapping_resumes _ _ _ Go)|exact (punched_reply _ _ _ _ R)].
Qed.
Theorem frame_unmapped : honest careless unmapping /\
  transferring careless second_jump /\ jump_input careless second_jump /\
  saved_regs newer RSP <= 3040 /\ 3048 <= saved_regs newer RBP /\ (forall a, mapped second_jump a = true) /\
  exists t, resumes unmapping jump second_jump (pc newer) t /\ mapped t 3040 = false.
Proof.
  destruct loop_twice as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Grant & Give & _ & _ & _ & _ & _ & t & Go & _).
  split; [exact unmapping_honest|]. split; [exact Grant|]. split; [exact Give|].
  split; [vm_compute; discriminate|]. split; [vm_compute; discriminate|]. split; [intro a; reflexivity|].
  exists (punch t). split; [exact (unmapping_resumes _ _ _ Go)|]. cbn [punch mapped]. apply andb_false_r.
Qed.
