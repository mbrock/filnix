(** A library cannot see the caller's local cell, but the collector
    must still find the heap pointer inside it. We check the caller's
    entry conditions and one library request that registers the pointer
    in an auxiliary slot as a [[root]]. The library returns with the
    cell intact and satisfies [flagged].

    The caller starts with no hidden cell and creates one before the
    call. We check this one exchange without building a link table
    with any entries or proving that a runtime meets every obligation. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Validate Runtime ExternalCalls ExternalMachine.
From Nanofil Require IRNotation.
From Backend Require Import SelectLibraryCell Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64AuditDecode Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld
  Amd64AuditTransfer Amd64AuditRegisters Amd64Checks Amd64Poll Amd64Published
  Gimso SelectRuntime Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory
  Amd64Procedure SelectRep SelectFootprint PlainHandles SelectTerms SelectAuxIndex SelectLocalSpace
  SelectContext SelectMap SelectFramedSafety SelectLibrary OpenIR SelectStack SelectCrossRestore SelectImport InitialCaps Flavours.
From Backend Require SelectLibrarySite.
Import ListNotations Body.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The two origin records describe the same cell. The child sees
    the caller's auxiliary array through its saved frame link. *)
Definition image x := if x <? 128 then bytes ArenaEntry.s x else match x with
  | 49153 => 181 | 52993 => 196 | 46352 | 50192 => 2 | 46376 | 50216 => 1
  | _ => bytes ArenaEntry.s x end.
Definition s := mkMachine (regs ArenaEntry.s) (fun _ => false) image (fun _ => true).
Definition model := SelectRuntime.World arena_valid (fun c _ _ => above_arena (call_machine c)) arena_history
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) (sample_origins "guest" 176) 2064
  (fun n => if name_eqb n (TAtom "visit") then Some 4096 else None)
  (fun _ => False) (fun _ _ => False) (fun _ => None) (fun n => name_eqb n (TAtom "visit")) [] empty_frame (16,32).
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) guest) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition request := mkFunctionCall (symbol spec) guest [] ArenaEntry.m s.
Definition child_image x := if (16 <=? x) && (x <? 128) || (896 <=? x) && (x <? 98304) then image x else match x with
  | 8 => 96 | 144 => 192 | 146 => 2 | 131273 => 192 | 131288 => 224 | 131290 => 2
  | 131296 => 1 | 131304 => 64 | _ => image x end.
Definition child := mkMachine (fun r => match r with RSP => 131208 | RDI => 128 | _ => 0 end)
  (fun _ => false) child_image (fun _ => true).
Example listed_child : valid md = Some true /\ label_pc code (origin_label "guest" "c") = Some 176%nat /\
  listed model (saved_origin child) (word_at child (saved_origin child)) /\
  frozen (fun _ => False) child 64.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - exists (Some ("guest","c")). left. reflexivity.
  - exists 131264,49152. split; [apply current; vm_compute; easy|].
    exists 1. right. split; [vm_compute; easy|]. split; [vm_compute; easy|]. exists 0. vm_compute. easy.
Qed.

(** The caller reserves addresses 16 through 31 for locals. Changes
    there preserve the heap allocator's record of the other bytes. *)
Lemma local_arena : stable arena_world.
Proof.
  intros v m t Hist Change. change (arena_history v m) in Hist.
  change (local_change (16,32) m t) in Change.
  assert (Same : forall x, 32 <= x -> m_bytes t x = m_bytes m x /\ m_aux t x = m_aux m x /\
    atomic_address t x = atomic_address m x).
  { destruct Change as [b n Lo Hi Pos End Fresh|b e t Lo Hi At Eq Outside|b e rs Lo Hi Pos End At Repl];
      cbn [fst snd] in *; intros x High.
    - cbn [allocated m_bytes m_aux atomic_address local_req req_extent].
      rewrite (proj2 (Z.ltb_ge x (b+n)) ltac:(lia)), andb_false_r. auto.
    - apply Outside. lia.
    - repeat split. }
  constructor.
  - intros x Range. rewrite (proj1 (Same x (proj1 Range))). exact (arena_storage _ _ Hist x Range).
  - intros x High. destruct (Same x High) as (B & A & _). rewrite B,A. exact (arena_bytes _ _ Hist x High).
  - clear Same. destruct Change as [b n Lo Hi Pos End Fresh|b e t Lo Hi At Eq Outside|b e rs Lo Hi Pos End At Repl];
      cbn [fst snd] in *; intros i r F.
    + cbn [allocated m_regions object_region r_id] in F. destruct (oid_eqb (new_id m b) i) eqn:E.
      * apply oid_eqb_eq in E. subst i. injection F as <-. left.
        destruct Fresh as (_ & Al & _). cbn [local_req req_align] in Al.
        pose proof (Z.div_mod b 16 ltac:(lia)). cbn [addr new_id r_end local_req req_extent]. lia.
      * rewrite lookup_retire in F. destruct (object_region i _) as [s|] eqn:Old; [|discriminate].
        injection F as <-. exact (arena_used _ _ Hist _ _ Old).
    + rewrite Eq in F. exact (arena_used _ _ Hist _ _ F).
    + cbn [m_regions] in F. rewrite (object_region_replace _ _ _ _ i Repl eq_refl) in F.
      destruct (oid_eqb i b) eqn:E; [|exact (arena_used _ _ Hist _ _ F)]. apply oid_eqb_eq in E. subst i.
      injection F as <-. destruct (arena_used _ _ Hist _ _ At) as [[A _]|[Slot _]]; [left; cbn; lia|destruct Slot; lia].
  - exact (arena_zero _ _ Hist).
  - intros x High. rewrite (proj2 (proj2 (Same x High))). exact (arena_unboxed _ _ Hist x High).
Qed.
Lemma pin n b : function_lower model n = Some b -> b = 4096.
Proof. cbn [model function_lower]. destruct (name_eqb _ _); congruence. Qed.
Lemma guest_meta x : metadata model x -> 896 <= x < 98304.
Proof.
  intros [Free|[(o & info & (key & [E|[E|[]]]) & Range)|[(n & b & Found & Range)|(? & BadOpaque & _)]]]; try contradiction.
  - change (2064-16 <= x < 2064) in Free. lia.
  - injection E as A B C. subst. unfold sample_address in *. lia.
  - injection E as A B C. subst. unfold sample_address in *. lia.
  - rewrite (pin _ _ Found) in Range. unfold function_bytes in Range. lia.
Qed.
Lemma guest_ready : SelectRuntime.ready model md request.
Proof.
  constructor; try solve [intro Bad; exfalso; now apply Bad].
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i [E|[]] Found. injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|].
    exists spec, (Amd64AuditWorld.World s ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor.
      * vm_compute. easy.
      * reflexivity.
      * vm_compute. easy.
      * vm_compute. easy.
      * left. vm_compute. easy.
      * intros r Bad. contradiction.
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [apply empty_callers; reflexivity|].
      split; [intros n; exact I|].
      split; [intros n g flag; discriminate|]. split; [|split; [apply empty_shadows|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]]].
      split.
      { intros fn [E|[]] which Kind. injection E as Eq. subst fn.
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
          [left; reflexivity| |right; left; reflexivity|];
          intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split. }
      split.
      * intros o info (key & [E|[E|[]]]); injection E as A B C; subst; vm_compute; easy.
      * intros x Meta. split; [reflexivity|]. pose proof (guest_meta _ Meta).
        change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 128+128 <= x < 128+640)). lia.
  - pose proof (initial_history _ _ _ arena_ready) as Old.
    constructor; [|exact (arena_bytes _ _ Old)|discriminate|reflexivity|reflexivity].
    intros x Range. change (image x = arena_byte x + m_bytes ArenaEntry.m x /\ mapped ArenaEntry.s x = true).
    unfold image. rewrite (proj2 (Z.ltb_lt x 128) ltac:(lia)).
    exact (arena_storage _ _ Old x Range).
  - intros n b x Row Range. rewrite (pin _ _ Row) in Range.
    change (~ (98304 <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). unfold function_bytes in Range. lia.
  - intro x. change (0 <= 0 < 256). lia.
  - split; intros b obj Bad; discriminate.
  - reflexivity.
  - split; [intros n lk a items link flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. destruct I as [I|[I|[I|[I|[I|[I|[I|[]]]]]]]]; discriminate.
  - intros n g sig (((h & b & d & [E|[]] & B & I) & _) & _). injection E as <-. destruct B as [<-|[]]. destruct I as [I|[I|[I|[I|[I|[I|[I|[]]]]]]]]; discriminate.
  - intros n ((h & b & d & args & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]].
    destruct I as [I|[I|[I|[I|[I|[I|[I|[]]]]]]]]; try discriminate. injection I as _ <- _. split; [reflexivity|now exists 4096].
  - intros n ((h & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. destruct I as [I|[I|[I|[I|[I|[I|[I|[]]]]]]]]; discriminate.
  - intros v t mem Old Change. split; [|reflexivity]. eapply arena_private; [|exact Old|exact Change].
    change (above_arena s). vm_compute. easy.
  - intros v t mem K ro arrays b obj a z value Old Heap Keep Found _ Lo Hi Map Write.
    pose proof (arena_retained _ _ _ _ _ Old Heap _ _ Keep Found) as [Slot _].
    split; [exact (arena_store _ _ _ _ _ _ _ _ Old Slot Found Lo Hi Map Write)|reflexivity].
  - intros v t mem K ro arrays b obj a p lw Old Heap Auth Keep Found _ _ NZ.
    contradiction (NZ (arena_no_array _ _ _ _ _ _ _ Old Heap Keep Found)).
  - assert (~nested md).
    { intros (f & b & g & d & args & [E|[]] & B & _ & _ & I). injection E as <-. destruct B as [<-|[]].
      destruct I as [(n & I & D)|[(p & I)|(p & I)]]; destruct I as [I|[I|[I|[I|[I|[I|[I|[]]]]]]]]; try discriminate.
      injection I as _ <- _. discriminate. }
    constructor; [|tauto|tauto|exact (fun _ => local_arena)].
    intros _. change (room (16,32) ArenaEntry.m 16). repeat split; try lia; discriminate.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.

(** The caller stores the pointer to address 64 in the cell at address
    16. The stack map identifies the pointer's lower word at 131304. *)
Module Visit.
Import IRNotation.
Definition fn := ir_fn{ "export" "visit"() -> RVoid { @"start": => ret void } }.
End Visit.
Definition id := Oid 64 O.
Definition local := allocated ArenaEntry.m (local_req 8) 16.
Definition heap := allocated local (heap_req 8 16) 64.
Definition saved_mem := store_aux (store_bytes heap 16 8 64) 16 (Obj id).
Definition env := mkGenv md [(TAtom "visit",mkPtr 4096 (Fn (TAtom "visit")))] free_res.
Definition site := mkCallSite (TAtom "start") CVoid (TAtom "visit") [] (skipn 5 (b_insts (hd (mkBlock (TAtom "start") [] [] JRetVoid) (fn_blocks Body.guest)))) (JRet (Tmp (TAtom "out"))).
Definition c := mkFunctionCall "visit" Visit.fn [] saved_mem child.
Definition K := plain (fun i => i = id).
Definition cell := new_id ArenaEntry.m 16.
Definition D := capture (fun x => 131216 <= x < 131408)
  (fun q cap => q = 131304 /\ cap = Obj id) (fun b => b = cell) c K.
Definition F := SelectContext.Context s (reserved child) 0 [131264] D K (fun _ => false) (fun _ => 0) [].
Definition v := set_reg S64 RDX 8 (set_reg S64 RSP 131216 child).
Lemma typed_cell : typed D model K saved_mem (fun _ => false) child.
Proof.
  intros q cap [-> ->]. left. left. split.
  - exact (RegionRoot saved_mem (fun _ => false) id (slot_object 64) eq_refl).
  - right. exists id. now split.
Qed.
Lemma apart_cell : separated D K saved_mem (fun _ => 0) child.
Proof.
  apply plain_separated.
  intros x X b obj -> Found. change (Some (slot_object 64) = Some obj) in Found. injection Found as <-.
  split; [right; change (80 <= x); change (131216 <= x < 131408) in X; lia|].
  split; [intros [NZ _]|intros a q (r & _ & _ & NZ & _)]; contradiction.
Qed.
Lemma numbered_cell : numbered_roots D model child.
Proof.
  intros p cap [-> ->]. split; [intros x X; change (131216 <= x < 131408); lia|].
  split; [reflexivity|]. intro NZ. right. exists 131264,49152,1,0.
  split; [apply current; vm_compute; easy|]. split; [exact (proj1 (proj2 (proj2 listed_child)))|vm_compute; easy].
Qed.
Lemma visit_registered : registered_generic model s c F D.
Proof.
  assert (Range : forall x, private D x -> stack child+8 <= x < stack s+8 /\ ~ reserved child x).
  { intros x X. split; [exact X|]. change (131216 <= x < 131408) in X.
    change (~ (98304 <= x < 131216 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia. }
  split.
  - split; [exact Range|]. split; [exact numbered_cell|]. split; [intros; discriminate|].
    split; [exact typed_cell|]. split; [exact apart_cell|]. split; [intros b ->; discriminate|].
    intros b ->. exists 24. reflexivity.
  - split; [intro x; split; [intro X; right; exact (Range _ X)|intros [Bad|[X _]]; [contradiction|exact X]]|].
    split; [intros x cap; change (roots D x cap <-> False \/ roots D x cap); tauto|].
    split; [intro b; change (hidden D b <-> False \/ hidden D b); tauto|split; intros; reflexivity].
Qed.
Lemma saved_safe : E_safe env site [] saved_mem RetVoid saved_mem.
Proof.
  exists [],saved_mem,[],[],[],[]. split; [constructor|]. split; [intros; contradiction|].
  split; [intros; contradiction|]. split; [apply local_effect_refl|]. split; [|split; [reflexivity|constructor]].
  intro x. change (0 <= m_bytes (store_bytes heap 16 8 64) x < 256).
  cbn [store_bytes m_bytes]. destruct (_ && _)%bool.
  - unfold byte_of. apply Z.mod_pos_bound. lia.
  - unfold heap,local. cbn [allocated m_bytes ArenaEntry.m]. repeat destruct (_ && _)%bool; lia.
Qed.
Lemma single p o : frame_chain v 131264 49152 p o -> p = 131264 /\ o = 49152.
Proof. intro H. induction H as [|p o _ [-> ->] NZ]; [auto|]. exfalso. apply NZ. reflexivity. Qed.
Lemma returned_map : all_slots model K saved_mem v 128 131216 131264 49152.
Proof.
  split.
  - split; [exists [131264]; vm_compute; easy|]. intros p o H. destruct (single _ _ H) as [-> ->].
    split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split.
    + unfold frame_apart_at,cc_at. split; [split; [right;lia|intros;lia]|].
      intros i Bound. change (0 <= i < 1) in Bound. split; [right;lia|intros;lia].
    + split; [lia|]. split; [reflexivity|]. split; [exact (proj1 (proj2 (proj2 listed_child)))|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; easy|].
      intros i Bound. change (0 <= i < 1) in Bound. assert (i = 0) by lia. subst. reflexivity.
  - intros p o H. destruct (single _ _ H) as [-> ->]. intros i Bound. change (0 <= i < 1) in Bound.
    assert (i = 0) by lia. subst. left. reflexivity.
Qed.

Definition before := set_reg S64 RSI 16 s.
Lemma grant : reserve before = Some (bump before 64) /\
  allocation_effect arena_world (plain (fun _ => False)) arena_history (fun c => above_arena (call_machine c)) false before (bump before 64) /\
  arena_history (bump before 64) heap.
Proof.
  pose proof (arena_reserve (plain (fun _ => False)) false before (bump before 64) ltac:(discriminate) eq_refl) as Grant.
  split; [reflexivity|]. split; [exact Grant|].
  assert (H : arena_history before local).
  { assert (Start : arena_history before ArenaEntry.m).
    { eapply arena_private with (s:=s) (v:=s); [vm_compute; easy|exact (initial_history _ _ _ guest_ready)|intros; now split]. }
    apply (local_arena before ArenaEntry.m local Start).
    apply local_begin; vm_compute; easy. }
  destruct (proj2 Grant local (fun _ => false) (fun _ => 0) H ltac:(apply plain_roots; intros; contradiction)
    (arena_heap _ _ (plain (fun _ => False)) (fun _ => false) (fun _ => 0) H (plain_authorized _ _) ltac:(intros i r Bad; contradiction))) as (_ & _ & _ & _ & G & _). exact G.
Qed.
Lemma child_history : arena_history v saved_mem.
Proof.
  assert (G : arena_history v heap).
  { pose proof (proj2 (proj2 grant)) as H.
    constructor; [|exact (arena_bytes _ _ H)|exact (arena_used _ _ H)|reflexivity|exact (arena_unboxed _ _ H)].
    intros x Range. split; [|reflexivity]. transitivity (bytes (bump before 64) x); [|exact (proj1 (arena_storage _ _ H x Range))].
    change (child_image x = (if x =? 8 then 96 else image x)). unfold child_image.
    rewrite (proj2 (Z.leb_le 16 x) ltac:(lia)), (proj2 (Z.ltb_lt x 128) ltac:(lia)), (proj2 (Z.eqb_neq x 8) ltac:(lia)). reflexivity. }
  apply (local_arena v heap saved_mem G). eapply local_write with (b:=Oid 16 O) (e:=24); try reflexivity; try (vm_compute; easy).
  intros x Outside. change (~ 16 <= x < 24) in Outside. unfold saved_mem. cbn [store_aux store_bytes m_bytes m_aux atomic_address].
  rewrite (proj2 (Z.eqb_neq x 16) ltac:(lia)).
  destruct (_ && _)%bool eqn:Test; [rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Test; lia|auto].
Qed.
Lemma retained_heap : SelectContext.retained model s saved_mem v K (fun _ => false) (fun _ => 0).
Proof.
  assert (High : above_arena s) by (vm_compute; easy).
  constructor.
  - exact child_history.
  - split; [constructor|]. split; [intros i Bad; contradiction|]. split; [reflexivity|constructor].
  - intros i Bad. contradiction.
  - intros t _ Change. apply arena_heap; [exact (arena_private _ _ _ _ High child_history Change)|apply plain_authorized|].
    intros b obj -> _. split; [left; reflexivity|now split].
  - intros n g flag. discriminate.
  - intros x Word b obj Keep Found. change (b = id) in Keep. subst b. change (Some (slot_object 64) = Some obj) in Found.
    injection Found as <-. split; [|split; [intros [NZ _]|intros a q (r & _ & _ & NZ & _)]; contradiction].
    right. change (80 <= x). destruct Word as [R|Meta|Frame|n g flag Bad|g Bad|u d r a lw Change D At P NZ].
    + change (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768) in R. lia.
    + pose proof (guest_meta _ Meta). lia.
    + destruct Frame as (p & o & Link & _). induction Link as [NZ|p o Link IH NZ]; [exfalso; apply NZ; reflexivity|exact IH].
    + discriminate.
    + contradiction.
    + contradiction.
  - apply plain_shadow. split; [intros lw b flag|split; intros lw n]; intros (d & r & a & D & At & _ & NZ & _); contradiction.
  - intros x Meta. split; [|reflexivity]. change (child_image x = image x). unfold child_image.
    pose proof (guest_meta _ Meta) as [Lo Hi]. rewrite (proj2 (Z.leb_le _ _) Lo),(proj2 (Z.ltb_lt _ _) Hi),orb_true_r. reflexivity.
Qed.
Lemma visit_delivered : library_delivery F (rebind model D) c 0 v site RetVoid saved_mem.
Proof.
  exists K,(fun _ => false),(fun _ => 0). split; [reflexivity|]. split.
  - repeat split. intros r _. destruct r; reflexivity.
  - split.
    + intros p o Link. destruct (single _ _ Link) as [-> ->]. clear Link. split; [change (131216 <= 131264); lia|].
      split; [right; change (152 <= 131264); lia|]. split; [exact (proj1 (proj2 (proj2 listed_child)))|].
      split; [left; change (131280 <= 131400); lia|]. intro Bad. exfalso. apply Bad. reflexivity.
    + split; [reflexivity|]. split.
      * exists RetVoid. split; [exact I|]. exists 0,0,CNone. split; [now split|].
        split; [left; left; split; [constructor|now left]|repeat split].
      * split; [apply retained_rebind; exact retained_heap|]. split; [reflexivity|]. split; [intros; reflexivity|]. split; [reflexivity|].
        split; [split; [exact returned_map|apply kept_plain; intros b _ i r _ Keep At; split; [exact Keep|now exists r]]|].
        split; [|intros _ _ n _ Room; exact Room].
        constructor.
        -- intros; now split.
        -- intros q cap [-> ->]. left. left. split.
           ++ exact (RegionRoot saved_mem (fun _ => false) id (slot_object 64) eq_refl).
           ++ right. exists id. now split.
        -- exact apart_cell.
        -- intros p o Link. split; [reflexivity|]. split; [reflexivity|]. intros q _. now split.
        -- intros i [_ Present]. exact Present.
        -- intros b ->. discriminate.
        -- intros k i [_ Held]. exact Held.
Qed.

Lemma guest_alloc : allocation_effect model (plain (fun _ => False)) arena_history
  (fun c => above_arena (call_machine c)) false before (bump before 64).
Proof.
  destruct (proj1 (proj2 grant)) as [Thread Allocate]. split; [exact Thread|].
  intros m ro arrays Hist _ Old.
  destruct (Allocate m ro arrays Hist ltac:(apply plain_roots; intros; contradiction) Old)
    as (Size & Fresh & End & Spares & Next & Heap & Auth & Preserved & _ & _ & Sep & Private).
  split; [exact Size|]. split; [exact Fresh|]. split; [exact End|]. split; [exact Spares|].
  split; [exact Next|]. split; [exact Heap|]. split; [exact Auth|]. split; [exact Preserved|].
  split; [|split; [|exact (conj Sep Private)]].
  - intros call High _. apply plain_shadow. split; [intros lw b flag|split; intros lw n];
      intros (d & r & a & D & At & _ & NZ & _); exfalso; apply NZ;
      exact (arena_no_array _ _ _ _ _ _ _ Next Heap D At).
  - intros call High _ x Word b obj Keep Found.
    assert (Zero := arena_no_array _ _ _ _ _ _ _ Next Heap Keep Found).
    split; [|split; [intros [NZ _]|intros a q (r & _ & _ & NZ & _)]; contradiction].
    destruct (arena_retained _ _ _ _ _ Next Heap _ _ Keep Found) as (Slot & _ & ->).
    cbn [slot_object r_end]. right. destruct High as [Low [Thread' Stack]].
    destruct Word as [R|Meta|Frame|n g flag Bad|g Bad|u d r a lw Change D At P NZ].
    + unfold reserved,cc,cc_at in R. destruct Slot; lia.
    + pose proof (guest_meta _ Meta). destruct Slot; lia.
    + destruct Frame as (p & o & _ & Above & [[Range|(i & [Lo _] & Range)]|(q & Aux & Range)]);
        try pose proof (storage_floor (call_machine call) (stack (call_machine call)+8) p o q
          (stack (call_machine call)+8) ltac:(lia) ltac:(lia) Aux); destruct Slot; lia.
    + discriminate.
    + contradiction.
    + exact (False_rect _ (NZ (arena_no_array _ _ _ _ _ _ _ Next Heap D At))).
Qed.

Definition visit (name : string) (u : machine) :=
  if String.eqb name "visit" then Some (set_reg S64 RDX 8 u) else None.
Lemma witnessed : SelectRuntime.ready model md request /\ initially env request /\
  m_aux saved_mem 16 = Obj id /\ frozen (fun _ => False) child (addr id) /\
  (exists flag, flavoured flag env [] saved_mem) /\
  visit "visit" (set_reg S64 RSP 131216 child) = Some v /\
  library_delivery F (rebind model D) c 0 v site RetVoid saved_mem /\ flagged env site [] saved_mem RetVoid saved_mem.
Proof.
  split; [exact guest_ready|]. split.
  - split; [|exists (fun _ => false)]; split; [intros p [<-|[]]; exact I|split; [intros; exact I|intros p Bad; contradiction]
    |intros p [<-|[]]; exact I|split; [intros; exact I|intros p Bad; contradiction]].
  - split; [reflexivity|]. split; [exact (proj2 (proj2 (proj2 listed_child)))|]. split.
    + exists (fun _ => false). split; [intros p [<-|[]]; exact I|]. split; [|intros p Bad; contradiction].
      intro a. unfold saved_mem,heap,local. cbn [store_aux store_bytes allocated m_aux ArenaEntry.m].
      destruct (a =? 16); [reflexivity|]. repeat destruct (_ && _)%bool; exact I.
    + split; [reflexivity|]. split; [exact visit_delivered|]. split; [exact saved_safe|].
      intros flag Flags. exists flag,[]. split; [reflexivity|]. split; [exact Flags|reflexivity].
Qed.

(** Registration fails if the library retains the hidden cell. It also
    fails if we set the auxiliary array's length to zero. *)
Example cannot_retain : forall F', kept F' cell -> ~ registered_generic model s c F' D.
Proof. intros F' Retained ((_ & _ & _ & _ & _ & Hide & _) & _). exact (Hide cell eq_refl Retained). Qed.

Definition empty_child := set_bytes (fun x => if x =? 131296 then 0 else child_image x) child.
Lemma single_child p o : frame_chain empty_child 131264 49152 p o -> p = 131264 /\ o = 49152.
Proof. intro H. induction H as [|p o _ [-> ->] NZ]; [auto|]. exfalso. apply NZ. reflexivity. Qed.
Example cannot_index : ~ numbered_roots D model empty_child.
Proof.
  intro H. destruct (H 131304 (Values.Obj id) (conj eq_refl eq_refl)) as (_ & _ & Seen).
  destruct (Seen ltac:(vm_compute; discriminate)) as [(a & o & i & Link & _ & Bound & Eq)|(a & o & i & j & Link & _ & Bound & _ & Range & _)].
  - destruct (single_child _ _ Link) as [-> ->]. change (0 <= i < 1) in Bound. lia.
  - destruct (single_child _ _ Link) as [-> ->]. destruct Bound as (_ & _ & I).
    change (1 <= i < 2) in I. assert (i = 1) by lia. subst i. change (0 <= j < 0) in Range. lia.
Qed.

Example hidden_visit : from_entry (SelectLibrarySite.caller_ready env model) guest md request /\
  registered_generic model s c F D /\ hidden D cell /\ ~ kept F cell /\
  roots D 131304 (Obj id) /\ m_aux saved_mem 16 = Obj id /\
  library_delivery F (rebind model D) c 0 v site RetVoid saved_mem /\
  flagged env site [] saved_mem RetVoid saved_mem.
Proof.
  destruct witnessed as (Ready & Init & Aux & _ & _ & _ & Answer).
  split; [split; [exact (conj Ready (conj Init (fun _ _ => eq_refl)))|reflexivity]|].
  split; [exact visit_registered|]. split; [reflexivity|].
  split; [intro Bad; exact (cannot_retain F Bad visit_registered)|].
  split; [now split|exact (conj Aux Answer)].
Qed.
