(** A packet adapter saves registers before asking for a snapshot.
    The physical call has no stack arguments. Its permissions therefore
    transfer to the adapter without borrowing the caller's stack. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditWorld Located Gimso
  SelectRep SelectStack SelectFile SelectFragment SelectVariadicSave SelectGenericSend.
From Backend Require PacketRoot PacketTransfer SelectVariadicDepth.
Import ListNotations.
From Backend Require Import SelectGenericSetup SelectRuntime SelectRouting.
From Backend Require ImageLibraryLines SelectRun ColdOrigin ImageOrigin SelectNamedRun ProviderCollect SelectPromotion.
From Backend Require Import SelectRetained SelectMap SelectInv SelectMapOuter.
From Backend Require ProviderScan.
From Backend Require Import Amd64Asm Amd64AuditDecode Amd64AuditEffect Amd64AuditDecodeProof SelectSpill SelectMoves.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** None of the instructions before the helper reads an argument home.
    The comparison fixes the carry flag, so the branch falls through
    for every choice the processor makes for undefined flags. *)
Lemma sequence {rt code} (a : addresses rt code) c lo l u short need post :
  let s := call_machine c in let sp := stack u in let size := get_reg S64 RDX u in
  24 <= sp <= stack s -> limit s - stack_slack <= sp-24 ->
  (forall p, sp-24 <= p <= sp-8 -> accessible S64 p u = true) ->
  0 <= need <= size -> size <= 256 ->
  (forall v, protected u v -> tls v = tls u -> get_reg S64 RBX v = tls u ->
    get_reg S64 RSI v = size -> post v) ->
  trace a c lo l (check short need) u post.
Proof.
  intros s sp size Range Floor Map Enough Small Next. unfold check.
  eapply trace_app; [exact (save a c lo l u Range Floor Map)|]. intros x (Keep & Thread & Count).
  assert (Fits : fits_signed S32 need = true) by (apply fits_signed_iff; change (-2147483648 <= need < 2147483648); lia).
  assert (Decode : audit_decode (ins "cmp" "q" [imm need;reg "rdx"]) = Some (Ordinary (IBinary BCmp S64 (SImm need) RDX))).
  { lazy -[fits_signed]. now rewrite Fits. }
  split.
  { exists (Basic (Ordinary (IBinary BCmp S64 (SImm need) RDX))). split.
    - lazy -[fits_signed]. now rewrite Fits.
    - intros p z r E. rewrite file_attempted_basic in E. discriminate. }
  intros h pc. set (y := set_flags h (binary_flags BCmp S64 size need) x). exists y. split.
  { unfold file_step. cbn [ins local_call extra_decode helper_form is_ret].
    rewrite (audit_decode_sound rt h _ _ _ Decode). cbn [audit_step Amd64Step.step source_value].
    now rewrite (wrap_small S64 need ltac:(change (0 <= need < 2^64); lia)),Count. }
  split; [eexists; split; [reflexivity|intros; discriminate]|]. intros h' j. exists y. split.
  { change (option_map (fun q => (Go q,y)) (resume_pc code (S j) (if size <? need then Some short else None)) = Some (Go (S j),y)).
    now rewrite (proj2 (Z.ltb_ge size need) ltac:(lia)). }
  set (z := set_reg S64 RBX (tls u) y). set (v := set_reg S64 RSI size z).
  eapply trace_app with (prefix:=[ins "mov" "q" [reg "rdi";reg "rbx"]])
    (tail:=[ins "mov" "q" [reg "rdx";reg "rsi"]]) (mid:=eq z).
  - eapply trace_move; [|reflexivity]. eapply decoded_move with (i:=IMov S64 (SReg RDI) RBX); [auto|reflexivity|intros; discriminate|].
    intro k. change (Amd64Step.Next (set_reg S64 RBX (tls x) y) = Amd64Step.Next z). now rewrite Thread.
  - intros t <-. eapply trace_move with (v:=v).
    + eapply decoded_move with (i:=IMov S64 (SReg RDX) RSI); [auto|reflexivity|intros; discriminate|].
      intro k. change (Amd64Step.Next (set_reg S64 RSI (get_reg S64 RDX x) z) = Amd64Step.Next v). now rewrite Count.
    + apply Next.
      * destruct Keep as (SP & M & B & A & D & E & G). split; [exact SP|]. split; [exact M|]. split; [exact B|].
        split; [exact A|]. split; [exact D|]. split; [exact E|]. intros r Member. rewrite <- (G r Member).
        destruct Member as [<-|[<-|[<-|[]]]]; reflexivity.
      * exact Thread.
      * change (get_reg S64 RBX z = tls u). unfold z. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
      * unfold v. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
Qed.
Section Start.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout).
Let s := call_machine c.
Let need := 8 * Z.of_nat (List.length (fn_params (call_function c))).
Definition saved w md short l args K ro :=
    trace a (PacketTransfer.physical c) lo l (check short need) s (fun v =>
      protected s v /\ tls v = tls s /\ get_reg S64 RBX v = tls s /\
      get_reg S64 RSI v = 8 * Z.of_nat (List.length args) /\
      site s SelectPromotion.helper v /\ top_link s v = top s /\
      packet_at c (home_lower w K (call_memory c) ro v) v 0 args (call_arguments c) /\
      retained_on w md c l v (SelectPromotion.small w K v (call_memory c) (call_arguments c)) ro (arrays_of s) /\
      scan_shape w s (tls s) (stack s+8) (top s) (saved_origin s) /\
      callers_linked w s s v /\ mapped_slots w s (SelectPromotion.small w K v (call_memory c) (call_arguments c)) (call_memory c) v /\
      lock_state w (bytes v) (tls s) = released).

(** The size comparison counts argument cells, regardless of the
    conversions the private body will perform. The collector sees the
    original words and the roots of the suspended caller. *)
Lemma save_packet w md short l args K ro : let m := call_memory c in let D := registered_frame w in
  lc_mem l = m -> preservation w md c -> represents_memory w s m ->
  lock_state w (bytes s) (tls s) = released -> inline_space c -> origin_tables w md s ->
  stack s mod 16 = 8 -> limit s <= stack s - 24 + SelectVariadicDepth.promotion_bound ->
  backing (limit s - stack_slack) (Amd64AuditWorld.World s m ro (fun _ => CNone)) ->
  private_heap s K m ro (arrays_of s) s -> caller_roots w K s m -> cache_state w K m ro s ->
  shadow_rules w s K m (arrays_of s) s -> protected_apart w s K m (arrays_of s) s ->
  numbered_roots D w s -> separated D K m (arrays_of s) s -> typed D w K m ro s ->
  (forall i, SelectRuntime.pins D i -> frozen (private D) s (addr i) /\ SelectRuntime.present K m i) ->
  (forall k i, handle_pins D k i -> frozen (private D) s (addr i) /\ SelectFootprint.handles K k i) ->
  (forall b, hidden D b -> ~ SelectFootprint.members K b) ->
  (forall b, hidden D b -> exists e, object_region b (m_regions m) = Some (mkRegion b e Stack Live)) ->
  (List.length (fn_params (call_function c)) <= List.length args <= 32)%nat ->
  get_reg S64 RDX s = 8 * Z.of_nat (List.length args) ->
  packet_at c (home_lower w K m ro s) s 0 args (call_arguments c) -> saved w md short l args K ro.
Proof.
  intros m D Mem Facts History Lock CC Origins Align Low (Zero & Apart & Pages) Heap Roots Data Shadows Meta
    Number Space Slots Pins Handles Rows Live [Few Count] Len Packet.
  unfold m,D in *. unfold saved.
  assert (State : retained_on w md c l s K ro (arrays_of s)).
  { constructor; try rewrite Mem; try assumption.
    - fold s. rewrite Lock. split; [constructor|].
      split; [intros x Bad; contradiction|]. split; [auto|constructor].
    - fold s. rewrite Lock. intros g Bad. contradiction.
    - intros x M. split; reflexivity.
    - constructor; [intros x X|exact Slots|exact Space|intros p o Link|intros i P; exact (proj2 (Pins _ P))|exact Rows|
        intros k i P; exact (proj2 (Handles _ _ P))]; repeat split; reflexivity. }
  assert (Floor : limit s - stack_slack <= stack s - 24) by (unfold stack_slack; lia).
  eapply sequence; [change (24 <= stack s <= stack s); lia|exact Floor| | | |].
  - intros p Range. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
    apply Pages. left. change (limit s - stack_slack <= p+i < stack s+8). lia.
  - unfold need. lia.
  - lia.
  - intros v Saved T B I. do 3 (split; [assumption|]). split; [now rewrite I,Len|].
    destruct Saved as (Sp & Map & Bytes & _). fold s in Align,Apart.
    assert (Head : top_link s v = top s).
    { change (top_link s v = top_link s s). apply read_at_agree. intros i Range. change (0 <= i < 8) in Range.
      apply Bytes. change (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) in Apart. lia. }
    assert (Change : private_change s s v) by (intros x Away; split; [apply Bytes; lia|now rewrite Map]).
    pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Facts State Map Change) as New.
    split.
    + split; [change (limit s - 1072 <= stack v <= stack s); lia|]. split.
      { rewrite Sp,Zminus_mod,Align. reflexivity. }
      split; [now left|]. right. right. unfold SelectPromotion.helper,site_helpers. simpl. tauto.
    + split; [exact Head|]. split.
      * eapply SelectNamedRun.packet_change with (R:=home_lower w K (call_memory c) ro s).
        -- eapply move_packet with (c:=c) (u:=s); [reflexivity| |lia|lia|exact Packet].
           intros x Hit. apply Bytes. pose proof (proj2 (proj2 CC x Hit)) as Away. fold s in Away. lia.
        -- intros lw cap Root. eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact (metadata_at _ _ _ _ _ _ _ _ New)].
      * assert (Top : top v = top s) by (change (top_link v v = top s); unfold top_link; now rewrite T).
        split; [rewrite <- Mem; exact (ProviderCollect.reduce_by _ _ _ _ _ _ _ _ _ _ Roots Origins Number
          (fun i P => proj1 (Pins i P)) (fun k i P => proj1 (Handles k i P)) New Top T)|].
        pose proof (proj1 (proj1 (proj1 (import_map _ _ _ _) Roots))) as Shape.
        pose proof (metadata_at _ _ _ _ _ _ _ _ New) as Kept.
        destruct (ProviderScan.copy w c s v K (call_memory c) (proj1 (initial_map _ _ _ _ Roots))
          (ProviderScan.original _ _ _ _ Roots) (initial_slots _ _ _ _ Roots) eq_refl Head Map Kept
          (fun x X => Bytes x (or_intror X))) as [Links Scan].
        split; [exact Shape|]. split; [exact Links|]. split.
        -- refine (ProviderScan.narrow _ _ _ _ _ _ (eq_trans Head (eq_sym Top)) _ Scan).
           rewrite Top. exact (proj1 (outer_shape _ _ _ Shape (links_held _ _ _ _ _ _ _ _
             (outside_at _ _ _ _ _ _ _ _ New)) (proj1 Scan) Kept)).
        -- exact (eq_trans (proj2 (entry_stable _ _ _ Facts _ _ _ History Change)) Lock).
Qed.

Theorem start w md short l : PacketRoot.Generic.ready w md c -> lc_mem l = call_memory c ->
  exists args K ro, PacketRoot.cells w c K ro args /\ saved w md short l args K ro.
Proof.
  intros Ready Mem. destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (_ & _ & _ & _ & _ & _ & _ & _ & Align & _ & _ & args & pl & rc & K & ro & _ & _ & Low & _ &
      Back & Heap & _ & Roots & Cells & Data & Origins & Shadows & Meta & _ & Number & Space & Slots & Pins & Handles & Rows & Live).
  exists args,K,ro. split; [exact Cells|]. destruct Cells as [(Size & _) [Len [Packet _]]].
  pose proof (proj2 (proj2 (SelectVariadicDepth.mixed_depth _ (proj2 Size)))) as Bound.
  refine (save_packet w md short l args K ro Mem _ (PacketRoot.Generic.initial_history _ _ _ Ready)
    (PacketRoot.Generic.initial_generation _ _ _ Ready) (PacketRoot.Generic.initial_cc _ _ _ Ready) Origins Align _
    Back Heap Roots Data Shadows Meta Number Space Slots Pins Handles Rows Live Size Len Packet).
  - apply ColdOrigin.source_preservation,ColdOrigin.source_entry. now right.
  - fold s in Low. lia.
Qed.
End Start.
