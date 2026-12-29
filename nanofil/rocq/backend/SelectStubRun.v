(** The fast path starts at the thunk's first push and ends just
    before the indirect call. The caller can now match the address
    in RSI to a function object and pass its arguments to the callee. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Memory ExternalMachine.
From Backend Require Import Asm Plan Layout Regs EmitObject EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64Layout
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectPacket SelectSpill SelectOutgoing SelectReservation
  SelectStack SelectWire SelectTransmit SelectReturn SelectStubPrefix SelectStubReload SelectRuntime SelectImportFrame
  SelectImportPacket SelectImport.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition setup args n fail sig generic g := let ws := Abi.fast_args args in
  prefix ws (import_alloc args) n fail sig generic ++ reload_lines ws g.

Theorem setup_run w md {rt code} (a : addresses rt code) c lo l args n fail sig generic g target zs entry before m :
  let s := call_machine c in let sp := stack entry in let ws := Abi.fast_args args in
  let pop := import_pop args in let alloc := import_alloc args in let low := limit s - stack_slack in
  honest w rt -> SelectRuntime.ready w md c -> (imported w n = true /\ exists b, function_lower w n = Some b) ->
  label_pc code (getter_symbol (name_text n)) = None -> fast_object w n = Some (sig,target) ->
  represents_memory w entry m -> tls entry = tls s -> limit entry = limit s ->
  (stack s + 8 <= tls s \/ tls s + 24 <= low) ->
  Forall (fun w => word_class w = W \/ word_class w = L) ws -> List.length ws = List.length zs ->
  Forall (fun z => wrap S64 z = z) zs ->
  (forall r, In r bank -> get_reg S64 (snd r) entry = get_reg S64 (snd r) (place bank zs before)) ->
  overflow_words false entry (skipn 4 zs) -> sp+8+pop <= stack s -> limit s <= sp+8+pop -> sp mod 16 = 8 ->
  import_room args = true -> 0 <= low -> (forall p, low <= p -> p+8 <= stack s+8 -> accessible S64 p entry = true) ->
  trace a c lo l (setup args n fail sig generic g) entry (fun u =>
    mapped u = mapped entry /\ (forall p, p < low \/ sp <= p -> bytes u p = bytes entry p) /\
    represents_memory w u m /\ function_lower w n = Some (get_reg S64 RSI u) /\
    accessible S64 (get_reg S64 RSI u) u = true /\ word_at u (get_reg S64 RSI u) = target /\
    accessible S64 (stack u - 8) u = true /\ 8 <= stack u /\ forall k, let child := push_address u k in
    thunk_saves entry child /\ stack child + 8 + pop + alloc + 24 = sp /\ stack child mod 16 = 8 /\
    mapped child = mapped entry /\ (forall p, p < low \/ sp <= p -> bytes child p = bytes entry p) /\
    tls child = tls s /\ limit child = limit s /\ overflow_words false child (skipn 4 zs) /\
    forall r, In r (firstn (List.length zs) bank) -> get_reg S64 (snd r) child = get_reg S64 (snd r) (place bank zs before)).
Proof.
  intros s sp ws pop alloc low H R Outside Label Fast Hist TLS Limit Apart Types Len Wide Bank Extra Top Floor Align Room Low Map.
  assert (Ints : Forall (fun w => float_class (word_class w) = false) ws).
  { eapply Forall_impl; [|exact Types]. intros w' [->| ->]; reflexivity. }
  destruct (reservation_size ws Ints) as (_ & Multiple & Pos & _). change (pop mod 16 = 0) in Multiple. change (0 <= pop) in Pos.
  unfold import_room in Room. apply Z.leb_le in Room. fold pop alloc in Room.
  pose proof (round16_bounds (eight + eight * Zlength ws)) as [Fit Aligned].
  change (alloc mod 16 = 0) in Aligned. change (8 + 8 * Zlength ws <= alloc) in Fit. rewrite Zlength_correct,Len in Fit.
  assert (Mod : (sp-24-alloc) mod 16 = 0) by (rewrite Zminus_mod,Aligned,(Zminus_mod sp 24),Align; reflexivity).
  unfold setup. fold ws alloc. eapply trace_app.
  { eapply (prefix_run w md a c lo l ws alloc n fail sig generic target zs entry before m H R Outside Label Fast Hist TLS Limit Apart
      Types Len Wide Bank Extra Top Fit); change (reservation ws) with pop; fold sp s; try lia; intros; apply Map; lia. }
  intros v (Saved & SP & M & Bytes & BX & Reg & HistV & (b & Row & Obj) & Words).
  pose proof (proj1 Saved) as BP. fold sp in SP,BP,Bytes. fold s in BX,Bytes. fold low in Bytes.
  rewrite <- (app_nil_r (reload_lines _ _)). eapply trace_app.
  { eapply (reload a c lo l ws g zs v b entry before alloc Types Len Fit); fold sp s; try change (reservation ws) with pop;
      try assumption; try lia. intros p A B. unfold accessible. rewrite M. apply Map; lia. }
  intros u (Mu & Bu & Ru & SI & DI & SU & Packet). change (stack u = stack v - pop) in SU. fold s in DI.
  assert (Mapped : mapped u = mapped entry) by congruence.
  assert (Same : forall p, p < low \/ sp <= p -> bytes u p = bytes entry p).
  { intros p P. rewrite Bu by lia. now apply Bytes. }
  assert (Current : represents_memory w u m).
  { refine (proj1 (private_stable _ _ _ R entry u m Hist _)). intros p P. fold s in P. fold low in P.
    split; [apply Same; lia|now rewrite Mapped]. }
  destruct (linked_fast _ _ H _ _ _ Fast) as (b' & adapter & Row' & _ & _ & Image). rewrite Row in Row'. injection Row' as <-.
  destruct (Image u m Current) as (Access & Word & _).
  split; [exact Mapped|]. split; [exact Same|]. split; [exact Current|]. rewrite SI. split; [exact Row|].
  split; [exact Access|]. split; [exact Word|]. split; [unfold accessible; rewrite Mapped; apply Map; lia|].
  split; [lia|]. intro k. set (child := push_address u k). destruct (Packet k) as (Size & Overflow & Lanes).
  change (stack child + 8 + pop + alloc + 24 = sp) in Size.
  assert (Address : wrap S64 (stack u-8) = stack u-8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). fold (stack u) in H0. lia. }
  assert (Keep : forall p, p < low \/ stack v <= p -> bytes child p = bytes v p).
  { intros p P. unfold child,push_address. rewrite Address. cbn [bytes set_reg set_bytes].
    unfold write_at. rewrite write_bytes_outside by (cbn; lia). apply Bu; lia. }
  assert (Equal : forall p, p < low \/ sp <= p -> bytes child p = bytes entry p).
  { intros p P. rewrite Keep by lia. now apply Bytes. }
  assert (Thread : tls child = tls s) by exact DI.
  split.
  - split.
    + unfold SelectThunkExit.saved_words. fold sp. split.
      * change (get_reg S64 RBP u = sp-8). rewrite Ru by (simpl; intuition discriminate). exact BP.
      * split; [intros p P; unfold accessible; change (mapped child) with (mapped u); rewrite Mu; apply (proj1 (proj2 Saved)); exact P|].
        assert (Read : forall p, sp-24 <= p -> read_at S64 (bytes child) p = read_at S64 (bytes v) p).
        { intros p P. apply read_at_agree. intros i I. apply Keep; lia. }
        rewrite !Read by lia. exact (proj2 (proj2 Saved)).
    + split; [lia|]. intros r Member. assert (Ne : r <> RSP /\ r <> RBP /\ r <> RBX /\ ~ In r caller_saved).
      { destruct Member as [<-|[<-|[<-|[]]]]; simpl; intuition discriminate. }
      unfold child,push_address. rewrite get_set_reg_other by tauto. cbn [get_reg set_bytes regs].
      change (get_reg S64 r u = get_reg S64 r entry). rewrite Ru,Reg by (simpl in *; intuition congruence). reflexivity.
  - split; [exact Size|]. split.
    + replace (stack child) with (sp-24-alloc-pop-8) by lia. rewrite Zminus_mod,(Zminus_mod (sp-24-alloc) pop),Mod,Multiple. reflexivity.
    + split; [exact Mapped|]. split; [exact Equal|]. split; [exact Thread|]. split; [|now split].
      rewrite <- Limit. unfold limit. rewrite Thread,TLS. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Equal. lia.
Qed.
