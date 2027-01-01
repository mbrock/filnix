(** The fast path starts at the thunk's first push and ends just
    before the indirect call. The caller can now match the address
    in RSI to a function object and pass its arguments to the callee. *)
From Backend Require BufferedAccess.
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Memory ExternalMachine.
From Backend Require Import Asm Plan Layout Regs EmitObject EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64Layout
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectPacket SelectSpill SelectOutgoing SelectReservation
  SelectStack SelectWire SelectTransmit SelectReturn SelectStubPrefix SelectStubReload SelectRuntime SelectImportFrame
  SelectImportPacket SelectImport SelectMixed SelectMixedWire SelectMixedReload.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require Import SelectFastGuard SelectStubGuard SelectStubRun SelectStubGetter BufferedLibraryPrefix.
Section Public.
Variable public : function_call.
Theorem guard w md {rt code} (a : addresses rt code) c lo l n v m b sig entry fail generic :
  let p := get_reg S64 RBP v - 24 in
  honest w rt -> BufferedAccess.setup w md public c -> function_lower w n = Some b -> fast_object w n = Some (sig,entry) ->
  represents_memory w v m -> get_reg S64 RAX v = b -> get_reg S64 RDX v = b ->
  0 <= p -> limit (call_machine c) - stack_slack <= p -> p+8 <= stack (call_machine c) ->
  accessible S64 p v = true -> trace a c lo l (checks fail sig generic) v (fun t =>
    mapped t = mapped v /\ bytes t = write_at S64 (bytes v) p b /\ kept_regs v t caller_saved /\
    represents_memory w t m /\ accessible S64 b t = true /\ word_at t b = entry).
Proof.
  intros p H R Row Fast Hist A D Low Limit High Access.
  destruct (linked_functions _ _ H n b Row) as [Link Header]. specialize (Header v m Hist).
  destruct (linked_fast _ _ H n sig entry Fast) as (x & adapter & Eq & _ & _ & Object). rewrite Row in Eq. injection Eq as <-.
  unfold checks. eapply trace_app; [exact (save_checked w md public a c lo l n v m b fail H R Row Hist A D Low Limit High Access)|].
  intros z (Map & Bytes & Keep & New & C). destruct (Object z m New) as (_ & _ & Mapped & Word & _).
  rewrite <- (app_nil_r (compare_lines sig generic)). eapply trace_app.
  { eapply signature_equal; [exact Link|exact (proj1 Header)|exact C|exact Mapped|exact Word]. }
  intros t Same. pose proof (preserved _ _ Same) as End. destruct Same as (B & M & _).
  assert (Final : represents_memory w t m).
  { refine (proj1 (stable _ _ _ _ R z t m New _)). intros q _. now rewrite B,M. }
  split; [exact (eq_trans M Map)|]. split; [exact (eq_trans B Bytes)|]. split.
  - intros r Other. rewrite End,Keep by assumption. reflexivity.
  - split; [exact Final|]. exact (conj (proj1 (Object t m Final)) (proj1 (proj2 (Object t m Final)))).
Qed.
Theorem prefix_run w md {rt code} (a : addresses rt code) c lo l ws alloc n fail sig generic target zs entry m :
  let s := call_machine c in let sp := stack entry in let pop := reservation ws in let bottom := sp-24-alloc in
  honest w rt -> BufferedAccess.setup w md public c -> (imported w n = true /\ exists b, function_lower w n = Some b) ->
  label_pc code (getter_symbol (name_text n)) = None -> fast_object w n = Some (sig,target) ->
  represents_memory w entry m -> tls entry = tls s -> limit entry = limit s ->
  (stack s + 8 <= tls s \/ tls s + 24 <= limit s - stack_slack) ->
  Forall2 fits_word ws zs -> packet ws zs entry (sp+8) -> sp+8+pop <= stack s ->
  8 + 8*Z.of_nat (List.length zs) <= alloc -> pop + alloc + 24 <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 -> bottom mod 16 = 0 ->
  (forall p, bottom-8 <= p -> p+8 <= stack s+8 -> accessible S64 p entry = true) ->
  trace a c lo l (prefix ws alloc n fail sig generic) entry (guarded w s entry bottom m n zs).
Proof.
  intros s sp pop bottom H R Outside Label Fast Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Align Map.
  assert (Pos : 0 <= pop) by exact (proj1 (proj2 (proj2 (proj2 (wire_layout ws))))).
  unfold prefix. eapply trace_app;
    [exact (prepare_run w md public a c lo l ws alloc n zs entry m R Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Map)|].
  intros x (Sx & Mx & Lx & HistX & Next). fold bottom in Sx. fold s in Lx.
  eapply trace_app; [eapply (resolve_getter w md public a c lo l n x m H R Outside Label HistX);
    [now rewrite Sx|lia| |exact Lx|lia|fold s; lia]|].
  { unfold accessible. rewrite Mx. apply Map; lia. }
  intros y (My & By & Ry & HistY & b & Row & A & D). destruct (Next y b My By Ry Row A) as [BP Done]. fold sp in BP.
  rewrite <- (app_nil_r (checks _ _ _)). eapply trace_app;
    [eapply (guard w md a c lo l n y m b sig target fail generic H R Row Fast HistY A D); fold s; try lia|].
  { unfold accessible. rewrite My,Mx. apply Map; lia. }
  intros v (Mv & Bv & Rv & HistV & _). now apply Done.
Qed.
Theorem setup_run w md {rt code} (a : addresses rt code) c lo l args n fail sig generic g target zs entry m :
  let s := call_machine c in let sp := stack entry in let ws := Abi.fast_args args in
  let pop := import_pop args in let alloc := import_alloc args in let low := limit s - stack_slack in
  honest w rt -> BufferedAccess.setup w md public c -> (imported w n = true /\ exists b, function_lower w n = Some b) ->
  label_pc code (getter_symbol (name_text n)) = None -> fast_object w n = Some (sig,target) ->
  represents_memory w entry m -> tls entry = tls s -> limit entry = limit s ->
  (stack s + 8 <= tls s \/ tls s + 24 <= low) ->
  Forall2 fits_word ws zs -> packet ws zs entry (sp+8) ->
  sp+8+pop <= stack s -> limit s <= sp+8+pop -> sp mod 16 = 8 ->
  import_room args = true -> 0 <= low -> (forall p, low <= p -> p+8 <= stack s+8 -> accessible S64 p entry = true) ->
  trace a c lo l (setup args n fail sig generic g) entry (fun u =>
    mapped u = mapped entry /\ (forall p, p < low \/ sp <= p -> bytes u p = bytes entry p) /\
    represents_memory w u m /\ function_lower w n = Some (get_reg S64 RSI u) /\
    accessible S64 (get_reg S64 RSI u) u = true /\ word_at u (get_reg S64 RSI u) = target /\
    accessible S64 (stack u - 8) u = true /\ 8 <= stack u /\ forall k, let child := push_address u k in
    thunk_saves entry child /\ stack child + 8 + pop + alloc + 24 = sp /\ stack child mod 16 = 8 /\
    mapped child = mapped entry /\ (forall p, p < low \/ sp <= p -> bytes child p = bytes entry p) /\
    tls child = tls s /\ limit child = limit s /\ packet ws zs child (stack child+8)).
Proof.
  intros s sp ws pop alloc low H R Outside Label Fast Hist TLS Limit Apart Types Input Top Floor Align Room Low Map.
  pose proof (Forall2_length Types) as Len.
  destruct (wire_layout ws) as (_ & _ & Multiple & Pos & _). change (pop mod 16 = 0) in Multiple. change (0 <= pop) in Pos.
  unfold import_room in Room. apply Z.leb_le in Room. fold pop alloc in Room.
  pose proof (round16_bounds (eight + eight * Zlength ws)) as [Fit Aligned].
  change (alloc mod 16 = 0) in Aligned. change (8 + 8 * Zlength ws <= alloc) in Fit. rewrite Zlength_correct,Len in Fit.
  assert (Mod : (sp-24-alloc) mod 16 = 0) by (rewrite Zminus_mod,Aligned,(Zminus_mod sp 24),Align; reflexivity).
  unfold setup. fold ws alloc. eapply trace_app.
  { eapply (prefix_run w md a c lo l ws alloc n fail sig generic target zs entry m H R Outside Label Fast Hist TLS Limit Apart
      Types Input Top Fit); change (reservation ws) with pop; fold sp s; try lia; intros; apply Map; lia. }
  intros v (Saved & SP & M & Bytes & BX & Reg & HistV & (b & Row & Obj) & Words).
  pose proof (proj1 Saved) as BP. fold sp in SP,BP,Bytes. fold s in BX,Bytes. fold low in Bytes.
  rewrite <- (app_nil_r (reload_lines _ _)). eapply trace_app.
  { eapply (reload a c lo l ws g zs v b entry alloc Types Fit); fold sp s; try change (reservation ws) with pop;
      try assumption; try lia. intros p A B. unfold accessible. rewrite M. apply Map; lia. }
  intros u (Mu & Bu & Ru & SI & DI & SU & Packet). change (stack u = stack v - pop) in SU. fold s in DI.
  assert (Mapped : mapped u = mapped entry) by congruence.
  assert (Same : forall p, p < low \/ sp <= p -> bytes u p = bytes entry p).
  { intros p P. rewrite Bu by lia. now apply Bytes. }
  assert (Current : represents_memory w u m).
  { refine (proj1 (stable _ _ _ _ R entry u m Hist _)). intros p P. fold s in P. fold low in P.
    split; [apply Same; lia|now rewrite Mapped]. }
  destruct (linked_fast _ _ H _ _ _ Fast) as (b' & adapter & Row' & _ & _ & Image). rewrite Row in Row'. injection Row' as <-.
  destruct (Image u m Current) as (Access & Word & _).
  split; [exact Mapped|]. split; [exact Same|]. split; [exact Current|]. rewrite SI. split; [exact Row|].
  split; [exact Access|]. split; [exact Word|]. split; [unfold accessible; rewrite Mapped; apply Map; lia|].
  split; [lia|]. intro k. set (child := push_address u k). destruct (Packet k) as [Size Lanes].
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
    + split; [exact Mapped|]. split; [exact Equal|]. split; [exact Thread|]. split; [|exact Lanes].
      rewrite <- Limit. unfold limit. rewrite Thread,TLS. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Equal. lia.
Qed.
End Public.
