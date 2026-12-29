(** The thunk keeps its saved words above the stack pointer while
    the [[getter]] runs. The getter may use the stack below that
    pointer, but it cannot change an argument or the return address. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Memory.
From Backend Require Import Asm Plan Layout Regs EmitObject EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines Amd64File
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectPacket SelectSpill SelectOutgoing SelectReservation
  SelectStack SelectWire SelectTransmit SelectReturn SelectStubSave SelectStubReload SelectStubFrame
  SelectRuntime SelectStubGetter SelectStubGuard SelectMixed SelectMixedWire SelectMixedSave.
From Backend Require SelectThunkExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition prepare ws alloc :=
  start_lines alloc ++ save_mixed_words ws (fst (fst (typed_locations ws Plan.Registers))) (EmitThunk.saved_words ws 0) ++
  [ins "xor" "l" [reg "esi";reg "esi"]].

Definition prefix ws alloc n fail sig generic := prepare ws alloc ++
  [ins0 "call" [plt (getter_symbol (name_text n))]] ++ checks fail sig generic.

Definition guarded w s entry bottom m n zs v := let sp := stack entry in
  SelectThunkExit.saved_words entry v /\ stack v = bottom /\ mapped v = mapped entry /\
  (forall p, p < limit s - stack_slack \/ sp <= p -> bytes v p = bytes entry p) /\
  get_reg S64 RBX v = tls s /\ kept_regs entry v (RBP::RBX::RSP::caller_saved) /\
  represents_memory w v m /\ (exists b, function_lower w n = Some b /\ read_at S64 (bytes v) (get_reg S64 RBP v - 24) = b) /\
  forall i z, nth_error zs i = Some z -> read_at S64 (bytes v) (get_reg S64 RBP v - 32 - 8*Z.of_nat i) = z.

(** The local and external getters return by different routes. Both
    preserve the stack above the return address. The signature test
    then writes the object into the slot just below the saves. *)
Definition prepared w s entry bottom m n zs x :=
  stack x = bottom /\ mapped x = mapped entry /\ limit x = limit s /\ represents_memory w x m /\
  forall y b, mapped y = mapped x ->
    (forall p, ~ (limit x - stack_slack <= p < stack x) -> bytes y p = bytes x p) ->
    kept_regs x y caller_saved -> function_lower w n = Some b -> get_reg S64 RAX y = b ->
    get_reg S64 RBP y = stack entry - 8 /\ forall v, mapped v = mapped y ->
    bytes v = write_at S64 (bytes y) (get_reg S64 RBP y - 24) b -> kept_regs y v caller_saved ->
    represents_memory w v m -> guarded w s entry bottom m n zs v.

Lemma prepare_run w md {rt code} (a : addresses rt code) c lo l ws alloc n zs entry m :
  let s := call_machine c in let sp := stack entry in let pop := reservation ws in let bottom := sp-24-alloc in
  SelectRuntime.ready w md c ->
  represents_memory w entry m -> tls entry = tls s -> limit entry = limit s ->
  (stack s + 8 <= tls s \/ tls s + 24 <= limit s - stack_slack) ->
  Forall2 fits_word ws zs -> packet ws zs entry (sp+8) -> sp+8+pop <= stack s ->
  8 + 8*Z.of_nat (List.length zs) <= alloc -> pop + alloc + 24 <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 ->
  (forall p, bottom-8 <= p -> p+8 <= stack s+8 -> accessible S64 p entry = true) ->
  trace a c lo l (prepare ws alloc) entry (prepared w s entry bottom m n zs).
Proof.
  intros s sp pop bottom R Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Map.
  assert (Pos : 0 <= pop) by exact (proj1 (proj2 (proj2 (proj2 (wire_layout ws))))).
  unfold prepare. eapply trace_app; [eapply start; fold sp s; try lia; intros; apply Map; lia|].
  intros u (Saved & SP & M & Bytes & BX & Xmm & Reg). pose proof (proj1 Saved) as BP. fold sp in BP.
  eapply trace_app; [eapply (save_packet a c lo l ws zs u Types); fold s pop; try lia|].
  - rewrite BP. replace (sp-8+16) with (sp+8) by lia. eapply packet_change; [exact Packet| |exact Xmm|intros; apply Bytes; lia].
    intros r InBank. apply Reg. destruct InBank as [<-|[<-|[<-|[<-|[]]]]]; simpl; intuition discriminate.
  - intros p A B. unfold accessible. rewrite M. apply Map; lia.
  - intros t (Mt & Rt & Bt & Words). split.
    + exists (Basic (Ordinary (IBinary BXor S32 (SReg RSI) RSI))). split; [reflexivity|].
      intros p q r Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intros h pc. set (x := set_flags h (binary_flags BXor S32 (get_reg S32 RSI t) (get_reg S32 RSI t)) (set_reg S32 RSI 0 t)).
      exists x. split; [unfold x; rewrite <- (Z.lxor_nilpotent (get_reg S32 RSI t)) at 1; reflexivity|].
      assert (X : forall r, r <> RSI -> get_reg S64 r x = get_reg S64 r t).
      { intros r Ne. unfold x. rewrite get_reg_set_flags. now apply get_set_reg_other. }
      assert (Mx : mapped x = mapped entry) by exact (eq_trans Mt M).
      assert (Same : forall p, p < bottom \/ sp <= p -> bytes x p = bytes entry p).
      { intros p P. change (bytes t p = bytes entry p). rewrite Bt by lia. apply Bytes; lia. }
      assert (Sx : stack x = bottom) by (unfold stack; rewrite X,Rt by discriminate; exact SP).
      assert (Tx : tls x = tls s) by (unfold tls; rewrite X,Rt,Reg by (simpl; intuition discriminate); exact TLS).
      assert (Lx : limit x = limit s).
      { rewrite <- Limit. unfold limit. rewrite Tx,TLS. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. lia. }
      assert (HistX : represents_memory w x m).
      { refine (proj1 (private_stable _ _ _ R entry x m Hist _)). intros p P. fold s in P. split; [apply Same; lia|now rewrite Mx]. }
      split; [exact Sx|]. split; [exact Mx|]. split; [exact Lx|]. split; [exact HistX|].
      intros y b My By Ry Row A.
      assert (Y : kept_regs u y caller_saved).
      { intros r Other. rewrite Ry,X,Rt; [reflexivity| | |exact Other]; intro E; subst r; apply Other; simpl; auto. }
      assert (Byp : get_reg S64 RBP y = sp-8) by (rewrite Y by (simpl; intuition discriminate); exact BP).
      split; [exact Byp|]. intros v Mv Bv Rv HistV.
      assert (V : kept_regs u v caller_saved) by (intros r Other; rewrite Rv,Y by assumption; reflexivity).
      assert (Bvp : get_reg S64 RBP v = sp-8) by (rewrite V by (simpl; intuition discriminate); exact BP).
      assert (Mv' : mapped v = mapped entry) by congruence.
      assert (Above : forall p, sp-24 <= p -> bytes v p = bytes u p).
      { intros p P. rewrite Bv. unfold write_at. rewrite write_bytes_outside by (cbn; lia). rewrite By by lia.
        exact (Bt p ltac:(lia)). }
      split.
      * unfold SelectThunkExit.saved_words. fold sp. split; [exact Bvp|]. split.
        -- intros p P. unfold accessible. rewrite Mv'. apply Map; lia.
        -- assert (Read : forall p, sp-24 <= p -> read_at S64 (bytes v) p = read_at S64 (bytes u) p).
           { intros p P. apply read_at_agree. intros i I. apply Above; lia. }
           rewrite !Read by lia. exact (proj2 (proj2 Saved)).
      * split; [unfold stack; rewrite V by (simpl; intuition discriminate); exact SP|]. split; [exact Mv'|]. split.
        -- intros p P. rewrite Bv. unfold write_at. rewrite write_bytes_outside by (cbn; lia).
           rewrite By by lia. apply Same. lia.
        -- split; [rewrite V,BX by (simpl; intuition discriminate); exact TLS|]. split.
           ++ intros r Other. rewrite V,Reg; [reflexivity| |]; intro Bad; apply Other; simpl in *; tauto.
           ++ split; [exact HistV|]. split.
              ** exists b. split; [exact Row|]. rewrite Bv,Bvp,Byp,read_write_at_same.
                 rewrite <- A. apply wrap_small,get_reg_range.
              ** intros i z N. specialize (Words i z N). rewrite Z.add_0_l,BP in Words.
                 rewrite Bv,Bvp,Byp,read_write_at_apart by (change (Z.of_nat (size_bytes S64)) with 8; lia). rewrite <- Words.
                 apply read_at_agree. intros j J. rewrite By; [reflexivity|].
                 assert (Idx : (i < List.length zs)%nat) by (apply nth_error_Some; congruence). lia.
Qed.

Theorem prefix_run w md {rt code} (a : addresses rt code) c lo l ws alloc n fail sig generic target zs entry m :
  let s := call_machine c in let sp := stack entry in let pop := reservation ws in let bottom := sp-24-alloc in
  honest w rt -> SelectRuntime.ready w md c -> (imported w n = true /\ exists b, function_lower w n = Some b) ->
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
    [exact (prepare_run w md a c lo l ws alloc n zs entry m R Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Map)|].
  intros x (Sx & Mx & Lx & HistX & Next). fold bottom in Sx. fold s in Lx.
  eapply trace_app; [eapply (resolve_getter w md a c lo l n x m H R Outside Label HistX);
    [now rewrite Sx|lia| |exact Lx|lia|fold s; lia]|].
  { unfold accessible. rewrite Mx. apply Map; lia. }
  intros y (My & By & Ry & HistY & b & Row & A & D). destruct (Next y b My By Ry Row A) as [BP Done]. fold sp in BP.
  rewrite <- (app_nil_r (checks _ _ _)). eapply trace_app;
    [eapply (guard w md a c lo l n y m b sig target fail generic H R Row Fast HistY A D); fold s; try lia|].
  { unfold accessible. rewrite My,Mx. apply Map; lia. }
  intros v (Mv & Bv & Rv & HistV & _). now apply Done.
Qed.
