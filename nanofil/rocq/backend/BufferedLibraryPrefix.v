(** A caller running under an adapter saves its arguments in the private frame before
    calling the library [[getter]]. We show that each write stays in
    the space that the public adapter already owns. *)
From Backend Require BufferedAccess BufferedLoan SelectThunkExit SelectLibraryMachine.
From Stdlib Require Import List String ZArith Lia Relations Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs EmitObject EmitInst EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines Amd64File
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectPacket SelectSpill SelectOutgoing SelectReservation
  SelectStack SelectWire SelectTransmit SelectReturn SelectStubSave SelectStubReload SelectStubFrame
  SelectRuntime SelectStubGetter SelectStubGuard SelectMixed SelectMixedWire SelectMixedSave SelectMismatch
  SelectSpanGuard SelectImport SelectStubPrefix SelectALU SelectFootprint SelectFastGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma stable w md public c : BufferedAccess.setup w md public c ->
  forall v t m, represents_memory w v m -> private_change (call_machine c) v t ->
  represents_memory w t m /\ lock_state w (bytes t) (tls (call_machine public)) = lock_state w (bytes v) (tls (call_machine public)).
Proof.
  intros R v t m H P. exact (SelectRetained.entry_stable _ _ _ (BufferedAccess.preserve _ _ _ (BufferedAccess.public _ _ _ _ R)) v t m H
    (BufferedLoan.private _ _ _ _ (BufferedAccess.private_root _ _ _ _ R) P)).
Qed.
Lemma prepare_run w md public {rt code} (a : addresses rt code) c lo l ws alloc n zs entry m :
  let s := call_machine c in let sp := stack entry in let pop := reservation ws in let bottom := sp-24-alloc in
  BufferedAccess.setup w md public c ->
  represents_memory w entry m -> tls entry = tls s -> limit entry = limit s ->
  (stack s + 8 <= tls s \/ tls s + 24 <= limit s - stack_slack) ->
  Forall2 fits_word ws zs -> SelectMixedWire.packet ws zs entry (sp+8) -> sp+8+pop <= stack s ->
  8 + 8*Z.of_nat (List.length zs) <= alloc -> pop + alloc + 24 <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 ->
  (forall p, bottom-8 <= p -> p+8 <= stack s+8 -> accessible S64 p entry = true) ->
  trace a c lo l (prepare ws alloc) entry (SelectStubPrefix.prepared w s entry bottom m n zs).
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
      { refine (proj1 (stable _ _ _ _ R entry x m Hist _)). intros p P. fold s in P. split; [apply Same; lia|now rewrite Mx]. }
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
Lemma resolve_getter w md public {rt code} (a : addresses rt code) c lo l n v m :
  honest w rt -> BufferedAccess.setup w md public c -> (imported w n = true /\ exists b, function_lower w n = Some b) ->
  label_pc code (getter_symbol (name_text n)) = None -> represents_memory w v m ->
  stack v mod 16 = 0 -> 8 <= stack v -> accessible S64 (stack v-8) v = true ->
  limit v = limit (call_machine c) -> limit v - stack_slack <= stack v - 8 -> stack v <= stack (call_machine c) ->
  trace a c lo l [ins0 "call" [plt (getter_symbol (name_text n))]] v (fun t =>
    mapped t = mapped v /\ (forall x, ~ (limit v - stack_slack <= x < stack v) -> bytes t x = bytes v x) /\
    kept_regs v t caller_saved /\ represents_memory w t m /\
    exists b, function_lower w n = Some b /\ reg64_at t RAX = b /\ reg64_at t RDX = b).
Proof.
  intros H R (Import & b & Row) Label Hist Aligned Space Access Limit Floor Top.
  destruct (external_get _ _ H n b v m Import Row Hist Aligned Space Access) as (t & Call & Map & Bytes & Kept & X & Y).
  split.
  - exists (Basic (Invoke (getter_symbol (name_text n)))). split.
    + unfold file_decode. change (local_call _ _) with (label_pc code (getter_symbol (name_text n))). now rewrite Label.
    + intros p len need Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
      left. left. fold (stack v). rewrite wrap_small; [lia|]. pose proof (get_reg_range S64 RSP v). unfold stack in *. lia.
  - intros h pc. exists t. split.
    + rewrite (external_plt a h pc _ v Label ltac:(discriminate) ltac:(discriminate)).
      change (helper_result rt pc (getter_symbol (name_text n)) v = Some (Go (S pc),t)). unfold helper_result. now rewrite Call.
    + split; [exact Map|]. split; [exact Bytes|]. split; [exact Kept|]. split; [|now exists b].
      apply (proj1 (stable _ _ _ _ R v t m Hist ltac:(intros x Away; split; [apply Bytes; lia|now rewrite Map]))).
Qed.
Lemma save_checked w md public {rt code} (a : addresses rt code) c lo l n v m b fail :
  let p := get_reg S64 RBP v - 24 in
  honest w rt -> BufferedAccess.setup w md public c -> function_lower w n = Some b ->
  represents_memory w v m -> get_reg S64 RAX v = b -> get_reg S64 RDX v = b ->
  0 <= p -> limit (call_machine c) - stack_slack <= p -> p+8 <= stack (call_machine c) ->
  accessible S64 p v = true -> trace a c lo l (save_object fail) v (fun t =>
    mapped t = mapped v /\ bytes t = write_at S64 (bytes v) p b /\ kept_regs v t caller_saved /\
    represents_memory w t m /\ get_reg S64 RCX t = b).
Proof.
  intros p H R Row Hist A D Low Limit High Access.
  destruct (linked_functions _ _ H n b Row) as [Link Header]. specialize (Header v m Hist).
  assert (Fits : wrap S64 b = b) by (apply wrap_small; change (0 <= b < 2^64); pose proof (proj1 Header); lia).
  set (u := set_reg S64 RCX b v).
  unfold save_object. eapply trace_app with (mid:=fun t => t = u).
  { eapply trace_move; [|reflexivity]. eapply decoded_move with (i:=IMov S64 (SReg RDX) RCX); [auto|reflexivity|intros; discriminate|].
    intro h. cbn [Amd64Step.step source_value]. now rewrite D. }
  intros t ->. eapply trace_app; [eapply check_function with (u:=u) (b:=b); [exact Header|exact Link|exact A|]|].
  { unfold u. rewrite get_set_reg_same by reflexivity. exact Fits. }
  intros y [Same C]. pose proof (SelectStubGuard.preserved _ _ Same) as Keep. destruct Same as (Bytes & Map & G).
  change (mapped y = mapped v) in Map. change (bytes y = bytes v) in Bytes.
  assert (Addr : effective_address (mkAddress RBP (-24)) y = p).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite G by (now left || discriminate).
    change (wrap S64 (get_reg S64 RBP v + -24) = p). rewrite wrap_small; unfold p in *; pose proof (get_reg_range S64 RBP v); lia. }
  set (z := set_bytes (write_at S64 (bytes v) p b) y).
  rewrite <- (app_nil_r [ins "mov" "q" [reg "rcx";Layout.mem saved_object "rbp"]]).
  eapply trace_app with (mid:=fun t => t = z).
  { eapply trace_move; [|reflexivity]. eapply decoded_move with (i:=IStore S64 RCX (mkAddress RBP (-24))); [auto|reflexivity| |].
    - intros q len r Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite Addr in Touch.
      injection Touch as <- <- <-. left. change (operand_size S64) with 8. lia.
    - intro h. cbn [Amd64Step.step]. rewrite Addr,C,Bytes. unfold accessible. rewrite Map. unfold accessible in Access. now rewrite Access. }
  intros t ->.
  assert (New : represents_memory w z m).
  { refine (proj1 (stable _ _ _ _ R v z m Hist _)). intros q Out. split; [apply write_bytes_outside; cbn; lia|exact (f_equal (fun f => f q) Map)]. }
  split; [exact Map|]. split; [reflexivity|]. split; [|now split].
  intros r Other. change (get_reg S64 r y = get_reg S64 r v). rewrite Keep by assumption.
  unfold u. rewrite get_set_reg_other; [reflexivity|intro E; subst r; apply Other; right; left; reflexivity].
Qed.
Section Thunk.
Variable public : function_call.
Context {result : FileCall.exit_contract} (w : world) (md : Syntax.module) {rt code}
  (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig).
Let s := call_machine c.

Theorem branch pc ws alloc n fail tag generic dst base target zs entry :
  let sp := stack entry in let pop := reservation ws in let bottom := sp-24-alloc in
  honest w rt -> BufferedAccess.setup w md public c -> imported w n = true -> function_lower w n = Some base ->
  label_pc code (getter_symbol (name_text n)) = None -> generic_header w base target ->
  (match tag with SigNumber sig => 0 < sig < size_modulus S64 /\ label_pc code generic = Some dst
   | SigNever _ _ => True end) ->
  represents_memory w entry (lc_mem l) -> tls entry = tls s -> limit entry = limit s ->
  (stack s + 8 <= tls s \/ tls s + 24 <= limit s - stack_slack) ->
  Forall2 fits_word ws zs -> SelectMixedWire.packet ws zs entry (sp+8) -> sp+8+pop <= stack s ->
  8 + 8*Z.of_nat (List.length zs) <= alloc -> pop + alloc + 24 <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 -> bottom mod 16 = 0 ->
  (forall p, bottom-8 <= p -> p+8 <= stack s+8 -> accessible S64 p entry = true) ->
  fragment result a c ge lo (fun d next v => d = SelectLibraryMachine.transfer tag generic /\ next = l /\
    guarded w s entry bottom (lc_mem l) n zs v) (SelectLibraryMachine.adapter_prefix ws alloc n fail tag generic) pc l entry.
Proof.
  intros sp pop bottom H R Outside Pin Label [_ Object] Route Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Align Map.
  assert (Pos : 0 <= pop) by exact (proj1 (proj2 (proj2 (proj2 (wire_layout ws))))).
  unfold SelectLibraryMachine.adapter_prefix. eapply prefix_trace;
    [exact (prepare_run w md public a c lo l ws alloc n zs entry _ R Hist TLS Limit Apart Types Packet Top Fit Room Low Floor Map)|].
  intros x (Sx & Mx & Lx & HistX & Next). fold bottom in Sx. fold s in Lx.
  eapply prefix_trace; [eapply (resolve_getter w md public a c lo l n x _ H R (conj Outside (ex_intro _ base Pin)) Label HistX);
    [now rewrite Sx|lia| |exact Lx|lia|fold s; lia]|].
  { unfold accessible. rewrite Mx. apply Map; lia. }
  intros y (My & By & Ry & HistY & b & Row & A & D). rewrite Pin in Row. injection Row as <-.
  destruct (Next y base My By Ry Pin A) as [BP Done]. fold sp in BP.
  destruct (linked_functions _ _ H n base Pin) as [Link Header].
  eapply prefix_trace; [eapply (save_checked w md public a c lo l n y _ base fail H R Pin HistY A D); fold s; try lia|].
  { unfold accessible. rewrite My,Mx. apply Map; lia. }
  intros z (Mz & Bytes & Keep & New & C). destruct tag as [sig|r args].
  2: { split; [reflexivity|]. split; [reflexivity|]. now apply Done. }
  destruct Route as [Fits Send]. destruct (Object z _ New) as (Mapped & Word & _).
  eapply dispatch; [exact Link|exact (proj1 (Header _ _ HistY))|exact C|exact Mapped|exact Word| |apply rt_refl|].
  - intros _. split; [lia|exact Send].
  - intros t Same. rewrite (proj2 (Z.eqb_neq 0 sig) ltac:(lia)). pose proof (SelectStubGuard.preserved _ _ Same) as Reg.
    destruct Same as (B & M & _). split; [reflexivity|]. split; [reflexivity|].
    apply Done; [exact (eq_trans M Mz)|exact (eq_trans B Bytes)| |].
    + intros r Other. now rewrite Reg,Keep by assumption.
    + refine (proj1 (stable _ _ _ _ R z t _ New _)). intros q _. now rewrite B,M.
Qed.
End Thunk.
