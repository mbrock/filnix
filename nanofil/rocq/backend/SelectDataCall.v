(** The helper accepts only a nonempty, aligned suffix of a live object.
    Its normal return gives the caller a byte count in RAX. If the
    runtime cannot allocate the buffers, it can stop instead. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Amd64Checks Located Gimso SelectRep SelectReturn SelectInv
  SelectRuntime SelectRetained SelectFile SelectRouting SelectPoll SelectHelper SelectDataFrame
  SelectDataExit SelectDataPacket SelectFootprint SelectShadowKeep SelectMapKeep.
From Backend Require SelectExternal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Call.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code}
  (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout) (cut : nat -> bool)
  (rep : function_call -> lconfig -> nat -> machine -> Prop) (w : world) (md : Syntax.module)
  (c : function_call) (l : lconfig) (rc : rctx) (K : SelectFootprint.tracked) (ro : oid -> bool) (arr : oid -> Z).
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.
Let s := call_machine c.
Let m := lc_mem l.
Hypothesis Ready : ready w md c.
Hypothesis Outside : returns_outside a c /\ services mode w md c.
Hypothesis Sig : fn_ret (call_function c) = RData.
Hypothesis Report : forall u xs, returning w md c l rc K ro arr u ->
  reports (function_lower w) result ge lo c l u K ro (RetData xs) (get_reg S64 RCX u).

Lemma empty pc u :
  returning w md c l rc K ro arr u -> lfinal ge lo l (RetData []) ->
  nth_error code pc = Some (ins "xor" "l" [reg "edx";reg "edx"]) ->
  forall done, nth_error code (S pc) = Some (label done) ->
  placed_at code (S (S pc)) (ending rc) ->
  (forall j, (pc < j < S (S pc) + List.length (ending rc))%nat -> cut j = false) ->
  run false l pc u.
Proof.
  intros State Final Clear done Label Here Interior.
  assert (More : (0 < List.length (ending rc))%nat).
  { unfold ending. rewrite length_app. cbn [rsuccess List.length]. lia. }
  eapply routed_line; [exact Clear|now apply ordinary_here| |].
  - exists (Basic (Ordinary (IBinary BXor S32 (SReg RDX) RDX))). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. set (t := set_flags h (binary_flags BXor S32 (get_reg S32 RDX u) (get_reg S32 RDX u)) (set_reg S32 RDX 0 u)).
    assert (Step : file_step a h pc (ins "xor" "l" [reg "edx";reg "edx"]) u = Some (Go (S pc),t)).
    { unfold t. rewrite <- (Z.lxor_nilpotent (get_reg S32 RDX u)) at 1. reflexivity. }
    unfold ins in Step. rewrite Step. exists l. split; [apply rt_refl|]. rewrite Interior by lia. eapply routed_skip; [exact Label|].
    rewrite Interior by lia. assert (New : returning w md c l rc K ro arr t).
    { refine (moved _ _ _ _ _ _ _ _ u t Ready State eq_refl eq_refl eq_refl eq_refl _). intros r; destruct r; reflexivity. }
    refine (finish a mode ge lo cut rep w md c l rc K ro arr t _ [] (proj1 Outside) New Sig Final _ (Report t [] New) Here _).
    + intros v _ _ A D. split; [exact A|]. split; [exact D|]. split; [cbn; lia|]. intros [|i] x Bad; discriminate.
    + intros; apply Interior; lia.
Qed.

Theorem copy pc v b obj x done dst :
  let xs := data_words m x (Z.to_nat (Z.max 0 (r_end obj-x) / 8)) in
  compiles_to_amd64 md code -> honest w rt -> rc_framed rc = true -> objects_fit (m_regions m) ->
  returning w md c l rc K ro arr v -> scan w c v -> stack v mod 16 = 0 ->
  K b -> object_region b (m_regions m) = Some obj -> r_life obj = Live -> addr b <= x < r_end obj -> x mod 8 = 0 ->
  reg64_at v RSI = x -> reg64_at v RDX = addr b -> tls v = tls s -> return_input v -> lfinal ge lo l (RetData xs) ->
  reaches mode c pc v -> nth_error code pc = Some (ins0 "call" [plt helper]) ->
  nth_error code (S pc) = Some (ins "mov" "q" [reg "rax";reg "rdx"]) ->
  nth_error code (S (S pc)) = Some (ins0 "jmp" [sym done]) -> label_pc code done = Some dst ->
  placed_at code dst (ending rc) -> (S (S pc) < dst)%nat ->
  (forall j, (pc < j < dst + List.length (ending rc))%nat -> cut j = false) -> run false l pc v.
Proof.
  intros xs Built H Framed Fit State Scan Align Member Found LiveObj Range Al X B Thread Guard Final Reach Here Move Jump Target End Pos Interior.
  pose proof (heap _ _ _ _ _ _ _ _ _ State) as Held.
  pose proof (frame_stack c rc s v (conj (Z.le_refl _) eq_refl) (registers _ _ _ _ _ _ _ _ _ State) (area _ _ _ _ _ _ _ _ _ State)) as Room.
  assert (Site : site s helper v).
  { split; [exact Room|]. split; [exact Align|]. split; [now left|]. right; right. unfold helper,site_helpers; simpl; tauto. }
  destruct (call_loan_by w md c a mode pc helper v m H Built Outside Reach Here eq_refl
    ltac:(unfold helper,reporter;simpl;intuition discriminate)
    (history_at _ _ _ _ _ _ _ _ Held) Site (locks_at _ _ _ _ _ _ _ _ Held) ltac:(intros Bad; discriminate)) as [Valid Loan].
  assert (Input : checked_input w helper v) by exact (conj Valid Guard).
  pose proof (SelectExternal.compiled_external md code helper Built eq_refl) as External.
  refine (borrowed_line_by w md a mode ge lo cut rep c l pc v helper (runtime_here mode pc helper v Here External eq_refl)
    Ready H Reach Here External ltac:(discriminate) _ _ Input Loan _ _).
  - unfold helper,reporter; simpl; intuition discriminate.
  - lia.
  - intros why Stop. change (why = Exhausted) in Stop. subst why. now left.
  - intros t _ _ Call Storage _. exists l. split; [apply rt_refl|]. rewrite Interior by lia.
    pose proof (after_call _ _ _ _ _ _ _ _ _ _ _ Ready H State Framed Thread Scan Input Loan Call Storage) as After.
    set (u := set_reg S64 RDX (get_reg S64 RAX t) t).
    assert (New : returning w md c l rc K ro arr u).
    { refine (moved _ _ _ _ _ _ _ _ t u Ready After eq_refl eq_refl eq_refl eq_refl _). intros r; destruct r; reflexivity. }
    eapply routed_line; [exact Move|now apply ordinary_here| |].
    + exists (Basic (Ordinary (IMov S64 (SReg RAX) RDX))). split; [reflexivity|].
      intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intro h. assert (Step : file_step a h (S pc) (ins "mov" "q" [reg "rax";reg "rdx"]) t = Some (Go (S (S pc)),u)) by reflexivity.
      unfold ins in Step. rewrite Step. exists l. split; [apply rt_refl|]. rewrite Interior by lia.
      eapply routed_line; [exact Jump|now apply ordinary_here| |].
      * exists (Basic (Amd64AuditDecode.Jump None done)). split; [reflexivity|].
        intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
      * intro g. assert (GoTo : file_step a g (S (S pc)) (ins0 "jmp" [sym done]) u = Some (Go dst,u)).
        { change (option_map (fun j => (Go j,u)) (label_pc code done) = Some (Go dst,u)). now rewrite Target. }
        unfold ins0 in GoTo. rewrite GoTo. exists l. split; [apply rt_refl|].
        assert (More : (0 < List.length (ending rc))%nat) by (unfold ending; rewrite length_app; cbn [rsuccess List.length]; lia).
        rewrite Interior by lia. refine (finish a mode ge lo cut rep w md c l rc K ro arr u dst xs (proj1 Outside) New Sig Final _ (Report u xs New) End _).
        2: { intros; apply Interior; lia. }
        intros z M Same Flag D. unfold u in D. rewrite get_set_reg_same in D by easy. rewrite wrap_small in D by apply get_reg_range.
        pose proof (return_ok _ _ H v t Input Call) as Effect.
        refine (copied w s K m ro arr v t z b obj x (retained_heap _ _ _ _ _ _ _ _ Held) _
          Member Found LiveObj Fit Range Al X B Thread Effect Flag D Same).
        assert (Change : private_change s t z).
        { intros p Away. split; [apply Same; unfold s in *; lia|exact (f_equal (fun f => f p) M)]. }
        assert (Meta : metadata_kept w v z).
        { eapply keep_metadata; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Storage)))))|].
          exact (private_metadata _ _ _ _ _ Ready Change). }
        pose proof (shadows_at _ _ _ _ _ _ _ _ Held) as Rules.
        intros lw cap Edge [[Root|(i & r & F & Dead & Last & Cap & Case)]|[(n & Cap & Header)|[(opaque & Cap & Eq & Header)|Handle]]].
        -- left. now left.
        -- left. right. exists i,r. split; [exact F|]. split; [exact Dead|]. split; [exact Last|]. split; [exact Cap|].
           rewrite Cap in Edge. destruct Case as [[-> Header]|[Ne Single]].
           ++ left. split; [reflexivity|].
              pose proof (grown_heap w s K m ro arr v i r (objects_at _ _ _ _ _ _ _ _ Held)
                (protected_at _ _ _ _ _ _ _ _ Held) Rules F Last Edge Header Dead) as Grow.
              destruct (proj1 (proj2 Effect) (grow K i) _ _ _ (history_at _ _ _ _ _ _ _ _ Held)
                (proj1 (proj2 (proj2 (proj2 Rules)))) (Grow v eq_refl ltac:(intros; now split))) as (_ & _ & _ & _ & _ & _ & _ & Private).
              exact (headers_on _ _ _ _ _ (Private c Loan Grow z M Change) i r (or_intror eq_refl) F).
           ++ right. split; [exact Ne|]. rewrite (proj1 (proj1 Rules _ _ _ Edge) Ne) in Single |- *.
              exact (keep_singleton _ _ _ Meta Single).
        -- right. left. exists n. split; [exact Cap|]. rewrite Cap in Edge.
           exact (keep_function _ _ _ _ _ Meta (proj1 (proj2 Rules) _ _ Edge) Header).
        -- right. right. left. exists opaque. split; [exact Cap|]. split; [exact Eq|]. rewrite Cap in Edge.
           exact (proj2 (SelectMapKeep.keep_opaque _ _ _ _ Meta (conj (proj2 (proj1 (proj2 (proj2 Rules)) _ _ Edge)) Header))).
        -- right. right. now right.
Qed.
End Call.
