(** Two routines stand between a variadic function and its caller.
    Each saves registers on the stack. We show that both routines
    recover the values they saved, even if the function changed the heap. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64LoopGuard
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64AuditCompiler Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectReturn SelectCall SelectThunkExit SelectInline SelectRelease
  SelectAdapterFrame SelectAdapterExit SelectAdapterResume SelectThunkRead SelectStack SelectDriver.
From Backend Require SelectRuntime SelectResult SelectTrace.
From Backend Require Import SelectRouting SelectInv.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Back.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}
  (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : Amd64Flow.linkage} (a : addresses rt (output_lines os)) (route : routing a)
  (c : function_call) (ge : genv) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (l : lconfig).
Let outer := call_machine c.
Let code := output_lines os.
Let cut := cuts os md.
Let lo := layout_of md.
Let run := run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

(** The caller expects its result as soon as it regains control.
    We take the IR return step when the machine jumps back to the caller. *)
Lemma return_cut lines pc resume v t :
  fragment result a c ge lo (fun dst q y => dst = Some (Resume resume) /\ q = l /\ y = t) lines pc l v ->
  (exists next, lreachable ge lo l next /\ run (cut resume) next resume t) ->
  fragment result a c ge lo (fun dst q y => dst = Some (Resume resume) /\ run (cut resume) q resume y) lines pc l v.
Proof.
  intros Run (next & Step & Done).
  enough (forall xs i q z, fragment result a c ge lo (fun dst q y => dst = Some (Resume resume) /\ q = l /\ y = t) xs i q z ->
    fragment result a c ge lo (fun dst q y => dst = Some (Resume resume) /\ run (cut resume) q resume y) xs i q z) by auto.
  induction xs as [|line tail IH]; intros i q z Exec; [destruct Exec as [Bad _]; discriminate|].
  destruct line as [[|name]| |op suf args|]; try contradiction; [now apply IH|].
  destruct Exec as [Safe Exec]. split; [exact Safe|]. intro h. specialize (Exec h).
  destruct (file_step a h i (Ins op suf args) z) as [[[j|why] y]|]; [|exact Exec|contradiction].
  destruct Exec as (q' & Reach & [[-> More]|(dst & At & Eq & -> & ->)]).
  - exists q'. split; [exact Reach|]. left. split; [reflexivity|now apply IH].
  - exists next. split; [eapply rt_trans; eassumption|]. right. exists dst. auto.
Qed.

Theorem thunk_back lf pd cs s u links parent before ls caller entry mid outgoing alloc drop
    d f v resume x low :
  unique_labels code = true -> SelectRuntime.ready w md c ->
  chain md outer ((lf,pd)::cs) s u links ->
  thunk_link md outer cs parent before ls caller entry mid s outgoing alloc drop ->
  thunk_window md os a caller d f mid s drop -> fn_ret f = SelectResult.result_type caller d ->
  (resume < List.length code)%nat -> caller_pc entry = address_of a resume ->
  stack outer + 8 <= tls s \/ tls s + 24 <= stack s ->
  limit outer - stack_slack <= stack s + 8 -> backed c v ->
  (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes v p = bytes u p) ->
  get_reg S64 RAX v = 0 -> result_half false (clear_half (fn_ret f) false) v = x ->
  result_half true (clear_half (fn_ret f) true) v = low ->
  stack v = wrap S64 (stack s + 8) -> get_reg S64 RBP v = get_reg S64 RBP s ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) ->
  (forall t, (forall p, ~ cc outer p -> bytes t p = bytes v p) -> mapped t = mapped v ->
    get_reg S64 RBP t = get_reg S64 RBP entry -> stack t = wrap S64 (stack entry + 8) ->
    (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) t = get_reg S64 (home_register r) entry) ->
    get_reg S64 RAX t = 0 ->
    (match d with SelectResult.Plain None => True
     | SelectResult.Plain (Some _) => get_reg S64 RDX t = wrap S64 x
     | SelectResult.Pair _ => get_reg S64 RDX t = wrap S64 x /\ get_reg S64 RCX t = wrap S64 low end) ->
    exists next, lreachable ge lo l next /\ run (cut resume) next resume t) ->
  forall pc, caller_pc s = address_of a pc -> (pc < List.length code)%nat -> run (cut pc) l pc v.
Proof.
  intros Unique Ready Chain ((Tail & _ & Gap & _) & _ & _ & Out & Alloc & Drop & Amount & Pos & Nonneg & _ & BX & Thread & _ & High & A & B & C & D & (Base & _ & E & F & G & H) & Kept)
    (res & srcs & done & out & retok & exc & first & last & exit & Res & _ & Offsets & Kind & Bound & Addr & Last & Return & Label & Body & Read & Exit & Inside & Rest & End)
    TypeF Size PC Apart Floor Map Bytes Clear Data Shadow SP BP Regs Done pc Address Range.
  pose proof (SelectRuntime.initial_cc _ _ _ Ready) as Space.
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (Ceiling & _ & TLS).
  pose proof (get_reg_range S64 RSP outer) as Max. fold (stack outer) in Max.
  pose proof (get_reg_range S64 RSP s) as Min. fold (stack s) in Min.
  rewrite wrap_small in SP by lia.
  assert (Same : forall p, stack v <= p <= stack outer -> read_at S64 (bytes v) p = read_at S64 (bytes s) p).
  { intros p P. apply read_at_agree. intros i I. cbn in I. rewrite Bytes by lia. apply (suspended_stack _ _ _ _ _ _ _ _ Chain). lia. }
  assert (Pages : forall p, stack v <= p <= stack outer -> accessible S64 p v = true).
  { intros p P. apply (SelectTrace.stack_word _ _ _ _ _ Ready Map); fold outer; lia. }
  assert (Start : pc = first).
  { rewrite Address in Addr. eapply (address_injective a); eassumption. }
  subst pc.
  assert (NoLane : double_result (fn_ret f) = false) by (destruct Kind as [<-|[<-|[<-|[<-|[]]]]]; reflexivity).
  pose proof (exit_adapter a c ge lo l (result:=result) (fn_ret f) res done first v mid last drop true
    ltac:(cbn in Kind |- *; tauto) Res Space Map (eq_trans (Regs HRbx ltac:(cbn; auto)) (eq_trans BX TLS)) Clear (proj1 Amount) ltac:(fold outer; lia)) as Run.
  cbn [save_size extra_words extra_pops] in Run.
  specialize (Run ltac:(fold outer; lia) ltac:(intros; apply Pages; lia)
    ltac:(rewrite !Same by lia; replace (stack v + drop) with (stack s + drop + 8) by lia;
       rewrite A; replace (stack s + drop + 8 + 8) with (stack s + drop + 16) by lia; auto)
    ltac:(rewrite Same by lia; replace (stack v + drop + 16) with (stack s + drop + 24) by lia; exact C) Last
    ltac:(rewrite Same by lia; replace (stack v + drop + 16 + 8) with (stack mid) by lia; congruence)).
  set (lines := tl (generic_entry_call res drop done) ++
    [ins "pop" "q" [reg "r13"]; ins "pop" "q" [reg "r12"]; ins "pop" "q" [reg "rbx"]; ins0 "ret" []]) in *.
  replace (cut first) with (match lines with [] => cut first | _ => false end)
    by (destruct lines; [reflexivity|symmetry; apply Inside; cbn [List.length]; lia]).
  refine (placed_by route FileCall.owned result ge lo cut rep c _ _ l _ _ _ _ _
    (rt_refl _ _ _) Body eq_refl ltac:(intros; apply Inside; lia)
    (routed_exit a c ge lo l route (fn_ret f) res done drop true _ first v ltac:(cbn in Kind |- *; tauto) Res Run)).
  intros dst next t i _ (-> & -> & g & h & ->) Dst. change (i = last) in Dst. subst i.
  set (z := restored c (fn_ret f) (released drop g v) mid true h).
  assert (ZMap : mapped z = mapped v) by (unfold z,restored,staged; rewrite NoLane; apply (released_map drop g v)).
  assert (ZBytes : forall p, ~ cc outer p -> bytes z p = bytes v p).
  { intros p Away. unfold z. rewrite restored_bytes by exact Away. now rewrite released_bytes. }
  assert (ZWord : forall sh, read_at S64 (bytes z) (tls outer + offset sh 0) = result_half sh (clear_half (fn_ret f) sh) v).
  { intro sh. unfold z,outer. rewrite restored_word. unfold staged. rewrite NoLane. unfold result_half. destruct (clear_half (fn_ret f) sh); [reflexivity|].
    apply released_reg. now destruct sh. }
  rewrite TypeF in Res.
  refine (thunk_result a route c ge lo cut rep l last z out retok exc exit caller d res srcs x low Res Offsets Unique Read Rest
    Space _ _ Label _ _ (eq_trans (ZWord false) Data) (eq_trans (ZWord true) Shadow) _).
  5: {
    intros y YBytes YMap YBP YRegs YClear Value.
    assert (Saved : saved_words entry y).
    { assert (ReadY : forall p, stack entry - 24 <= p <= stack entry -> read_at S64 (bytes y) p = read_at S64 (bytes s) p).
      { intros p P. rewrite YBytes, <- Same by lia. apply read_at_agree. intros i I. cbn in I. apply ZBytes.
        intro In. exact (proj2 (proj2 Space _ In) ltac:(fold outer; lia)). }
      split; [rewrite YBP; unfold z,restored,staged; rewrite NoLane; change (get_reg S64 RBP (released drop g v) = stack entry - 8); rewrite released_reg by easy; congruence|].
      split; [intros; unfold accessible; rewrite YMap,ZMap; apply Pages; lia|]. rewrite !ReadY by lia. auto. }
    unfold cut. rewrite End by (cbn [epilogue List.length]; lia).
    refine (placed_local route c ge lo cut rep _ _ l _ epilogue exit l y
      ltac:(intros i Member state; repeat (destruct Member as [<-|Member]; [apply ordinary_here; discriminate|]); contradiction)
      (rt_refl _ _ _) Exit eq_refl ltac:(intros; apply End; lia)
      (return_cut _ _ _ _ _ (return_to_caller a c ge lo l exit resume entry y ltac:(lia) ltac:(fold outer; lia) Saved Size PC) _)).
    1: { intros target next t i _ [-> RunNext] Target. change (i = resume) in Target. now subst i. }
    apply (Done (unwind entry y)).
    + intros p Away. change (bytes y p = bytes v p). rewrite YBytes. now apply ZBytes.
    + exact (eq_trans YMap ZMap).
    + unfold unwind,pop. rewrite get_set_reg_other,get_set_reg_same by easy. apply wrap_small,get_reg_range.
    + unfold unwind,stack. now rewrite get_set_reg_same.
    + intros r InR. unfold unwind,pop. destruct r; try solve [simpl in InR; intuition discriminate];
        cbn [home_register]; repeat rewrite get_set_reg_other by discriminate;
        try solve [rewrite get_set_reg_same by easy; apply wrap_small,get_reg_range];
        rewrite YRegs by (cbn; auto); unfold z,restored,extra_restored,pop,staged; rewrite NoLane; repeat rewrite get_set_reg_other by discriminate;
        try solve [rewrite get_set_reg_same by easy; rewrite wrap_small by apply get_reg_range; apply Kept; cbn; auto].
      * change (get_reg S64 R14 (released drop g v) = get_reg S64 R14 entry). rewrite released_reg by easy.
        exact (eq_trans (Regs HR14 InR) (eq_trans (High R14 ltac:(cbn; auto)) (Kept R14 ltac:(cbn; auto)))).
      * change (get_reg S64 R15 (released drop g v) = get_reg S64 R15 entry). rewrite released_reg by easy.
        exact (eq_trans (Regs HR15 InR) (eq_trans (High R15 ltac:(cbn; auto)) (Kept R15 ltac:(cbn; auto)))).
    + exact YClear.
    + destruct d as [[n|]|n]; exact Value. }
  - unfold backed. rewrite ZMap. exact Map.
  - unfold z,restored,pop. rewrite get_set_reg_other,get_set_reg_same by easy. rewrite wrap_small by apply get_reg_range. exact (eq_trans Thread TLS).
  - apply clear_bit. unfold z,restored,staged. rewrite NoLane. change (get_reg S64 RAX (released drop g v) = 0). now rewrite released_reg by easy.
  - reflexivity.
Qed.
End Back.
