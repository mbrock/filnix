(** A buffered return writes to the caller's stack before it restores
    the callee's saved registers. The caller's loan bounds the writes.
    The callee's frame bounds the reads, including the final return
    address. We check both against the outer call's [[stack]]. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AuditCompiler Amd64File Amd64AllocatedHome Amd64Frame Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectReturn SelectCall SelectBufferLoad SelectBufferStore SelectRouting SelectDriver.
From Backend Require Import Amd64EmitStack Amd64StaticUsesLines.
From Backend Require SelectBuffer ResultArea SetjmpResult SetjmpExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Replay.
Context {rt code} (a : addresses rt code) (outer : function_call) (lo : layout) (l : lconfig).
Let o := call_machine outer.

(** Each move advances by one line for every choice of flags. Only
    the last instruction may use the address on the stack. *)
Definition plain i := match i with
  | Ins op _ _ => op <> "call" /\ helper_form i = i /\ local_call code i = None /\
      extra_decode i = None /\ is_ret i = false /\ fast_indirect i = false
  | _ => False end.

Inductive path : list line -> machine -> Prop :=
| pop v : limit o - stack_slack <= stack v <= stack o -> path [ins0 "ret" []] v
| more ls tail v t : Forall plain ls -> moves a outer lo l v ls t -> path tail t -> path (ls ++ tail) v.

Lemma quiet {os} (mode : routing a) md ls u : code = output_lines os -> path ls u ->
  Forall (fun i => plan_call os md i = false /\ forall v, stays mode i v) ls.
Proof.
  intros Eq P. induction P as [v R|ls tail v t Lines M _ IH].
  - constructor; [split; [reflexivity|intro; apply ordinary_here; discriminate]|constructor].
  - apply Forall_app. split; [|exact IH]. eapply Forall_impl; [|exact Lines].
    intros [| |op suf args|] H; try contradiction. destruct H as (Not & _ & Local & _ & _ & Fast).
    split; [unfold plan_call; now rewrite <- Eq,Local|intro; now apply ordinary_here].
Qed.

(** One successful procedure run fixes the final machine. The file
    proof additionally grants each attempted operand and supplies a
    successor for every choice of undefined flags. *)
Lemma replay {result : FileCall.exit_contract} ge (post : option target -> lconfig -> machine -> Prop) ls u : path ls u ->
  forall hs i target t events pc resume last,
  run_from rt hs ls i None u = Some (Returned target,t,events) -> line_at a target = Some resume ->
  lreachable ge lo l last -> post (Some (Resume resume)) last t -> fragment result a outer ge lo post ls pc l u.
Proof.
  intro P. induction P as [v R|ls tail v w Lines M _ IH]; intros hs i target t events pc resume final Run At Reach Done.
  - cbn [run_from] in Run.
    rewrite (audit_decode_sound _ _ (Ins "ret" None []) Return _ eq_refl) in Run. cbn [audit_step] in Run.
    change (get_reg S64 RSP v) with (stack v) in Run. destruct (accessible S64 (stack v) v) eqn:Read; [|discriminate].
    injection Run as <- <- <-. eapply return_inside with (entry:=v) (next:=final) (resume:=resume);
      [exact At|exact Read|reflexivity|exact R|exact Reach|exact Done].
  - destruct M as (op & suf & args & -> & Safe & Step). inversion Lines as [|? ? H _]; subst.
    destruct H as (_ & Form & Local & Extra & Ret & _).
    (* A named jump cannot fall through at two distinct program counters. *)
    pose proof (Step (hs O) O) as A. pose proof (Step (hs O) 1%nat) as B.
    unfold file_step in A,B. rewrite Local,Extra,Ret,Form in A,B.
    cbn [app run_from] in Run.
    destruct (procedure_step _ _ _ _) as [[[ [dst|] |why] next]|] eqn:Exec in Run,A,B; try discriminate.
    { cbn [advance_file next_pc resume_pc] in A,B. congruence. }
    injection A as ->. destruct (run_from _ _ _ _ _ _) as [[[exit last] log]|] eqn:Rest in Run; [|discriminate].
    injection Run as -> -> <-. split; [exact Safe|]. intro h. rewrite Step. exists l.
    split; [apply rt_refl|]. left. split; [reflexivity|]. eapply IH; eassumption.
Qed.
End Replay.

(** ## Restoring the caller *)

(** The reloads need only the frame pointer and the map. The unlink
    also needs the saved thread pointer. We keep that word below the
    result area while the callee writes the tuple. *)
Section Frame.
Context {rt code} (a : addresses rt code) (outer : function_call) (lo : layout) (l : lconfig)
  (rc : rctx) (s u : machine).
Hypothesis Bound : within outer s.
Hypothesis Room : exit_area rc s u.
Let follows := path a outer lo l.

Local Ltac simple := constructor; [repeat split; discriminate|constructor].

Lemma restores saves v : incl saves (rc_saves rc) ->
  get_reg S64 RBP v = stack s - 8 -> mapped v = mapped u ->
  follows (callee_save_restores saves ++ leave_ret) v.
Proof.
  revert v. induction saves as [|[r d] saves IH]; intros v Sub BP Map.
  - set (w := set_reg S64 RSP (stack s) (set_reg S64 RBP (read_at S64 (bytes v) (stack s-8)) v)).
    pose proof (exit_limit _ _ _ Room) as Low. pose proof (exit_nonneg _ _ _ Room) as Size.
    destruct Bound as [High Eq]. unfold at_slot in Low.
    apply more with (ls:=[ins0 "leave" []]) (tail:=[ins0 "ret" []]) (t:=w); [simple| |].
    + exists "leave",None,[]. split; [reflexivity|]. split.
      * exists (Basic Leave). split; [reflexivity|]. intros p n r Touch. rewrite file_attempted_basic in Touch.
        change (Some (wrap S64 (get_reg S64 RBP v + 0),8,Read) = Some (p,n,r)) in Touch.
        rewrite Z.add_0_r,wrap_small in Touch by apply get_reg_range. injection Touch as <- <- <-.
        left. left. rewrite BP. unfold stack_slack. split; [lia|]. split; [lia|discriminate].
      * intros h pc. unfold file_step. cbn [ins0 local_call helper_form is_ret extra_decode].
        rewrite (audit_decode_sound _ _ (Ins "leave" None []) Leave _ eq_refl). cbn [audit_step].
        assert (Read : accessible S64 (stack s-8) v = true).
        { unfold accessible. rewrite Map. apply (exit_map _ _ _ Room). left. unfold at_slot. lia. }
        rewrite BP,Read. replace (stack s - 8 + 8) with (stack s) by lia. reflexivity.
    + apply pop. assert (SP : stack w = stack s) by (unfold w,stack; rewrite get_set_reg_same by easy; apply wrap_wrap).
      rewrite SP. unfold stack_slack. lia.
  - apply more with (ls:=[save_restore_line (r,d)]) (tail:=callee_save_restores saves ++ leave_ret)
      (t:=set_reg S64 (home_register r) (contents s v d) v); [simple| |].
    + exact (read_saved_at a outer lo l rc s u Bound Room v d _ _ _
        (exit_saves _ _ _ Room _ _ (Sub _ (or_introl eq_refl))) (home_spelling r) BP Map eq_refl).
    + apply IH; [intros x X; apply Sub; now right|destruct r; exact BP|exact Map].
Qed.

Lemma unlink v : tls s = tls (call_machine outer) -> frame rc s u ->
  get_reg S64 RBP v = stack s - 8 -> mapped v = mapped u ->
  (forall p, p < stack s -> bytes v p = bytes u p) -> follows (rframe_pop rc ++ rleave_ret rc) v.
Proof.
  intros Thread (_ & _ & _ & _ & Words) BP Map Below. unfold rframe_pop.
  destruct (rc_framed rc) eqn:F; [|now apply restores].
  destruct (exit_link _ _ _ Room F) as (Base & d & Slot & Range).
  assert (Saved : contents s v d = tls s).
  { unfold contents. erewrite read_at_agree; [apply Words; right; right; left; now exists d|].
    intros i I. change (0 <= i < 8) in I. apply Below. unfold at_slot. lia. }
  set (k := cx_base (rc_cx rc)). set (t := set_reg S64 RSI (tls s) v).
  set (w := set_reg S64 RDI (contents s t k) t).
  unfold frame_pop,slot_load,with_slot. rewrite Slot,<- app_assoc.
  eapply more; [simple|exact (read_saved_at a outer lo l rc s u Bound Room v d "rsi" RSI _ Range eq_refl BP Map Saved)|].
  apply more with (ls:=[ins "mov" "q" [mem (-k) "rbp";reg "rdi"]])
    (tail:=ins "mov" "q" [reg "rdi";mem 16 "rsi"] :: rleave_ret rc) (t:=w); [simple| |].
  - exact (read_saved_at a outer lo l rc s u Bound Room t k "rdi" RDI _ Base eq_refl BP Map eq_refl).
  - apply more with (ls:=[ins "mov" "q" [reg "rdi";mem 16 "rsi"]]) (tail:=rleave_ret rc)
      (t:=set_bytes (write_at S64 (bytes w) (tls s+16) (get_reg S64 RDI w)) w); [simple| |now apply restores].
    assert (Addr : effective_address (mkAddress RSI 16) w = tls s + 16).
    { unfold effective_address. cbn [address_base address_displacement].
      change (wrap S64 (wrap S64 (wrap S64 (tls s)) + 16) = tls s+16).
      unfold tls. unfold get_reg. rewrite !wrap_wrap. fold (get_reg S64 RDI s).
      apply wrap_small. pose proof (get_reg_range S64 RDI s). pose proof (exit_thread _ _ _ Room). unfold tls in *. lia. }
    eapply decoded_move with (i:=IStore S64 RDI (mkAddress RSI 16)); [auto|reflexivity| |].
    + intros q n need Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite Addr in Touch.
      injection Touch as <- <- <-. right; left. change (operand_size S64) with 8. rewrite Thread. intuition lia.
    + intro h. cbn [Amd64Step.step]. rewrite Addr. assert (M : accessible S64 (tls s+16) w = true).
      { unfold accessible. change (mapped w) with (mapped v). rewrite Map. apply (exit_map _ _ _ Room). now right. }
      now rewrite M.
Qed.

(** ## Writing the result *)

(** The source machine identifies each temporary's home. We read
    that home in the current machine. The procedure run in replay
    already determines the value of the word, so the permission
    proof need not reconstruct it from the IR. *)
Hypothesis Layout : slots_laid_out (rc_cx rc).

Lemma wide_move src x z v : wide rt rc src x z ->
  get_reg S64 RBP v = stack s-8 -> mapped v = mapped u ->
  Forall (@plain code) (rload rc x L "d") /\
  exists y, moves a outer lo l v (rload rc x L "d") (set_reg S64 RDX y v).
Proof.
  intros W BP M. destruct x as [p|n|g].
  - destruct W as (h & Loc & _). pose proof (home_cases _ _ _ Loc) as Home.
    cbn [rload class_half]. destruct h as [r|d|]; [rewrite Home|destruct Home as [N D]|contradiction].
    + split; [simple|]. exists (get_reg S64 (home_register r) v).
      eapply decoded_move with (i:=IMov S64 (SReg (home_register r)) RDX);
        [auto|destruct r; reflexivity|intros; discriminate|reflexivity].
    + unfold with_slot. rewrite N,D. split; [simple|]. exists (contents s v d).
      exact (read_saved_at a outer lo l rc s u Bound Room v d "rdx" RDX _ (proj1 (Layout _ _ D)) eq_refl BP M eq_refl).
  - split.
    + cbn [rload class_half]. unfold load_const_reg. cbv zeta.
      destruct (_ && _)%bool; [simple|destruct (_ && _)%bool; simple].
    + exists (wrap S64 n). exact (SelectMoves.constant a outer lo l v n false "rdx" "edx" RDX eq_refl eq_refl).
  - destruct W as [Addr _]. split; [simple|]. exists z,"lea",(Some "q"),[rip (name_text g);reg "rdx"].
    split; [reflexivity|]. split.
    + exists (Basic (Rip (name_text g) RDX)). split; [reflexivity|]. intros p n r T. rewrite file_attempted_basic in T. discriminate.
    + intros h pc. unfold file_step. cbn [local_call helper_form is_ret extra_decode].
      rewrite (audit_decode_sound _ _ (Ins "lea" (Some "q") [rip (name_text g);reg "rdx"]) (Rip (name_text g) RDX) _ eq_refl).
      cbn [audit_step]. now rewrite Addr.
Qed.

Lemma fetch_move src w z v : source_at rt rc src w z ->
  get_reg S64 RBP v = stack s-8 -> mapped v = mapped u ->
  Forall (@plain code) (fetch rc w) /\
  exists y, moves a outer lo l v (fetch rc w) (set_reg S64 (dest w) y v).
Proof.
  intros W BP M. destruct w as [k src0]. destruct k; try contradiction. destruct src0; try contradiction.
  - exact (wide_move _ _ _ _ W BP M).
  - match type of W with source_at _ _ _ (Wf _ (SrcLower ?x)) _ => destruct x end; try contradiction.
    + destruct W as (d & D & _). cbn [fetch rlower_load lower_load]. unfold slot_load,with_slot. rewrite D.
      split; [simple|]. exists (contents s v d).
      exact (read_saved_at a outer lo l rc s u Bound Room v d "rcx" RCX _ (proj1 (Layout _ _ D)) eq_refl BP M eq_refl).
    + split; [simple|]. exists 0. exact (immediate a outer lo l v "mov" "q" "rcx" false 0 RCX (or_introl eq_refl) eq_refl).
  - destruct k; try contradiction. exact (wide_move _ _ _ _ W BP M).
Qed.

Variables (b n : Z).
Hypothesis Range : stack s + 8 <= b /\ 0 <= n <= 4 /\ b + 8 + 8*n <= stack (call_machine outer).
Hypothesis Mapped : forall x, SetjmpResult.space b n x -> mapped u x = true.
Hypothesis Frame : frame rc s u.
Hypothesis Thread : tls s = tls (call_machine outer).

Lemma writes src ws zs : Forall2 (source_at rt rc src) ws zs -> forall off v,
  during b u v -> 8 <= off -> off + 8 * Z.of_nat (List.length ws) <= 8+8*n ->
  follows (stores rc ws off ++ rframe_pop rc ++ rleave_ret rc) v.
Proof.
  pose proof (exit_limit _ _ _ Room) as Low. pose proof (exit_nonneg _ _ _ Room) as Size.
  pose proof (exit_low _ _ _ Room) as Floor. unfold at_slot in Low. pose proof (proj2 Bound) as Limit.
  pose proof (get_reg_range S64 RSP (call_machine outer)) as Top. fold (stack (call_machine outer)) in Top.
  intro Words. induction Words as [|w z ws zs W Rest IH]; intros off v Same Lo Hi.
  - assert (Ea : effective_address (mkAddress RAX 0) v = b).
    { unfold effective_address. cbn [address_base address_displacement].
      rewrite (accumulator _ _ _ Same),Z.add_0_r. apply wrap_small. lia. }
    eapply more with (ls:=[clear]) (t:=set_bytes (write_at S8 (bytes v) b 0) v); [simple| |].
    + exists "mov",(Some "b"),[imm 0;mem 0 "rax"]. split; [reflexivity|]. split.
      * exists (Basic (Immediate S8 0 (mkAddress RAX 0))). split; [reflexivity|].
        intros p k r T. rewrite file_attempted_basic in T. cbn [attempted touches] in T. rewrite Ea in T.
        injection T as <- <- <-. left; left. change (operand_size S8) with 1. unfold stack_slack. intuition lia.
      * intros h pc. unfold file_step. cbn [local_call helper_form is_ret extra_decode].
        rewrite (audit_decode_sound _ _ clear (Immediate S8 0 (mkAddress RAX 0)) _ eq_refl).
        cbn [audit_step]. rewrite Ea. assert (M : accessible S8 b v = true).
        { unfold accessible. rewrite (mapping _ _ _ Same). apply all_mapped_spec. intros i I.
          change (0 <= i < 1) in I. apply Mapped. unfold SetjmpResult.space. lia. }
        now rewrite M.
    + apply unlink; [exact Thread|exact Frame| |exact (mapping _ _ _ Same)|].
      * rewrite get_reg_set_bytes. unfold get_reg. rewrite (frame_base _ _ _ Same). exact (proj1 Frame).
      * intros p P. rewrite bytes_set_bytes. unfold write_at. rewrite write_bytes_outside by (left; lia).
        apply (below _ _ _ Same). lia.
  - cbn [List.length] in Hi. rewrite Nat2Z.inj_succ in Hi.
    assert (BP : get_reg S64 RBP v = stack s - 8).
    { unfold get_reg. rewrite (frame_base _ _ _ Same). exact (proj1 Frame). }
    destruct (fetch_move _ _ _ _ W BP (mapping _ _ _ Same)) as [Plain [y Move]].
    rewrite (first_word _ _ _ _ _ _ _ W),<- app_assoc. eapply more; [exact Plain|exact Move|].
    set (t := set_reg S64 (dest w) y v).
    apply more with (ls:=[put_word w off]) (tail:=stores rc ws (off+8) ++ rframe_pop rc ++ rleave_ret rc)
      (t:=set_bytes (write_at S64 (bytes v) (b+off) (get_reg S64 (dest w) t)) t); [simple| |].
    + assert (Ea : effective_address (mkAddress RAX off) t = b+off).
      { unfold effective_address,t. cbn [address_base address_displacement].
        rewrite get_set_reg_other by (destruct w as [k q]; destruct q; discriminate).
        rewrite (accumulator _ _ _ Same). apply wrap_small. lia. }
      eapply decoded_move with (i:=IStore S64 (dest w) (mkAddress RAX off)); [auto| | |].
      * assert (Fit : fits_signed S32 off = true) by (apply fits_signed_iff; cbn; lia).
        destruct w as [k q]. destruct q; lazy -[fits_signed]; now rewrite Fit.
      * intros p k r T. cbn [attempted touches ordinary_footprint] in T. rewrite Ea in T.
        injection T as <- <- <-. left. change (operand_size S64) with 8. unfold stack_slack. intuition lia.
      * intro h. cbn [Amd64Step.step]. rewrite Ea. assert (M : accessible S64 (b+off) t = true).
        { unfold accessible. change (mapped t) with (mapped v). rewrite (mapping _ _ _ Same).
          apply all_mapped_spec. intros i I. change (0 <= i < 8) in I. apply Mapped. unfold SetjmpResult.space. lia. }
        now rewrite M.
    + apply IH; [|lia|lia]. destruct (step_keeps _ _ _ w y off Same Lo) as [A B M H _].
      constructor; [exact A|exact B|exact M|exact H|]. intros p P. rewrite bytes_set_bytes.
      unfold write_at. rewrite write_bytes_outside by (left; lia). now apply (below _ _ _ Same).
Qed.

Theorem epilogue src ws zs from next : SetjmpExit.returns_at rc s u b ->
  Forall2 (source_at rt rc src) ws zs -> Z.of_nat (List.length ws) = n ->
  follows (rpjump_lines rc from next (PReturnBuffer ws)) u.
Proof.
  intros (d & Slot & D & Cell) Words Count. cbn [rpjump_lines].
  unfold slot_load,with_slot. rewrite Slot. eapply more; [simple| |].
  - exact (read_saved_at a outer lo l rc s u Bound Room u d "rax" RAX b D eq_refl (proj1 Frame) eq_refl Cell).
  - rewrite app_assoc. apply (writes _ _ _ Words eight); [|unfold eight; lia|unfold eight; lia].
    constructor; try reflexivity.
    + rewrite get_set_reg_same by easy. apply wrap_small. pose proof (exit_low _ _ _ Room).
      pose proof (exit_nonneg _ _ _ Room). pose proof (get_reg_range S64 RSP (call_machine outer)). unfold stack in *. lia.
    + intros []; reflexivity.
Qed.
End Frame.
