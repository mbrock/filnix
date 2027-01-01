(** The ordinary prologue can run all its argument moves when the
    last stack argument lies within a signed displacement. Successful
    encoding rules out missing stores. It does not check that last
    displacement, so we state its exact bound separately. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Validate.
From Backend Require Import Asm Encode Plan Abi Layout Emit Regs Amd64Word Amd64Frame
  Amd64Machine Amd64Step Amd64Asm Amd64Survives Amd64StaticUsesLines Amd64AuditInterface
  Amd64Compiled Amd64AuditCompiler Amd64EmitFrame Amd64EmitListing Amd64Labels
  Located LocatedAllocation SelectDriver SelectRep SelectInstall SelectHomes
  SelectImagePrefix SelectImageHeader SelectImageOrdinary SelectImageLoad SelectImageBank.
From Backend Require SelectFrameEncoding SelectPollLayout SelectMapEntry Gimso.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Lemma skip n ls : incl (skipn n ls) (ls : list line).
Proof.
  intros l I. rewrite <- (firstn_skipn n ls). apply in_or_app. now right.
Qed.

Local Lemma emitted md code rest obj f pl rc : Gimso.compiles_to_amd64 md code ->
  encode_lines rest code = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  Forall real (suffix rc f pl).
Proof.
  intros (os & Built & -> & _) Enc M L C. apply In_nth_error in M as [i At].
  destruct (emitted_function_piece _ _ _ _ Built At) as (p & ls & Low & Emit & Piece).
  rewrite L in Low. injection Low as <-.
  destruct (allocated_body_at _ _ _ _ Emit) as (ctx & tail & Eq & _ & Lines).
  rewrite C in Eq. injection Eq as <-. apply Forall_forall. intros l I msg E. subst l.
  assert (Here : In (ins0 todo_op [sym msg]) (output_lines os)).
  { unfold output_lines. apply in_concat. exists ls. split.
    - apply in_concat. exists [ls]. split; [now apply nth_error_In in Piece|now left].
    - rewrite Lines. apply in_or_app. left. unfold allocated_head. apply in_or_app. right. apply in_or_app. right.
      unfold suffix,transfers in I. exact (skip _ _ _ (skip _ _ _ I)). }
  destruct (SelectFrameEncoding.runs _ _ _ _ Enc Here) as (st & next & Step).
  assert (Missing : sm_find (Encode.mnemonic todo_op None) form_table = None) by (vm_compute; reflexivity).
  unfold ins0,Encode.step in Step. rewrite Missing in Step. discriminate Step.
Qed.

Section Function.
Context (md : Syntax.module) (code : list line) (rest : bool) (obj : Encode.obj) (f : func) (pl : plan) (rc : rctx).
Hypothesis V : valid md = Some true.
Hypothesis Built : Gimso.compiles_to_amd64 md code.
Hypothesis Enc : encode_lines rest code = inl obj.
Hypothesis M : In (IFunc f) md.
Hypothesis L : lower_function (module_symbols md) f = Some pl.
Hypothesis C : allocated_context (module_symbols md) f pl = Some rc.
Hypothesis Fixed : variadic_func f = false.
Hypothesis Ret : pl_return pl = Registers.

Theorem execution rs : (exists im, arguments f pl rc rs = Some im) <-> stack_words (private_body f) <= 268435454.
Proof.
  assert (Words : pl_incoming (entry_plan f pl) = fast_params (fn_params (private_body f))).
  { pose proof (lowered_words _ _ _ L) as W.
    unfold entry_plan,share_param_lowers. destruct (shared_flights _); exact W. }
  unfold arguments. split.
  - intros [im Run]. destruct (compute _ _ _ _ _) as [mid|]; [|discriminate].
    exact (needed _ (private_body f) _ Words (executed _ _ _ _ _ _ Run)).
  - intro Limit. destruct (SelectFrameEncoding.compiled _ _ _ _ _ V Built Enc M)
      as (p & r & Low & Context & _ & _ & Fits).
    rewrite L in Low. injection Low as <-. rewrite C in Context. injection Context as <-.
    pose proof (SelectPollLayout.ready _ _ _ _ _ V M L C) as Ready.
    pose proof (emitted _ _ _ _ _ _ _ Built Enc M L C) as Real.
    rewrite (SelectImageOrdinary.parts _ _ _ _ Ready Ret),!Forall_app in Real.
    destruct Real as [Before [_ [After _]]].
    destruct (execute _ _ _ (symbolic_labels (allocated_tail f pl rc)) (installed rc rs)
      (SelectImageBank.start _ (private_body f) _ Words Ready Fits Limit Before)) as [mid A].
    rewrite A. apply execute. exact (finish _ (private_body f) _ Words Ready Fits Limit After).
Qed.

(** With the size and snapshot checks settled, the only questions
    about the final image are which [[root|roots]] it installed and
    which values reached the parameter homes. *)
Theorem checked :
  ((exists im, final_image f pl rc = Some im) <-> pl_sites pl = [] /\ stack_words f <= 268435454) /\
  (checked_image f pl rc = true <-> pl_sites pl = [] /\ stack_words f <= 268435454 /\
    forall im, final_image f pl rc = Some im ->
      SelectMapEntry.check_entry_slots rc pl im (args_of f) = true /\
      parameters im (allocated_placement f pl rc) (args_of f) (incoming_registers pl) = true).
Proof.
  destruct (ordinary _ _ _ _ _ _ _ V Built Enc M L C Fixed Ret) as (rs & _ & _ & Image & _ & Check).
  pose proof (execution rs) as Run. rewrite (fixed_body _ Fixed) in Run. rewrite Check,Image, <- Run. destruct (pl_sites pl) as [|site sites].
  - split; [tauto|]. split.
    + intros [_ [im [A Tests]]]. split; [reflexivity|]. split; [now exists im|].
      intros other B. rewrite A in B. injection B as <-. exact Tests.
    + intros [_ [[im A] All]]. split; [reflexivity|]. exists im. exact (conj A (All im A)).
  - split; [split; [intros [im E]; discriminate|intros [E _]; discriminate]|intuition discriminate].
Qed.
End Function.

(** The last aligned load below the limit decodes. The next load
    produces the same object as a load two gibibytes below RBP, but
    the symbolic machine refuses its positive displacement. *)
Local Definition fetch i := ins "mov" "q" [mem (16 + 8*i) "rbp";reg "rax"].

Example boundary : decode_line (fetch 268435453) = Some (ILoad S64 (mkAddress RBP 2147483640) RAX) /\
  decode_line (fetch 268435454) = None /\
  exists o, encode_lines false [fetch 268435454] = inl o /\
    encode_lines false [ins "mov" "q" [mem (-2147483648) "rbp";reg "rax"]] = inl o.
Proof. vm_compute. split; [reflexivity|]. split; [reflexivity|]. eexists. now split. Qed.
