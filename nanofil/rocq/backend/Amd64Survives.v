(** A pointer store can call the runtime before it has finished
    reading its operands. The register allocator checks that every
    such operand lives in a spill slot or a callee-saved register.
    We follow this check from the numbered instructions back to the
    names in the emitted code. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Cfg.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs RegsProof
  Amd64Access Amd64Callee Amd64AllocatedState Amd64Frame Amd64Layout
  Amd64AllocatedLayout.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The backward pass

    The allocator checks instructions in reverse order. A call
    during the reads requires the registers of all operands to
    survive, even when the instruction is their last use. *)

(** Merging the uses with the live set never drops a use. Only
    membership matters here, so neither input needs a sorting proof. *)
Local Lemma union_keeps_uses xs ys x :
  In x ys -> In x (nset_union xs ys).
Proof.
  unfold nset_union.
  enough (forall fuel xs ys acc, In x acc \/ In x ys ->
            In x (nset_union_acc fuel xs ys acc)) by auto.
  intro fuel. induction fuel as [|fuel IH]; intros [|a xs'] [|b ys'] acc H;
    cbn [nset_union_acc];
    try (rewrite rev_append_rev, in_app_iff, <- in_rev;
         try rewrite in_app_iff; cbn [In] in *; tauto).
  destruct (Nat.compare_spec a b); apply IH; cbn [In] in *; subst; tauto.
Qed.

Local Lemma checked_operand rm ris ri live out t r :
  check_rinsts_rev rm (Some (rm_dom_map rm)) ris live = Some out ->
  In ri ris -> ri_call ri = RCallDuringReads ->
  In t (ri_uses ri) -> zmap_find_nat t rm = Some r ->
  hreg_callee_saved r = true.
Proof.
  intros Checked At Call Use Home. apply in_split in At as [pre [post ->]].
  destruct (check_rinsts_rev_app_some _ _ _ _ _ _ Checked) as [mid [_ H]].
  cbn [check_rinsts_rev] in H. rewrite Call in H.
  destruct (negb (no_dup_hregs _ _)); [discriminate|].
  destruct (negb (_ && no_dup_hregs _ _)) eqn:OK; [discriminate|].
  apply negb_false_iff, andb_true_iff in OK as [Saved _].
  eapply all_callee_saved_spec; [exact Saved| |exact Home].
  apply union_keeps_uses. apply (proj2 (nset_of_list_spec _) t).
  apply filter_keep_dom_iff. split; [exact Use|congruence].
Qed.

(** The block checker uses the domain of the register map to
    filter the live set. An empty map needs no check, since the
    allocator has spilled every temporary. *)
Theorem valid_alloc_saved cmap params rbs rm rb ri t r :
  valid_alloc cmap params rbs rm = true ->
  In rb rbs -> In ri (rb_insts rb) -> ri_call ri = RCallDuringReads ->
  In t (ri_uses ri) -> zmap_find_nat t rm = Some r ->
  hreg_callee_saved r = true.
Proof.
  intros Valid Block Inst Call Use Home. unfold valid_alloc in Valid.
  destruct (ZMap.elements rm) as [|pair rest] eqn:Entries.
  - apply zmap_find_in_elements in Home. rewrite Entries in Home. contradiction.
  - destruct (negb (classes_eligible _ _)); [discriminate|].
    destruct (rblock_liveness _ _) as [[[lin lout] across]|]; [|discriminate].
    apply andb_true_iff in Valid as [_ Blocks].
    destruct (check_rblocks_in _ _ _ _ _ _ _ Blocks Block) as [live [_ [Checked _]]].
    unfold rm_dom_map in *. rewrite <- Entries in Checked.
    eapply checked_operand; [exact Checked| |exact Call|exact Use|exact Home].
    unfold rev'. now rewrite <- rev_alt, <- in_rev.
Qed.

Lemma allocate_regs_valid cmap va params rbs rm :
  allocate_regs cmap va params rbs = Some rm ->
  valid_alloc cmap params rbs rm = true.
Proof.
  unfold allocate_regs.
  destruct (take_candidates_acc _ _ _ _) as [km [|candidate rest]].
  - intro H. injection H as <-. reflexivity.
  - destruct (rblock_liveness _ _) as [[[lin lout] across]|]; [|discriminate].
    destruct (build_intervals_blocks _ _ _ _ _ _ _ _ _ _ _) as [[ivm calls] polls].
    destruct (valid_alloc _ _ _ _) eqn:Valid; [|discriminate].
    intro H. now injection H as <-.
Qed.

(** A function that calls setjmp keeps every value in its frame, and an
    assignment without registers has nothing to check. *)
Lemma function_registers_valid f cmap va params rbs rm :
  function_registers f cmap va params rbs = Some rm -> valid_alloc cmap params rbs rm = true.
Proof.
  unfold function_registers. destruct (setjmp_func f); [|apply allocate_regs_valid].
  intro E. injection E as <-. reflexivity.
Qed.

(** ## From temporary numbers back to names

    The allocator numbers a temporary the first time it sees a
    definition and records its name in a list. The emitter rebuilds
    a register map from that list. We show that every entry comes
    from the same numbered temporary the allocator checked. *)

(** Each numbered operand reaches the corresponding instruction
    of the numbered block. The numbering pass can skip a name
    only when it has no number and therefore no register. *)
Local Lemma numbered_use tm p i ns :
  nm_find p tm = Some i -> In p ns -> In i (names_to_tids tm ns).
Proof.
  intros Lookup Use. unfold names_to_tids.
  enough (forall acc, In p ns \/ In i acc -> In i (names_to_tids_acc tm ns acc)) by auto.
  clear Use. induction ns as [|n ns IH]; intros acc H.
  - cbn [names_to_tids_acc] in *. unfold rev'. rewrite <- rev_alt, <- in_rev.
    destruct H; [contradiction|assumption].
  - cbn [names_to_tids_acc]. destruct (nm_find n tm) eqn:N; apply IH;
      destruct H as [[<-|Use]|Seen]; cbn [In]; intuition congruence.
Qed.

Local Lemma numbered_instruction tm ei eis :
  In ei eis ->
  In (mkRInst (names_to_tids tm (einst_uses ei))
              (names_to_tids tm (einst_defs ei)) (einst_call ei))
     (einsts_to_r_acc tm eis []).
Proof.
  intro H. set (ri := mkRInst _ _ _).
  enough (forall acc, In ei eis \/ In ri acc -> In ri (einsts_to_r_acc tm eis acc)) by auto.
  clear H. induction eis as [|e eis IH]; intros acc H.
  - cbn [einsts_to_r_acc]. unfold rev'. rewrite <- rev_alt, <- in_rev.
    destruct H; [contradiction|assumption].
  - cbn [einsts_to_r_acc]. apply IH. destruct H as [[->|Use]|Seen]; cbn [In]; auto.
Qed.

Local Lemma numbered_block tm bm eb ebs :
  In eb ebs ->
  exists rb, In rb (eblocks_to_r_acc tm bm O ebs []) /\
             rb_insts rb = einsts_to_r_acc tm (eb_insts eb) [].
Proof.
  rewrite eblocks_to_r_acc_eq. cbn [rev app]. generalize O.
  induction ebs as [|b ebs IH]; intros idx H; [contradiction|].
  destruct H as [<-|InRest].
  - eexists. split; [now left|reflexivity].
  - destruct (IH (S idx) InRest) as [rb [InBlock Is]].
    exists rb. split; [now right|exact Is].
Qed.

Definition reads_survive rc ebs :=
  forall eb ei p, In eb ebs -> In ei (eb_insts eb) ->
    einst_call ei = RCallDuringReads -> In p (einst_uses ei) -> survives_call rc p.

Local Lemma numbered_reads_survive rc tm cm names rm params bm ebs :
  (forall p r, nm_find p (build_name_reg_map (rev names) O rm nm_empty) = Some r ->
    exists i, nm_find p tm = Some i /\ zmap_find_nat i rm = Some r) ->
  rc_reg rc = build_name_reg_map (rev' names) O rm nm_empty ->
  valid_alloc cm params (eblocks_to_r_acc tm bm O ebs []) rm = true ->
  reads_survive rc ebs.
Proof.
  intros Lookup Reg Valid eb ei p Block Inst Call Use r H.
  unfold rev' in Reg. rewrite <- rev_alt in Reg. rewrite Reg in H.
  destruct (Lookup p r H) as [i [Id Home]].
  destruct (numbered_block tm bm _ _ Block) as [rb [B Def]].
  pose proof (numbered_instruction tm _ _ Inst) as I. rewrite <- Def in I.
  eapply valid_alloc_saved; [exact Valid|exact B|exact I|exact Call| |exact Home].
  exact (numbered_use _ _ _ _ Id Use).
Qed.

(** ## The emitted function

    The emitter can share root slots with parameters and can omit
    the frame link in a function that makes no calls. Neither choice
    changes the instructions given to the allocator or the register
    assigned to a temporary. *)

Definition allocated_blocks p :=
  build_eblocks_acc (plan_read_counts_acc (pl_blocks p) nm_empty) (pl_blocks p) [].

Local Lemma blocks_shared f p :
  pl_blocks (share_param_lowers f p) = pl_blocks p.
Proof. unfold share_param_lowers. destruct (shared_flights _); reflexivity. Qed.

Definition entry_plan f p := share_param_lowers f p.

(** Both entry sequences use the same registers and offsets. The
    choice to link the frame changes only the flag in the context. *)
Definition context_selection sy f p rc :=
  let '(tm,cm,names,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let ebs := allocated_blocks p in
  let bm := number_eblocks_labels ebs O nm_empty in
  let params := names_to_tids tm (map snd (body_params f)) in
  exists rm, function_registers f cm (nm_find FrameSlots.va_snapshot tm) params
               (eblocks_to_r_acc tm bm O ebs []) = Some rm /\
    let built := build_rctx (entry_plan f p) (rev' names) cm rm in
    rc = mkRCtx (rc_cx built) (rc_reg built) (rc_class built) (rc_saves built)
                (rc_framed rc) sy.

Theorem allocated_body_choice sy f p code :
  function_code_allocated sy f p = Some code ->
  exists rc pre gap post,
    context_selection sy f p rc /\
    code = pre ++ rentry_lines rc (entry_plan f p) ++
           reblocks_lines_acc rc (allocated_blocks p) [] ++ gap ++
           flat_map (rcheck_fail_block rc) (access_check_kinds (pl_blocks p)) ++ post /\
    (locals_sized p -> slots_laid_out (rc_cx rc) /\ origin_layout (rc_cx rc)) /\
    reads_survive rc (allocated_blocks p) /\
    ((forall ctx, lines_reach_safepoint (reblocks_lines_acc ctx (allocated_blocks p) []) = true)
      -> rc_framed rc = true).
Proof.
  pose proof (function_numbered f) as Numbered.
  unfold function_code_allocated. cbn zeta.
  destruct (number_func_blocks _ _) as [[[tm cm] names] count] eqn:Number.
  destruct Numbered as [_ [_ [_ Lookup]]].
  rewrite blocks_shared. fold (allocated_blocks p).
  destruct (function_registers _ _ _ _ _) as [rm|] eqn:Allocated; [|discriminate].
  destruct (if lines_reach_safepoint _ then _ else _) as [rc body] eqn:Choice.
  assert (Layout : locals_sized p -> slots_laid_out (rc_cx rc) /\ origin_layout (rc_cx rc)).
  { intro Locals.
    assert (Sized : locals_sized (entry_plan f p)).
    { unfold entry_plan, share_param_lowers. destruct (shared_flights _); exact Locals. }
    pose proof (allocated_frame_layout _ (rev' names) cm rm Sized) as Parts.
    destruct (lines_reach_safepoint _) in Choice; injection Choice as <- _; exact Parts. }
  assert (Pick : rc_reg rc = build_name_reg_map (rev' names) O rm nm_empty /\
                 body = reblocks_lines_acc rc (allocated_blocks p) []).
  { destruct (lines_reach_safepoint _) in Choice; injection Choice as <- <-;
      split; [apply build_rctx_regs | reflexivity | apply build_rctx_regs | reflexivity]. }
  assert (Frame : (forall ctx,
      lines_reach_safepoint (reblocks_lines_acc ctx (allocated_blocks p) []) = true) ->
      rc_framed rc = true).
  { intro Reach. rewrite Reach in Choice. injection Choice as <- _. reflexivity. }
  destruct Pick as [Reg ->].
  assert (Get : forall xs ys : list line, Some xs = Some ys -> xs = ys) by congruence.
  intro Run. apply Get in Run. subst code.
  assert (Reads : reads_survive rc (allocated_blocks p)).
  { exact (numbered_reads_survive _ _ _ _ _ _ _ _ (Lookup rm) Reg
             (function_registers_valid _ _ _ _ _ _ Allocated)). }
  assert (Selected : context_selection sy f p rc).
  { unfold context_selection. rewrite Number. exists rm. split; [exact Allocated|].
    destruct (lines_reach_safepoint _) in Choice; injection Choice as <- _; reflexivity. }
  exists rc. rewrite !app_assoc.
  match goal with
  | |- context [?start ++ rentry_lines rc _] => exists start; generalize start
  end.
  intro start.
  match goal with
  | |- context [((_ ++ ?exit) ++ ?restore) ++ flat_map (rcheck_fail_block rc) _] =>
      exists (exit ++ restore)
  end.
  rewrite <- !app_assoc. eexists. split; [exact Selected|].
  split; [reflexivity|]. split; [exact Layout|now split].
Qed.

(** A body that reaches a call always has a linked frame. Its
    context assigns callee-saved registers to the operands that
    the call might otherwise clobber. When the plan gives each
    local a nonnegative size, the same context also keeps the
    slots above the origin. *)
Theorem allocated_body_survives sy f p code :
  function_code_allocated sy f p = Some code ->
  exists rc pre gap post,
    code = pre ++ rentry_lines rc (entry_plan f p) ++
           reblocks_lines_acc rc (allocated_blocks p) [] ++ gap ++
           flat_map (rcheck_fail_block rc) (access_check_kinds (pl_blocks p)) ++ post /\
    (locals_sized p -> slots_laid_out (rc_cx rc) /\ origin_layout (rc_cx rc)) /\
    reads_survive rc (allocated_blocks p) /\
    ((forall ctx, lines_reach_safepoint (reblocks_lines_acc ctx (allocated_blocks p) []) = true)
      -> rc_framed rc = true).
Proof.
  intro Compiled.
  destruct (allocated_body_choice _ _ _ _ Compiled) as [rc [pre [gap [post [_ Body]]]]].
  exists rc, pre, gap, post. exact Body.
Qed.

(** The line emitter accumulates instructions and blocks in reverse
    order. Reversing the accumulator places the selected instruction's
    lines together inside its block. *)
Local Lemma instruction_lines rc b eis acc :
  reinsts_lines_acc rc b eis acc = rev acc ++ flat_map (reinst_lines rc b) eis.
Proof.
  induction eis as [|ei eis IH] in acc |- *.
  - cbn [reinsts_lines_acc flat_map]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [reinsts_lines_acc flat_map].
    now rewrite IH, rev_append_rev, rev_app_distr, rev_involutive, app_assoc.
Qed.

Local Lemma block_prefix rc ebs acc :
  exists rest, reblocks_lines_acc rc ebs acc = rev acc ++ rest.
Proof.
  induction ebs as [|eb ebs IH] in acc |- *.
  - exists []. cbn [reblocks_lines_acc]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [reblocks_lines_acc].
    match goal with
    | |- context [reblocks_lines_acc rc ebs ?xs] => destruct (IH xs) as [rest H]
    end.
    rewrite H, rev_append_rev, rev_app_distr, rev_involutive, <- app_assoc.
    eexists. reflexivity.
Qed.

Lemma emitted_sequence rc ebs acc eb left eis right :
  In eb ebs -> eb_insts eb = left ++ eis ++ right ->
  exists pre post, reblocks_lines_acc rc ebs acc =
    pre ++ flat_map (reinst_lines rc (eb_label eb)) eis ++ post.
Proof.
  induction ebs as [|b ebs IH] in acc |- *; intros At Inst; [contradiction|].
  cbn [reblocks_lines_acc]. destruct At as [<-|At]; [|now apply IH].
  match goal with
  | |- context [reblocks_lines_acc rc ebs ?xs] =>
      destruct (block_prefix rc ebs xs) as [rest ->]
  end.
  rewrite rev_append_rev, rev_app_distr, rev_involutive, instruction_lines.
  rewrite Inst, !flat_map_app. cbn [flat_map rev app].
  exists (rev acc ++ label (block_label (rc_cx rc) (eb_label b)) ::
                      flat_map (reinst_lines rc (eb_label b)) left).
  eexists. rewrite <- !app_assoc. cbn [app]. now rewrite <- !app_assoc.
Qed.

Lemma emitted_instruction rc ebs acc eb ei :
  In eb ebs -> In ei (eb_insts eb) ->
  exists pre post, reblocks_lines_acc rc ebs acc =
    pre ++ reinst_lines rc (eb_label eb) ei ++ post.
Proof.
  intros Block Inst. apply in_split in Inst as [left [right Rest]].
  destruct (emitted_sequence rc ebs acc eb left [ei] right Block Rest) as [pre [post Eq]].
  exists pre, post. cbn [flat_map] in Eq. now rewrite app_nil_r in Eq.
Qed.

(** ## Instructions that remain in the plan

    The emitter can combine a pointer calculation with the following
    access. It can also fold a comparison into the jump at the end of
    a block. Neither transformation consumes a reused access or an
    instruction that calls a helper during its reads. *)

Local Definition stays_plain pi :=
  pinst_call pi = RCallDuringReads \/ exists ac, pi = PInst (FReused ac).

Local Lemma fused_not_plain reads i j first second ei :
  try_fuse_flight reads i first j second = Some ei ->
  ~ stays_plain first /\ ~ stays_plain second.
Proof.
  unfold try_fuse_flight.
  destruct first as [[ins| | |]|]; try discriminate.
  destruct ins; try discriminate.
  destruct second as [[|test ac| |]|]; try discriminate.
  destruct test; try discriminate.
  match goal with
  | |- (match ?z with 0 => _ | _ => _ end) = _ -> _ => destruct z; try discriminate
  end.
  destruct (_ && _) eqn:OK; [|discriminate].
  repeat rewrite andb_true_iff in OK. destruct OK as [[[ _ Call] _] _].
  intros _. split; intros [During|[a Same]]; try discriminate. cbn [pinst_call] in During.
  destruct (access_call ac); discriminate.
Qed.

Local Lemma kept_instruction pi reads ps idx acc :
  stays_plain pi ->
  (In pi ps \/ exists i, In (EPlain i pi) acc) ->
  exists i, In (EPlain i pi) (build_einsts_rev reads idx ps acc).
Proof.
  intro Keep. revert ps idx acc. fix IH 1.
  intros [|first tail] idx acc H.
  - destruct H; [contradiction|assumption].
  - destruct tail as [|second rest] eqn:Tail.
    + destruct H as [[->|[]]|[i Seen]].
      * exists idx. now left.
      * exists i. now right.
    + cbn [build_einsts_rev].
      destruct (try_fuse_flight _ _ _ _ _) as [ei|] eqn:Fused.
      * destruct (fused_not_plain _ _ _ _ _ _ Fused) as [A B].
        apply IH. destruct H as [[->|[->|Rest]]|[i Seen]]; try contradiction.
        -- now left.
        -- right. exists i. now right.
      * pose proof (IH tail (idx + 1) (EPlain idx first :: acc)) as Next.
        rewrite Tail in Next. apply Next. destruct H as [[->|Rest]|[i Seen]].
        -- right. exists idx. now left.
        -- now left.
        -- right. exists i. now right.
Qed.

Local Lemma keep_past_let i pi idx d k op args rest :
  stays_plain pi ->
  In (EPlain i pi) (EPlain idx (PInst (FPlain (Let d k op args))) :: rest) ->
  In (EPlain i pi) rest.
Proof.
  intros Keep [Eq|Seen]; [|exact Seen]. injection Eq as _ <-.
  destruct Keep as [During|[a Same]]; [destruct op|]; discriminate.
Qed.

Local Lemma stays_plain_block reads b pi :
  stays_plain pi -> In pi (pb_insts b) ->
  exists i, eb_label (build_eblock reads b) = pb_label b /\
            In (EPlain i pi) (eb_insts (build_eblock reads b)).
Proof.
  intros Keep Seen.
  destruct (kept_instruction pi reads (pb_insts b) 0 [] Keep (or_introl Seen)) as [i At].
  exists i. unfold build_eblock.
  remember (build_einsts_rev reads 0 (pb_insts b) []) as eis.
  repeat match goal with
  | |- eb_label (match ?x with _ => _ end) = _ /\ _ => destruct x
  end.
  all: split; [reflexivity|]; cbn [eb_insts]; unfold rev'; rewrite <- rev_alt, <- in_rev.
  all: first [exact At | exact (keep_past_let _ _ _ _ _ _ _ _ Keep At) |
    exact (keep_past_let _ _ _ _ _ _ _ _ Keep (keep_past_let _ _ _ _ _ _ _ _ Keep At))].
Qed.

Lemma kept_block_instruction reads b pi :
  pinst_call pi = RCallDuringReads -> In pi (pb_insts b) ->
  exists i, eb_label (build_eblock reads b) = pb_label b /\
            In (EPlain i pi) (eb_insts (build_eblock reads b)).
Proof. intro Call. apply stays_plain_block. now left. Qed.

Lemma kept_reused_instruction reads b ac :
  In (PInst (FReused ac)) (pb_insts b) ->
  exists i, eb_label (build_eblock reads b) = pb_label b /\
            In (EPlain i (PInst (FReused ac))) (eb_insts (build_eblock reads b)).
Proof. apply stays_plain_block. right. now exists ac. Qed.

Lemma selected_block_in p b :
  In b (pl_blocks p) ->
  In (build_eblock (plan_read_counts_acc (pl_blocks p) nm_empty) b) (allocated_blocks p).
Proof.
  unfold allocated_blocks. set (reads := plan_read_counts_acc _ _).
  generalize (pl_blocks p). intro bs. intro At.
  enough (forall acc, In b bs \/ In (build_eblock reads b) acc ->
    In (build_eblock reads b) (build_eblocks_acc reads bs acc)) by auto.
  clear At. induction bs as [|head bs IH]; intros acc H.
  - cbn [build_eblocks_acc]. unfold rev'. rewrite <- rev_alt, <- in_rev.
    destruct H; [contradiction|assumption].
  - cbn [build_eblocks_acc]. apply IH. destruct H as [[->|Use]|Seen]; cbn [In]; auto.
Qed.

(** The instruction occurs in the actual body of the accepted
    function. Its register assignment comes from the same validation
    that allowed the compiler to emit this body. *)
Theorem allocated_instruction_survives sy f p code b pi :
  function_code_allocated sy f p = Some code ->
  In b (pl_blocks p) -> In pi (pb_insts b) -> pinst_call pi = RCallDuringReads ->
  exists rc i pre mid post,
    code = pre ++ rentry_lines rc (entry_plan f p) ++ mid ++
           reinst_lines rc (pb_label b) (EPlain i pi) ++ post /\
    (locals_sized p -> slots_laid_out (rc_cx rc) /\ origin_layout (rc_cx rc)) /\
    (forall x, In x (pinst_uses pi) -> survives_call rc x) /\
    ((forall ctx, lines_reach_safepoint (reinst_lines ctx (pb_label b) (EPlain i pi)) = true)
      -> rc_framed rc = true).
Proof.
  intros Run Block Inst Call.
  destruct (allocated_body_survives _ _ _ _ Run)
    as [rc [start [gap [end_ [-> [Layout [Reads Frame]]]]]]].
  set (reads := plan_read_counts_acc (pl_blocks p) nm_empty).
  destruct (kept_block_instruction reads b pi Call Inst) as [i [Label At]].
  pose proof (selected_block_in p b Block) as B.
  destruct (emitted_instruction rc _ [] _ _ B At) as [pre [post Body]].
  exists rc, i, start, pre, (post ++ gap ++
    flat_map (rcheck_fail_block rc) (access_check_kinds (pl_blocks p)) ++ end_). split.
  - unfold reads in Label. rewrite Label in Body. rewrite Body. now rewrite !app_assoc.
  - split; [exact Layout|]. split; [intros x Use; exact (Reads _ _ x B At Call Use)|].
    intro Calls. apply Frame. intro ctx.
    destruct (emitted_instruction ctx _ [] _ _ B At) as [left [right Eq]].
    unfold reads in Label. rewrite Label in Eq. rewrite Eq.
    unfold lines_reach_safepoint in *. rewrite !existsb_app, Calls. now rewrite orb_true_r.
Qed.

(** The atomic store calls its helper directly. An ordinary store
    also has a call in the emitted code, even when the object
    already has an [[aux]] array at run time. *)
Lemma pointer_store_calls rc b i side n rights al off v dest effects :
  In AuxEnsure effects \/ In AtomicWrite effects ->
  lines_reach_safepoint (reinst_lines rc b (EPlain i
    (PInst (FFused (aligned_check side n rights al)
      (AStorePointer off v (AtValue (Tmp dest)) effects))))) = true.
Proof.
  intro Calls.
  assert (Helper : exists h, In (ins0 "call" [plt h])
            (flat_map (rpointer_store_effect rc b (decimal i) v (Tmp dest)) effects)).
  { destruct Calls as [Ensure|Atomic].
    - exists "filc_object_ensure_aux_ptr_outline"%string. apply in_flat_map.
      exists AuxEnsure. split; [exact Ensure|]. cbn [rpointer_store_effect].
      rewrite !in_app_iff. cbn [In]. tauto.
    - exists "filc_store_ptr_atomic_outline"%string. apply in_flat_map.
      exists AtomicWrite. split; [exact Atomic|]. cbn [rpointer_store_effect].
      rewrite !in_app_iff. cbn [In]. tauto. }
  destruct Helper as [h H]. apply existsb_exists. exists (ins0 "call" [plt h]).
  split; [|reflexivity]. destruct side; cbn [reinst_lines rpinst_lines aligned_check access_place];
    apply in_or_app; right; apply in_or_app; now right.
Qed.

(** The selected prologue links a frame. The store can reload the
    destination and the value from preserved registers or spills.
    These guarantees concern the same context and the exact instruction
    sequence that occurs in the function. *)
Theorem allocated_pointer_store_survives sy f p code b side n rights al off v dest effects :
  let pi := PInst (FFused (aligned_check side n rights al)
                   (AStorePointer off v (AtValue (Tmp dest)) effects)) in
  function_code_allocated sy f p = Some code ->
  In b (pl_blocks p) -> In pi (pb_insts b) ->
  (In AuxEnsure effects \/ In AtomicWrite effects) ->
  exists rc i pre mid post,
    code = pre ++ rentry_lines rc (entry_plan f p) ++ mid ++
           reinst_lines rc (pb_label b) (EPlain i pi) ++ post /\
    (locals_sized p -> slots_laid_out (rc_cx rc) /\ origin_layout (rc_cx rc)) /\
    rc_framed rc = true /\ survives_call rc dest /\ source_survives_call rc v.
Proof.
  intros pi Run Block Inst Calls.
  destruct (allocated_instruction_survives sy f p code b pi Run Block Inst eq_refl)
    as [rc [i [pre [mid [post [Eq [Layout [Saved Frame]]]]]]]].
  exists rc, i, pre, mid, post. split; [exact Eq|]. split; [exact Layout|]. split.
  - apply Frame. intro ctx. now apply pointer_store_calls.
  - split.
    + apply Saved. unfold pi. cbn [pinst_uses finst_uses access_uses].
      apply in_or_app. right. now left.
    + destruct v as [x| |]; [apply Saved; now left|exact I|exact I].
Qed.
