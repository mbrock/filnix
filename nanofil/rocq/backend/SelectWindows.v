(** Two instructions can start at the same address when one disappears.
    No instruction may start inside the lines of another. We prove this
    from the compiler's order of emission, then split calls to IR
    functions at the address where the caller resumes. *)

From Stdlib Require Import String List Bool ZArith Relations Lia.
From Backend Require EmitData.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64StaticUsesLines Amd64Survives
  Amd64AuditCompiler Amd64Compiled Amd64File Located LocatedAllocation
  SelectLayout SelectEdges SelectFile Gimso SelectDriver Amd64EmitListing Amd64EmitSafety Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section Windows.
Context (outputs : list (list (list line))).
Let at_pc := start outputs.

(** The intervals include their first line and exclude their last
    address. Empty intervals can therefore share either endpoint. *)
Definition finish x := at_pc x + length (emitted x).
Definition apart x y := x = y \/ finish x <= at_pc y \/ finish y <= at_pc x.
Definition partitioned a b xs :=
  (forall x, In x xs -> a <= at_pc x /\ finish x <= b) /\
  (forall x y, In x xs -> In y xs -> apart x y).

Lemma join a b c xs ys : partitioned a b xs -> partitioned b c ys -> a <= b -> b <= c ->
  partitioned a c (xs ++ ys).
Proof.
  intros [L A] [R B] P Q. split.
  - intros x H. apply in_app_iff in H as [H|H]; [specialize (L _ H)|specialize (R _ H)]; lia.
  - intros x y X Y. apply in_app_iff in X as [X|X]; apply in_app_iff in Y as [Y|Y];
      [now apply A| | |now apply B]; unfold apart.
    + specialize (L _ X). specialize (R _ Y). lia.
    + specialize (R _ X). specialize (L _ Y). lia.
Qed.

Lemma one_item a b x : a <= at_pc x -> finish x <= b -> partitioned a b [x].
Proof.
  intros L R. split; [intros y [<-|[]]; auto|intros y z [<-|[]] [<-|[]]; now left].
Qed.

Lemma optional_item a b x (flag : bool) : a <= at_pc x -> finish x <= b -> partitioned a b (if flag then [x] else []).
Proof.
  destruct flag; [apply one_item|intros; split; intros; contradiction].
Qed.

(** Numbering the blocks and numbering the instructions within a
    block use the same argument. Monotone offsets separate different
    indices even when the compiler leaves no gap between them. *)
Lemma partition_numbered {A} (xs : list A) emit (offset : nat -> nat) :
  (forall n, offset n <= offset (S n)) ->
  (forall n v, nth_error xs n = Some v -> partitioned (offset n) (offset (S n)) (emit n v)) ->
  partitioned (offset 0) (offset (length xs)) (numbered emit 0 xs).
Proof.
  intros Step Each. assert (Mono : forall i j, i <= j -> offset i <= offset j).
  { intros i j Le. induction Le; [lia|specialize (Step m); lia]. }
  split.
  - intros x H. apply numbered_in in H as (n & v & At & InList).
    destruct (proj1 (Each n v At) x InList) as [L R].
    assert (N : n < length xs) by (apply nth_error_Some; congruence).
    split; [eapply Nat.le_trans; [apply Mono; lia|exact L]|eapply Nat.le_trans; [exact R|apply Mono; lia]].
  - intros x y X Y. apply numbered_in in X as (n & v & At & X). apply numbered_in in Y as (m & w & Bt & Y).
    destruct (Nat.eq_dec n m) as [->|Ne].
    + rewrite At in Bt. injection Bt as <-. exact (proj2 (Each _ _ At) _ _ X Y).
    + destruct (proj1 (Each n v At) _ X), (proj1 (Each m w Bt) _ Y). unfold apart.
      destruct (Nat.lt_ge_cases n m); [pose proof (Mono (S n) m ltac:(lia))|pose proof (Mono (S m) n ltac:(lia))]; lia.
Qed.

Lemma prefix_step {A B} (emit : A -> list B) xs k :
  length (flat_map emit (firstn k xs)) <= length (flat_map emit (firstn (S k) xs)).
Proof.
  revert xs. induction k; intros [|x xs]; try apply Nat.le_0_l.
  change (length (emit x ++ flat_map emit (firstn k xs)) <= length (emit x ++ flat_map emit (firstn (S k) xs))).
  rewrite !length_app. specialize (IHk xs). lia.
Qed.

Lemma prefix_at {A B} (emit : A -> list B) xs k x : nth_error xs k = Some x ->
  length (flat_map emit (firstn (S k) xs)) = length (flat_map emit (firstn k xs)) + length (emit x).
Proof.
  revert xs. induction k; intros [|v xs] At; try discriminate.
  - injection At as <-. cbn. now rewrite app_nil_r.
  - change (length (emit v ++ flat_map emit (firstn (S k) xs)) = length (emit v ++ flat_map emit (firstn k xs)) + length (emit x)).
    rewrite !length_app, (IHk _ At). lia.
Qed.

Lemma block_step r bs n : length (preceding_blocks r n bs) <= length (preceding_blocks r (S n) bs).
Proof.
  revert bs. induction n; intros [|v bs]; try apply Nat.le_0_l.
  change (length (emitted_block r v bs ++ preceding_blocks r n bs) <=
    length (emitted_block r v bs ++ preceding_blocks r (S n) bs)).
  rewrite !length_app. specialize (IHn bs). lia.
Qed.

Lemma block_at r bs n v : nth_error bs n = Some v ->
  length (preceding_blocks r (S n) bs) = length (preceding_blocks r n bs) +
    length (emitted_block r v (skipn (S n) bs)).
Proof.
  revert bs. induction n; intros [|b bs] At; try discriminate.
  - injection At as <-. cbn [preceding_blocks skipn length]. now rewrite app_nil_r.
  - change (length (emitted_block r b bs ++ preceding_blocks r (S n) bs) =
      length (emitted_block r b bs ++ preceding_blocks r n bs) + length (emitted_block r v (skipn (S n) bs))).
    rewrite !length_app, (IHn _ At). lia.
Qed.

Lemma all_blocks r bs : preceding_blocks r (length bs) bs = reblocks_lines_acc r bs [].
Proof.
  induction bs; [reflexivity|]. cbn [length preceding_blocks]. now rewrite emitted_cons, IHbs.
Qed.

(** ## The listing separates the items

    The public and private entry sequences end before the first
    block label. Each block accounts for its label, its instructions
    and the moves and branches of its terminator. *)
Lemma function_partition i f p r :
  partitioned (length (output_lines (firstn i outputs)))
    (length (head outputs i f p r) + length (reblocks_lines_acc r (allocated_blocks p) []))
    (function_items i f p r).
Proof.
  set (base := fun n => length (before_block outputs i f p r n)).
  assert (Body : partitioned (base 0) (base (length (allocated_blocks p)))
    (numbered (fun n eb =>
      (if targeted f eb then [Item i f p r (BlockEntry n eb)] else []) ++
      numbered (fun k op => [Item i f p r (Instruction n eb k op)]) 0 (eb_insts eb) ++
      [Item i f p r (Terminator n eb)]) 0 (allocated_blocks p))).
  { apply partition_numbered.
    - intro n. unfold base,before_block. rewrite !length_app. pose proof (block_step r (allocated_blocks p) n). lia.
    - intros n eb At. set (emit := reinst_lines r (eb_label eb)).
      set (off := fun k => S (base n) + length (flat_map emit (firstn k (eb_insts eb)))).
      assert (Ops : partitioned (off 0) (off (length (eb_insts eb)))
        (numbered (fun k op => [Item i f p r (Instruction n eb k op)]) 0 (eb_insts eb))).
      { apply partition_numbered.
        - intro k. unfold off. pose proof (prefix_step emit (eb_insts eb) k). lia.
        - intros k op Here. apply one_item; [apply Nat.le_refl|]. unfold off. rewrite (prefix_at emit _ _ _ Here), Nat.add_assoc.
          apply Nat.le_refl. }
      unfold off in Ops. rewrite firstn_all in Ops. cbn [firstn flat_map length] in Ops. rewrite Nat.add_0_r in Ops.
      assert (End : base (S n) = S (base n) + length (flat_map emit (eb_insts eb)) +
        length (rejump_lines r (eb_label eb) (following p n) (eb_jump eb))).
      { unfold base,before_block,emit,following. rewrite !length_app, (block_at _ _ _ _ At), block_contents.
        cbn [length]. rewrite length_app. lia. }
      apply join with (b:=S (base n)); [apply optional_item| |lia|lia].
      + change (base n <= S (base n) + 0). lia.
      + change (S (base n) + 0 + 0 <= S (base n)). lia.
      + eapply join; [exact Ops| |lia|lia]. apply one_item; [apply Nat.le_refl|]. rewrite End. apply Nat.le_refl. }
  unfold base,before_block in Body. rewrite !length_app, all_blocks in Body.
  cbn [preceding_blocks length] in Body. rewrite Nat.add_0_r in Body.
  unfold function_items. cbn zeta. set (make := Item i f p r).
  assert (Pro : partitioned (length (output_lines (firstn i outputs))) (length (head outputs i f p r))
    ([make Entry] ++ (if has_private_entry (entry_plan f p) then [make PrivateEntry] else []))).
  { unfold head. change (allocated_head f p r) with (symbol_lines (entry_plan f p) (rc_cx r) ++
      shim f p r ++ rentry_lines r (entry_plan f p)).
    destruct (has_private_entry (entry_plan f p)) eqn:Priv.
    - apply join with (b:=at_pc (make PrivateEntry)); try apply one_item;
        unfold finish,at_pc,make; cbn [start emitted index fn lowered context action]; rewrite ?Priv, !length_app; lia.
    - rewrite app_nil_r. apply one_item; unfold finish,at_pc,make,shim; cbn [start emitted index fn lowered context action];
        rewrite ?Priv, !length_app; cbn [length]; lia. }
  pose proof (proj1 Pro (make Entry) (or_introl eq_refl)) as Range. unfold finish in Range.
  pose proof (join _ _ _ _ _ Pro Body ltac:(lia) ltac:(lia)) as Total.
  rewrite <- app_assoc in Total. exact Total.
Qed.

Definition file_offset i := length (output_lines (firstn i outputs)).

Lemma file_bound md i f p r x : force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md i = Some (IFunc f) -> setjmp_func f = false ->
  Abi.lower_function (Abi.module_symbols md) f = Some p ->
  allocated_context (Abi.module_symbols md) f p = Some r -> In x (function_items i f p r) ->
  file_offset i <= at_pc x /\ finish x <= file_offset (S i).
Proof.
  intros Built At Plain Plan Ctx Member. destruct (function_piece _ _ _ _ Built At Plain) as (q & ls & P & Emit & Piece).
  rewrite Plan in P. injection P as <-. destruct (allocated_body_at _ _ _ _ Emit) as (s & tail & R & _ & Lines).
  rewrite Ctx in R. injection R as <-. destruct (proj1 (function_partition i f p r) _ Member) as [L U].
  split; [exact L|]. unfold file_offset. unfold head in U. rewrite length_app in U.
  assert (Split : firstn (S i) outputs = firstn i outputs ++ [[ls]]).
  { revert Piece. generalize outputs. intros os Piece. destruct (nth_error_split _ _ Piece) as (pre & post & -> & <-).
    rewrite !firstn_app, firstn_all, firstn_all2 by lia. rewrite Nat.sub_diag, Nat.sub_succ_l by lia.
    rewrite Nat.sub_diag. now rewrite app_nil_r. }
  rewrite Split. unfold output_lines in *. rewrite !concat_app.
  change (List.concat (List.concat [[ls]])) with (ls ++ []).
  rewrite app_nil_r, Lines, !length_app. lia.
Qed.

Lemma file_mono a b : a <= b -> file_offset a <= file_offset b.
Proof.
  intro Le. unfold file_offset.
  replace (firstn a outputs) with (firstn a (firstn b outputs)) by (rewrite firstn_firstn, Nat.min_l; auto).
  generalize (firstn b outputs). intro xs. unfold output_lines.
  pose proof (f_equal (fun ys => length (List.concat (List.concat ys))) (firstn_skipn a xs)) as E.
  cbn beta in E. rewrite !concat_app, length_app in E. lia.
Qed.

Lemma file_apart md x y : force_pieces (module_code_allocated md) = Some outputs ->
  In x (items md) -> In y (items md) -> apart x y.
Proof.
  intros Built X Y. apply item_origin in X as (i & f & p & r & At & Sx & P & R & X).
  apply item_origin in Y as (j & g & q & s & Bt & Sy & Q & T & Y).
  destruct (Nat.eq_dec i j) as [->|Ne].
  - rewrite At in Bt. injection Bt as <-. rewrite P in Q. injection Q as <-. rewrite R in T. injection T as <-.
    exact (proj2 (function_partition _ _ _ _) _ _ X Y).
  - pose proof (file_bound _ _ _ _ _ _ Built At Sx P R X).
    pose proof (file_bound _ _ _ _ _ _ Built Bt Sy Q T Y).
    unfold apart. destruct (Nat.lt_ge_cases i j); [pose proof (file_mono (S i) j ltac:(lia))|pose proof (file_mono (S j) i ltac:(lia))]; lia.
Qed.

(** ## The next cut ends the window

    A call can add a cut inside an item. The return addresses occur
    in increasing order, so the first one after the current line
    bounds the lines that the local proof may execute. *)
Lemma resume_bound md x pc : In pc (resumes outputs md x) -> at_pc x < pc <= finish x.
Proof.
  unfold resumes. rewrite numbered_in. intros (i & l & At & Here).
  destruct (plan_call _ _ l); [|contradiction]. destruct Here as [<-|[]].
  assert (i < length (emitted x)) by (apply nth_error_Some; congruence). unfold finish,at_pc. lia.
Qed.

(** A getter runs outside the caller's slice. Every line after the
    first directive of its data definition lies strictly between two
    file offsets. Neither an item nor a return cut can start there. *)
Theorem data_interior md i n lk align data pc : force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md i = Some (IData n lk align data) -> file_offset i < pc < file_offset (S i) ->
  cuts outputs md pc = false.
Proof.
  intros Built Data Range. destruct (cuts outputs md pc) eqn:Cut; [|reflexivity].
  apply existsb_exists in Cut as (x & X & Here). apply existsb_exists in Here as (j & Point & Eq).
  apply Nat.eqb_eq in Eq. subst j. apply item_origin in X as (k & f & p & r & At & Plain & Plan & Ctx & X).
  pose proof (file_bound _ _ _ _ _ _ Built At Plain Plan Ctx X) as Bound.
  assert (Inside : at_pc x <= pc <= finish x).
  { destruct Point as [<-|Resume]; [unfold finish,at_pc; lia|pose proof (resume_bound md _ _ Resume); lia]. }
  destruct (Nat.lt_trichotomy i k) as [Lt|[<-|Gt]]; [pose proof (file_mono (S i) k Lt); lia|congruence|].
  pose proof (file_mono (S k) i Gt). lia.
Qed.

(** The getter returns inside the calling instruction without advancing
    the IR. The segment proof can follow the call and return directly. *)
Lemma data_call md i n lk align data line pc : force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md i = Some (IData n lk align data) -> file_offset i < pc < file_offset (S i) ->
  local_call (output_lines outputs) line = Some pc -> plan_call outputs md line = false.
Proof.
  intros Built Data Range Call. unfold plan_call. rewrite Call.
  pose proof (data_interior _ _ _ _ _ _ _ Built Data Range) as No.
  destruct (entry_at outputs md pc) eqn:Entry; [|reflexivity].
  apply existsb_exists in Entry as (x & X & Test).
  assert (Start : Nat.eqb pc (start outputs x) = true) by (destruct (action x); discriminate || assumption).
  assert (Cut : cuts outputs md pc = true).
  { apply existsb_exists. exists x. split; [exact X|]. cbn [existsb]. now rewrite Start. }
  congruence.
Qed.

(** A getter call cannot add a resume point. If it is the item's
    last line, the next item can still start at the return address. *)
Lemma no_resume md x k line : nth_error (emitted x) k = Some line -> plan_call outputs md line = false ->
  ~ In (S (start outputs x + k)) (resumes outputs md x).
Proof.
  intros At No Here. apply numbered_in in Here as (i & l & Pick & Point).
  destruct (plan_call _ _ l) eqn:Call; [|contradiction]. destruct Point as [Eq|[]].
  assert (i = k) by lia. subst i. congruence.
Qed.

(** Even a cycle of global references makes just one runtime call
    for the relocation table. The runtime contract accounts for nested
    getters. No relocation expands the machine segment recursively
    when the file leaves the helper external. *)
Lemma relocation_calls rs obj table :
  label_pc (output_lines outputs) "filc_execute_constant_relocations"%string = None ->
  Forall (fun l => local_call (output_lines outputs) l = None) (EmitData.relocations_call rs obj table).
Proof.
  intro External. destruct rs; repeat constructor; exact External.
Qed.

Lemma resume_first md pc j x : In j (resumes outputs md x) -> pc < j ->
  exists k, find (Nat.ltb pc) (resumes outputs md x) = Some k /\ k <= j.
Proof.
  unfold resumes. generalize (start outputs x). generalize (emitted x). intro lines.
  induction lines as [|line ls IH]; intros base Here Lt; [contradiction|].
  cbn [numbered] in Here |- *. destruct (plan_call _ _ line); [|exact (IH _ Here Lt)].
  cbn [app find]. destruct (Nat.ltb pc (S base)) eqn:Test.
  - exists (S base). split; [reflexivity|]. destruct Here as [<-|More]; [lia|].
    apply numbered_in in More as (i & v & _ & Pick). destruct (plan_call _ _ v); [|contradiction].
    destruct Pick as [<-|[]]. lia.
  - apply Nat.ltb_ge in Test. destruct Here as [<-|More]; [lia|exact (IH _ More Lt)].
Qed.

Theorem window_interior md x pc j : force_pieces (module_code_allocated md) = Some outputs ->
  In x (items md) -> start outputs x <= pc -> pc < j < pc + length (window outputs md x pc) ->
  cuts outputs md j = false.
Proof.
  intros Built X Start Range. unfold window in Range. cbn zeta in Range.
  assert (Bound : j < finish x).
  { unfold finish,at_pc. destruct (find _ _) in Range; [rewrite length_firstn in Range|]; rewrite length_skipn in Range; lia. }
  destruct (cuts outputs md j) eqn:Cut; [|reflexivity]. apply existsb_exists in Cut as (y & Y & Here).
  apply existsb_exists in Here as (k & Point & Eq). apply Nat.eqb_eq in Eq. subst k.
  assert (Inside : at_pc y <= j <= finish y).
  { destruct Point as [<-|Resume]; [unfold finish,at_pc; lia|pose proof (resume_bound md _ _ Resume); lia]. }
  change (at_pc x <= pc) in Start. destruct (file_apart _ _ _ Built X Y) as [<-|Disjoint]; [|lia].
  destruct Point as [Eq|Resume]; [unfold at_pc in Start; lia|].
  destruct (resume_first md pc j x Resume ltac:(lia)) as (k & Found & Le).
  rewrite Found, length_firstn in Range. lia.
Qed.

Lemma cut_member md x pc : In x (items md) -> pc = start outputs x \/ In pc (resumes outputs md x) ->
  cuts outputs md pc = true.
Proof.
  intros X Here. apply existsb_exists. exists x. split; [exact X|]. apply existsb_exists. exists pc.
  split; [destruct Here as [->|H]; [now left|now right]|apply Nat.eqb_refl].
Qed.

Theorem window_end md x pc : In x (items md) -> start outputs x <= pc <= finish x ->
  let last := pc + length (window outputs md x pc) in
  last = finish x \/ (In last (resumes outputs md x) /\ cuts outputs md last = true).
Proof.
  intros X Bounds last. unfold last,window. cbn zeta. unfold finish,at_pc in *.
  destruct (find _ _) as [next|] eqn:F.
  - apply find_some in F as [Here Lt]. apply Nat.ltb_lt in Lt.
    pose proof (resume_bound md _ _ Here) as Range. unfold finish,at_pc in Range.
    rewrite length_firstn, length_skipn, Nat.min_l by lia. replace (pc + (next - pc)) with next by lia.
    right. split; [exact Here|apply (cut_member md x); auto].
  - rewrite length_skipn. left. lia.
Qed.

(** The item carries its own copy of the plan and register context.
    Membership ties those fields to the compiler's actual choices. *)
Lemma item_facts md x : In x (items md) ->
  nth_error md (index x) = Some (IFunc (fn x)) /\ setjmp_func (fn x) = false /\
  Abi.lower_function (Abi.module_symbols md) (fn x) = Some (lowered x) /\
  allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some (context x) /\
  In x (function_items (index x) (fn x) (lowered x) (context x)).
Proof.
  intros X. apply item_origin in X as (i & f & p & r & At & Plain & P & R & Member).
  assert (Origin : exists a, x = Item i f p r a).
  { unfold function_items in Member. cbn zeta in Member. destruct Member as [<-|Rest]; [eauto|].
    apply in_app_iff in Rest as [Priv|Blocks].
    - destruct (has_private_entry _); [destruct Priv as [<-|[]]; eauto|contradiction].
    - apply numbered_in in Blocks as (n & eb & _ & Here). apply in_app_iff in Here as [Entry|More].
      + destruct (targeted _ _); [destruct Entry as [<-|[]]; eauto|contradiction].
      + apply in_app_iff in More as [Ops|[<-|[]]]; [|eauto]. apply numbered_in in Ops as (k & op & _ & [<-|[]]). eauto. }
  destruct Origin as [a ->]. exact (conj At (conj Plain (conj P (conj R Member)))).
Qed.

(** Falling through to a label can leave the machine one line short
    of a cut. The label changes no register or located configuration. *)
Lemma site_address md x l pc : site outputs md x l pc -> cuts outputs md pc = true \/
  (exists name, nth_error (output_lines outputs) pc = Some (label name) /\
    cuts outputs md (S pc) = true /\ site outputs md x l (S pc)).
Proof.
  intros (X & Fn & Listed & Match). pose proof (cut_member md x pc X) as Cut.
  unfold matches in Match. cbn zeta in Match.
  destruct (action x) as [| |n eb k op|n eb|n eb] eqn:Act;
    destruct (lf_at (lc_frame l)) as [|name [pred|]|b ins j] eqn:Pt; try contradiction;
    try solve [left; apply Cut; tauto].
  destruct Match as ([Here|Here] & Pos & Name & Edge); [left; apply Cut; auto|].
  right. destruct (item_facts md x X) as (_ & _ & Lower & _).
  inversion Pos as [m block from At Eq Len|]; subst.
  destruct (block_groups _ _ _ _ (lower_aligned _ _ _ Lower) At) as (em & gs & E & Aligned).
  destruct (block_lines_at _ _ _ _ _ Listed m block em gs E Aligned) as [tail File].
  exists (target_name (context x) block). split.
  - rewrite File. replace pc with (length (before_block outputs (index x) (fn x) (lowered x) (context x) m)) by lia.
    now rewrite nth_error_app2, Nat.sub_diag by lia.
  - split; [apply (cut_member md x); auto|]. split; [exact X|]. split; [exact Fn|]. split; [exact Listed|].
    unfold matches. rewrite Act, Pt. split; [auto|]. split; [exact Pos|auto].
Qed.

(** A local proof names the destination and establishes the state
    there. Normalization takes only located steps, except that the
    machine may also have to pass a pending label. *)
Theorem window_exit md ge lo (ok : lconfig -> Prop) (rank : lconfig -> nat)
    (advance : forall pc x l, site outputs md x l pc -> ok l -> ~ visible outputs md x pc ->
      exists y next, lreachable ge lo l next /\ site outputs md y next pc /\ ok next /\ rank next < rank l)
    pc x l : site outputs md x l pc -> ok l ->
  exists j y next, (j = pc \/ (j = S pc /\ exists name, nth_error (output_lines outputs) pc = Some (label name))) /\
    cuts outputs md j = true /\ lreachable ge lo l next /\ site outputs md y next j /\ ok next /\ visible outputs md y j.
Proof.
  intros Site State. destruct (site_address md x l pc Site) as [Cut|(name & Label & Cut & Here)].
  - destruct (normalize outputs md ge lo pc ok rank (advance pc) x l Site State) as (y & next & End).
    exists pc,y,next. split; [now left|now split].
  - destruct (normalize outputs md ge lo (S pc) ok rank (advance (S pc)) x l Here State) as (y & next & End).
    exists (S pc),y,next. split; [right; split; [reflexivity|now exists name]|now split].
Qed.
End Windows.

(** ## Recovering the next source group

    The grouping proof may put several instructions in one interval.
    We split the remaining interval at its first selected instruction.
    Source locations before that instruction occupy no machine lines. *)

Lemma plain_chunk xs idx i : selected_chunk xs (EPlain idx (PInst (FPlain i))) -> xs = [i].
Proof.
  intro C. inversion C as [ys j pi Plan|a b reads j p q e A B Flight]; subst.
  - destruct Plan as (fi & sy & payload & reads & F & L).
    assert (Fi : fi = FPlain i).
    { unfold Abi.lower_inst in L. repeat match type of L with
      | (match ?v with _ => _ end) = _ => destruct v
      end; try discriminate; injection L as <-; reflexivity. }
    subst fi. inversion F as [single pr src rest fi take Step]; subst.
    unfold fused_step in Step. match type of Step with
    | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] end.
    + destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
    + unfold fused_inst in Step. repeat match type of Step with
      | (match ?v with _ => _ end) = _ => destruct v
      end; try discriminate; injection Step as <- <-; reflexivity.
  - unfold try_fuse_flight in Flight. repeat match type of Flight with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate.
Qed.

Lemma intervals_cover gs : Forall interval gs -> covers selected_chunk (prepared_insts (flat_map source gs)) (flat_map chosen gs).
Proof.
  induction 1 as [|g rest I More IH]; [constructor|]. cbn [flat_map]. unfold prepared_insts. rewrite flat_map_app.
  unfold interval,prepared_insts in I. induction I; [exact IH|]. rewrite <- app_assoc. constructor; auto.
Qed.

Definition real_head xs := match xs with Loc _ _ :: _ => False | _ => True end.

Lemma split_locations xs : exists prefix rest, xs = prefix ++ rest /\ prepared_insts prefix = [] /\ real_head rest.
Proof.
  induction xs as [|i xs (pre & post & Eq & Empty & Head)].
  - exists [],[]. repeat split.
  - destruct i; try solve [exists []; eexists; split; [reflexivity|now split]].
    subst xs. match goal with |- context [Loc ?a ?b] => exists (Loc a b :: pre),post end.
    split; [reflexivity|]. split; assumption.
Qed.

Lemma scalar_source xs d k o args : real_head xs -> (k = W \/ k = L \/ k = Single \/ k = Double) ->
  prepared_insts xs = [Let d k o args] -> exists tail, xs = Let d k o args :: tail /\ prepared_insts tail = [].
Proof.
  destruct xs as [|i xs]; [discriminate|]. intros Head Kind E.
  assert (Step : prepared_insts (i::xs) = prepared_check i :: prepared_insts xs) by (destruct i; try contradiction; reflexivity).
  rewrite Step in E. injection E as First Rest. exists xs. split; [|exact Rest].
  unfold prepared_check in First. repeat match type of First with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection First as <- <- <- <-; try reflexivity; destruct Kind as [|[|[]]]; discriminate.
Qed.

Lemma single_source xs d k o args : real_head xs -> (k = W \/ k = L) ->
  prepared_insts xs = [Let d k o args] -> exists tail, xs = Let d k o args :: tail /\ prepared_insts tail = [].
Proof. intros Head Kind. apply scalar_source; tauto. Qed.

Definition source_shape op xs := match op with
  | EPlain _ (PInst (FPlain (Let d (W as k) o args)))
  | EPlain _ (PInst (FPlain (Let d (Single as k) o args)))
  | EPlain _ (PInst (FPlain (Let d (Double as k) o args)))
  | EPlain _ (PInst (FPlain (Let d (L as k) o args))) => xs = [Let d k o args]
  | EPlain _ (PInst (FPlain (Flight d o args lw))) => xs = [Flight d o args lw]
  | _ => True end.

Lemma chunk_source xs op : real_head xs -> selected_chunk (prepared_insts xs) op ->
  exists front tail, xs = front ++ tail /\ prepared_insts tail = [] /\ source_shape op front.
Proof.
  intros Head Pick. destruct op as [idx pi|]; try solve [exists xs,[]; now rewrite app_nil_r].
  destruct pi as [fi|]; try solve [exists xs,[]; now rewrite app_nil_r].
  destruct fi as [i| | |]; try solve [exists xs,[]; now rewrite app_nil_r].
  destruct i as [d k o args|d o args lw| | | | | | | | |]; try solve [exists xs,[]; now rewrite app_nil_r].
  2: { pose proof (plain_chunk _ _ _ Pick) as E. destruct xs as [|i xs]; [discriminate|].
       assert (Step : prepared_insts (i::xs) = prepared_check i :: prepared_insts xs)
         by (destruct i; try contradiction; reflexivity).
       rewrite Step in E. injection E as First Rest. exists [i],xs. split; [reflexivity|]. split; [exact Rest|].
       unfold prepared_check in First. repeat match type of First with
       | (match ?v with _ => _ end) = _ => destruct v
       end; try discriminate; injection First as <- <- <- <-; reflexivity. }
  destruct k; try solve [exists xs,[]; now rewrite app_nil_r].
  all: match type of Pick with context [Let _ ?kind _ _] =>
    destruct (scalar_source _ d kind o args Head ltac:(auto) (plain_chunk _ _ _ Pick)) as (tail & -> & Empty);
    exists [Let d kind o args],tail; split; [reflexivity|now split] end.
Qed.

Lemma front_groups xs op ops : covers selected_chunk (prepared_insts xs) (op::ops) ->
  exists locs front rest, xs = locs ++ front ++ rest /\ prepared_insts locs = [] /\
    interval (Group front [op]) /\ source_shape op front /\ interval (Group rest ops).
Proof.
  intro C. inversion C as [|ys y zs tail Pick More Eq]; subst.
  destruct (prepared_split _ _ _ (eq_sym Eq)) as (left & right & -> & L & R).
  destruct (split_locations left) as (locs & first & -> & Empty & Head).
  unfold prepared_insts in L,Empty. rewrite flat_map_app, Empty in L. cbn [app] in L. subst ys.
  destruct (chunk_source _ _ Head Pick) as (front & extra & -> & Skip & Shape).
  exists locs,front,(extra ++ right). split; [now rewrite !app_assoc|]. split; [exact Empty|].
  unfold interval. cbn [source chosen]. unfold prepared_insts in *. rewrite flat_map_app, Skip, R.
  rewrite flat_map_app, Skip, app_nil_r in Pick. split; [|now split].
  rewrite <- (app_nil_r (flat_map _ front)). constructor; [exact Pick|constructor].
Qed.

Lemma regroup p b eb pre post next : aligned p b eb (pre ++ post) ->
  flat_map source post = flat_map source next -> flat_map chosen post = flat_map chosen next ->
  Forall interval next -> aligned p b eb (pre ++ next).
Proof.
  unfold aligned,residual. rewrite !flat_map_app. intros (Name & Phis & Body & Insts & J & End & All) Src Ops Tail.
  rewrite <- Src, <- Ops. apply Forall_app in All. repeat split; try assumption. apply Forall_app. tauto.
Qed.

(** The next instruction may start with source locations. The result
    separates those locations from the actual site, so the caller can
    spend the corresponding located steps before handing off control. *)
Section Successor.
Context (outputs : list (list (list line))) (md : Syntax.module) (x : plan_item)
  (X : In x (items md)) (Listed : listing outputs (index x) (fn x) (lowered x) (context x)).

Lemma suffix_site n b eb pre post : nth_error (fn_blocks (fn x)) n = Some b ->
  nth_error (allocated_blocks (lowered x)) n = Some eb -> aligned (lowered x) b eb (pre ++ post) ->
  let pc := S (length (before_block outputs (index x) (fn x) (lowered x) (context x) n)) +
    length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen pre)) in
  cuts outputs md pc = true /\ exists locs rest,
    flat_map source post ++ residual b (pre ++ post) = locs ++ rest /\ prepared_insts locs = [] /\
    forall l, lf_fn (lc_frame l) = fn x -> lf_at (lc_frame l) = Exec (b_label b) rest (b_jump b) ->
      exists y, site outputs md y l pc.
Proof.
  intros B E Aligned pc. pose proof Aligned as (_ & _ & _ & Ops & _ & _ & All).
  rewrite flat_map_app in Ops. apply Forall_app in All as [_ Tail].
  destruct (item_facts md x X) as (At & Plain & P & R & _).
  set (make := Item (index x) (fn x) (lowered x) (context x)).
  assert (Member : forall a, In (make a) (numbered (fun k op => [make (Instruction n eb k op)]) 0 (eb_insts eb) ++
    [make (Terminator n eb)]) -> In (make a) (items md)).
  { intros a Here. apply item_origin. exists (index x),(fn x),(lowered x),(context x).
    split; [exact At|]. split; [exact Plain|]. split; [exact P|]. split; [exact R|]. right.
    apply in_app_iff. right. apply numbered_in. exists n,eb. split; [exact E|]. apply in_app_iff. now right. }
  destruct (flat_map chosen post) as [|op ops] eqn:Chosen.
  - rewrite app_nil_r in Ops. assert (Y : In (make (Terminator n eb)) (items md)) by (apply Member,in_app_iff; right; now left).
    assert (Start : pc = start outputs (make (Terminator n eb))) by (unfold pc; rewrite <- Ops; reflexivity).
    split; [apply (cut_member _ _ _ _ Y); auto|]. exists [],(flat_map source post ++ residual b (pre ++ post)).
    split; [reflexivity|]. split; [reflexivity|]. intros l Fn Pt. exists (make (Terminator n eb)).
    split; [exact Y|]. split; [exact Fn|]. split; [exact Listed|]. unfold matches. rewrite Pt.
    split; [exact Start|]. exists b,pre,post. auto 8.
  - set (k := length (flat_map chosen pre)). set (y := make (Instruction n eb k op)).
    assert (Y : In y (items md)).
    { apply Member,in_app_iff. left. apply numbered_in. exists k,op. split; [|now left].
      unfold k. now rewrite Ops, nth_error_app2, Nat.sub_diag by lia. }
    assert (Prefix : firstn k (eb_insts eb) = flat_map chosen pre).
    { unfold k. rewrite Ops,firstn_app,firstn_all,Nat.sub_diag. now rewrite app_nil_r. }
    assert (Start : pc = start outputs y) by (unfold pc; rewrite <- Prefix; reflexivity).
    split; [apply (cut_member _ _ _ _ Y); auto|]. pose proof (intervals_cover _ Tail) as Cover. rewrite Chosen in Cover.
    destruct (front_groups _ _ _ Cover) as (locs & front & rest & Src & Empty & One & Shape & More).
    set (before := pre ++ [Group locs []]). set (g := Group front [op]). set (after := [Group rest ops]).
    assert (Re : aligned (lowered x) b eb (before ++ g :: after)).
    { unfold before,g,after. rewrite <- app_assoc. apply (regroup _ _ _ _ _ _ Aligned).
      - cbn [flat_map source app]. now rewrite app_nil_r.
      - cbn [flat_map chosen app]. now rewrite app_nil_r.
      - constructor; [unfold interval; cbn [source chosen]; rewrite Empty; constructor|].
        constructor; [exact One|constructor; [exact More|constructor]]. }
    exists locs,(front ++ rest ++ residual b (pre ++ post)). split; [rewrite Src; now rewrite <- !app_assoc|].
    split; [exact Empty|]. intros l Fn Pt. exists y. split; [exact Y|]. split; [exact Fn|]. split; [exact Listed|].
    unfold matches. rewrite Pt. left. split; [exact Start|]. exists b,before,g,after.
    split; [exact B|]. split; [exact E|]. split; [exact Re|]. split.
    + unfold before. rewrite flat_map_app. cbn [flat_map chosen app]. now rewrite app_nil_r.
    + split; [reflexivity|]. split; [|exact Shape]. unfold residual,before,g,after.
      rewrite !flat_map_app. cbn [source flat_map]. rewrite !app_nil_r, Src, <- !app_assoc. reflexivity.
Qed.
End Successor.

Lemma skip_locations ge lo f st locals cs b locs rest j m fuel : prepared_insts locs = [] ->
  lreachable ge lo (mkLConfig (mkLFrame f st locals None (Exec b (locs ++ rest) j)) cs m fuel)
    (mkLConfig (mkLFrame f st locals None (Exec b rest j)) cs m fuel).
Proof.
  induction locs as [|i locs IH]; intro Empty; [apply rt_refl|]. destruct i; try discriminate.
  eapply rt_trans; [|exact (IH Empty)]. apply rt_step.
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=config_of lo (mkLConfig (mkLFrame f st locals None (Exec b (locs ++ rest) j)) cs m fuel));
    try apply loses_same; try reflexivity.
  - apply step_next. reflexivity.
  - split; [|intros; reflexivity]. intros n k Member [Bad|Bad]; [contradiction|exfalso; apply Bad; reflexivity].
Qed.

(** A public prologue falls through the first label. The block may
    start with source locations, but every other instruction, including
    the terminator of an empty block, already has a site. *)
Theorem first_site outputs md i f pl rc b bs : In (Item i f pl rc Entry) (items md) ->
  listing outputs i f pl rc -> fn_blocks f = b :: bs ->
  let pc := S (length (head outputs i f pl rc)) in
  cuts outputs md pc = true /\ exists locs rest, b_insts b = locs ++ rest /\ prepared_insts locs = [] /\
    forall l, lf_fn (lc_frame l) = f -> lf_at (lc_frame l) = Exec (b_label b) rest (b_jump b) ->
      exists y, site outputs md y l pc.
Proof.
  intros X Listed Blocks pc. destruct (item_facts _ _ X) as (_ & _ & Lower & _).
  assert (At : nth_error (fn_blocks f) 0 = Some b) by now rewrite Blocks.
  destruct (block_groups f pl 0 b (lower_aligned _ _ _ Lower) At) as (eb & gs & E & Aligned).
  pose proof (suffix_site outputs md _ X Listed 0 b eb [] gs At E Aligned) as Here.
  cbn [index fn context lowered flat_map app before_block preceding_blocks] in Here.
  unfold before_block in Here. cbn [preceding_blocks] in Here. rewrite app_nil_r, Nat.add_0_r in Here.
  rewrite (proj1 (proj2 (proj2 Aligned))). exact Here.
Qed.

Lemma prologue_label outputs md i f pl rc b bs : force_pieces (module_code_allocated md) = Some outputs ->
  In (Item i f pl rc Entry) (items md) -> fn_blocks f = b :: bs ->
  resumes outputs md (Item i f pl rc (if has_private_entry (entry_plan f pl) then PrivateEntry else Entry)) = [] ->
  cuts outputs md (length (head outputs i f pl rc)) = false.
Proof.
  intros Built X Blocks NoCall. destruct (item_facts _ _ X) as (At & Plain & P & R & _).
  cbn [index fn lowered context] in At,Plain,P,R. set (pc := length (head outputs i f pl rc)).
  assert (First : nth_error (fn_blocks f) 0 = Some b) by now rewrite Blocks.
  destruct (block_groups _ _ _ _ (lower_aligned _ _ _ P) First) as (eb & gs & E & _).
  assert (T : In (Item i f pl rc (Terminator 0 eb)) (function_items i f pl rc)).
  { right. apply in_app_iff. right. apply numbered_in. exists 0,eb. split; [exact E|].
    apply in_app_iff. right. apply in_app_iff. right. now left. }
  destruct (file_bound _ _ _ _ _ _ _ Built At Plain P R T) as [_ Upper].
  unfold finish in Upper. cbn [start index fn lowered context action] in Upper.
  unfold before_block in Upper. cbn [preceding_blocks] in Upper. rewrite app_nil_r in Upper. fold pc in Upper.
  assert (Private : start outputs (Item i f pl rc PrivateEntry) < pc).
  { unfold pc,head. change (allocated_head f pl rc) with (symbol_lines (entry_plan f pl) (rc_cx rc) ++
      shim f pl rc ++ rentry_lines rc (entry_plan f pl)). cbn [start index fn lowered context action]. rewrite !length_app.
    unfold rentry_lines. cbn zeta. rewrite !length_app. cbn [length]. lia. }
  assert (Lower : start outputs (Item i f pl rc Entry) < pc).
  { cbn [start index fn lowered context action] in Private |- *. rewrite !length_app in Private. rewrite length_app. lia. }
  destruct (cuts outputs md pc) eqn:Cut; [|reflexivity]. apply existsb_exists in Cut as (y & Y & Here).
  apply existsb_exists in Here as (k & Point & Eq). apply Nat.eqb_eq in Eq. subst k.
  assert (Bounds : start outputs y <= pc <= finish outputs y).
  { destruct Point as [<-|Resume]; [unfold finish; lia|pose proof (resume_bound _ md _ _ Resume); lia]. }
  apply item_origin in Y as (j & g & q & s & Bt & Plain' & Q & S' & Y).
  destruct (file_bound _ _ _ _ _ _ _ Built Bt Plain' Q S' Y) as [A B].
  destruct (Nat.lt_trichotomy i j) as [Lt|[<-|Gt]].
  - pose proof (file_mono outputs (S i) j Lt). lia.
  - rewrite At in Bt. injection Bt as <-. rewrite P in Q. injection Q as <-. rewrite R in S'. injection S' as <-.
    unfold function_items in Y. cbn zeta in Y. destruct Y as [<-|Y].
    + destruct (has_private_entry (entry_plan f pl)) eqn:H.
      * unfold finish in Bounds. cbn [start emitted index fn lowered context action] in Bounds,Private.
        rewrite H,!length_app in Bounds. rewrite !length_app in Private. lia.
      * rewrite NoCall in Point. destruct Point as [Eq|[]]. lia.
    + apply in_app_iff in Y as [Y|Y].
      { destruct (has_private_entry (entry_plan f pl)); [destruct Y as [<-|[]]|contradiction].
        rewrite NoCall in Point. destruct Point as [Eq|[]]. lia. }
      apply numbered_in in Y as (n & block & _ & Y).
      assert (After : pc <= length (before_block outputs i f pl rc n)) by (unfold before_block; rewrite length_app; unfold pc; lia).
      apply in_app_iff in Y as [Lab|More].
      * destruct (targeted _ _); [destruct Lab as [<-|[]]|contradiction]. cbn [start index fn lowered context action Nat.add] in Bounds. lia.
      * apply in_app_iff in More as [Ops|[<-|[]]].
        -- apply numbered_in in Ops as (k & op & _ & [<-|[]]). cbn [start index fn lowered context action Nat.add] in Bounds. lia.
        -- cbn [start index fn lowered context action Nat.add] in Bounds. lia.
  - pose proof (file_mono outputs (S j) i Gt). unfold file_offset in *. cbn [start index fn lowered context action] in Lower.
    rewrite length_app in Lower. lia.
Qed.
