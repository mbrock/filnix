(** A child can convert a pointer to an integer without moving its
    address. Several IR instructions then share a program counter.
    The next machine access needs the operands of the instruction
    that emitted it, so the driver first skips the erased copies. *)
From Backend Require SelectLocalPrefix BufferedLet BufferEntry ConvertedInvoke ConvertedChild
  ConvertedLive ConvertedScalar ConvertedCut ConvertedDelivery MissEntry RootLet.
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectFamilies SelectIdentity SelectRouting SelectTerms SelectLet SelectCompare
  SelectALU SelectSpill SelectCount.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition accepts x := fam_silent x || fam_shift x.

Section Child.
Context (effect : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : call_site).
Let lo := layout_of md.
Let combined := ConvertedChild.combined effect w md os a mode ge c ys call.
Let nested := ConvertedInvoke.nested effect w md os a ge c ys.
Definition settled origin l p u := ConvertedCut.initial effect w md os a mode ge c ys call origin l p u \/
  ((exists x, site os md x l p /\ fam_silent x = false) /\ nested origin l p u) \/
  ConvertedChild.pending effect w md os a ge c ys origin l p u.

Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Program : program_ok md ge.
Hypothesis Origins : SelectRuntime.origin_links w rt.

(** The instruction changes the name of a register. Its private step
    preserves every byte and carries the child's replay to the next site. *)
Lemma step K ro words rc x l pc u : MissEntry.entry w md c K ro call ys words rc ->
  site os md x l pc -> nested c l pc u -> fam_silent x = true ->
  exists next, lreachable ge lo l next /\ combined c next pc u /\ (remaining next < remaining l)%nat.
Proof.
  intros Entry (X & Fn & List & Match) Inv Ok.
  destruct (silent_spec x Ok) as (n & eb & k & idx & d & width & src & o & args & Act & SameOp & Test).
  unfold silent_word in Test. rewrite !andb_true_iff in Test. destruct Test as [[[D S] Share] Empty].
  destruct (emitted x) eqn:Lines; [|discriminate].
  assert (No : resumes os md x = []) by (unfold resumes; now rewrite Lines).
  unfold matches in Match. rewrite Act in Match.
  pose proof Inv as (_ & _ & _ & Replay & _ & _ & _ & _ & _ & Begin & root & Anchor & Phase & Direct).
  assert (Fresh : ~ resume_suffix md os pc).
  { destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction.
    destruct Match as [[-> _]|[Bad _]]; [exact (fresh_cut _ _ Built _ X)|rewrite No in Bad; contradiction]. }
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s0 CurrentFrame] _|l pc u r z Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & Locals & Neg & _).
    cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals.
    subst f doom. destruct pt as [|name [pred|]|]; try contradiction.
    pose proof (SelectInv.here _ _ _ _ _ _ _ _ CurrentFrame) as State.
    destruct Match as [[-> At]|[Bad _]]; [|rewrite No in Bad; contradiction].
    destruct At as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & Form).
    set (cls := match width with Some true => W | _ => L end) in *.
    set (i := Let d cls o args) in *.
    assert (Src : source g = [i]) by (destruct width as [[]|]; exact Form).
    rewrite Src in Point. injection Point as -> -> ->.
    assert (Al : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (rewrite <- app_assoc; exact Aligned).
    destruct (suffix_site os md x X List n b eb (pre ++ [g]) post B E Al) as (_ & locs & rest & Parts & Skip & Next).
    rewrite <- app_assoc in Parts. cbn [app] in Parts. rewrite Parts in *.
    rewrite flat_map_app,Prefix in Next. cbn [flat_map] in Next. rewrite Pick,app_nil_r,flat_map_app in Next.
    unfold emitted in Lines. rewrite Act in Lines. cbn [flat_map] in Next. rewrite Lines,!app_nil_r in Next.
    destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
    assert (Pm : lo_place lo (fn x) = placement_of x).
    { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Plan,Ctx. }
    destruct (temp_at md (proj1 Program) _ _ _ X D) as [DI DK]. destruct (temp_at md (proj1 Program) _ _ _ X S) as [SI _].
    unfold shared_register in Share. destruct (pm_home _ d) as [r| |] eqn:Dst; try discriminate.
    destruct (pm_home _ src) as [s| |] eqn:From; try discriminate.
    assert (Same : r = s) by (destruct r,s; discriminate || reflexivity). subst s.
    set (here := at_inst (fn x) st locals cs (b_label b) (i :: locs ++ rest) (b_jump b) m fuel).
    set (last := at_inst (fn x) st locals cs (b_label b) rest (b_jump b) m fuel).
    pose proof (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as Reads.
    assert (Local : local_path ge lo [] here last).
    { eapply rt_trans; [|exact (local_locations ge lo [] _ st locals cs _ locs rest _ m fuel Skip)].
      eapply scalar_local with (d:=d) (k:=cls); [|reflexivity|reflexivity|reflexivity|rewrite <- Pm in DK; exact DK|destruct width as [[]|]; discriminate].
      destruct width as [half|].
      2: { destruct SameOp as [-> ->]. rewrite <- Pm in DI,DK,SI,Dst,From.
           destruct (Reads src P (or_introl eq_refl) SI) as (v & Value & Read & _).
           eapply ptoi_step; [exact DI|exact DK|exact (eq_trans Dst (eq_sym From))|exists v; now split]. }
      pose proof (proj1 (same_spec half o args src d SameOp)) as Used.
      assert (Input : word_input x cls (Tmp src) = true) by (unfold word_input,register_input; now rewrite From,S).
      destruct (input_at md x s0 st locals cs (b_label b) (i :: locs ++ rest) (b_jump b) m fuel u half (Tmp src) X Input
        ltac:(intros t off Eq _ Home; injection Eq as Eq; subst t; congruence)
        ltac:(intros t Eq; injection Eq as Eq; subst t; exact Used) State Reads) as [raw [Lookup _]].
      set (z := wrap (width half) raw).
      specialize (Lookup ge).
      rewrite <- Pm in DI,DK,SI,Dst,From. destruct (Reads src cls Used SI) as (v & Value & Read & Canon).
      change (lookup src (view (lo_place (layout_of md) (fn x)) st) = Some v) in Value.
      assert (Eq : v = WInt z).
      { unfold value_x in Lookup. rewrite Value in Lookup. change (word_at_class cls v = Some (WInt z)) in Lookup. congruence. }
      subst v.
      eapply identity_step with (half:=half) (x:=z); [exact SameOp|exact Lookup|apply wrap_wrap|exact DI|exact DK|].
      change (read_temp (lo_place lo (fn x)) st src cls = Some (WInt z)) in Read.
      unfold cls in *. unfold lo,layout_of in Dst,From. destruct half; cbn [SelectCompare.int_class read_temp] in Read |- *; now rewrite Dst, <- From. }
    assert (Site : exists y, site os md y last (start os x)) by (unfold start; rewrite Act; now apply Next).
    pose proof (local_run _ _ _ _ _ Local) as Steps.
    exists last. split; [exact Steps|]. split.
    + refine (ConvertedScalar.advance effect w md os a mode ge c ys call _ _ _ _ here _ u root s0
        Origins Program Entry Inv Anchor Direct CurrentFrame Member ltac:(discriminate) last _ u Site Begin _ State _).
      * repeat split; auto; discriminate.
      * split.
        -- split; [reflexivity|]. split; [reflexivity|]. split; [intros h cap H _; now exists h|].
           split; [reflexivity|split; [reflexivity|intros p Away; reflexivity]].
        -- exists []. split; [exact Local|]. split; [|now apply fixed_slots].
           split; [reflexivity|]. split; [|now apply unchanged_words].
           change (SelectLocalPrefix.declarations rest = SelectLocalPrefix.declarations (locs ++ rest)).
           symmetry. now apply skip_declarations.
    + cbn [remaining last at_inst lf_at lc_frame List.length]. rewrite length_app. lia.
  - contradiction.
Qed.

(** A shorter instruction suffix bounds the number of steps that can
    leave the program counter unchanged. The final site belongs to the
    new IR state even if the first site has the same address. *)
Theorem settle K ro words rc : MissEntry.entry w md c K ro call ys words rc ->
  forall l p u, combined c l p u -> exists last, lreachable ge lo l last /\ settled c last p u.
Proof.
  intros Entry l p u. remember (remaining l) as n. revert l Heqn.
  induction n using lt_wf_ind. intros l Eq [First|[([x Site] & Child)|Pending]].
  - exists l. split; [apply rt_refl|now left].
  - destruct (fam_silent x) eqn:Test.
    + destruct (step _ _ _ _ x l p u Entry Site Child Test) as (next & Path & After & Less).
      destruct (H _ ltac:(subst n; exact Less) next eq_refl After) as (last & More & Done).
      exists last. split; [eapply rt_trans; eassumption|exact Done].
    + exists l. split; [apply rt_refl|]. right. left. split; [now exists x|exact Child].
  - exists l. split; [apply rt_refl|exact (or_intror (or_intror Pending))].
Qed.

(** A shift can read a long value and a word count from different
    slots. Both slots lie in the child's frame. The public packet
    lends the stack that contains that frame. *)
Theorem shift : BufferedLet.scalar w md os a ge mode fam_shift.
Proof.
  pose proof Program as (V & Plain & Keep & _).
  assert (Sites : RootLet.let_sites_by w md os a ge mode shift_ok typed_use).
  { apply RootLet.home_sites_by; [exact V|exact Plain|exact Keep|exact Built|].
    intros x ord eb off idx d k o args Act Ok.
    destruct (shift_shape _ _ _ _ _ Ok) as (half & kind & t & y & p & q & -> & -> & -> & _).
    assert (Kind : scalar_class (int_class half)) by (left; destruct half; auto).
    split; [exact Kind|]. split; [intros f Valid n j; exact (typed_arg _ _ _ _ _ _ _ _ Kind Valid)|].
    apply no_resumes. unfold emitted. rewrite Act,shift_lines. apply Forall_app. split.
    - apply shift_form.
    - unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor. }
  intros x inner l pc u Ok Site Cut Phase Typed contract lender.
  assert (Stay : stays_on mode (emitted x)).
  { refine (let_stays _ _ _ _ _ x Ok). intros rc d k o args Test.
    destruct (shift_shape _ _ _ _ _ Test) as (half & kind & t & y & p & q & -> & -> & -> & _).
    destruct half,kind; reflexivity. }
  unfold fam_shift,let_family in Ok.
  destruct (action x) as [| |ord eb off ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  destruct (Sites x inner l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut Phase Typed) as
    (s & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & Rep & Plan & Ctx & Member & Unique & Home & Input & Bounds).
  destruct (shift_shape _ _ _ _ _ Ok) as (half & kind & t & y & p & q & -> & -> & -> & Loc & X & Y & Active).
  exists s,(after_let (fn x) locals cs (eb_label eb) rest j m fuel).
  split; [exact Rep|]. split; [discriminate|]. split; [exact Stay|]. split.
  { unfold emitted. rewrite Act,shift_lines. intro Empty. apply app_eq_nil in Empty as [Empty _].
    unfold shift_core,rshift_into in Empty. destruct y as [n|i|]; try discriminate.
    - apply app_eq_nil in Empty as [_ Empty]. apply app_eq_nil in Empty. discriminate (proj2 Empty).
    - apply negb_true_iff in Active. apply app_eq_nil in Empty as [_ Empty].
      replace (i mod (if half then 32 else 64)) with (count half i) in Empty by (destruct half; reflexivity).
      rewrite Active in Empty. discriminate. }
  split; [exact Bounds|]. split; [apply BufferedLet.advance; exact Skip|].
  unfold emitted. rewrite Act,shift_lines. intros Bound State.
  assert (Access : forall off z need, slot_access (context x) inner s m u off z need ->
      slot_access (context x) lender s m u off z need).
  { intros off' z need [[_ Slot] _]. apply slot_accessible; [exact Bound|exact Slot|].
    destruct State as (pl & rc & _ & _ & Body). exact (proj1 (body_frame _ _ _ _ _ Body)). }
  set (pm := lo_place lo (fn x)).
  assert (Read : forall n k, typed_use (shift_op kind) (int_class half) [t;y] n k ->
      has_location (context x) n = true -> integer_input ge pm (context x) lender s m st u n k).
  { intros n k Use Where. specialize (Input n k Use Where). unfold integer_input in *.
    destruct (nm_find n _); [exact Input|]. destruct Input as (off' & P & H & A & Value).
    exists off'. exact (conj P (conj H (conj (Access _ _ _ A) Value))). }
  assert (Classes : op_arg_classes (shift_op kind) (int_class half) = Some [int_class half;W]) by (destruct kind; reflexivity).
  assert (K : int_class half = W \/ int_class half = L) by (destruct half; auto).
  destruct (operand_value _ t p ge pm st lender s m u half X) as [Left A].
  { intros n Eq. subst t. apply Read. exists [int_class half;W]. exact (conj Classes (conj (or_introl eq_refl) (or_introl K))). }
  destruct (operand_value _ y q ge pm st lender s m u true Y) as [Right B].
  { intros n Eq. subst y. apply Read. exists [int_class half;W]. split; [exact Classes|].
    exact (conj (or_intror (or_introl eq_refl)) (or_introl (or_introl eq_refl))). }
  destruct (shift_trace a lender lo (cursor (fn x) st locals cs (eb_label eb)
    (Let d (int_class half) (shift_op kind) [t;y]::locs ++ rest) j m fuel)
    (context x) kind half t y p q (nm_find d (rc_reg (context x))) u X Y Active Left Right) as [Nonempty Run].
  refine (finish_trace (result:=contract) md lender s a ge _ _ _ st locals cs _ locs rest j m fuel d (int_class half) _ _ u _ _
    Skip Plan Ctx (or_introl K) Member Unique _ _ _ Nonempty Run Bound State).
  - specialize (Home Loc). unfold integer_destination in *. destruct (nm_find d _); [exact Home|].
    destruct Home as (off' & P & H & A'). exists off'. exact (conj P (conj H (Access _ _ _ A'))).
  - replace (integer_size (int_class half)) with (width half) by (destruct half; reflexivity).
    apply shift_range; [apply input_range|apply count_small].
  - unfold pm,lo in *. destruct kind,half; cbn -[value_x view lo_place read_input] in A,B |- *; rewrite A,B; reflexivity.
Qed.
End Child.
