(** A copied address without a [[capability]] fails its first full
    [[check]]. The processor branches to the reporter before it can
    read the payload, even if the address points into a live object. *)
From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse EmitInst Emit Amd64Word Amd64Machine
  Amd64Step Amd64LoopGuard Amd64File Amd64Labels Amd64Compiled Amd64AuditCompiler Amd64Checks
  Located LocatedAllocation LocatedTyped SelectRep SelectFile Gimso SelectFragment SelectCompare
  SelectDriver SelectInv SelectMoves SelectLayout SelectCopy SelectWindows SelectLocalWindow
  SelectAccessSetup SelectAccessSource SelectLoadForm SelectLoad SelectRetained SelectSpill
  SelectOffset SelectFlightInputs SelectALU SelectDivide SelectGuard SelectReport Amd64Guarded
  Amd64IR SelectRouting.
From Backend Require LocatedCuts LocatedLive SelectRuntime SelectPanic SelectPair SelectStack.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The interpreter copies the pointer before checking it. The compiler
    needs no register or stack slot for the copy, so we must account
    for both halves of the pointer in the interpreter alone. *)
Section CallerMode.
Context {allow_locals : bool}.

Lemma copied_null ge lo f st locals cs b rest j m fuel d arg lw x :
  let pm := lo_place lo f in
  flight_arg_x ge (view pm st) arg = Some (WInt x) ->
  flight_cap ge (view pm st) lw = Some CNone ->
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  pm_home pm d = HGhost d false -> pm_lower pm d = HGhost d true ->
  exists last, lstep ge lo (cursor f st locals cs b (Flight d Copy [arg] lw :: rest) j m fuel)
    (cursor f last locals cs b rest j m fuel) /\
    lookup d (view pm last) = Some (WPtr (mkPtr x CNone)).
Proof.
  intros pm Value Cap Member Unique Home Lower.
  set (ptr := WPtr (mkPtr x CNone)).
  destruct (replace_cell st (HGhost d true) (CCap CNone)) as (mid & Other & Base).
  destruct (replace_cell mid (HGhost d false) (CWord (WInt x))) as (last & Keep & Cell).
  assert (Read : read_temp pm last d P = Some ptr).
  { unfold read_temp. rewrite Home,Lower,Cell,Keep,Base by discriminate. reflexivity. }
  exists last. split.
  - set (cfg := config_of lo (cursor f st locals cs b rest j m fuel)).
    eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
      (c':=at_code cfg b rest j (put d ptr (view pm st)) m); try apply loses_same; try reflexivity.
    + apply step_next. cbn [Semantics.step config_of with_store cursor c_frame frame_of fr_at fr_doomed
        c_mem lc_frame lc_mem lf_at lf_doomed inst_step fr_env lf_store lf_fn map_option].
      fold pm. now rewrite Value,Cap.
    + change (writes pm [d] (view pm st) (put d ptr (view pm st)) st last). split.
      * intros z k InT Write. rewrite lookup_put_name in *.
        destruct (name_eqb z d) eqn:Eq.
        -- apply name_eqb_true in Eq. subst z. now rewrite (Unique k InT).
        -- apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
      * intros h Free. specialize (Free d P Member (or_introl (or_introl eq_refl))).
        unfold occupies in Free. rewrite Home,Lower in Free. rewrite Keep,Other by tauto. reflexivity.
  - apply LocatedLive.view_read; [exact (in_map fst _ _ Member)|]. intros k InT. now rewrite (Unique k InT).
Qed.

Definition clear_lower (literal : bool) := if literal then [ins "mov" "q" [imm 0;reg "rcx"]]
  else [ins "xor" "l" [reg "ecx";reg "ecx"]].

Lemma null_setup {rt code} (a : addresses rt code) c lo l rc v src literal u :
  locate rc v = Some src -> allowed rc c (lc_mem l) u S64 src ->
  trace a c lo l (rload_into rc v false "rax" "eax" ++ clear_lower literal) u
    (fun t => unchanged u t RAX /\ get_reg S64 RCX t = 0).
Proof.
  intros Loc Access. eapply trace_app; [exact (move_address a c lo l rc v src None u Loc Access)|].
  intros mid [(B & M & Keep) _].
  assert (Done : forall t, bytes t = bytes mid -> mapped t = mapped mid ->
    (forall r, r <> RCX -> get_reg S64 r t = get_reg S64 r mid) -> get_reg S64 RCX t = 0 ->
    unchanged u t RAX /\ get_reg S64 RCX t = 0).
  { intros t Bytes Map Reg Zero. split; [|exact Zero]. split; [congruence|]. split; [congruence|].
    intros r Obs Ne. rewrite Reg; [now apply Keep|]. destruct Obs as [->|[->|[hr ->]]]; try discriminate. destruct hr; discriminate. }
  destruct literal.
  - eapply trace_move; [exact (immediate a c lo l mid "mov" "q" "rcx" false 0 RCX (or_introl eq_refl) eq_refl)|].
    apply Done; try reflexivity. intros r Ne. now rewrite get_set_reg_other.
  - eapply trace_ordinary with (insts:=[IBinary BXor S32 (SReg RCX) RCX]); [repeat constructor|].
    intros out Run. destruct (runs_cons_inv _ _ _ _ Run) as (h & [(t & Step & End)|(fault & Bad & _) ]); [|discriminate].
    destruct (final_step Toggle true (SReg RCX) RCX mid h) as [eff Eq].
    cbn [instruction_for width answer source_value] in Eq. rewrite Z.lxor_nilpotent in Eq.
    rewrite Eq in Step. injection Step as <-. eexists. split; [exact (runs_nil_inv _ _ End)|].
    apply Done; try reflexivity. intros r Ne. exact (get_set_reg_other S64 S32 RCX r 0 mid Ne).
Qed.

(** No address can pass a full check with a zero lower. We can
    therefore stop the simulation at the reporter without decoding
    the instructions that would have read the payload. *)
Lemma null_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result)
    os md x {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge lo rep w c s l last u K ro arrays
    n r al pc pre tail pm st :
  let rc := context x in let cut := cuts os md in
  let lines := pre ++ guard_lines (rc_cx rc) None n r al ++ tail in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectPanic.link_ok rc = true ->
  In (mkKind n (rights_write r) al) (access_check_kinds (pl_blocks (lowered x))) ->
  SelectRuntime.ready w md c -> within c s -> tls s = tls (call_machine c) ->
  body pm rc s st u -> SelectReturn.exit_area rc s u ->
  retained_on w md c l u K ro arrays -> supported_check n al ->
  stays_on mode pre -> trace a c lo l pre u (fun t => unchanged u t RAX /\ get_reg S64 RCX t = 0) ->
  lreachable ge lo l last -> lc_mem last = lc_mem l -> lfinal ge lo last (Trap NullCapability) ->
  placed_at (output_lines os) pc lines -> (forall j, (pc < j < pc + List.length lines)%nat -> cut j = false) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c false l pc u.
Proof.
  intros rc cut lines Built Labels X Frame Kind Ready Bounds TLS Body Area Ret Size Local Trace Path Mem Final Here Inside.
  unfold lines in Here,Inside. rewrite !length_app in Inside.
  destruct (Amd64NativeReuseSetup.placed_split _ _ _ _ Here) as [Setup More].
  destruct (Amd64NativeReuseSetup.placed_split _ _ _ _ More) as [Guard _].
  refine (SelectPair.run_trace_from_by a mode ge lo cut rep c l pc u _ _ Local Trace Setup _ _).
  { intros j J. apply Inside. assert (0 < List.length (guard_lines (rc_cx rc) None n r al))%nat by apply Nat.lt_0_succ. lia. }
  intros v [Same Zero] _. pose proof Same as (B & M & _).
  refine (guard_segment_by a c lo l mode ge cut rep w md u K ro arrays v CNone (rc_cx rc) None n r al _
    Ret B M _ _ _ Size I Guard _ _ _).
  - rewrite Zero. left. left. split; [constructor|now left].
  - split; [intros b E; unfold object_cap in E; destruct (ro b); discriminate|intros; discriminate].
  - intros [(k & i & Bad & _)|Bad]; discriminate.
  - intros j J. apply Inside. lia.
  - intros t Keep Pass. discriminate.
  - intros t why Keep Bad. injection Bad as <-.
    pose proof (checked_body _ _ _ _ _ _ Keep (preserve_body _ _ _ _ _ _ Same Body)) as State.
    destruct Keep as (Bytes & Map & Regs).
    refine (failure_segment_by Failure os md x a mode ge lo rep w c l last u t K ro arrays CNone n r al NullCapability s
      Built Labels X Frame Kind Ready Bounds TLS (body_frame _ _ _ _ _ State) _ Ret
      (eq_trans Map M) (eq_trans Bytes B) _ Size (or_introl eq_refl) Path Mem Final).
    + destruct Area as [? ? ? ? ? ? Mapped ? ?]. constructor; try assumption.
      intros y Y. unfold accessible. rewrite Map,M. now apply Mapped.
    + assert (Z : get_reg S64 RCX t = 0) by (unfold get_reg in *; now rewrite Regs by discriminate).
      rewrite Z. left. left. split; [constructor|now left].
Qed.

(** A constant used as a pointer has no lower bound. A [[flight]]
    can also discard the lower bound of its input explicitly. A
    temporary that supplies a lower bound might name a real object. *)
Definition null_item x e := match e with
  | EPlain _ (PInst (FFused (Check 0 n r al) (ALoad _ _ _ 0 (AtValue (Const _))))) =>
      SelectPanic.link_ok (context x) && has_kind x n r al
  | EFlightFused _ _ p Copy [arg] lw ck (ALoad _ _ _ 0 (AtValue (Tmp use))) =>
      name_eqb p use && temp x p P && negb (kept x p) && arg_ok x arg &&
      match locate (context x) (flight_arg_val arg),lw with
      | Some _, (LowerNone | LowerOf (Const _)) => SelectPanic.link_ok (context x) &&
          has_kind x (ck_size ck) (if ck_write ck then Write else Read) (ck_align ck)
      | _,_ => false end
  | _ => false end.

Definition fam_null_load := access_family false null_item.

Lemma null_shape x e xs : null_item x e = true -> selected_chunk (prepared_insts xs) e ->
  forallb (source_check false) xs = true ->
  exists n r al q v src literal lead ins,
    SelectPanic.link_ok (context x) = true /\ has_kind x n r al = true /\ supported_check n al /\
    locate (context x) v = Some src /\ xs = lead ++ ins /\ prepared_insts lead = [] /\
    (forall b, exists tail, reinst_lines (context x) b e =
      (rload_into (context x) v false "rax" "eax" ++ clear_lower literal) ++
      guard_lines (rc_cx (context x)) None n r al ++ tail) /\
    ((exists z rest, v = Const z /\ ins = Let q A (Check 0 n r al) [Const z] :: rest) \/
     exists p arg lw gap rest, v = flight_arg_val arg /\ temp x p P = true /\ kept x p = false /\
       arg_ok x arg = true /\ (forall ge env, flight_cap ge env lw = Some CNone) /\
       prepared_insts gap = [] /\ ins = Flight p Copy [arg] lw :: gap ++ Let q A (Check 0 n r al) [Tmp p] :: rest).
Proof.
  unfold null_item. repeat match goal with
  | |- (match ?v with _ => _ end) = _ -> _ => destruct v eqn:?; try discriminate end.
  { rewrite andb_true_iff. intros [Link Kind] Pick All.
    match type of Pick with context [FFused (Check _ ?n ?r ?al) ?ac] =>
      destruct (selected_check _ _ [] _ None n r al ac Pick eq_refl (conj eq_refl eq_refl))
        as (q & old & raw & Src & _ & Size & _) end.
    destruct (source_head _ _ _ _ All Src) as (lead & inst0 & rest & Code & Lead & _ & _ & Good & Eq).
    destruct (Amd64FullCheck.prepared_cases inst0) as [Same|(? & ? & ? & ? & ? & ? & Full & Change)].
    2: { inversion Change; subst; discriminate. }
    rewrite Same in Eq. subst inst0. cbn [prepared_guard] in Code.
    match type of Code with context [Const ?z] =>
      do 3 eexists; exists q,(Const z),(Literal z),true,lead; eexists end.
    split; [exact Link|]. split; [exact Kind|]. split; [exact Size|]. split; [reflexivity|].
    split; [exact Code|]. split; [exact Lead|]. split; [intro; eexists; reflexivity|left; eauto]. }
  all: rewrite !andb_true_iff, name_eqb_true,negb_true_iff; intros [[[[-> Pm] Ghost] Arg] Rest] Pick All.
  all: repeat match type of Rest with context [match ?v with _ => _ end] => destruct v eqn:?; try discriminate end.
  all: match goal with ck : check_kind |- _ => destruct ck as [width [] alignment]; try discriminate end.
  all: cbn [ck_write ck_size ck_align] in Rest; rewrite andb_true_iff in Rest; destruct Rest as [Link Kind].
  all: match type of Pick with context [EFlightFused _ _ ?p _ [?arg] ?lw _ ?ac] =>
    match type of Kind with has_kind _ ?n ?r ?al = true =>
      destruct (selected_check _ _ [Flight p Copy [arg] lw] (Tmp p) None n r al ac Pick eq_refl ltac:(repeat split))
        as (q & old & raw & Src & _ & Size & _) end end.
  all: destruct (original_head _ _ _ _ All Src I) as (lead & more & Code & Lead & Next & Prep).
  all: match type of Prep with context [prepared_guard _ (Tmp ?p) _ ?n ?r ?al _] =>
    destruct (renewal_head false _ q p None n r al old [raw] Next Prep)
      as (prior & gap & rest & More & Gap & _ & _ & _ & Allow) end.
  all: destruct prior; [|exfalso; discriminate (Allow eq_refl ltac:(discriminate))]; rewrite More in Code.
  all: match goal with H : locate _ ?v = Some ?src |- _ =>
    do 3 eexists; exists q,v,src;
    match type of Pick with context [LowerNone] => exists false | _ => exists true end;
    exists lead; eexists;
    split; [exact Link|]; split; [exact Kind|]; split; [exact Size|]; split; [exact H|];
    split; [exact Code|]; split; [exact Lead|]; split end.
  all: try (intro; unfold reinst_lines; rewrite app_assoc; eexists; reflexivity).
  all: right; do 5 eexists; split; [reflexivity|]; split; [exact Pm|]; split; [exact Ghost|]; split; [exact Arg|];
    split; [|split; [exact Gap|reflexivity]]; intros; reflexivity.
Qed.

Theorem run_null_load_by {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result)
    {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  preserving_by w md os a ge allow_locals mode (result:=result) fam_null_load.
Proof.
  intros Built Labels Typed x c l pc u Ok Site Cut Machine Inv.
  destruct (access_site false null_item os md x Ok) as (ord & eb & k & e & Act & Test & Empty & Original).
  destruct (instruction_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ Built Act Empty Site Inv)
    as (s & st & locals & cs & b & pre & g & post & extra & rest & m & fuel & -> & -> & _ & Active & B & Aligned & Prefix & Pick & One & Extra & Body & Here & Inside & _).
  destruct (original_interval false _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
  destruct (null_shape _ _ _ Test Chunk All) as (n & r & al & q & v & src & literal & lead & ins & Link & Kind & Size & Loc & Code & Lead & Lines & Shape).
  destruct (Lines (eb_label eb)) as [tail Lines']. unfold emitted in Here,Inside. rewrite Act,Lines' in Here,Inside.
  rewrite Code, <- app_assoc in Active,Inv |- *.
  pose proof (proj1 Site) as X. destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  pose proof Inv as [Ready Outside Origin Path Replay Back _ Roots Program Live].
  destruct Roots as (K & ro & arrays & Ret & _). apply kind_member in Kind.
  destruct (SelectInv.suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & _).
  destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS).
  pose proof (bounds_at _ _ _ _ _ _ _ _ Active) as Bounds.
  set (lo := layout_of md). set (pm := lo_place lo (fn x)).
  assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Image : body pm (context x) s st u).
  { destruct (here _ _ _ _ _ _ _ _ Active) as (pl & rc & Plan' & Ctx' & Image). cbn [at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Image.
    rewrite Plan in Plan'. injection Plan' as <-. rewrite Ctx in Ctx'. now injection Ctx' as <-. }
  set (cur := cursor (fn x) st locals cs (b_label b) (ins ++ extra ++ rest) (b_jump b) m fuel).
  pose proof (skip_locations ge lo (fn x) st locals cs (b_label b) lead (ins ++ extra ++ rest) (b_jump b) m fuel Lead) as Strip.
  assert (Stop : allowed (context x) c m u S64 src /\ exists last, lreachable ge lo cur last /\
    lc_mem last = m /\ lfinal ge lo last (Trap NullCapability)).
  { destruct Shape as [(z & more & V & Is)|(p & arg & lw & gap & more & V & Member & Ghost & Arg & Cap & Gap & Is)]; subst v ins.
    - injection Loc as <-. split; [exact I|]. exists cur. split; [apply rt_refl|]. split; [reflexivity|].
      exists st. split; [apply loses_same|reflexivity].
    - set (i := Flight p Copy [arg] lw).
      assert (Operands : operand_reads pm st i).
      { destruct Path as (ticks & init & first & Neg & Start & Run). apply (Typed c cur Ready).
        exists ticks,init,first. split; [exact Neg|]. split; [exact Start|]. eapply SelectLiveness.append_core; eassumption. }
      rewrite Pm in Operands,Image.
      destruct (flight_value x c s u st i Bounds Image (fun y ty off => slots _ _ _ _ _ _ _ _ Active _ _ y ty off Plan Ctx)
        Operands ge m arg src Arg Loc) as [Access Eval].
      { intros y E. destruct arg; cbn [flight_arg_val] in E; subst; now left. }
      rewrite <- Pm in Eval. split; [exact Access|]. apply temp_member in Member.
      pose proof (valid_function_temps _ _ (proj1 Program) At) as Unique.
      assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
      unfold kept in Ghost.
      destruct (copied_null ge lo (fn x) st locals cs (b_label b) ((gap ++ Let q A (Check 0 n r al) [Tmp p] :: more) ++ extra ++ rest)
        (b_jump b) m fuel p arg lw _ Eval (Cap _ _) ltac:(fold pm; now rewrite Inventory)
        ltac:(fold pm; rewrite Inventory; intros j J; exact (LocatedCuts.unique_class _ _ _ _ Unique J Member))
        ltac:(fold pm; rewrite Pm; cbn [allocated_placement pm_home]; unfold temp_home; now rewrite Ghost)
        ltac:(fold pm; rewrite Pm; cbn [allocated_placement pm_lower]; unfold lower_home; now rewrite Ghost)) as (last & Step & Read).
      eexists. split.
      + eapply rt_trans; [apply rt_step; exact Step|rewrite <- app_assoc; now apply skip_locations].
      + split; [reflexivity|]. exists last. split; [apply loses_same|].
        unfold final. cbn [app Semantics.step config_of with_store c_frame c_mem lc_frame lc_mem frame_of lf_at lf_doomed fr_at fr_doomed inst_step fr_env lf_store lf_fn value_x map2_option op_arg_classes].
        now rewrite Read. }
  destruct Stop as (Access & last & Run & Mem & Final).
  refine (null_segment_by Failure os md x a mode ge lo (region_post m (rep os md (inv_by w md os a ge allow_locals mode))) w c s _ last u K ro arrays n r al
    (start os x) _ tail pm st Built Labels X Link Kind Ready Bounds TLS Image (SelectInv.area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)
    Ret Size _ _ (rt_trans _ _ _ _ _ Strip Run) Mem Final Here Inside).
  - intros z Member t. apply in_app_iff in Member as [Load|Clear].
    + refine (word_load_stays a mode (context x) v "a" z _ t).
      destruct v as [y| |]; try exact Load. unfold rload_into in Load. cbn [rload class_half].
      destruct (nm_find y _) as [reg|]; [destruct (_ && _)%bool; [contradiction|]|]; exact Load.
    + destruct literal; destruct Clear as [<-|[]]; apply ordinary_here; discriminate.
  - eapply null_setup; eassumption.
Qed.
End CallerMode.
