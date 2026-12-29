(** This function reads the next word before reading the current
    word. The first check establishes the upper bound for the
    second load. The lower bound still matters when the argument
    points one word before the object. *)

From Stdlib Require Import String ZArith List Bool Lia Relations.Relation_Operators.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Walk Runtime Chain.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Frame Amd64Access Amd64Flow
  Amd64Checks Amd64IR Amd64Pair Amd64AllocatedPair Amd64AllocatedLoad
  Amd64AllocatedHome Amd64AllocatedExamples Amd64Survives Amd64SelectedAccess
  Amd64CheckedSlice Amd64HalfReach Amd64ReachedInteger.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Module HalfIR.
Import IRNotation.

Definition read_back :=
  ir_fn{ "export" "read_back"(P %"p") -> (RClass L) {
    @"entry":
      %"x" = %"p" +p #8;
      %"q" : A = (Check 0 8 Read 8) %"x";
      %"v" : L = (RawLoad LdL 0) %"q";
      %"r" : A = (HalfCheck Lower 0 8 Read 8) %"q", %"p";
      %"y" : L = (RawLoad LdL 0) %"r"
      => ret %"y"
  } }.

End HalfIR.
Import HalfIR.

Definition half_module := [IFunc read_back].
Definition half_ge := mkGenv half_module [] InterpRuntime.free.
Definition half_symbols := module_symbols half_module.

(** ## The two access sites

    The allocator fuses the addition with the first check and
    load. The second check uses the original address in R10.
    The second load can overwrite that address. *)

Definition next_choice :=
  EFlightFused 0 1 (TAtom "x") Add [FAddress (Tmp (TAtom "p")); FValue (Const 8)]
    (LowerOf (Tmp (TAtom "p"))) (mkKind 8 false 8)
    (ALoad (TAtom "v") L LdL 0 (AtValue (Tmp (TAtom "x")))).
Definition back_choice i :=
  EPlain i (PInst (FFused (HalfCheck Lower 0 8 Read 8)
    (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "p")))))).

Definition read_context :=
  let slots := nm_of_list [(key_term (KLower (KTmp (TAtom "p"))),40)] in
  let cx := mkCtx "read_back" slots nm_empty 64 56 nm_empty in
  let homes := nm_of_list [(TAtom "p",HR10); (TAtom "v",HR11); (TAtom "y",HR10)] in
  mkRCtx cx homes nm_empty [] false half_symbols.

Definition next_lines := reinst_lines read_context (TAtom "entry") next_choice.
Definition back_lines := reinst_lines read_context (TAtom "entry") (back_choice 2).
Definition half_failure := failure_label_aligned (rc_cx read_context) 8 Read 8.

Example read_back_compiled :
  checked_module half_module /\
  block_choices read_back = [[next_choice;back_choice 2]] /\
  exists pre post, allocated_function read_back = Some (pre ++ next_lines ++ back_lines ++ post).
Proof.
  split; [split; vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  set (code := match allocated_function read_back with Some ls => ls | _ => [] end).
  exists (firstn 14 code), (skipn (14 + List.length (next_lines ++ back_lines)) code).
  vm_compute. reflexivity.
Qed.

(** The selected lines use these three homes. We only need
    the size of the frame and the name of the failure label
    from the rest of the allocator's context. *)
Definition back_layout rc :=
  let cx := rc_cx rc in
  cx_size cx = 64 /\ key_pm_loc rc (KTmp (TAtom "p")) = Some (PmReg HR10) /\
  slot cx (KLower (KTmp (TAtom "p"))) = Some 40 /\
  key_pm_loc rc (KTmp (TAtom "y")) = Some (PmReg HR10) /\
  failure_label_aligned cx 8 Read 8 = half_failure /\
  nm_find (TAtom "y") (rc_reg rc) = Some HR10 /\
  forall i, reinst_lines rc (TAtom "entry") (back_choice i) = back_lines.

Local Definition computed_layout f pl :=
  let '(tm,cm,names,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let ebs := allocated_blocks pl in
  let bm := number_eblocks_labels ebs O nm_empty in
  let params := names_to_tids tm (map snd (body_params f)) in
  match allocate_regs cm (nm_find FrameSlots.va_snapshot tm) params
    (eblocks_to_r_acc tm bm O ebs []) with
  | Some rm => back_layout (build_rctx (entry_plan f pl) (rev' names) cm rm)
  | None => False
  end.

Local Lemma example_layout :
  match lower_function half_symbols read_back with
  | Some plan => computed_layout read_back plan | None => False end.
Proof. vm_compute. repeat split. Qed.

Local Lemma back_layout_fields rc sy framed :
  back_layout rc ->
  back_layout (mkRCtx (rc_cx rc) (rc_reg rc) (rc_class rc) (rc_saves rc) framed sy).
Proof. now destruct rc. Qed.

Local Lemma built_layout sy f pl rc :
  computed_layout f pl -> context_selection sy f pl rc -> back_layout rc.
Proof.
  intro Layout.
  unfold computed_layout in Layout. unfold context_selection.
  destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  intros [rm [Map Ctx]]. cbv zeta in Layout. rewrite Map in Layout.
  rewrite Ctx. exact (back_layout_fields _ _ _ Layout).
Qed.

Lemma read_back_layout pl rc :
  lower_function half_symbols read_back = Some pl ->
  context_selection half_symbols read_back pl rc -> back_layout rc.
Proof.
  pose proof example_layout as Layout.
  intro Lower. rewrite Lower in Layout. exact (built_layout half_symbols read_back pl rc Layout).
Qed.

(** ## Reaching the half check

    The object contains the words 37 and 95. Starting at the
    first word or one word before it, adding eight gives a valid
    address. The interpreter can therefore reach the second
    check in both runs. *)

Definition back_address (inside : bool) := if inside then 8192 else 8184.
Definition half_data a := if a =? 8192 then 37 else if a =? 8200 then 95 else 0.
Definition half_memory := mkMem half_data [mkRegion (global_id 8192) 8208 Heap Live] (fun _ => CNone).
Definition half_pointer a := WPtr (mkPtr a (Obj (global_id 8192))).
Definition half_input inside := [(TAtom "p",half_pointer (back_address inside))].
Definition half_initial inside :=
  Semantics.mkFrame read_back (half_input inside) [] None (Enter (TAtom "entry") None).
Definition half_start inside := mkConfig (half_initial inside) [] half_memory 1.
Definition half_env inside :=
  let old := half_pointer (back_address inside + 8) in
  put (TAtom "v") (WInt (if inside then 95 else 37))
    (put (TAtom "q") old (put (TAtom "x") old (half_input inside))).
Definition half_rest :=
  [aligned_test (TAtom "p") (TAtom "r") (TAtom "q") (Some Lower) 8 Read 8;
   Let (TAtom "y") L (RawLoad LdL 0) [Tmp (TAtom "r")]].
Definition half_pending inside :=
  at_code (mkConfig (half_initial inside) [] half_memory 0) (TAtom "entry") half_rest
    (JRet (Tmp (TAtom "y"))) (half_env inside) half_memory.

Lemma half_memory_ready : InterpRuntime.ready 16384 half_memory.
Proof.
  split; [unfold InterpRuntime.address_end; lia|]. split.
  - intros base r Region. cbn [half_memory m_regions object_region r_id] in Region.
    destruct (oid_eqb (global_id 8192) base) eqn:B; [|discriminate].
    apply oid_eqb_eq in B; subst base. injection Region as <-. cbn [r_end r_life addr global_id]. split; [lia|].
    split; [lia|discriminate].
  - intros a Above. cbn [m_bytes m_aux half_memory]. unfold half_data.
    destruct (a =? 8192) eqn:B; [apply Z.eqb_eq in B; lia|].
    destruct (a =? 8200) eqn:C; [apply Z.eqb_eq in C; lia|]. now split.
Qed.

Lemma back_reached inside :
  mreachable half_ge (half_start inside,16384) (half_pending inside,16384).
Proof.
  destruct inside.
  all: do 3 (eapply rt_trans; [eapply rt_step, mstep_next; reflexivity|]).
  all: apply rt_step, mstep_next; vm_compute; reflexivity.
Qed.

(** ## Running the selected lines

    The machine starts with the argument in R10 and its lower
    bound in the root at offset forty. The first load leaves
    these intact and puts the word it read in R11. *)

Definition half_bytes a :=
  if (a =? 4057) || (a =? 8177) then 32 else if a =? 8176 then 16 else half_data a.
Definition half_map a :=
  ((4032 <=? a) && (a <? 4096)) || ((8176 <=? a) && (a <? 8208)).
Definition half_state inside :=
  mkMachine (fun r => match r with RBP => 4096 | R10 => back_address inside | _ => 0 end)
    (fun _ => false) half_bytes half_map.

Local Definition after_first inside u :=
  bytes u = half_bytes /\ mapped u = half_map /\ regs u RBP = 4096 /\
  regs u R10 = back_address inside /\ regs u R11 = (if inside then 95 else 37).

Local Lemma first_runs inside hs :
  exists u, run_flow no_helpers hs next_lines (half_state inside) = Some (None,u,[]) /\
    after_first inside u.
Proof.
  assert (Result : match run_flow no_helpers hs next_lines (half_state inside) with
    | Some (None,u,[]) => after_first inside u
    | _ => False end) by (destruct inside; vm_compute; repeat split).
  destruct (run_flow _ _ _ _) as [[[[] u] [|x more]]|]; try contradiction. now exists u.
Qed.

Local Lemma back_inputs inside u rc :
  after_first inside u -> back_layout rc ->
  let cx := rc_cx rc in
  let a := back_address inside in
  frame_encodable cx /\ frame_placed cx u /\ allocated_pointer rc u (TAtom "p") a 8192 /\
  heap_operand cx u half_memory a 8 8192 (Obj (global_id 8192)) None.
Proof.
  intros [Bytes [Map [Frame [Address _]]]] [Size [P [Root _]]] cx a. unfold cx.
  split; [unfold frame_encodable; lia|]. split.
  - unfold frame_placed. rewrite Size, Frame. split; [change (64 <= 4096 < 2 ^ 64); lia|].
    intros x Range. rewrite Map. unfold half_map. apply orb_true_iff. left.
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
  - split.
    + split.
      * exists (PmReg HR10). split; [exact P|]. cbn [read_home home_register].
        unfold get_reg. rewrite Address. now destruct inside.
      * exists 40. split; [exact Root|]. unfold slot_address. now rewrite Frame, Bytes.
    + apply (ObjectOperand _ _ _ _ _ (global_id 8192) (mkRegion (global_id 8192) 8208 Heap Live) false).
      * eapply header_reloaded with (s := half_state inside);
          [exact Bytes|exact Map|reflexivity|].
        constructor; try reflexivity; try discriminate; cbn [addr global_id] in *; lia.
      * reflexivity.
      * split; [right; cbn [addr global_id] in *; lia|]. intros x Range. cbn [r_end addr global_id] in Range. split.
        -- rewrite Map. unfold half_map. apply orb_true_iff. right.
           rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
        -- rewrite Bytes. split.
           ++ unfold half_bytes.
              destruct (x =? 4057) eqn:B; [apply Z.eqb_eq in B; lia|].
              destruct (x =? 8177) eqn:C; [apply Z.eqb_eq in C; lia|].
              destruct (x =? 8176) eqn:D; [apply Z.eqb_eq in D; lia|reflexivity].
           ++ cbn [m_bytes half_memory]. unfold half_data.
              destruct (x =? 8192), (x =? 8200); lia.
      * exact I.
Qed.

Definition back_result (inside : bool) :=
  if inside then
    Next (at_code (half_pending true) (TAtom "entry") [] (JRet (Tmp (TAtom "y")))
      (put (TAtom "y") (WInt 37) (put (TAtom "r") (half_pointer 8192) (half_env true)))
      half_memory)
  else Done (Trap OutOfBounds).

Definition back_target (inside : bool) := if inside then None else Some half_failure.

Local Opaque lower_function function_code_allocated.

(** The two runs reach the same compiled instruction. We ask
    the general load theorem for the check evidence and for
    the lines at that instruction. *)
Local Lemma second_runs inside hs u :
  after_first inside u ->
  two_steps half_ge (half_pending inside) = back_result inside /\
  exists t, run_flow no_helpers hs back_lines u = Some (back_target inside,t,[]) /\
    bytes t = half_bytes /\ mapped t = half_map /\
    get_reg S64 R10 t = (if inside then 37 else 8184) /\
    get_reg S64 R11 t = (if inside then 95 else 37).
Proof.
  intro First.
  assert (Half : Some Syntax.Lower <> None) by (intro H; discriminate H).
  destruct (proj2 (proj2 read_back_compiled)) as [start [finish Emit]].
  unfold allocated_function in Emit. cbv zeta in Emit. fold half_module half_symbols in Emit.
  destruct (lower_function half_symbols read_back) as [pl|] eqn:Lower; [|discriminate Emit].
  pose proof (reached_integer_load half_module [] read_back
    [half_pointer (back_address inside)] (half_initial inside) half_memory 1 16384
    (half_pending inside) 16384 (TAtom "entry") [] (JRet (Tmp (TAtom "y")))
    (TAtom "p") (TAtom "r") (TAtom "q") (Some Syntax.Lower) 8 Read 8 (TAtom "y") LdL L S64
    half_symbols pl (start ++ next_lines ++ back_lines ++ finish)
    (proj1 read_back_compiled) (or_introl eq_refl) eq_refl
    half_memory_ready (back_reached inside) eq_refl eq_refl eq_refl
    (or_introl Half) Lower Emit) as Site.
  destruct Site as (b & _ & Label & pb & ei & rc & pre & post & _ & _ & _ & _ &
      Choice & Context & _ & _ & Execute).
  destruct (separate_choice _ _ (TAtom "p") (Some Syntax.Lower) 8 Read 8
    (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "p")))) ei
    eq_refl (or_introl Half) Choice) as [i ->].
  pose proof (read_back_layout pl rc Lower Context) as Layout.
  destruct (back_inputs inside u rc First Layout) as [Enc [Frame [Ptr DataObj]]].
  destruct Layout as [_ [_ [_ [Dest [Fail [_ Lines]]]]]].
  cbv zeta in Execute. cbn [aligned_check] in Execute. fold (back_choice i) in Execute.
  rewrite Label, (Lines i), Fail in Execute.
  specialize (Execute no_helpers hs u (back_address inside) 8192 (Obj (global_id 8192)) (fun _ => False)
    (PmReg HR10) eq_refl Enc Frame Ptr DataObj
    (fun _ => conj (fun _ _ H _ => False_rect _ H) Dest)).
  destruct First as [Data [Map [_ [Addr Old]]]]. destruct inside.
  - destruct Execute as [IR [t [trace [Run [-> [Home [Mapped _]]]]]]].
    destruct Home as [_ Value Bytes _ Keep].
    split; [exact IR|]. exists t. split; [exact Run|]. split; [exact (eq_trans Bytes Data)|].
    split; [exact (eq_trans Mapped Map)|]. split; [exact Value|].
    unfold get_reg. change (wrap S64 (regs t (home_register HR11)) = 95).
    rewrite Keep by (intro H; discriminate H). cbn [home_register]. rewrite Old. reflexivity.
  - destruct Execute as [IR [t [Run [Bytes [Mapped Keep]]]]].
    split; [exact IR|]. exists t. split; [exact Run|].
    split; [exact (eq_trans Bytes Data)|]. split; [exact (eq_trans Mapped Map)|].
    split; unfold get_reg; rewrite Keep by (intro H; discriminate H).
    + rewrite Addr. reflexivity.
    + rewrite Old. reflexivity.
Qed.

(** In bounds, the second load reads 37. Below the object, the
    first load still reads 37 but the second check branches to
    the failure label with the original address in R10. Neither
    execution changes memory. *)
Example read_back_result inside hs :
  let body := next_lines ++ back_lines in
  (exists pre post, allocated_function read_back = Some (pre ++ body ++ post)) /\
  mreachable half_ge (half_start inside,16384) (half_pending inside,16384) /\
  two_steps half_ge (half_pending inside) = back_result inside /\
  exists t, run_flow no_helpers hs body (half_state inside) = Some (back_target inside,t,[]) /\
    bytes t = half_bytes /\ mapped t = half_map /\
    get_reg S64 R10 t = (if inside then 37 else 8184) /\
    get_reg S64 R11 t = (if inside then 95 else 37).
Proof.
  intro body. split.
  - destruct (proj2 (proj2 read_back_compiled)) as [start [finish Emit]].
    exists start,finish. unfold body. now rewrite <- app_assoc.
  - split; [exact (back_reached inside)|].
    destruct (first_runs inside hs) as [u [First State]].
    destruct (second_runs inside (advance hs next_lines) u State)
      as [IR [t [Second Out]]].
    split; [exact IR|]. exists t. split; [|exact Out].
    exact (flow_continue _ _ _ _ _ _ _ _ _ _ First Second).
Qed.
