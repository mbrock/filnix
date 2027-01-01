(** The processor reads a code address from the function object and
    jumps there. We show that it enters the function the IR calls
    and leaves the caller ready to receive the result. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Steps.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditWorld Amd64AuditCompiler Amd64File
  Amd64StaticUsesLines Amd64LoopGuard Located LocatedAllocation Gimso SelectRep SelectStack SelectEntry SelectCall
  SelectReturn SelectMoves SelectDriver SelectInv SelectLocal SelectFragment SelectFile SelectDirect SelectLiveness
  SelectInvoke SelectPacket SelectFastStep SelectFastCall SelectInstall SelectHomes SelectRouting.
From Backend Require SelectSuspended SelectRuntime SelectRetained SelectResult SelectRoutes ImageLibraryLines.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem fast_invoke {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result)
    (route : routing a) c s u pc f st locals b rest j cs m fuel pl rc d q n base off args xs zs g first bs init dst target
    (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let sy := Abi.module_symbols md in let lo := layout_of md in let outer := call_machine c in let pm := lo_place lo f in
  let res := SelectResult.result_binding rc d in let call := RawCall res (Tmp q) args in
  let l := mkLConfig (mkLFrame f st locals None (Exec b (call::rest) j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in let callers := (lf,mkPending res None)::cs in
  let lines := rfast_call rc Plan.Registers (Abi.fast_args args) None in let resume := (pc + List.length lines)%nat in
  validated md -> SelectRuntime.honest w rt -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> backed c u -> SelectRetained.resident w md c l u ->
  active_frame w md os a c s l u -> fuel < 0 -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  saved_locals md c lf cs ->
  (local_objects f <> [] -> SelectLocalState.live w md c l u /\ SelectLocalState.done_at (lc_frame l)) -> call_home pm rc d -> packed rc s u (view pm st)
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    args xs zs -> (List.length zs <= List.length bank)%nat ->
  lookup q (view pm st) = Some (WPtr (mkPtr base (Fn n))) -> function_check_res ge (mkPtr base (Fn n)) = Some ok ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents s u off = base -> wrap S64 base = base ->
  symbol_address rt (function_object_symbol (name_text n)) = Some (base-16) ->
  accessible S64 base u = true -> line_at a (read_at S64 (bytes u) base) = Some dst ->
  find_fn ge n = Some (Semantics.Defined g) ->
  SelectResult.compatible_result (fn_ret g) (SelectResult.result_type rc d) ->
  map fst (fn_params g) = map arg_class args -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> SelectRuntime.local_target g r = true) ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> depth r + 24 <= limit outer) ->
  (forall entry, packet g xs entry -> loaded (lo_place lo g) (bindings g xs) (init entry)) ->
  label_pc (output_lines os) target = Some dst -> cuts os md dst = true ->
  resume_suffix md os resume -> channel_window md os lf cs rc (SelectResult.result_slots d) 0 resume ->
  (forall m fuel, exists x, site os md x (mkLConfig lf cs m fuel) resume) -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cuts os md i = false) ->
  (forall v, line_at a (SelectRuntime.word_at v (get_reg S64 RSI v)) = Some dst -> stays route indirect_line v) ->
  (forall entry, let next := entry_state g (init entry) first callers m fuel in
    lstep ge lo l next -> backed c entry -> SelectRetained.resident w md c next entry ->
    incoming_frame w md os a c (mkFunctionCall target g xs m entry) callers fuel -> packet g xs entry -> after c next dst entry) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) after c false l pc u.
Proof.
  intros sy lo outer pm res call l lf callers lines resume Valid Honest Plain Reads Env Ready Path Back Roots State Neg
    Member Suffix Plan Ctx Framed Depth Objects Cells Result Given Fits Q Checked Aux Off Word Small Link Map Addr Find Ret Params Blocks
    Fixed PaidTarget Reserve Load Label Cut Resume Window Site Here Inside LocalTarget Exit.
  pose proof State as [(p & r & P & R & Body) _ Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some r) in R. rewrite Ctx in R. injection R as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (call_space _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed Align Depth)
    as (Range & Floor & _ & Push & Apart & NZ & Sep & _).
  destruct (exit_link _ _ _ Area Framed) as (_ & td & Thread & Extent).
  assert (Bound : (resume < List.length (output_lines os))%nat).
  { destruct Window as [At _]. destruct d; specialize (At 0%nat _ eq_refl); rewrite Nat.add_0_r in At;
      apply nth_error_Some; congruence. }
  assert (Len : resume = (pc + List.length zs + 3)%nat).
  { unfold resume,lines. rewrite (fast_lines _ _ _ _ _ _ _ _ _ _ Given Fits Thread Aux),length_app,
      (proj1 (load_shapes _ _ _ _ _ _ _ _ bank [] Given Fits)). cbn [List.length]. lia. }
  assert (Unique : forall x k, In (k,x) (fn_params g) -> In (P,x) (fn_params g) -> k = P).
  { pose proof (find_fn_in _ _ _ Find) as G. rewrite (proj1 Env) in G.
    intros x k A B. apply (LocatedCuts.unique_class _ x k P (valid_function_temps _ _ Valid G));
      unfold function_temps,Abi.body_params; rewrite Fixed; apply in_or_app; left; apply in_map_iff.
    - now exists (k,x).
    - now exists (P,x). }
  set (v := SelectPacket.place bank zs u). set (t := prepare_fast (tls s) base v).
  set (entry := push_address t (address_of a resume)). set (next := entry_state g (init entry) first callers m fuel).
  assert (Lanes : forall r, In r bank -> get_reg S64 (snd r) entry = get_reg S64 (snd r) v)
    by (intros r [<-|[<-|[<-|[<-|[]]]]]; reflexivity).
  assert (Args : packet g xs entry).
  { intros env Eq. eapply packet_pair. eapply received; [exact Given|exact Fits|exact Params|exact Unique|now rewrite Eq]. }
  assert (Size : List.length xs = List.length (fn_params g)).
  { apply (f_equal (@List.length class)) in Params. rewrite !length_map in Params.
    now rewrite (proj1 (packed_size _ _ _ _ _ _ _ _ Given)),Params. }
  assert (Step : lstep ge lo l next).
  { eapply raw_suspend with (g:=g) (xs:=xs)
      (fr:=Semantics.mkFrame g (bindings g xs) (map (fun xs => (fst xs,None)) (local_objects g)) None
        (Enter (b_label first) None)); [exact Q|exact Checked| |exact Find|exact (packet_conversion _ _ _ _ _ _ _ _ _ _ Given Params Ret)|
          exact (packet_frame_at _ _ _ _ Size Blocks Fixed)|exact (Load entry Args)].
    eapply sent_values. do 2 eexists. split; [exact Given|now split]. }
  destruct (placed u bank zs (incl_refl _)) as (Bytes & Mapped & Regs). fold v in Bytes,Mapped,Regs.
  assert (Stack : stack v = stack u) by (apply Regs; cbn; intuition discriminate).
  assert (Base : get_reg S64 RBP v = get_reg S64 RBP u) by (apply Regs; cbn; intuition discriminate).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
  pose proof (private_bounds md f pl rc s u Valid Member Plan Ctx Framed Area) as Bounds.
  destruct (push_frame md outer cs s u ls lf (mkPending res None) pl rc t (address_of a resume) Chain Plan Ctx Body Range Stack
    ltac:(change (get_reg S64 RDI (set_reg S64 RDI (tls s) v) = tls s); rewrite get_set_reg_same by easy; apply wrap_wrap)
    Bytes Base ltac:(intros r CS; destruct r; apply Regs; cbn; intuition discriminate) ltac:(lia) Limit
    ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds) ltac:(auto)) as [Saved Child]. rewrite Framed in Child.
  assert (SP : wrap S64 (stack entry + 8) = get_reg S64 RBP entry - depth rc).
  { destruct Frame as (BP & SP & _). unfold entry. rewrite pushed_stack by (change (8 <= stack v); lia).
    change (wrap S64 (stack v - 8 + 8) = get_reg S64 RBP v - depth rc).
    replace (stack v - 8 + 8) with (stack v) by lia. rewrite wrap_small by apply get_reg_range. now rewrite Stack,Base,BP,SP. }
  set (moves := fast_moves rc args td off).
  set (at_call := (pc + List.length moves)%nat).
  assert (Parts : lines = moves ++ [indirect_line]).
  { unfold lines,moves,fast_moves. rewrite (fast_lines _ _ _ _ _ _ _ _ _ _ Given Fits Thread Aux),<- app_assoc. reflexivity. }
  rewrite Parts in Here. destruct (SelectRoutes.placed_split _ _ _ _ Here) as [Setup Call]. fold at_call in Call.
  assert (Lookup : line_at a (caller_pc entry) = Some resume).
  { unfold entry. rewrite saved_address by exact Bound.
    assert (End : resume = S at_call) by (unfold resume,at_call; rewrite Parts,length_app; cbn; lia).
    rewrite End in Bound |- *. pose proof (Call 0%nat indirect_line eq_refl) as At. rewrite Nat.add_0_r in At.
    exact (Amd64File.returns_to _ _ a _ _ _ At Bound). }
  destruct (pushed_call w md os a ge Valid Honest Plain Reads Env c s u f st locals b [] rest j cs m fuel pl rc d call args xs zs
    g first bs init target resume ls entry (Single.raw_call_defs _ _ _) Ready Path Back Roots State Neg eq_refl Member Suffix Plan
    Ctx Framed Depth Objects (fun H => proj1 (Cells H) H) eq_refl Result Given Fits Ret Params Blocks Fixed Unique PaidTarget Reserve Load Resume Window Site Chain Count Saved Child Args
    Lookup SP (ex_intro _ t (conj eq_refl (conj Stack (conj Bytes Mapped)))) Lanes)
    as (Back' & NextRoots & Incoming).
  set (post := fun dest l' t' => dest = Some (Named target) /\ l' = next /\ t' = entry).
  destruct (current_call w md os a c s f cs Cont) as (parent & Eq & Borrow).
  pose proof (fast_packet (result:=result) a parent ge lo post pc l rc u (view pm st)
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    args xs zs td off base target n dst next) as Run. cbn zeta in Run. rewrite <- Eq,<- Len in Run.
  specialize (Run Area Frame Given Fits Thread Extent Aux Off Word Small Label Link Map Addr Bound Range ltac:(lia) Push
    (rt_step _ _ _ _ Step) ltac:(repeat split)).
  assert (SizeMoves : at_call = S (S (pc + List.length zs))).
  { unfold at_call,moves,fast_moves. rewrite length_app,(proj1 (load_shapes _ _ _ _ _ _ _ _ bank [] Given Fits)). cbn. lia. }
  assert (Stay : stays_on route moves).
  { apply ImageLibraryLines.plain. unfold moves,fast_moves. apply ImageLibraryLines.append. split; [|reflexivity].
    clear - rc args. generalize bank. generalize (Abi.fast_args args). induction l as [|[k src] ws IH]; intros [|r rs]; try reflexivity.
    cbn [loads]. apply ImageLibraryLines.append. split; [apply ImageLibraryLines.load_word|apply IH]. }
  assert (Outer : fragment result a c ge lo (fun dest m z => dest = None /\ m = l /\ z = t) moves pc l u /\
    fragment result a c ge lo post [indirect_line] at_call l t).
  { rewrite SizeMoves. destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    split; eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact (proj1 Run)|exact Chain|exact Borrow|exact Local|exact (proj2 Run)]. }
  destruct Outer as [Moves [Permit Go]].
  assert (Interior : cuts os md at_call = false) by (apply Inside; lia).
  assert (Nonempty : moves <> []) by (intro Bad; unfold at_call in SizeMoves; rewrite Bad in SizeMoves; cbn in SizeMoves; lia).
  destruct moves; [contradiction|].
  refine (placed_local route c ge lo (cuts os md) after _ at_call l _ _ _ _ _ Stay
    (rt_refl _ _ _) Setup eq_refl ltac:(intros; apply Inside; lia) Moves).
  intros dest l' t' dst' _ (-> & -> & ->) To. change (dst' = at_call) in To. rewrite To,Interior.
  refine (routed_line route FileCall.owned result ge lo (cuts os md) after c l at_call t _ _ _ _ _ Permit _).
  - specialize (Call O _ eq_refl). now rewrite Nat.add_0_r in Call.
  - apply LocalTarget. unfold t,prepare_fast. rewrite get_set_reg_same,Small by reflexivity.
    change (line_at a (read_at S64 (bytes v) base) = Some dst). now rewrite Bytes.
  - intro h. specialize (Go h). match goal with |- context[file_step _ _ _ ?line _] => change indirect_line with line in Go; destruct (file_step a h at_call line t) as [[[j'|why] z]|]; try exact Go end.
    destruct Go as (m' & Path' & [[_ [Bad _]]|(name & Target & Eq' & -> & ->)]); [discriminate|].
    injection Eq' as ->. change (label_pc (output_lines os) target = Some j') in Target.
    rewrite Label in Target. injection Target as <-. exists next. split; [exact Path'|]. rewrite Cut.
    apply local_leaf. exact (Exit entry Step Back' NextRoots Incoming Args).
Qed.
