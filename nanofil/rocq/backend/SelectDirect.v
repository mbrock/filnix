(** The register convention uses the same result channel for both
    integer widths. We recover the width from the original call by
    counting the instructions that precede it in the [[block]]. *)

From Stdlib Require Import String List Bool Arith ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics.
From Backend Require Import Asm Plan Layout Fuse Regs SelectLayout SelectWindows SelectAccessSource
  EmitInst Emit Amd64File Amd64ProcedureLoop SelectMoves SelectCall
  Amd64LoopGuard Amd64Survives Amd64AuditCompiler Amd64Compiled Located SelectDriver SelectInv SelectRoutes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** Source locations emit no code. The count ignores them, but the
    suspended caller keeps the exact suffix that follows the call. *)
Fixpoint seek n (xs : list inst) := match xs with
  | [] => []
  | Loc _ _ :: tail => seek n tail
  | i :: tail => match n with O => i :: tail | S k => seek k tail end
  end.

Lemma seek_app pre xs : seek (length (filter unlocated pre)) (pre ++ xs) = seek 0 xs.
Proof.
  induction pre as [|i pre IH]; [reflexivity|]. destruct i; exact IH.
Qed.

Definition call_suffix b eb off := seek (preceding (firstn off (eb_insts eb))) (b_insts b).

Lemma call_source pl b eb pre g post off op :
  aligned pl b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [op] -> source_count op = 1 ->
  exists lead i trail, source g = lead ++ i :: trail /\ prepared_insts lead = [] /\
    prepared_insts trail = [] /\ call_suffix b eb off =
      i :: trail ++ flat_map source post ++ residual b (pre ++ g :: post).
Proof.
  intros (_ & _ & Body & _ & _ & _ & Groups) Prefix Pick Count.
  apply Forall_app in Groups as [Earlier Groups]. pose proof (Forall_inv Groups) as Cover.
  unfold interval in Cover. rewrite Pick in Cover. inversion Cover as [|xs y rest ys C Tail Eq]; subst.
  inversion Tail; subst. rewrite app_nil_r in Eq.
  destruct (split_locations (source g)) as (lead & xs' & Src & Skip & Head).
  rewrite Src in Eq. unfold prepared_insts in Eq,Skip. rewrite flat_map_app,Skip in Eq.
  pose proof (selected_length _ _ C) as Size. rewrite Count,Eq in Size.
  destruct xs' as [|i trail]; [discriminate|].
  assert (Step : prepared_insts (i::trail) = prepared_check i :: prepared_insts trail)
    by (destruct i; try contradiction; reflexivity).
  change (length (prepared_insts (i::trail)) = 1) in Size. rewrite Step in Size.
  exists lead,i,trail. split; [exact Src|]. split; [exact Skip|]. split.
  - apply length_zero_iff_nil. now injection Size.
  - unfold call_suffix. rewrite <- Prefix,(preceding_length _ Earlier),Body,flat_map_app,<- app_assoc,seek_app.
    cbn [flat_map]. rewrite Src, <- !app_assoc.
    assert (Zero : length (filter unlocated lead) = 0) by (rewrite source_length; unfold prepared_insts; now rewrite Skip).
    rewrite <- Zero,seek_app. destruct i; try contradiction; reflexivity.
Qed.

Lemma no_prefix locs rest : real_head (locs ++ rest) -> prepared_insts locs = [] -> locs = [].
Proof. destruct locs as [|i locs]; [reflexivity|]. destruct i; simpl; tauto || discriminate. Qed.

(** When the callee returns, the caller tests the exception flag
    and copies any result from RDX. The IR waits at the next instruction. *)
Lemma call_window os md x n eb b pre g post off op d invoke st locals cs :
  let pc := start os x in let resume := pc + length invoke in
  let rest := flat_map source post ++ residual b (pre ++ g :: post) in
  let lf := mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)) in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  listing os (index x) (fn x) (lowered x) (context x) -> action x = Instruction n eb off op ->
  nth_error (fn_blocks (fn x)) n = Some b -> nth_error (allocated_blocks (lowered x)) n = Some eb ->
  aligned (lowered x) b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [op] -> real_head rest ->
  emitted x = invoke ++ rfast_result (context x) Registers (channel d) ->
  resumes os md x = [resume] -> placed_at (output_lines os) pc (emitted x) ->
  placed_at (output_lines os) pc invoke /\ (forall j, pc < j < resume -> cuts os md j = false) /\
  resume_suffix md os resume /\ result_window md os lf cs (context x) d resume /\
  forall m fuel, site os md x (mkLConfig lf cs m fuel) resume.
Proof.
  intros pc resume rest lf Built X Listed Act B E Aligned Prefix Pick Head Code Returns Here.
  pose proof Aligned as (Name & _ & _ & Ops & _). rewrite flat_map_app,Prefix in Ops.
  cbn [flat_map] in Ops. rewrite Pick in Ops. cbn [app] in Ops.
  assert (Bound : off < length (eb_insts eb)).
  { pose proof (f_equal (@length _) Ops) as Size. rewrite length_app,length_firstn in Size. cbn [length] in Size. lia. }
  assert (Len : length (flat_map chosen pre) = off) by (rewrite Prefix,length_firstn; lia).
  assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by now rewrite <- app_assoc.
  destruct (suffix_site os md x X Listed n b eb (pre ++ [g]) post B E Next)
    as (Cut & locs & tail & Tail & Empty & Site).
  rewrite <- app_assoc in Tail. change (rest = locs ++ tail) in Tail. rewrite Tail in Head.
  apply no_prefix in Head; [subst locs|exact Empty]. cbn [app] in Tail. subst tail.
  set (result := rfast_result (context x) Registers (channel d)) in *.
  assert (End : S (length (before_block os (index x) (fn x) (lowered x) (context x) n)) +
    length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))) = resume + length result).
  { unfold resume,pc,start. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
    cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r.
    unfold emitted in Code. rewrite Act in Code. rewrite Code,length_app. lia. }
  rewrite End in Cut,Site. rewrite Code in Here. destruct (placed_split _ _ _ _ Here) as [Before After].
  assert (Positive : 0 < length result) by (unfold result,rfast_result,channel; cbn [app length]; lia).
  assert (Inside : forall j, pc < j < resume + length result -> j <> resume -> cuts os md j = false).
  { intros j Range Diff. destruct (cuts os md j) eqn:Test; [|reflexivity].
    apply existsb_exists in Test as (y & Y & Test). apply existsb_exists in Test as (k & At & Eq).
    apply Nat.eqb_eq in Eq. subst k. assert (InY : start os y <= j <= finish os y).
    { destruct At as [<-|R]; [unfold finish; lia|pose proof (resume_bound os md _ _ R); lia]. }
    pose proof (file_apart os md x y Built X Y) as Apart.
    destruct Apart as [<-|Apart].
    - rewrite Returns in At. destruct At as [Eq|[Eq|[]]]; unfold pc in *; lia.
    - unfold finish in Apart,InY. rewrite Code,length_app in Apart. unfold resume,pc in *. lia. }
  split; [exact Before|]. split; [intros; apply Inside; lia|]. split.
  - exists x. rewrite Returns,Code,length_app. unfold resume,pc. split; [exact X|]. split; [now left|lia].
  - split.
    + split; [exact After|]. split.
      * intros j Range. change (resume < j < resume + length result) in Range. apply Inside; lia.
      * split; [exact Cut|]. intros; apply Site; reflexivity.
    + intros m fuel. split; [exact X|]. split; [reflexivity|]. split; [exact Listed|].
      unfold matches. rewrite Act. right. split; [rewrite Returns; now left|].
      exists b,(pre ++ [g]),post. split; [exact B|]. split; [exact E|]. split; [exact Next|].
      rewrite flat_map_app. cbn [flat_map]. rewrite Pick,app_nil_r.
      rewrite <- Prefix in Ops. rewrite Ops. replace (S off) with (length (flat_map chosen pre ++ [op])) by (rewrite length_app,Len; cbn; lia).
      change (flat_map chosen pre ++ op :: flat_map chosen post) with (flat_map chosen pre ++ [op] ++ flat_map chosen post).
      rewrite app_assoc,firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag. cbn [firstn skipn app].
      rewrite app_nil_r,<- app_assoc. repeat split; reflexivity.
Qed.

(** A private call omits the instruction that clears the closure
    register. In either case only the call creates a resume point. *)
Lemma scalar_resume os md x rc private target dst d off args xs s u e v :
  let invoke := direct_lines rc private (Abi.fast_args args) target in
  let resume := SelectCall.continuation private (start os x + length (Abi.fast_args args)) in
  sent rc s u e args xs v -> slot (rc_cx rc) KThread = Some off ->
  (match d with Some n => exists r, nm_find n (rc_reg rc) = Some r | None => True end) ->
  label_pc (output_lines os) target = Some dst ->
  entry_at os md dst = true -> emitted x = invoke ++ rfast_result rc Registers (channel d) ->
  resume = start os x + length invoke /\ resumes os md x = [resume].
Proof.
  intros invoke resume Sent Slot Dest Label Entry Code.
  assert (Call : plan_call os md (ins0 "call" [sym target]) = true).
  { unfold plan_call. change (local_call _ _) with (label_pc (output_lines os) target). now rewrite Label. }
  destruct Sent as [|half src val Input|src val lw cap Input Value].
  { assert (Lines : invoke = ins "mov" "q" [Layout.mem (-off)%Z "rbp";reg "rdi"] ::
      (if private then [ins0 "call" [sym target]] else [ins "xor" "l" [reg "esi";reg "esi"];ins0 "call" [sym target]])).
    { destruct private; unfold invoke,direct_lines,rprivate_call,rfast_call; cbn [Abi.fast_args flat_map typed_locations map bank_locations];
        unfold entry_call,slot_load,with_slot; rewrite Slot; reflexivity. }
    unfold resumes,resume. cbn [Abi.fast_args flat_map length]. rewrite Nat.add_0_r,Code,Lines. unfold rfast_result,channel.
    destruct d; [destruct Dest as [r Dest]; cbn [rreg_slot_stores_acc rstore_key]; rewrite Dest|];
      destruct private; split; try (cbn [length SelectCall.continuation]; lia); cbn [numbered app]; rewrite Call; reflexivity. }
  2: { assert (Loads : exists a b, rload rc src L "d" = [a] /\ rlower_load rc src "rcx" = [b] /\
         plan_call os md a = false /\ plan_call os md b = false).
       { destruct src as [n|z|]; [| |contradiction].
         - destruct Input as [Where (q & Lower & _)]. unfold rlower_load,lower_load,slot_load,with_slot. rewrite Lower.
           cbn [rload class_half]. destruct (nm_find n (rc_reg rc)); [do 2 eexists; repeat split; reflexivity|].
           destruct Where as (k & At & _). unfold with_slot. rewrite At. do 2 eexists; repeat split; reflexivity.
         - cbn [rload class_half]. unfold load_const_reg. repeat match goal with |- context [if ?b then _ else _] => destruct b end;
             do 2 eexists; repeat split; reflexivity. }
       destruct Loads as (a & b & Addr & Low & NoA & NoB).
       assert (Lines : invoke = a :: b :: ins "mov" "q" [Layout.mem (-off)%Z "rbp";reg "rdi"] ::
         (if private then [ins0 "call" [sym target]] else [ins "xor" "l" [reg "esi";reg "esi"];ins0 "call" [sym target]])).
       { unfold invoke. rewrite (pointer_lines rc private src target a b Addr Low).
         destruct private; unfold direct_lines,rprivate_call,rfast_call; cbn [typed_locations map bank_locations];
           unfold entry_call,slot_load,with_slot; rewrite Slot; reflexivity. }
       unfold resumes,resume. replace (start os x + length (Abi.fast_args [Arg P src])) with (S (S (start os x))) by (cbn; lia).
       rewrite Code,Lines. unfold rfast_result,channel.
       destruct d; [destruct Dest as [r Dest]; cbn [rreg_slot_stores_acc rstore_key]; rewrite Dest|];
         destruct private; split; try (cbn [length SelectCall.continuation]; lia); cbn [numbered app]; rewrite NoA,NoB,Call; reflexivity. }
  set (k := if half then W else L) in *.
  assert (Load : exists line, rload rc src k "d" = [line] /\ plan_call os md line = false).
  { unfold rload,k. replace (class_half (if half then W else L)) with (Some half) by (destruct half; reflexivity).
    destruct src as [n|n|]; [| |contradiction].
    - destruct Input as [_ Where]. destruct (nm_find n (rc_reg rc)); [eexists; split; reflexivity|].
      destruct Where as (q & At & _). unfold with_slot. rewrite At. eexists; split; reflexivity.
    - unfold load_const_reg. repeat match goal with |- context [if ?b then _ else _] => destruct b end;
        eexists; split; reflexivity. }
  destruct Load as (line & Move & No).
  assert (Loc : typed_locations [Wf k (SrcVal k src)] Registers = ([LocReg "d"],0%Z,0%Z))
    by (unfold k; destruct half; reflexivity).
  assert (Lines : invoke = line :: ins "mov" "q" [Layout.mem (-off)%Z "rbp";reg "rdi"] ::
    (if private then [ins0 "call" [sym target]] else [ins "xor" "l" [reg "esi";reg "esi"];ins0 "call" [sym target]])).
  { unfold invoke. replace (Abi.fast_args [Arg k src]) with [Wf k (SrcVal k src)] by (unfold k; destruct half; reflexivity).
    destruct private; unfold direct_lines,rfast_call,rprivate_call; rewrite Loc;
      cbn [rtyped_register_args_acc rword_reg_load]; rewrite Move; unfold entry_call,slot_load,with_slot; rewrite Slot; reflexivity. }
  unfold resumes,resume. replace (length (Abi.fast_args [Arg k src])) with 1 by (unfold k; destruct half; reflexivity).
  rewrite Nat.add_1_r,Code,Lines. unfold rfast_result,channel.
  destruct d; [destruct Dest as [r Dest]; cbn [rreg_slot_stores_acc rstore_key]; rewrite Dest|];
    destruct private; split; try (cbn [length SelectCall.continuation]; lia);
    cbn [numbered app]; rewrite No,Call; reflexivity.
Qed.
