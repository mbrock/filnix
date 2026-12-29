(** The register convention uses the same result channel for both
    integer widths. We recover the width from the original call by
    counting the instructions that precede it in the [[block]]. *)

From Stdlib Require Import String List Bool Arith ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics.
From Backend Require Import Asm Plan Layout Fuse Regs SelectLayout SelectWindows SelectAccessSource
  EmitInst Emit Amd64File Amd64ProcedureLoop SelectMoves SelectPacket SelectCall SelectResult SelectReservation SelectOutgoing SelectTransmit
  Amd64LoopGuard Amd64Survives Amd64AuditCompiler Amd64Compiled Located SelectDriver SelectInv SelectRoutes SelectImportLane.
Import ListNotations.
From Backend Require SelectMixedCaller SelectMixedSend.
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

(** Both local and imported calls resume at the exact source suffix.
    The caller must finish the result moves before this next cut. *)
Lemma call_successor os md x n eb b pre g post off op :
  let rest := flat_map source post ++ residual b (pre ++ g :: post) in
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) -> action x = Instruction n eb off op ->
  nth_error (fn_blocks (fn x)) n = Some b -> nth_error (allocated_blocks (lowered x)) n = Some eb ->
  aligned (lowered x) b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [op] -> real_head rest -> ordinary_cut os md (finish os x) /\
  forall l, lf_fn (lc_frame l) = fn x -> lf_at (lc_frame l) = Exec (b_label b) rest (b_jump b) ->
    exists y, site os md y l (finish os x).
Proof.
  intros rest X Listed Act B E Aligned Prefix Pick Head.
  assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by now rewrite <- app_assoc.
  destruct (suffix_site os md x X Listed n b eb (pre ++ [g]) post B E Next)
    as (Cut & locs & tail & Tail & Empty & Site).
  rewrite <- app_assoc in Tail. change (rest = locs ++ tail) in Tail. rewrite Tail in Head.
  apply no_prefix in Head; [subst locs|exact Empty]. cbn [app] in Tail. subst tail.
  assert (End : S (length (before_block os (index x) (fn x) (lowered x) (context x) n)) +
    length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))) = finish os x).
  { unfold finish,start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
    cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
  now rewrite End in Cut,Site.
Qed.

(** When the callee returns, the caller tests the exception flag
    and copies the result from its return registers. The IR waits at the next instruction. *)
Lemma call_window os md x n eb b pre g post off op d invoke extra st locals cs pop :
  let pc := start os x in let resume := pc + length invoke in
  let last := resume + length (release pop ++ rfast_result (context x) Registers (channels_of d)) in
  let rest := flat_map source post ++ residual b (pre ++ g :: post) in
  let lf := mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)) in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  listing os (index x) (fn x) (lowered x) (context x) -> action x = Instruction n eb off op ->
  nth_error (fn_blocks (fn x)) n = Some b -> nth_error (allocated_blocks (lowered x)) n = Some eb ->
  aligned (lowered x) b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [op] -> real_head rest ->
  emitted x = invoke ++ (release pop ++ rfast_result (context x) Registers (channels_of d)) ++ extra ->
  (extra = [] \/ exists name tail, extra = ins0 "jmp" [sym name] :: tail /\
    label_pc (output_lines os) name = Some (last + length extra)) ->
  In resume (resumes os md x) -> (forall j, In j (resumes os md x) -> j = resume \/ last < j) ->
  placed_at (output_lines os) pc (emitted x) ->
  placed_at (output_lines os) pc invoke /\ (forall j, pc < j < resume -> cuts os md j = false) /\
  resume_suffix md os resume /\ channel_window md os lf cs (context x) (channels_of d) pop resume /\
  forall m fuel, site os md x (mkLConfig lf cs m fuel) resume.
Proof.
  intros pc resume last rest lf Built X Listed Act B E Aligned Prefix Pick Head Code Exit Return Returns Here.
  pose proof Aligned as (Name & _ & _ & Ops & _). rewrite flat_map_app,Prefix in Ops.
  cbn [flat_map] in Ops. rewrite Pick in Ops. cbn [app] in Ops.
  assert (Bound : off < length (eb_insts eb)).
  { pose proof (f_equal (@length _) Ops) as Size. rewrite length_app,length_firstn in Size. cbn [length] in Size. lia. }
  assert (Len : length (flat_map chosen pre) = off) by (rewrite Prefix,length_firstn; lia).
  assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by now rewrite <- app_assoc.
  destruct (call_successor os md x n eb b pre g post off op X Listed Act B E Aligned Prefix Pick Head) as [Cut Site].
  set (result := release pop ++ rfast_result (context x) Registers (channels_of d)) in *.
  assert (End : finish os x = last + length extra) by (unfold finish,last,resume,pc; rewrite Code,!length_app; lia).
  rewrite End in Cut,Site. rewrite Code in Here. destruct (placed_split _ _ _ _ Here) as [Before Both].
  destruct (placed_split _ _ _ _ Both) as [After Extra].
  assert (Positive : 0 < length result) by (destruct d as [[]| | ]; unfold result,rfast_result; rewrite length_app; cbn [channels_of result_slots channel pointer_channel app length]; lia).
  assert (Inside : forall j, pc < j < last + length extra -> j <= last -> j <> resume -> cuts os md j = false).
  { intros j Range Early Diff. destruct (cuts os md j) eqn:Test; [|reflexivity].
    apply existsb_exists in Test as (y & Y & Test). apply existsb_exists in Test as (k & At & Eq).
    apply Nat.eqb_eq in Eq. subst k. assert (InY : start os y <= j <= finish os y).
    { destruct At as [<-|R]; [unfold finish; lia|pose proof (resume_bound os md _ _ R); lia]. }
    pose proof (file_apart os md x y Built X Y) as Apart.
    destruct Apart as [<-|Apart].
    - destruct At as [Eq|R]; [unfold pc in *; lia|specialize (Returns _ R); lia].
    - unfold finish in Apart,InY. rewrite Code,!length_app in Apart. unfold last,resume,pc in *. lia. }
  unfold last in *.
  split; [exact Before|]. split; [intros; apply Inside; lia|]. split.
  - exists x. rewrite Code,!length_app. unfold resume,pc. split; [exact X|]. split; [exact Return|lia].
  - split.
    + split; [exact After|]. split.
      * intros j Range. change (resume < j < resume + length result) in Range. apply Inside; lia.
      * destruct Exit as [->|(name & tail & Eq & Target)].
        -- rewrite Nat.add_0_r in Cut,Site. left. split; [exact Cut|]. intros; apply Site; reflexivity.
        -- right. exists name,(resume + length result + length extra). split.
           ++ specialize (Extra 0 _ ltac:(rewrite Eq; reflexivity)). rewrite Nat.add_0_r in Extra. exact Extra.
           ++ split; [|split; [exact Target|]].
              { change (cuts os md (resume + length result) = false). apply Inside; subst extra; cbn [length]; lia. }
              split; [exact Cut|]. intros; apply Site; reflexivity.
    + intros m fuel. split; [exact X|]. split; [reflexivity|]. split; [exact Listed|].
      unfold matches. rewrite Act. right. split; [exact Return|].
      exists b,(pre ++ [g]),post. split; [exact B|]. split; [exact E|]. split; [exact Next|].
      rewrite flat_map_app. cbn [flat_map]. rewrite Pick,app_nil_r.
      rewrite <- Prefix in Ops. rewrite Ops. replace (S off) with (length (flat_map chosen pre ++ [op])) by (rewrite length_app,Len; cbn; lia).
      change (flat_map chosen pre ++ op :: flat_map chosen post) with (flat_map chosen pre ++ [op] ++ flat_map chosen post).
      rewrite app_assoc,firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag. cbn [firstn skipn app].
      rewrite app_nil_r,<- app_assoc. repeat split; reflexivity.
Qed.

(** Preparing arguments cannot introduce another return address.
    This holds for stack stores as well as register loads. *)
Lemma load_free rc code src r :
  Forall (fun line => uninterrupted (outside_code code) line = true) (rword_reg_load rc src r).
Proof.
  destruct src; unfold rword_reg_load,rload,rlower_load,lower_load,slot_load,with_slot,load_const_reg;
    repeat match goal with
    | |- context [match ?v with _ => _ end] => destruct v
    | |- context [if ?v then _ else _] => destruct v
    end; repeat constructor.
Qed.

Lemma mixed_free rc ws code :
  Forall (fun line => uninterrupted (outside_code code) line = true) (SelectMixedCaller.setup rc ws).
Proof.
  unfold SelectMixedCaller.setup. rewrite !Forall_app. split; [unfold reserve; destruct (_ >? _)%Z; repeat constructor|].
  generalize (SelectMixedWire.locations ws),0%Z. induction ws as [|[k src] ws IH]; intros [|loc ls] j; try (split; constructor).
  destruct (IH ls (j+1)%Z) as [Stack Reg]. cbn [SelectMixedSend.emit_args]. rewrite !Forall_app.
  split; split; try assumption; destruct loc; cbn [SelectMixedSend.stack_lines SelectMixedSend.register_lines SelectMixedSend.load].
  all: try apply Forall_nil; try apply load_free.
  all: apply Forall_app; split; [apply load_free|destruct k; repeat constructor].
Qed.

Lemma setup_free rc private ws code :
  Forall (fun line => uninterrupted (outside_code code) line = true) (setup_lines rc private ws).
Proof.
  pose proof (load_free rc code) as One.
  assert (Regs : forall words rs, Forall (fun line => uninterrupted (outside_code code) line = true) (loads rc words rs)).
  { induction words as [|[k src] words IH]; intros [|r rs]; try constructor.
    cbn [loads]. apply Forall_app. auto. }
  unfold setup_lines. rewrite !Forall_app. split; [unfold reserve; destruct (_ >? _)%Z; repeat constructor|].
  split; [|auto]. generalize (Z.of_nat (holes private)).
  induction (skipn (holes private) (skipn 4 ws)) as [|[k src] words IH]; intro i; [constructor|].
  cbn [stack_lines]. apply Forall_app. split; [apply One|now constructor].
Qed.

(** The caller releases its argument space and saves the result
    without making another call, even when both words go to the stack. *)
Lemma result_free os md rc d pop :
  forallb (fun l => negb (plan_call os md l)) (release pop ++ rfast_result rc Registers (channels_of d)) = true.
Proof.
  rewrite forallb_app,andb_true_iff. split; [unfold release; destruct (pop >? 0)%Z; reflexivity|].
  destruct d as [[[d|]|d]|[] d|x y]; unfold rfast_result; cbn [channels_of result_slots channel pointer_channel rreg_slot_stores_acc rstore_key];
    unfold slot_store,with_slot; repeat match goal with
    | |- context [nm_find ?n ?m] => destruct (nm_find n m)
    | |- context [slot ?c ?k] => destruct (slot c k)
    end; reflexivity.
Qed.

(** A private call omits the instruction that clears the closure
    register. In either case only the call creates a resume point. *)
Lemma scalar_resume os md x rc private target dst d off ws prefix :
  let invoke := prefix ++ direct_lines rc private [] target in
  let resume := SelectCall.continuation private (start os x + length prefix) in
  Forall (fun line => uninterrupted (outside_code (output_lines os)) line = true) prefix ->
  slot (rc_cx rc) KThread = Some off ->
  label_pc (output_lines os) target = Some dst ->
  emitted x = invoke ++ release (reservation ws) ++ rfast_result rc Registers (channels_of d) ->
  resume = start os x + length invoke /\ resumes os md x =
    if entry_at os md dst || variadic_thunk md (ins0 "call" [sym target]) then [resume] else [].
Proof.
  intros invoke resume No Slot Label Code.
  assert (Call : plan_call os md (ins0 "call" [sym target]) =
    (entry_at os md dst || variadic_thunk md (ins0 "call" [sym target]))%bool).
  { unfold plan_call. change (local_call _ _) with (label_pc (output_lines os) target). now rewrite Label. }
  assert (Lines : invoke = prefix ++ ins "mov" "q" [Layout.mem (-off)%Z "rbp";reg "rdi"] ::
    (if private then [ins0 "call" [sym target]] else [ins "xor" "l" [reg "esi";reg "esi"];ins0 "call" [sym target]])).
  { unfold invoke,direct_lines.
    destruct private; unfold rprivate_call,rfast_call; cbn [typed_locations map bank_locations];
      unfold entry_call,slot_load,with_slot; rewrite Slot; reflexivity. }
  assert (Skip : forall ls, Forall (fun line => uninterrupted (outside_code (output_lines os)) line = true) ls -> forall pc tail,
    numbered (fun i line => if plan_call os md line then [S i] else []) pc (ls ++ tail) =
    numbered (fun i line => if plan_call os md line then [S i] else []) (pc + length ls) tail).
  { intros ls Free. induction Free; intros pc tail; [now rewrite Nat.add_0_r|].
    cbn [numbered app length]. rewrite (uninterrupted_line _ md _ H),Nat.add_succ_r. apply IHFree. }
  unfold resumes,resume. rewrite Code,Lines,length_app,<- app_assoc,Skip by exact No.
  pose proof (result_free os md rc d (reservation ws)) as Free.
  remember (release (reservation ws) ++ rfast_result rc Registers (channels_of d)) as tail in Free |- *.
  assert (NoMore : forall pc, numbered (fun i line => if plan_call os md line then [S i] else []) pc tail = []).
  { clear -Free. induction tail as [|l tail IH]; intro pc; [reflexivity|].
    cbn [forallb] in Free. apply andb_true_iff in Free as [Quiet Rest]. apply negb_true_iff in Quiet.
    cbn [numbered]. rewrite Quiet. now apply IH. }
  destruct private; split; try (cbn [length SelectCall.continuation]; lia); cbn [numbered app];
    rewrite Call,NoMore; now destruct (entry_at os md dst || variadic_thunk md (ins0 "call" [sym target]))%bool.
Qed.
