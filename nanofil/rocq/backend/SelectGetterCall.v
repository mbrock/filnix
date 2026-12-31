(** A call to a data [[getter]] returns to the middle of the
    instruction that requested the pointer. A cache hit takes no
    locks. A miss can run the collector and publish more objects,
    but both paths must leave the caller ready to store the pair. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold
  Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Located Gimso SelectTerms
  SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall
  SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectFunctionGet SelectGetterForm SelectImportedReturn.
From Backend Require Import SelectRouting SelectInv.
From Backend Require SelectStubGetter.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Lemma getter_member m ro lw i flag (K : oid -> Prop) :
  native_root m ro lw (object_cap i flag) -> K i ->
  object_cap i flag = CNone \/ exists j, object_cap i flag = object_cap j (ro j) /\ K j.
Proof.
  intros Root Keep. right. exists i. split; [|assumption].
  remember (object_cap i flag) as c eqn:E in Root. destruct Root as [|j obj Found]; [destruct flag; discriminate|].
  assert (j = i) by (unfold object_cap in E; destruct flag,(ro j); congruence). now subst j.
Qed.

(** Taking a function's address and calling it by name can both
    require the same lookup. The [[getter]] returns that address in
    two registers. We check the return jump separately at each use. *)
Lemma local_pair {rt code} (a : addresses rt code) c ge lo result post l dst v n b :
  symbol_address rt (function_object_symbol (name_text n)) = Some (b-16) -> wrap S64 b = b ->
  fragment result a c ge lo post [ins0 "ret" []] (S (S dst)) l (set_reg S64 RDX b (set_reg S64 RAX b v)) ->
  fragment result a c ge lo post (getter_lines n) dst l v.
Proof.
  intros Symbol Small Ret. unfold getter_lines. split; [eexists; split; [reflexivity|intros; discriminate]|].
  intro h.
  assert (Lea : file_step a h dst (ins "lea" "q" [ORip (EmitObject.payload_of (function_object_symbol (name_text n)));reg "rax"]) v =
    Some (Go (S dst),set_reg S64 RAX b v)).
  { change (option_map (fun header => (Go (S dst),set_reg S64 RAX (header+16) v))
      (symbol_address rt (function_object_symbol (name_text n))) = Some (Go (S dst),set_reg S64 RAX b v)).
    rewrite Symbol. cbn [option_map]. now rewrite Z.sub_add. }
  rewrite Lea. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  split; [eexists; split; [reflexivity|intros; discriminate]|]. intro h'.
  set (y := set_reg S64 RDX b (set_reg S64 RAX b v)).
  assert (Move : file_step a h' (S dst) (ins "mov" "q" [reg "rax";reg "rdx"]) (set_reg S64 RAX b v) =
    Some (Go (S (S dst)),y)).
  { change (Some (Go (S (S dst)),set_reg S64 RDX (get_reg S64 RAX (set_reg S64 RAX b v)) (set_reg S64 RAX b v)) = Some (Go (S (S dst)),y)).
    rewrite get_set_reg_same by reflexivity. now rewrite Small. }
  rewrite Move. exists l. split; [apply rt_refl|]. now left.
Qed.

Theorem getter_call_run_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt outputs} (a : addresses rt (output_lines outputs)) c ge lo (mode : routing a) rep l pc u
    w md K ro arrays n (remote : bool) (Route : stays mode (ins0 "call" [get_operand remote n]) u) :
  let code := output_lines outputs in let cut := cuts outputs md in let s := call_machine c in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  force_pieces (Regs.module_code_allocated md) = Some outputs -> unique_labels code = true ->
  environment_of md rt ge -> honest w rt -> SelectRuntime.ready w md c -> returns_outside a c /\ services mode w md c ->
  ((remote = true /\ limit s <= stack u /\ (value_only_import md n \/ outside_name md n) /\
      (forall b, function_lower w n = Some b -> lookup n (ge_globals ge) = Some (mkPtr b (Fn n))) /\
      label_pc code (getter_symbol (name_text n)) = None) \/ SelectWeak.object_value w md ge n) ->
  retained_on w md c l u K ro arrays -> entry_roots w c l K u ->
  reaches mode c pc u -> nth_error code pc = Some (ins0 "call" [get_operand remote n]) ->
  (S pc < List.length code)%nat -> 16 <= stack u <= stack s -> limit s - 16 <= stack u -> stack u mod 16 = 0 ->
  (stack s+8 <= tls s \/ tls s+24 <= stack u-16) ->
  accessible S64 (stack u-8) u = true -> accessible S64 (stack u-16) u = true ->
  limit u = limit s ->
  (label_pc code (getter_symbol (name_text n)) = None -> forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall x, ~ (limit s - stack_slack <= x < stack u) -> bytes t x = bytes u x) -> intact w c u t) ->
  (forall t b cap K' ro' arr, lookup n (ge_globals ge) = Some (mkPtr b cap) ->
    intact w c u t -> (word_at t (top u+8) = word_at u (top u+8) \/ word_at t (top u+8) = passed u) ->
    lock_state w (bytes t) (tls s) = released -> reg64_at t RAX = b -> reg64_at t RDX = b ->
    growth (lc_mem l) K K' ro ro' -> retained_on w md c l t K' ro' arr ->
    home_lower w K' (lc_mem l) ro' t b cap -> run (cut (S pc)) l (S pc) t) ->
  run false l pc u.
Proof.
  intros code cut s run Built Unique Env H Ready Out Test State Roots Reach Here Bound Range Low Align Sep Map Scratch Limit Preserve Next.
  destruct Test as [[-> [Above Test]]|Test].
  { destruct Test as (Kind & Lookup & External).
    assert (Class : (value_only_import md n /\ exists g flag, imported_data w n = Some (g,flag)) \/
      (imported w n = true /\ exists b, function_lower w n = Some b)).
    { destruct Kind as [Value|Called]; [|right; exact (initial_import _ _ _ Ready n Called)].
      destruct (initial_imported_value _ _ _ Ready n Value) as [(g & flag & obj & Row & _)|Fn]; [|now right].
      left. split; [exact Value|now exists g,flag]. }
    destruct Class as [(Value & g & flag & Row)|FnRow].
    2: { destruct (SelectStubGetter.resolve_getter w md a c lo l n u (lc_mem l) H Ready
           FnRow External (history_at _ _ _ _ _ _ _ _ State)
           Align ltac:(lia) Map Limit ltac:(rewrite Limit; unfold stack_slack; lia) (proj2 Range)) as [Safe Step].
      eapply routed_line; [exact Here|exact Route|exact Safe|]. intro h.
      destruct (Step h pc) as (t & Go & Mapped & Bytes & Saved & Hist & b & Row & AX & DX).
      unfold ins0 in Go. cbn [get_operand] in *. rewrite Go. exists l. split; [apply rt_refl|]. rewrite Limit in Bytes.
      assert (Private : private_change s u t).
      { intros x Away. split; [apply Bytes; lia|now rewrite Mapped]. }
      refine (Next t b (Fn n) K ro arrays (Lookup b Row) (Preserve External t Saved Mapped Bytes) _ _ AX DX _ _ _).
      - left. apply read_at_agree. intros i I. cbn in I. apply Bytes. pose proof (proj1 (proj2 (proj2 Roots))). lia.
      - exact (eq_trans (proj2 (private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ State) Private))
          (proj1 (proj2 Roots))).
      - split; auto.
      - exact (retained_change _ _ _ _ _ _ _ _ _ Ready State Mapped Private).
      - right. left. exists n. split; [reflexivity|]. split; [exact Row|exact (proj2 (linked_functions _ _ H _ _ Row) _ _ Hist)]. }
    assert (Global : lookup n (ge_globals ge) = Some (mkPtr (payload_base g) (object_cap (global_id (payload_base g)) flag))).
    { apply (linked_imported_value _ _ _ Env n _ _ Value). unfold imported_data in Row.
      destruct (existsb _ _) eqn:Listed; [|discriminate]. pose proof (linked_data _ _ H _ _ _ Row) as Link.
      rewrite Listed in Link. exact (proj2 (proj2 (proj2 Link))). }
    pose proof Roots as (Thread & Free & Frame & _ & _ & Prefix & _ & Live).
    set (name := getter_symbol (name_text n)).
    assert (Site : data_getter_site w c name u).
    { split; [exact (classified _ _ _ _ Row)|]. split; [fold s; lia|now split]. }
    assert (Comp : compiles_to_amd64 md code) by (exists outputs; auto).
    assert (Ord : ~ reporter name) by (unfold reporter,name; simpl; intuition discriminate).
    destruct (proj2 Out pc _ name u _ H Comp (proj1 Out) (service_here mode w c pc u _ Reach Here Route
      (ex_intro _ name (conj Here (conj Ord (or_intror (proj1 Site)))))) Here (or_introl (conj External eq_refl))
      (history_at _ _ _ _ _ _ _ _ State) (or_intror Site) (locks_at _ _ _ _ _ _ _ _ State)
      ltac:(intros Bad; discriminate)) as [Valid Loan].
    refine (borrowed_line_by w md a mode ge lo cut rep c l pc u name Route Ready H Reach Here External ltac:(unfold name; discriminate) _ _ Valid Loan _ _).
    - unfold reporter,name. simpl. intuition discriminate.
    - fold s. lia.
    - intros why Halt. change (if data_getter w name then why = BeginOverflow \/ why = Exhausted else False) in Halt.
      unfold name in Halt. rewrite (classified _ _ _ _ Row) in Halt. destruct Halt as [-> | ->]; left; exact I.
    - intros t _ _ Call Storage _. exists l. split; [apply rt_refl|].
      destruct (external_data_get _ _ H _ _ _ Row _ _ Valid Call) as (Conv & Origin & _ & _ & X & Y).
      assert (Keep : intact w c u t).
      { eapply intact_helper; [|exact Thread|now left|right; right; right; now exists n|exact Storage|exact Conv].
        constructor; [intros r _; reflexivity|unfold top; now rewrite Thread|reflexivity|unfold links_kept; auto|intros; reflexivity|intros; reflexivity|intros; now split|unfold rows_kept; repeat split|unfold SelectAuxGetter.arrays_kept; repeat split]. }
      assert (Lock : lock_state w (bytes u) (tls u) = released) by (change (tls u) with (reg64_at u RDI); now rewrite Thread).
      destruct (imported_return _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Prefix H Row Valid Loan Call State Live Lock)
        as (K' & ro' & arr & Grow & After & Kept & Root).
      eapply Next; [exact Global|exact Keep|apply Origin; lia| |exact X|exact Y|exact Grow|exact After|].
      + destruct Storage as (_ & _ & _ & Same & _). eapply eq_trans; [apply Same|exact Free]. unfold name; simpl; intuition discriminate.
      + left. left. split; [exact Root|eapply getter_member; eassumption]. }
  set (v := push_address u (address_of a (S pc))).
  assert (SP : stack v = stack u-8) by (apply pushed_stack; lia).
  assert (B : bytes v = write_at S64 (bytes u) (stack u-8) (address_of a (S pc))).
  { unfold v,push_address. cbn [set_reg bytes]. rewrite wrap_small; [reflexivity|].
    pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  assert (Away : separate c u) by (unfold separate; fold s; lia).
  destruct (push_facts w md c l K u v Ready (history_at _ _ _ _ _ _ _ _ State) Roots ltac:(fold s; lia) SP
    (proj2 Range) Away eq_refl eq_refl eq_refl eq_refl ltac:(intros x X; rewrite B; apply write_bytes_outside; cbn; lia))
    as (Head & Arg & Enter & Private).
  assert (Kept : retained_on w md c l v K ro arrays) by (eapply retained_change; [exact Ready|exact State|reflexivity|exact Private]).
  set (post := fun dst' l' t => dst' = Some (Resume (S pc)) /\ l' = l /\ run (cut (S pc)) l (S pc) t).
  assert (Exit : forall last dst' l' t j, lreachable ge lo l l' -> post dst' l' t ->
    destination code last dst' j -> run (cut j) l' j t).
  { intros last dst' l' t j _ (-> & -> & ResumeAt) Eq. change (j = S pc) in Eq. now subst j. }
  assert (Ret : forall b cap, lookup n (ge_globals ge) = Some (mkPtr b cap) -> forall j y K' ro' arr, intact w c v y ->
    (word_at y (top v+8) = word_at v (top v+8) \/ word_at y (top v+8) = passed v) ->
    lock_state w (bytes y) (tls s) = released -> reg64_at y RAX = b -> reg64_at y RDX = b ->
    growth (lc_mem l) K K' ro ro' -> retained_on w md c l y K' ro' arr ->
    home_lower w K' (lc_mem l) ro' (set_reg S64 RSP (stack y+8) y) b cap ->
    fragment result a c ge lo post [ins0 "ret" []] j l y).
  { intros b cap Global j y K' ro' arr Keep Origin Free X Y Grow After Root.
    set (t := set_reg S64 RSP (stack y+8) y).
    assert (Regs : kept_regs u t caller_saved).
    { intros r Safe. unfold t. assert (Dec : {r = RSP} + {r <> RSP}) by decide equality. destruct Dec as [->|Other].
      - rewrite get_set_reg_same by easy. rewrite (intact_sp _ _ _ _ Keep),SP,Z.sub_add. apply wrap_small,get_reg_range.
      - rewrite get_set_reg_other by assumption. rewrite (intact_regs _ _ _ _ Keep _ Safe). unfold v,push_address.
        now rewrite get_set_reg_other by assumption. }
    pose proof (proj1 (proj2 (proj2 Roots))) as Frame.
    destruct (restore_word w md c u v y t _ Ready Keep SP Head eq_refl B (address_word _ _ a _ Bound) eq_refl eq_refl
      (fun _ => Regs) ltac:(fold s; lia) (proj2 Range) Frame Away Map) as (Word & Access & Restored).
    eapply return_inside with (entry:=y) (resume:=S pc) (next:=l);
      [unfold caller_pc; unfold word_at in Word; rewrite Word; exact (Amd64File.returns_to _ _ a _ _ _ Here Bound)|exact Access|reflexivity|rewrite (intact_sp _ _ _ _ Keep); fold s; unfold stack_slack; lia|apply rt_refl|].
    split; [reflexivity|]. split; [reflexivity|]. eapply Next;
      [exact Global|exact Restored| |exact Free| | |exact Grow| |exact Root].
    - rewrite Head,Arg in Origin. destruct Origin as [Same|Same]; [left|now right].
      change (word_at y (top u+8) = word_at u (top u+8)). rewrite Same. apply read_at_agree.
      intros k I. rewrite B. apply write_bytes_outside. right. change (stack u-8+8 <= top u+8+k). lia.
    - unfold reg64_at. rewrite get_set_reg_other by discriminate. exact X.
    - unfold reg64_at. rewrite get_set_reg_other by discriminate. exact Y.
    - eapply retained_change; [exact Ready|exact After|reflexivity|intros; split; reflexivity]. }
  assert (Operand : forall name, (if remote then plt else sym) name = sym name \/ (if remote then plt else sym) name = plt name)
    by (destruct remote; auto).
  destruct Test as [Test|[Test [b [Row Global]]]].
  2: { destruct (function_position _ _ _ Built Unique Test) as (dst & Label & Lines & Interior).
    destruct (linked_functions _ _ H _ _ Row) as [Symbol Header].
    specialize (Header _ _ (history_at _ _ _ _ _ _ _ _ Kept)).
    assert (Small : wrap S64 b = b) by (apply wrap_small; change (0 <= b < 2^64); pose proof (proj1 Header); lia).
    eapply (getter_call_by a c ge lo mode cut rep result l pc _ dst u _ Route (Operand _)
      Here Label Bound Reach ltac:(fold s; lia) ltac:(fold s; unfold stack_slack; lia) Map).
    intros _ _. fold v. fold cut in Interior. rewrite Interior by lia.
    eapply (placed_local mode c ge lo cut rep post (dst+3)%nat l
      (Exit _) (getter_lines n) dst l v); [intros line Seen t; simpl in Seen; repeat (destruct Seen as [<-|Seen]; [apply ordinary_here; discriminate|]); contradiction|apply rt_refl|exact Lines|reflexivity|intros; apply Interior; lia|].
    eapply local_pair; [exact Symbol|exact Small|].
    set (y := set_reg S64 RDX b (set_reg S64 RAX b v)).
    eapply (Ret b _ Global _ y K ro arrays).
    - eapply intact_prepare with (t:=v); [|reflexivity|reflexivity|].
      + constructor; [intros r _; reflexivity|unfold top; now rewrite (proj1 Enter)|reflexivity|unfold links_kept; auto|intros; reflexivity|intros; reflexivity|intros; now split|unfold rows_kept; repeat split|unfold SelectAuxGetter.arrays_kept; repeat split].
      + intros r Safe. unfold y. rewrite !get_set_reg_other by (intro E; subst r; apply Safe; simpl; auto). reflexivity.
    - now left.
    - exact (proj1 (proj2 Enter)).
    - unfold y,reg64_at. rewrite get_set_reg_other, get_set_reg_same by discriminate. exact Small.
    - unfold y,reg64_at. rewrite get_set_reg_same by reflexivity. exact Small.
    - split; auto.
    - eapply retained_change; [exact Ready|exact Kept|reflexivity|intros; split; reflexivity].
    - right. left. exists n. split; [reflexivity|now split]. }
  destruct (checked_getter _ _ Test) as (lk & align & items & linkage & flags & Member & Flags & Fits).
  destruct (In_nth_error _ _ Member) as [i At].
  destruct (getter_position _ _ _ _ _ _ _ _ _ Built Unique At Flags) as (dst & Label & Warm & Cold & Interior & Table & Defined).
  fold cut in Interior. destruct (data_addresses _ _ _ _ _ _ _ _ _ _ _ Env H Ready Member Flags) as (g & Entry & Local & Global).
  set (d := LocalData (name_text n) (has_readonly flags) align items) in *.
  set (b := payload_base g). specialize (Ret _ _ Global).
  eapply (getter_call_by a c ge lo mode cut rep result l pc (local_getter d) dst u _ Route (Operand _)
    Here Label Bound Reach ltac:(fold s; lia) ltac:(fold s; unfold stack_slack; lia) Map).
  intros Arrive _. fold v in Arrive |- *. rewrite Interior by lia.
  assert (Case : miss v g \/ (word_at v (address g) <> 0 /\ word_at v (address g+8) <> 0)).
  { unfold miss. destruct (Z.eq_dec (word_at v (address g)) 0), (Z.eq_dec (word_at v (address g+8)) 0); tauto. }
  destruct Case as [Miss|[Left Right]].
  - eapply (cold_getter_by a mode ge lo cut rep c l w md K ro arrays n g _ align items dst v Ready H
      (ex_intro _ outputs (conj Built (conj eq_refl Unique))) Out Entry Local Kept Enter Miss Arrive Warm Cold Interior Table Fits Defined);
      [fold s; lia|fold s; lia|rewrite SP; replace (stack u-8-8) with (stack u-16) by lia; now rewrite Zminus_mod,Align|
       unfold separate; fold s; lia|rewrite SP; replace (stack u-8-8) with (stack u-16) by lia; exact Scratch|].
    intros j y K' ro' arr _ Line Keep Saved Free X Y Grow After Live Root.
    eapply (placed_local mode c ge lo cut rep post (j+1)%nat l
      (Exit _) [ins0 "ret" []] j l y); [intros line Seen t; simpl in Seen; repeat (destruct Seen as [<-|Seen]; [apply ordinary_here; discriminate|]); contradiction|apply rt_refl| |reflexivity|intros; lia|exact (Ret _ _ _ _ _ Keep (or_intror Saved) Free X Y Grow After (or_introl (or_introl (conj Root (getter_member _ _ _ _ _ _ Root Live)))))].
    intros [|[|k]] row Eq; try discriminate. injection Eq as Eq. subst row. now rewrite Nat.add_0_r.
  - destruct (warm_hit _ _ _ _ _ _ _ _ _ _ _ _ align items H Kept Entry Local Left Right) as (Hit & Live & Root).
    eapply (placed_local mode c ge lo cut rep post (dst+7)%nat l
      (Exit _) (warm_lines d) dst l v); [intros line Seen t; simpl in Seen; repeat (destruct Seen as [<-|Seen]; [apply ordinary_here; discriminate|]); contradiction|apply rt_refl|exact Warm|reflexivity|intros; apply Interior; lia|].
    eapply (warm_getter a c ge lo post l d _ _ v dst [ins0 "ret" []] _ _ _ _ _ Ready Kept Hit Defined).
    intros y After Bytes Maps X Y Regs. eapply (Ret _ y K ro arrays);
      [|left; unfold word_at; now rewrite Bytes|rewrite Bytes; exact (proj1 (proj2 Enter))|exact X|exact Y|split; auto|exact After|left; left; split; [exact Root|eapply getter_member; eassumption]].
    eapply intact_prepare; [|exact Bytes|exact Maps|intros r Safe; apply Regs; intro E; subst r; apply Safe; simpl; auto].
    constructor; [intros r _; reflexivity|unfold top; now rewrite (proj1 Enter)|reflexivity|unfold links_kept; auto|intros; reflexivity|intros; reflexivity|intros; now split|unfold rows_kept; repeat split|unfold SelectAuxGetter.arrays_kept; repeat split].
Qed.

(** In a single file the processor follows the file schedule at each step. *)
Definition getter_call_run {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt outputs} (a : addresses rt (output_lines outputs)) c ge lo hs rep l pc u w md K ro arrays n remote :=
  @getter_call_run_by OutsideStep result rt outputs a c ge lo (FileRun a hs) rep l pc u w md K ro arrays n remote eq_refl.
