(** A data [[getter]] can return a pointer while its cache is still
    empty. A recursive visit leaves publication to the outermost
    initializer. Only the thread that started initialization calls
    the matching end helper. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Layout Emit EmitData Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache
  Amd64GetterCold Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectFile
  SelectFragment SelectReturn SelectCall SelectDriver SelectStack Amd64Labels Amd64AuditCompiler Amd64Compiled SelectWindows.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The branch after begin tests only the low bit. In particular,
    a nonzero even return value still skips the end helper. *)
Lemma owner_branch v : init_completed v = false <-> owner v.
Proof.
  unfold init_completed, owner. rewrite Z.eqb_neq.
  change (Z.land (get_reg S8 RAX v) 1) with (Z.land (get_reg S8 RAX v) (Z.ones 1)).
  rewrite Z.land_ones by lia.
  change (get_reg S8 RAX v mod 2 <> 0 <-> get_reg S8 RAX v mod 2 = 1).
  pose proof (Z.mod_pos_bound (get_reg S8 RAX v) 2 ltac:(lia)). lia.
Qed.

(** The begin call either leaves the generation alone or puts this
    getter at its head. With no enclosing initializer the first case
    can only return an already published pair. *)
Theorem begin_branch w rt v t : honest w rt -> valid_call w begin_name v ->
  call_helper rt begin_name v = Some t ->
  let thread := reg64_at v RDI in let g := lock_state w (bytes v) thread in
  let next := lock_state w (bytes t) thread in let pair := begin_pair v in
  if init_completed t then next = g /\ (published t pair \/ In pair (pending g)) /\
    (active g = [] -> published t pair)
  else next = Generation (pair :: active g) (pair :: pending g).
Proof.
  intros H Valid Call thread g next pair.
  destruct (start_ok _ _ H v t Valid Call) as (_ & Start & _).
  change (started v t g next) in Start. destruct (init_completed t) eqn:Skip.
  - assert (No : ~ owner t) by (rewrite <- owner_branch; congruence).
    destruct (nonowner _ _ _ _ Start No) as [Same Cases]. split; [exact Same|]. split; [exact Cases|].
    intros Empty. destruct Cases as [Hit|Pending]; [exact Hit|].
    destruct Start as [(_ & _ & Clear & _) _]. rewrite Clear in Pending by assumption. contradiction.
  - apply owner_branch in Skip. destruct Start as (_ & _ & [[_ [_ Eq]]|[No _]]); [exact Eq|contradiction].
Qed.

(** An initializer can ask for other globals while it fills in
    pointers. The runtime makes all their addresses visible together
    when the outermost initializer finishes. *)
Theorem end_branch w rt v t pair rest : honest w rt -> valid_call w end_name v ->
  call_helper rt end_name v = Some t ->
  let thread := reg64_at v RDI in let g := lock_state w (bytes v) thread in
  let next := lock_state w (bytes t) thread in
  active g = pair :: rest ->
  match rest with
  | [] => next = released /\ published t pair /\ Forall (published t) (pending g)
  | _ :: _ => next = Generation rest (pending g) /\ cache_pair t pair 0
  end.
Proof.
  intros H Valid Call thread g next Stack.
  destruct (end_ok _ _ H v t Valid Call) as (_ & Finish & _).
  change (ended v t g next) in Finish.
  destruct Finish as ((_ & Included & _) & Coherent & head & tail & Eq & Done).
  assert (Member : In pair (pending g)) by (apply Included; rewrite Stack; now left).
  rewrite Stack in Eq. injection Eq as A B. subst head tail. destruct rest.
  - destruct Done as [Same All]. split; [exact Same|]. split; [|exact All]. now apply Forall_forall with (x:=pair) in All.
  - split; [exact Done|]. rewrite Done in Coherent. destruct Coherent as (_ & _ & _ & Empty).
    apply Forall_forall with (x:=pair) in Empty; [exact (proj1 Empty)|exact Member].
Qed.

(** The collector may have replaced a freed pointer's lower word
    with the free singleton. The old object can leave the retained
    set, but the pointer still carries its original permission. *)
Definition growth m (K K' : SelectFootprint.tracked) (ro ro' : oid -> bool) :=
  (forall b, K b -> K' b /\ ro' b = ro b) /\
  (forall k i, handles K k i -> handles K' k i) /\
  (forall b obj, object_region b (m_regions m) = Some obj -> r_life obj = Freed -> ro' b = ro b) /\
  (forall b obj, K' b -> object_region b (m_regions m) = Some obj -> r_kind obj = Stack -> K b).

Theorem publication w md c l K ro arrays v t name rt :
  SelectRuntime.ready w md c -> honest w rt -> checked_input w name v -> borrows w c name v ->
  call_helper rt name v = Some t -> helper_prefix c v -> retained_on w md c l v K ro arrays ->
  may_publish w name = true ->
  represents_memory w t (lc_mem l) -> private_heap (call_machine c) K (lc_mem l) ro arrays t ->
  exists (K' : SelectFootprint.tracked) (ro' : oid -> bool) arrays',
    growth (lc_mem l) K K' ro ro' /\ retained_on w md c l t K' ro' arrays'.
Proof.
  intros Ready H Valid Loan Call Prefix [Hist Locks Apart Old Data Meta Shadows Initial Held Hidden] Kind Next Private.
  destruct (borrowed_ok _ _ H _ _ _ _ Valid Loan Call) as (_ & _ & Preserve & _ & Saved & _ & _ & Effect).
  destruct (Preserve Locks Apart) as [Locks' Apart'].
  unfold cache_effect in Effect. rewrite Kind in Effect.
  destruct (Effect _ _ _ _ Hist Next Data Private Meta Shadows) as (K' & ro' & arrays' & More & Handles & Data' & Dead & Shadows' & New & Meta' & Space & StackOld).
  exists K',ro',arrays'. split; [exact (conj More (conj Handles (conj Dead StackOld)))|]. constructor; try assumption.
  - eapply keep_metadata; eassumption.
  - eapply held_helper; [exact Ready|exact H|exact Valid|exact Loan|exact Call|exact Prefix|eassumption|exact Held|exact Space| |].
    + intros b B NewB. destruct (Hidden b B) as [e F]. exact (StackOld b _ NewB F eq_refl).
    + intros lw cap Same Lower. eapply home_change; [exact Lower|reflexivity|exact More|exact Handles|exact Dead|exact Same].
Qed.

(** ## The cache hit

    The runtime and the IR agree through the address of the object
    header. Both local calls and calls through the linkage table read
    the same two words when they resolve to this file. *)

Theorem data_addresses md rt ge w c n lk align items linkage flags :
  environment_of md rt ge -> honest w rt -> SelectRuntime.ready w md c ->
  In (IData n lk align items) md -> linkage_flags lk = Some (linkage,flags) ->
  exists g, data_cache w n = Some (g,has_readonly flags) /\
    existsb (name_eqb n) (imported_data_names w) = false /\
    lookup n (ge_globals ge) = Some (mkPtr (payload_base g) (object_cap (global_id (payload_base g)) (has_readonly flags))).
Proof.
  intros Env H Ready Member Flags.
  destruct (proj1 (initial_data _ _ _ Ready) _ _ _ _ _ _ Member Flags) as (g & Entry & Local).
  pose proof (linked_data _ _ H _ _ _ Entry) as Link. rewrite Local in Link. destruct Link as (_ & _ & Address & _).
  exists g. split; [exact Entry|]. split; [exact Local|].
  pose proof (linked_global _ _ _ Env _ _ _ _ _ _ _ Member Flags Address) as Global.
  now replace (payload_base g - 16 + 16) with (payload_base g) in Global by lia.
Qed.

Lemma warm_hit w md rt c l v K ro arrays n g flag align items :
  let d := LocalData (name_text n) flag align items in let b := payload_base g in
  honest w rt -> retained_on w md c l v K ro arrays -> data_cache w n = Some (g,flag) ->
  existsb (name_eqb n) (imported_data_names w) = false ->
  word_at v (address g) <> 0 -> word_at v (address g+8) <> 0 ->
  warm_cache d rt (address g) b v /\ K (global_id b) /\ native_root (lc_mem l) ro b (object_cap (global_id b) flag).
Proof.
  intros d b H State Entry Local Left Right.
  destruct (data_at _ _ _ _ _ _ _ _ State _ _ _ Entry) as (M & N & Hit).
  destruct (Hit Left Right) as (A & B & Keep & RO & obj & Found & _).
  pose proof (linked_data _ _ H _ _ _ Entry) as Links. rewrite Local in Links. destruct Links as (_ & Link & Object & Range).
  unfold linked_word in Link. destruct (symbol_address _ _) as [gp|] eqn:Addr; [|discriminate].
  destruct (_ && _)%bool eqn:Bounds; [|discriminate]. injection Link as E.
  assert (Same : gp = address g) by lia. subst gp. rewrite !Bool.andb_true_iff, !Z.leb_le in Bounds.
  split; [constructor; try assumption; lia|]. split; [exact Keep|]. rewrite <- RO. exact (RegionRoot _ _ _ _ Found).
Qed.

Section Warm.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout)
  (post : option target -> lconfig -> machine -> Prop) (l : lconfig).

Local Lemma load_word {result : FileCall.exit_contract} d off dst pc op suf args u p tail :
  let line := Ins op suf args in
  file_decode code line = Some (Extra (LoadLinked (local_cache d) off dst)) ->
  (off = 0 \/ off = 8) -> linked_word rt (local_cache d) off = Some p -> accessible S64 p u = true ->
  (exists before after, code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
    Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list) ->
  fragment result a c ge lo post tail (S pc) l (set_reg S64 dst (word_at u p) u) ->
  fragment result a c ge lo post (line::tail) pc l u.
Proof.
  intros line Decode Offset Link Map (before & after & Defined) Next. split.
  - eexists. split; [exact Decode|]. intros x n need (At & -> & ->). right. left. left.
    left. split; [reflexivity|]. split; [reflexivity|]. exists (local_symbol d), off, before, after. auto.
  - intro h. rewrite (extra_decoded a h pc _ _ u Decode).
    cbn [extra_step]. rewrite Link, Map. exists l. split; [apply rt_refl|left; auto].
Qed.

Local Lemma register_line {result : FileCall.exit_contract} pc op suf args tail u (next : havoc -> machine) i :
  let line := Ins op suf args in file_decode code line = Some (Basic i) ->
  is_ret line = false -> attempted (Basic i) u = None ->
  (forall h, procedure_step rt h (helper_form line) u = Some (Continue None,next h)) ->
  (forall h, fragment result a c ge lo post tail (S pc) l (next h)) ->
  fragment result a c ge lo post (line::tail) pc l u.
Proof.
  intros line Decode Ret No Step Next. split.
  - exists (Basic i). split; [exact Decode|]. intros p n r Touch. rewrite file_attempted_basic, No in Touch. discriminate.
  - intro h. unfold file_decode in Decode. destruct (local_call code line) eqn:Local; [discriminate|].
    destruct (extra_decode line) eqn:Extra; [discriminate|]. unfold line in *.
    rewrite ordinary_step; try assumption; rewrite Step; [|discriminate].
    exists l. split; [apply rt_refl|]. left. split; [reflexivity|apply Next].
Qed.

(** Neither conditional jump transfers control on a hit. The six
    lines leave the return address untouched. The continuation decides
    whether that address leads back into the file. *)
Theorem warm_getter {result : FileCall.exit_contract} d gp base u pc tail w md K ro arrays :
  SelectRuntime.ready w md c -> retained_on w md c l u K ro arrays -> warm_cache d rt gp base u ->
  (exists before after, code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
    Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list) ->
  (forall t, retained_on w md c l t K ro arrays -> bytes t = bytes u -> mapped t = mapped u ->
    reg64_at t RAX = base -> reg64_at t RDX = base ->
    (forall r, r <> RAX -> r <> RDX -> reg64_at t r = reg64_at u r) ->
    fragment result a c ge lo post tail (pc+6)%nat l t) ->
  fragment result a c ge lo post (firstn 6 (warm_lines d) ++ tail)%list pc l u.
Proof.
  intros Ready State Warm Defined Next.
  pose proof (proj2 (warm_value _ _ _ _ _ Warm)) as Nonzero.
  pose proof Warm as [Addr Obj Bounds _ Left Right A B].
  assert (Link : forall off, off = 0 \/ off = 8 -> linked_word rt (local_cache d) off = Some (gp + off)).
  { intros off Offset. unfold linked_word. rewrite Addr.
    assert (Check : ((0 <=? gp) && (0 <=? off) && (gp + off + 8 <=? size_modulus S64))%bool = true)
      by (rewrite !Bool.andb_true_iff, !Z.leb_le; lia). now rewrite Check. }
  pose proof (Link 0 (or_introl eq_refl)) as First. rewrite Z.add_0_r in First.
  unfold warm_lines. eapply load_word with (d:=d) (off:=0) (dst:=RAX); [reflexivity|now left|exact First|exact Left|exact Defined|].
  unfold word_at. rewrite A. eapply load_word with (d:=d) (off:=8) (dst:=RDX);
    [reflexivity|now right|exact (Link 8 (or_intror eq_refl))|exact Right|exact Defined|].
  change (word_at (set_reg S64 RAX base u) (gp+8)) with (read_at S64 (bytes u) (gp+8)). rewrite B.
  eapply register_line with (next:=cache_test base (Amd64GetterCache.cache_pair base u));
    [reflexivity|reflexivity|reflexivity|intro h; exact (cache_test_address _ _ _ _ _ h Warm)|].
  intro first. set (v := cache_test base (Amd64GetterCache.cache_pair base u) first).
  eapply register_line with (next:=fun _ => v);
    [reflexivity|reflexivity|reflexivity|intro h; exact (cache_nonzero rt base _ h first (local_slow d) Nonzero)|].
  intros _. eapply register_line with (next:=cache_test base v);
    [reflexivity|reflexivity|reflexivity|intro h; exact (cache_test_lower _ _ _ _ _ h first Warm)|].
  intro second. eapply register_line with (next:=fun _ => cache_test base v second);
    [reflexivity|reflexivity|reflexivity|intro h; exact (cache_nonzero rt base v h second (local_slow d) Nonzero)|].
  intros _. replace (S (S (S (S (S (S pc)))))) with (pc+6)%nat by lia. apply Next.
  - eapply retained_change; [exact Ready|exact State|reflexivity|intros x _; split; reflexivity].
  - reflexivity.
  - reflexivity.
  - unfold reg64_at, v, cache_test, Amd64GetterCache.cache_pair.
    rewrite !get_reg_set_flags, get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    exact (proj1 (warm_value _ _ _ _ _ Warm)).
  - unfold reg64_at, v, cache_test, Amd64GetterCache.cache_pair.
    rewrite !get_reg_set_flags, get_set_reg_same by reflexivity. exact (proj1 (warm_value _ _ _ _ _ Warm)).
  - intros r X Y. unfold reg64_at, v, cache_test, Amd64GetterCache.cache_pair.
    now rewrite !get_reg_set_flags, !get_set_reg_other by assumption.
Qed.
End Warm.

(** A getter is not an IR call. The return address leads back into
    the same instruction, before the caller stores the two words.
    A PLT reference can take this path only if the file defines it. *)
Theorem getter_call_by {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) c ge lo (mode : routing a) cut rep result l pc name dst u target (HereRoute : stays mode (ins0 "call" [target]) u) :
  let s := call_machine c in let resume := S pc in let v := push_address u (address_of a resume) in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  (target = sym name \/ target = plt name) -> nth_error code pc = Some (ins0 "call" [target]) ->
  label_pc code name = Some dst -> (resume < List.length code)%nat -> reaches mode c pc u ->
  8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 -> accessible S64 (stack u - 8) u = true ->
  (reaches mode c dst v -> caller_pc v = address_of a resume -> run (cut dst) l dst v) ->
  run false l pc u.
Proof.
  intros s resume v run Target Here Label Bound Reach Range Low Map Next.
  assert (Local : local_call code (ins0 "call" [target]) = Some dst) by (destruct Target as [->| ->]; exact Label).
  assert (SP : wrap S64 (stack u - 8) = stack u - 8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  eapply routed_line; [exact Here|exact HereRoute| |].
  - exists (Direct dst). split; [unfold file_decode; unfold ins0 in Local; rewrite Local; reflexivity|].
    intros p n r Touch. rewrite file_attempted_direct in Touch.
    change (Some (wrap S64 (stack u - 8),8,Write) = Some (p,n,r)) in Touch.
    rewrite SP in Touch. injection Touch as <- <- <-. left. left. fold s. intuition lia.
  - intro h. assert (Go : file_step a h pc (ins0 "call" [target]) u = Some (Go dst,v)).
    { unfold file_step. rewrite Local. fold (stack u). unfold resume in Bound. apply Nat.ltb_lt in Bound.
      unfold v, push_address. rewrite Bound, SP, Map. reflexivity. }
    unfold ins0 in Go. rewrite Go. exists l. split; [apply rt_refl|]. apply Next; [eapply reach_step; [eassumption|eassumption|exact HereRoute|eassumption]|now apply saved_address].
Qed.

(** A relocation table adds five lines between the ownership test
    and the end call. Both versions use the same prefix and suffix. *)
Definition table_name d := (".Lpizlonated_" ++ local_symbol d ++ "..relocs")%string.
Definition cold_lines d :=
  let rs := rev' (snd (payload_items (local_items d) 0 [])) in
  (firstn 8 (slow_lines d) ++ relocations_call rs (local_object d) (table_name d) ++ skipn 8 (slow_lines d))%list.

(** The same list of relocations controls the table and its use. *)
Lemma getter_emission n lk align items linkage flags : linkage_flags lk = Some (linkage,flags) ->
  let d := LocalData (name_text n) (has_readonly flags) align items in
  exists pre middle, data_object n lk align items =
    (pre ++ [section_line SBss; p2align 4; label (local_cache d); zero 16] ++ middle ++
      label (local_getter d) :: warm_lines d ++ cold_lines d)%list /\
    (rev' (snd (payload_items items 0 [])) <> [] -> In (label (table_name d)) middle).
Proof.
  intros Flags d. unfold data_object, cold_lines. cbn [d local_items]. rewrite Flags.
  destruct (payload_items _ _ _) as [[payload size] entries]. cbn [snd].
  repeat rewrite app_assoc.
  match goal with
  | |- exists _ _, (((((((?pre ++ _) ++ ?aux) ++ ?text) ++ ?globals) ++ ?body) ++ _) ++ _)%list = _ /\ _ =>
    exists pre, (aux ++ text ++ globals ++ firstn 1 body)%list
  end. split; [repeat rewrite <- app_assoc; reflexivity|].
  intro Nonempty. apply in_or_app. left. destruct (rev' entries); [contradiction|].
  cbn [aux_array app In]. auto 8.
Qed.

(** The data item contributes one piece to the file. Its getter
    starts after the cache reservation, and even the return lies
    strictly inside that piece, where the driver has no cuts. *)
Theorem getter_position outputs md i n lk align items linkage flags :
  let code := output_lines outputs in let d := LocalData (name_text n) (has_readonly flags) align items in
  force_pieces (Regs.module_code_allocated md) = Some outputs -> unique_labels code = true ->
  nth_error md i = Some (IData n lk align items) -> linkage_flags lk = Some (linkage,flags) ->
  exists dst, label_pc code (local_getter d) = Some dst /\ placed_at code dst (warm_lines d) /\
    placed_at code (dst+7)%nat (cold_lines d) /\
    (forall j, (dst <= j < dst + 7 + List.length (cold_lines d))%nat -> cuts outputs md j = false) /\
    (rev' (snd (payload_items items 0 [])) <> [] -> exists p, label_pc code (table_name d) = Some p) /\
    exists before after, code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
      Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list.
Proof.
  intros code d Built Unique At Flags.
  assert (Piece : nth_error (Regs.module_code_allocated md) i =
    Some (Regs.item_piece_allocated (Abi.module_symbols md) (IData n lk align items))).
  { unfold Regs.module_code_allocated. rewrite nth_error_app1, nth_error_map.
    - rewrite At. reflexivity.
    - rewrite length_map. apply nth_error_Some. rewrite At. discriminate. }
  destruct (Amd64Compiled.piece_at _ _ _ _ Built Piece) as (lines & Eq & Here).
  change (Some [data_lines n lk align items] = Some lines) in Eq. injection Eq as E. subst lines.
  assert (Ordinary : data_lines n lk align items = data_object n lk align items) by (destruct lk; try discriminate; reflexivity).
  destruct (getter_emission n lk align items _ _ Flags) as (pre & middle & Emit & Table).
  set (tail := cold_lines d). fold d tail in Emit. rewrite Ordinary, Emit in Here.
  destruct (nth_error_split _ _ Here) as (lefts & rights & Split & Len).
  set (cache := [section_line SBss; p2align 4; label (local_cache d); zero 16]).
  set (before := (output_lines lefts ++ pre ++ cache ++ middle)%list).
  assert (File : code = (before ++ label (local_getter d) :: warm_lines d ++ tail ++ output_lines rights)%list).
  { unfold code, before, cache, output_lines. rewrite Split, !concat_app. cbn [List.concat].
    rewrite !concat_app. cbn [List.concat]. now rewrite app_nil_r, <- !app_assoc. }
  exists (S (List.length before)). split; [exact (label_pc_at _ _ _ _ Unique File)|]. split.
  - pose proof (placed_in_piece (before ++ [label (local_getter d)])%list (warm_lines d)
      (tail ++ output_lines rights)%list) as Place.
    rewrite length_app, <- app_assoc, Nat.add_1_r in Place. rewrite File. exact Place.
  - split.
    + pose proof (placed_in_piece (before ++ [label (local_getter d)] ++ warm_lines d)%list tail
        (output_lines rights)) as Place.
      rewrite !length_app, <- !app_assoc in Place. change (List.length (warm_lines d)) with 7%nat in Place.
      rewrite Nat.add_assoc, Nat.add_1_r in Place.
      rewrite File. exact Place.
    + split.
      * intros j Range. eapply data_interior; [exact Built|exact At|].
        unfold file_offset, before, cache, output_lines in Range |- *. rewrite Split, <- Len, !firstn_app, firstn_all.
        rewrite (@firstn_all2 _ (S (List.length lefts)) lefts) by lia.
        rewrite Nat.sub_diag, Nat.sub_succ_l by lia. rewrite Nat.sub_diag.
        cbn [firstn]. rewrite app_nil_r, !concat_app. cbn [List.concat]. rewrite !concat_app. cbn [List.concat].
        rewrite !length_app. rewrite !length_app in Range. cbn [List.length] in Range |- *.
        rewrite length_app. change (List.length (warm_lines d)) with 7%nat. unfold tail in *. lia.
      * split.
        -- intro Nonempty. assert (Member : In (label (table_name d)) code).
           { rewrite File. unfold before. repeat rewrite in_app_iff. specialize (Table Nonempty). tauto. }
           destruct (in_split _ _ Member) as (xs & ys & Eq'). eexists. exact (label_pc_at _ _ _ _ Unique Eq').
        -- exists (output_lines lefts ++ pre)%list, (middle ++ label (local_getter d) :: warm_lines d ++ tail ++ output_lines rights)%list.
           rewrite File. unfold before, cache. now rewrite <- !app_assoc.
Qed.

(** The caller receives the global and its lower in RAX and RDX.
    The only write was the return address below its stack pointer.
    No frame root is needed because a hit never calls the runtime. *)
Theorem fam_getter_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt outputs} (a : addresses rt (output_lines outputs)) c ge lo (mode : routing a) rep l pc u target (HereRoute : stays mode (ins0 "call" [target]) u)
    w md K ro arrays n lk align items linkage flags :
  let code := output_lines outputs in let cut := cuts outputs md in
  let s := call_machine c in let d := LocalData (name_text n) (has_readonly flags) align items in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  force_pieces (Regs.module_code_allocated md) = Some outputs -> unique_labels code = true ->
  environment_of md rt ge -> honest w rt -> SelectRuntime.ready w md c ->
  In (IData n lk align items) md -> linkage_flags lk = Some (linkage,flags) ->
  retained_on w md c l u K ro arrays -> backed c u -> reaches mode c pc u ->
  (target = sym (local_getter d) \/ target = plt (local_getter d)) ->
  nth_error code pc = Some (ins0 "call" [target]) ->
  (S pc < List.length code)%nat -> 8 <= stack u <= stack s -> limit s - 16 <= stack u - 8 ->
  accessible S64 (stack u - 8) u = true ->
  (forall g, data_cache w n = Some (g,has_readonly flags) -> word_at u (address g) <> 0 /\ word_at u (address g+8) <> 0) ->
  (forall v b, lookup n (ge_globals ge) = Some (mkPtr b (object_cap (global_id b) (has_readonly flags))) ->
    K (global_id b) -> native_root (lc_mem l) ro b (object_cap (global_id b) (has_readonly flags)) ->
    retained_on w md c l v K ro arrays -> backed c v -> stack v = stack u ->
    reg64_at v RAX = b -> reg64_at v RDX = b ->
    (forall x, stack u <= x -> bytes v x = bytes u x) ->
    (forall r, r <> RAX -> r <> RDX -> r <> RSP -> reg64_at v r = reg64_at u r) ->
    run (cut (S pc)) l (S pc) v) -> run false l pc u.
Proof.
  intros code cut s d run Built Unique Env H Ready Member Flags State Back Reach Target Here Bound Range Low Map Hit Next.
  destruct (In_nth_error _ _ Member) as [i At].
  destruct (getter_position _ _ _ _ _ _ _ _ _ Built Unique At Flags) as (dst & Label & Placed & _ & Interior & _ & Defined).
  fold cut in Interior.
  destruct (data_addresses _ _ _ _ _ _ _ _ _ _ _ Env H Ready Member Flags) as (g & Entry & Local & Global).
  destruct (Hit g Entry) as [Left Right].
  destruct (warm_hit _ _ _ _ _ _ _ _ _ _ _ _ align items H State Entry Local Left Right) as (Warm & Kept & Root).
  set (b := payload_base g). set (v := push_address u (address_of a (S pc))).
  assert (SP : stack v = stack u - 8) by (apply pushed_stack; lia).
  assert (Written : forall x, x < stack u - 8 \/ stack u <= x -> bytes v x = bytes u x).
  { intros x Outside. unfold v, push_address. rewrite wrap_small.
    - apply write_bytes_outside. change (x < stack u - 8 \/ stack u - 8 + 8 <= x). lia.
    - pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  assert (Private : private_change s u v).
  { intros x Outside. unfold stack_slack in Outside. split; [apply Written; lia|reflexivity]. }
  assert (Warm' : warm_cache d rt (address g) b v).
  { eapply warm_stable; [exact Warm|reflexivity|]. intros x R. apply Written.
    pose proof (proj2 (proj2 (initial_data _ _ _ Ready) _ _ _ Entry x R)) as Apart.
    unfold reserved,stack_slack in Apart. fold s in Apart. lia. }
  eapply (getter_call_by a c ge lo mode cut rep result l pc _ dst u target HereRoute Target Here Label Bound Reach Range
    ltac:(fold s; unfold stack_slack; lia) Map).
  intros _ Word. rewrite Interior by lia.
  set (post := fun dst' l' t => dst' = Some (Resume (S pc)) /\ l' = l /\ run (cut (S pc)) l (S pc) t).
  eapply (placed_by mode FileCall.owned result ge lo cut rep c post (dst+7)%nat l
    _ (warm_lines d) dst l v); [apply rt_refl|exact Placed|reflexivity|intros; apply Interior; lia|].
  apply SelectRun.local_fragment_lift; [repeat constructor; intro; apply ordinary_here; discriminate|].
  assert (Keep : retained_on w md c l v K ro arrays) by (eapply retained_change; [exact Ready|exact State|reflexivity|exact Private]).
  eapply (warm_getter a c ge lo post l d _ _ v dst [ins0 "ret" []] _ _ _ _ _ Ready Keep Warm' Defined).
  intros t Ret Bytes Maps X Y Regs.
  assert (Stack : stack t = stack v) by (apply (Regs RSP); discriminate).
  eapply return_inside with (entry:=t) (resume:=S pc) (next:=l).
  - unfold caller_pc. rewrite Bytes, Stack. change (line_at a (caller_pc v) = Some (S pc)).
    fold v in Word. rewrite Word. exact (Amd64File.returns_to _ _ a _ _ _ Here Bound).
  - unfold accessible. rewrite Stack, SP, Maps. exact Map.
  - reflexivity.
  - rewrite Stack. fold s. unfold stack_slack. lia.
  - apply rt_refl.
  - split; [reflexivity|]. split; [reflexivity|].
    apply (Next _ b Global Kept Root).
    + eapply retained_change; [exact Ready|exact Ret|reflexivity|intros x _; split; reflexivity].
    + change (backed c t). unfold backed. rewrite Maps. exact Back.
    + unfold stack at 1. rewrite get_set_reg_same by reflexivity. rewrite Stack, SP, Z.sub_add. apply wrap_small, get_reg_range.
    + unfold reg64_at. rewrite get_set_reg_other by discriminate. exact X.
    + unfold reg64_at. rewrite get_set_reg_other by discriminate. exact Y.
    + intros x R. change (bytes t x = bytes u x). rewrite Bytes. apply Written. now right.
    + intros r A D P. unfold reg64_at in Regs |- *.
      rewrite get_set_reg_other by assumption. rewrite (Regs r A D).
      unfold v, push_address, reg64_at. rewrite get_set_reg_other by assumption. reflexivity.
  Unshelve. intros dst' l' t j _ (-> & -> & ResumeAt) Eq. change (j = S pc) in Eq. now subst j.
Qed.

(** In a single file every instruction follows the file machine.
    We use its schedule and its original reachability test. *)
Definition getter_call {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) c ge lo hs cut rep result l pc name dst u target :=
  @getter_call_by OutsideStep rt code a c ge lo (FileRun a hs) cut rep result l pc name dst u target eq_refl.
Definition fam_getter {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt outputs} (a : addresses rt (output_lines outputs)) c ge lo hs rep l pc u target :=
  @fam_getter_by OutsideStep result rt outputs a c ge lo (FileRun a hs) rep l pc u target eq_refl.
