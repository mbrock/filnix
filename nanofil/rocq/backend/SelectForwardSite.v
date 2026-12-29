(** When a program reuses a [[check]], the processor first computes
    the address and then transfers the bytes. We identify the original
    instruction and the register that supplies its pointer. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate Dominance Invariant.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine
  Amd64RawLoad Amd64RawStore Amd64AllocatedHome Located LocatedAllocation SelectDriver
  SelectAccessSource SelectLayout SelectWindows SelectLoadForm SelectStoreForm SelectForwardUse SelectForwardForm.
From Backend Require Import LocatedCuts SelectForwardWindow SelectLoad.
From Backend Require LocatedLive SelectPointerForm Amd64Reused.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive transfer (x : plan_item) (q : name) (off : Z) : inst -> access_type -> rights -> list line -> Prop :=
| reading d k t z : SelectLoadLine.scalar_load t k = Some z -> SelectLet.has_location (context x) d = true ->
    temp x d k = true -> kept x d = true ->
    transfer x q off (Let d k (RawLoad t off) [Tmp q]) (XLoad t) Read (rraw_load (context x) t k d)
| writing w v z k : integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
    rc_framed (context x) = true -> store_value x v k = true ->
    transfer x q off (RawStore w off v (Tmp q)) (XWidth w) Write (rraw_store (context x) w v).

Lemma forward_shape x e xs : forward_item x e = true -> selected_chunk (prepared_insts xs) e ->
  exists p off lead raw trail q kind need,
    xs = lead ++ raw::trail /\ prepared_insts lead = [] /\ prepared_insts trail = [] /\
    filter unlocated xs = [raw] /\ Validate.raw_access raw = Some (q,kind,off,need) /\
    forward_base x p off kind = true /\
    ((exists tail, transfer x q off raw kind need tail /\
      forall b src, nm_find p (rc_reg (context x)) = Some src ->
        reinst_lines (context x) b e = ins "lea" "q" [Layout.mem off (hreg64 src);reg "rax"] :: tail) \/
     exists d dest index, raw = Let d P (RawLoadPointer off load_effects) [Tmp q] /\
       SelectAllocForm.address_ok (context x) d dest = true /\ temp_is_w (context x) d = false /\
       slot (rc_cx (context x)) (KLower (KTmp d)) = Some dest /\ temp x d P = true /\ kept x d = true /\
       forall b, reinst_lines (context x) b e = rflight_load (context x) (Tmp p) ++ Amd64Reused.offset_lines off ++
         flat_map (pointer_load_effect (rc_cx (context x)) b index) load_effects ++ rflight_store (context x) d).
Proof.
  unfold forward_item. repeat match goal with
  | |- (match ?v with _ => _ end) = _ -> _ => destruct v eqn:?; try discriminate end.
  all: rewrite !andb_true_iff; intros [[Data Home] Good] Pick.
  all: destruct (original_reuse _ _ _ _ Pick eq_refl) as (lead & raw & trail & q & Code & Lead & Trail & Only & Access).
  - apply load_source in Access. subst raw.
    do 8 eexists. split; [exact Code|]. split; [exact Lead|]. split; [exact Trail|]. split; [exact Only|].
    split; [reflexivity|]. split; [exact Good|]. left. eexists. split; [eapply reading; eassumption|].
    intros b src Reg. cbn [reinst_lines rpinst_lines access_place access_offset rraw_access]. now rewrite Reg.
  - apply store_source in Access. subst raw.
    do 8 eexists. split; [exact Code|]. split; [exact Lead|]. split; [exact Trail|]. split; [exact Only|].
    split; [reflexivity|]. split; [exact Good|]. left. eexists. split; [eapply writing; eassumption|].
    intros b src Reg. cbn [reinst_lines rpinst_lines access_place access_offset rraw_access]. now rewrite Reg.
  - apply SelectPointerForm.pointer_source in Access. subst raw. destruct Data as [Addr Data]. apply negb_true_iff in Data.
    do 8 eexists. split; [exact Code|]. split; [exact Lead|]. split; [exact Trail|]. split; [exact Only|].
    split; [reflexivity|]. split; [exact Good|]. right. do 3 eexists.
    split; [reflexivity|]. split; [exact Addr|]. split; [exact Data|]. split; [eassumption|].
    destruct Home as [Member Keep]. split; [exact Member|]. split; [exact Keep|].
    intro b. cbn [reinst_lines rpinst_lines access_place access_offset rraw_access].
    now rewrite <- app_assoc.
Qed.

Lemma check_filter pm p q start xs : checked_since pm p q start (filter unlocated xs) = checked_since pm p q start xs.
Proof. induction xs as [|i xs IH]; [reflexivity|]. destruct i; cbn [filter unlocated checked_since]; now rewrite IH. Qed.

(** The plan counts instructions without source locations. The
    located frame still includes them, so we put the locations back
    before asking which registers the check protects. *)
Lemma held_at md x b eb off pre g post lead raw rest st locals why p q ptr reg slot D :
  let pm := lo_place (layout_of md) (fn x) in
  valid md = Some true -> In (IFunc (fn x)) md -> In b (fn_blocks (fn x)) ->
  pm = allocated_placement (fn x) (lowered x) (context x) ->
  aligned (lowered x) b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  source g ++ flat_map source post ++ residual b (pre ++ g :: post) = lead ++ raw :: rest ->
  prepared_insts lead = [] -> LocatedLive.ready (fn x) D (Exec (b_label b) (raw :: rest) (b_jump b)) ->
  In (p,P) (function_temps (fn x)) -> pm_home pm p = HReg reg -> pm_lower pm p = HSlot slot ->
  lookup q (view pm st) = Some (WPtr ptr) -> held_source x b eb off p q = true ->
  forward_window md (mkLFrame (fn x) st locals why (Exec (b_label b) (raw :: rest) (b_jump b))) p q ptr.
Proof.
  intros pm V M B Pm (_ & _ & Body & _ & _ & _ & Groups) Prefix Tail Lead Ready PI HP LP Read Test.
  unfold held_source in Test. rewrite !andb_true_iff,negb_true_iff in Test. destruct Test as [[QI Ghost] Check].
  apply temp_member in QI. split.
  - exists b,(flat_map source pre ++ lead).
    split.
    + inversion Ready as [| |blk k ins Found Reach Suffix Bound Scope]; subst.
      destruct (LocatedLive.facts _ _ V M) as (_ & _ & _ & _ & Unique & _).
      rewrite (find_block_unique _ _ _ _ Unique Found B ltac:(congruence)). exact Found.
    + rewrite flat_map_app in Body. cbn [flat_map] in Body. rewrite <- !app_assoc,Tail in Body.
      split; [now rewrite <- app_assoc|].
      * apply Forall_app in Groups as [Before _].
        assert (Empty : filter unlocated lead = []) by (apply length_zero_iff_nil; now rewrite source_length,Lead).
        rewrite <- Prefix,(preceding_length _ Before),Body,filter_app,firstn_app,firstn_all,Nat.sub_diag,app_nil_r in Check.
        change (checked_since pm p q (incoming_check pm (fn x) (b_label b) p q) (rev (flat_map source pre ++ lead)) = true).
        rewrite Pm,<- check_filter,filter_rev,filter_app,Empty,app_nil_r. exact Check.
  - split; [exact PI|]. split; [exact QI|]. split; [now exists reg|]. split; [now exists slot|]. split.
    + change (pm_home pm q = HGhost q false). rewrite Pm. unfold kept in Ghost. cbn [allocated_placement pm_home]. unfold temp_home. now rewrite Ghost.
    + change (read_temp pm st q A = Some (WPtr ptr)). rewrite <- Read. symmetry. apply LocatedLive.view_read.
      * rewrite Pm. exact (in_map fst _ _ QI).
      * intros k InK. rewrite Pm in InK. now rewrite (unique_class _ _ _ _ (valid_function_temps _ _ V M) InK QI).
Qed.
