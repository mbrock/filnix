(** A linked frame records the old top and the function's origin
    before publishing its address. The stores touch neither the saved
    words nor the roots that the prologue has just cleared. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Asm Plan PlanTerm Fuse FrameSlots Abi Layout Emit Regs Amd64Word Amd64Frame
  Amd64Machine Amd64Step Amd64Flow Amd64AuditDecode Amd64AllocatedHome
  Amd64Survives Amd64StaticUsesLines Amd64AuditInterface Amd64EmitFrame Amd64EmitStack
  Amd64EmitListing Amd64Labels SelectRep SelectInstall SelectHomes SelectImagePrefix SelectImageMoves.
From Backend Require Amd64EmitHeader RegsProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A register return has no buffer to save. Neither the storage pools
    nor the aliases for shared [[root|roots]] introduce a buffer key. *)
Local Lemma storage sites ps bs ts ks roots als : temp_storage sites ps bs ts = Some (ks,roots,als) ->
  ~ In KRetbuf ks /\ ~ In KRetbuf roots /\ forall b, ~ In (KRetbuf,b) als.
Proof.
  unfold temp_storage. destruct sites; intro H.
  - destruct (temp_slots _ _ _); [|discriminate]. injection H as <- <- <-.
    unfold storage_keys. rewrite !in_app_iff. split.
    + intros [I|[I|I]]; apply in_map_iff in I as (i & E & _); discriminate.
    + split; [intro I; apply in_map_iff in I as (i & E & _); discriminate|].
      intros b I. apply in_flat_map in I as ([n [pool i]] & _ & I).
      destruct pool; cbn [fst snd In] in I; intuition discriminate.
  - destruct (_ || _) in H; [discriminate|]. injection H as <- <- <-. split.
    + intro I. apply in_map_iff in I as (i & E & _). discriminate.
    + split; [|intros b []]. intro I. apply in_flat_map in I as ([x k] & _ & I).
      destruct k; cbn [fst snd In] in I; intuition discriminate.
Qed.

Local Lemma absent sy f pl : lower_function sy f = Some pl -> pl_return pl = Registers ->
  let fr := pl_frame (entry_plan f pl) in
  ~ In KRetbuf (fr_plain fr) /\ ~ In KRetbuf (fr_roots fr) /\ forall b, ~ In (KRetbuf,b) (fr_aliases fr).
Proof.
  unfold lower_function,frame_of. intro L.
  destruct (fused_blocks _ _); [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (temp_storage _ _ _ _) as [[[ks roots] als]|] eqn:S in L; [|discriminate].
  destruct (all_some _ _) in L; [|discriminate]. destruct (public_object _) in L; [|discriminate].
  injection L as <-. cbn [pl_return]. intros ->. destruct (storage _ _ _ _ _ _ _ S) as (K & R & A).
  assert (Keep : forall fps b, ~ In (KRetbuf,b) (share_aliases fps als)).
  { intros fps b I. apply in_map_iff in I as ([k src] & E & I).
    destruct k; try discriminate; [exact (A _ I)|]. destruct k; try discriminate. cbn [fst] in E.
    repeat match type of E with (match ?v with _ => _ end) = _ => destruct v end; discriminate. }
  unfold entry_plan,share_param_lowers. destruct (shared_flights _);
    cbn [pl_frame fr_plain fr_roots fr_aliases]; split; [|split| |split]; try assumption; try apply Keep.
  all: intro I; rewrite !in_app_iff in I; cbn [In app] in I; rewrite ?in_app_iff in I;
    repeat destruct I as [I|I]; try contradiction; try discriminate;
    try (apply in_map_iff in I as (a & E & _); discriminate);
    apply in_flat_map in I as ([n k] & _ & I); destruct k; cbn [fst snd In] in I; intuition discriminate.
Qed.

Theorem no_retbuf sy f pl rc : lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  pl_return pl = Registers -> slot (rc_cx rc) KRetbuf = None.
Proof.
  intros L C Ret. destruct (absent _ _ _ L Ret) as (P & R & A).
  assert (Plain : forall ks st, ~ In KRetbuf ks -> nm_find (key_term KRetbuf) (fst (fst st)) = None ->
    nm_find (key_term KRetbuf) (fst (fst (fold_left plain_slot ks st))) = None).
  { induction ks as [|k ks IH]; intros [[slots locals] off] N H; [exact H|].
    apply IH; [intro I; apply N; now right|]. assert (K : k <> KRetbuf) by (intro E; apply N; now left).
    destruct k; try contradiction; try destruct p; cbn [plain_slot fst]; try exact H;
      rewrite nm_find_add; exact H. }
  assert (Roots : forall base ks st, ~ In KRetbuf ks -> nm_find (key_term KRetbuf) (fst st) = None ->
    nm_find (key_term KRetbuf) (fst (fold_left (lower_slot base) ks st)) = None).
  { intros base ks. induction ks as [|k ks IH]; intros [slots i] N H; [exact H|].
    apply IH; [intro I; apply N; now right|]. cbn [lower_slot fst]. rewrite nm_find_add.
    destruct k; try exact H. exfalso. apply N. now left. }
  assert (Aliases : forall als src m, (forall b, ~ In (KRetbuf,b) als) -> nm_find (key_term KRetbuf) m = None ->
    nm_find (key_term KRetbuf) (add_alias_slots als src m) = None).
  { induction als as [|[k b] als IH]; intros src m N H; [exact H|]. cbn [add_alias_slots].
    apply IH; [intros a I; apply (N a); now right|]. destruct (nm_find _ src); [|exact H].
    rewrite nm_find_add. destruct k; try exact H. exfalso. apply (N b). now left. }
  unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection C as <-.
  unfold slot. cbn [rc_cx]. unfold build_rctx.
  destruct (fold_left plain_slot _ _) as [[slots locals] off] eqn:Placed.
  destruct (place_callee_saves _ _ _) as [saves size].
  destruct (fold_left (lower_slot _) _ _) as [out i] eqn:Done.
  apply Aliases; [exact A|]. change (nm_find (key_term KRetbuf) (fst (out,i)) = None).
  rewrite <- Done. apply Roots; [exact R|].
  change (nm_find (key_term KRetbuf) (fst (fst (slots,locals,off))) = None).
  rewrite <- Placed. apply Plain; [intro I; apply filter_In in I; tauto|apply nm_find_empty].
Qed.

Definition header rc := let cx := rc_cx rc in let base := cx_base cx in
  if rc_framed rc then
    [ins "mov" "q" [mem thread_top_frame "rdi"; reg "rax"];
     ins "mov" "q" [reg "rax"; mem (-base) "rbp"]] ++ origin_store cx "c" ++
    [ins "lea" "q" [mem (-base) "rbp"; reg "rax"];
     ins "mov" "q" [reg "rax"; mem thread_top_frame "rdi"]]
  else [].

Definition publish rc im := let cx := rc_cx rc in let base := cx_base cx in
  if rc_framed rc then
    let a := Address base in let o := Origin (origin_label (cx_name cx) "c") in
    let parent := put_slot (put_reg im RAX (link im)) base (link im) in
    let tagged := put_slot (put_reg parent RAX o) (base-8) o in
    put_link (put_reg tagged RAX a) a
  else im.

Section Frame.
Context (rc : rctx) (count : Z).
Hypothesis Ready : frame_ready rc count.

Lemma fields : (16 <=? cx_base (rc_cx rc)) = true /\ slot_test rc (cx_base (rc_cx rc)) = true /\
  slot_test rc (cx_base (rc_cx rc)-8) = true.
Proof.
  pose proof (base_bounds _ _ Ready). pose proof (base_aligned _ _ Ready) as Align.
  unfold slot_test,depth. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq.
  repeat split; try lia. apply Z.mod_divide in Align as [i I]; [|lia].
  apply Z.mod_divide; [lia|]. exists (i-1). lia.
Qed.

Lemma install f pl im : frame_encodable (rc_cx rc) ->
  compute rc (private_body f) (symbolic_labels (allocated_tail f pl rc)) im (header rc) = Some (publish rc im).
Proof.
  intro Fits. unfold header,publish. destruct (rc_framed rc); [|reflexivity].
  set (b := cx_base (rc_cx rc)). set (o := origin_label (cx_name (rc_cx rc)) "c").
  assert (Label : existsb (String.eqb o) (symbolic_labels (allocated_tail f pl rc)) = true).
  { apply existsb_exists. exists o. split; [|apply String.eqb_refl].
    unfold allocated_tail,origins. cbn zeta. rewrite !symbolic_labels_app.
    do 7 (apply in_or_app; right). apply in_or_app. left. apply in_or_app. right.
    apply in_or_app. left. right. now left. }
  destruct fields as [_ [Base Orig]]. fold b in Base,Orig.
  assert (Both : fits_signed S32 (-b) = true /\ fits_signed S32 (-(b-8)) = true).
  { pose proof (base_bounds _ _ Ready). unfold frame_encodable in Fits. rewrite !fits_signed_iff.
    change (size_modulus S32 / 2) with 2147483648. unfold b. lia. }
  assert (Store : forall d mid, fits_signed S32 (-d) = true -> slot_test rc d = true ->
    transfer rc (private_body f) (symbolic_labels (allocated_tail f pl rc)) mid (ins "mov" "q" [reg "rax";mem (-d) "rbp"]) =
      Some (put_slot mid d (registers mid RAX))).
  { intros d mid Fit Test. pose proof (decode_stack_store d "rax" RAX Fit eq_refl) as D.
    unfold ins in D |- *. cbn [transfer]. rewrite D. cbn [move store_source]. now rewrite Z.opp_involutive,Test. }
  assert (Rip : forall mid, transfer rc (private_body f) (symbolic_labels (allocated_tail f pl rc)) mid
    (ins "lea" "q" [rip o;reg "rax"]) = Some (put_reg mid RAX (Origin o))).
  { intro mid. pose proof (Amd64EmitHeader.decode_origin o "rax" RAX eq_refl) as D.
    unfold ins in D |- *. cbn [transfer]. now rewrite D,Label. }
  assert (Addr : forall mid, transfer rc (private_body f) (symbolic_labels (allocated_tail f pl rc)) mid
    (ins "lea" "q" [mem (-b) "rbp";reg "rax"]) = Some (put_reg mid RAX (Address b))).
  { intro mid. pose proof (Amd64EmitHeader.decode_frame_address b "rax" RAX (proj1 Both) eq_refl) as D.
    unfold ins in D |- *. cbn [transfer]. now rewrite D,Z.opp_involutive. }
  assert (Read : transfer rc (private_body f) (symbolic_labels (allocated_tail f pl rc)) im
    (ins "mov" "q" [mem thread_top_frame "rdi";reg "rax"]) = Some (put_reg im RAX (link im))) by reflexivity.
  unfold origin_store. fold b o. replace (eight - b) with (-(b-8)) by (unfold eight; lia).
  cbn [app compute]. rewrite Read,(Store b _ (proj1 Both) Base),Rip,(Store _ _ (proj2 Both) Orig),Addr.
  reflexivity.
Qed.

(** The private arguments arrive before the link changes. The other
    arguments arrive after it changes. Both groups respect the same
    boundary between temporary slots and the caller's saved words. *)
Lemma protected f rs mid out : slot (rc_cx rc) KRetbuf = None ->
  cx_name (rc_cx rc) = name_text (fn_name f) -> untouched rs ->
  intact rc (installed rc rs) mid -> intact rc (publish rc mid) out ->
  saved_image rc out = true /\ origin_image f rc out = true.
Proof.
  intros NoBuffer Name U [L [S R]] [L' [S' R']]. destruct (unchanged rc rs) as [Regs Top].
  rewrite Top in L. pose proof (base_bounds _ _ Ready) as Bounds.
  assert (Earlier : forall d, d <= cx_base (rc_cx rc)-16 -> ~ temporary_slot rc d ->
    slots out d = slots (installed rc rs) d).
  { intros d B N. rewrite S' by exact N. unfold publish. destruct (rc_framed rc); [|now apply S].
    cbn [slots put_link put_reg put_slot]. rewrite (proj2 (Z.eqb_neq d (cx_base (rc_cx rc)-8)) ltac:(lia)),
      (proj2 (Z.eqb_neq d (cx_base (rc_cx rc))) ltac:(lia)). now apply S. }
  assert (Old : forall d, d <= 0 -> slots out d = slots (start_image rs) d).
  { intros d D. rewrite Earlier; [exact (caller _ _ Ready _ _ D)|lia|]. intros [[B _] _]. lia. }
  assert (Save : forall d r, frame_word (rc_cx rc) d -> ~ temporary_slot rc d ->
    slots (installed rc rs) d = Original r -> saved_slot rc out d r = true).
  { intros d r [B A] N E. unfold saved_slot,slot_test,depth. rewrite Earlier by assumption || lia.
    rewrite E. cbn [same_source]. rewrite gpr_eqb_refl,!andb_true_iff,!Z.leb_le,Z.eqb_eq,!orb_true_iff. intuition lia. }
  assert (Thread : saved_slot rc out (thread_offset rc) RDI = true).
  { apply Save; [exact (word_bounds _ _ Ready _ _ (thread_at _ _ Ready))|intros [_ [N _]]; now apply N|].
    unfold installed. cbn [slots put_slot]. now rewrite Z.eqb_refl. }
  assert (Saves : forallb (fun rd => saved_slot rc out (snd rd) (home_register (fst rd))) (rc_saves rc) = true).
  { apply forallb_forall. intros [h d] I. apply Save; [exact (proj1 (save_bounds _ _ Ready _ _ I))| |exact (saved _ _ Ready _ _ _ I)].
    intros [_ [_ N]]. exact (N h I). }
  assert (Others : forallb (fun r => existsb (fun rd => hreg_eqb r (fst rd)) (rc_saves rc) ||
    same_source (registers out (home_register r)) (Original (home_register r))) callee_saved_hregs = true).
  { apply forallb_forall. intros h I. destruct (existsb _ _) eqn:E; [reflexivity|].
    assert (H : hreg_callee_saved h = true) by (destruct h; cbn [callee_saved_hregs In] in I; intuition discriminate).
    assert (N : ~ saved_register rc h).
    { unfold saved_register. intros InH%in_map_iff. destruct InH as (rd & <- & InH).
      apply Bool.diff_true_false. rewrite <- E. symmetry. apply existsb_exists. exists rd. split; [exact InH|apply RegsProof.hreg_eqb_refl]. }
    rewrite R' by assumption. assert (Eq : registers (publish rc mid) (home_register h) = registers mid (home_register h))
      by (unfold publish; destruct (rc_framed rc),h; reflexivity).
    rewrite Eq,R,Regs,U by assumption. cbn [same_source]. now rewrite gpr_eqb_refl. }
  unfold saved_image,origin_image. rewrite NoBuffer,(Old (-8) ltac:(lia)),(Old 0 ltac:(lia)),(thread_at _ _ Ready),Thread,Saves,Others,L'.
  unfold publish in S' |- *. destruct (rc_framed rc); [|now rewrite L].
  destruct fields as [Lo [Base Orig]]. rewrite Lo,Base,Orig.
  rewrite S' by (intros [[B _] _]; lia). rewrite S' by (intros [[B _] _]; lia).
  cbn [slots link put_link put_slot put_reg same_source].
  rewrite (proj2 (Z.eqb_neq (cx_base (rc_cx rc)) (cx_base (rc_cx rc)-8)) ltac:(lia)),!Z.eqb_refl,L,Name.
  cbn [same_source]. now rewrite !String.eqb_refl.
Qed.
End Frame.
