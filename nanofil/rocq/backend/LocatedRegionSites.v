(** The IR can change the region table at a call or an allocation.
    The compiler keeps each of these instructions separate, even when
    it combines nearby checks and accesses. This lets us recover the
    original call from its position in the selected block. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Semantics.
From Backend Require Import Plan Fuse Abi Regs LocatedBranch SelectLayout SelectDriver
  SelectAccessSource SelectDirect LocatedRestrictions.
Import ListNotations.
Local Open Scope nat_scope.

Definition changes i := match i with
  | Let _ _ (Alloc _) _ | LocalAlloc _ _ | Call _ (Global _) _ => True
  | _ => False end.

(** A check can absorb a raw access, but it cannot absorb a call
    by name or an allocation. *)
Lemma separate xs fi i : fusion xs fi -> In i xs -> changes i -> xs = [i] /\ fi = FPlain i.
Proof.
  intros F Here Kind. destruct F as [single pr j rest fi take Step].
  destruct Here as [<-|Tail].
  - destruct j; try contradiction.
    + destruct o; try contradiction. destruct k; cbn [fused_step reusable fused_inst not_emitted] in Step;
        try discriminate; injection Step as <- <-; auto.
    + destruct callee; try contradiction. injection Step as <- <-; auto.
    + injection Step as <- <-; auto.
  - destruct take; [|contradiction]. destruct rest as [|h rest]; [contradiction|].
    destruct Tail as [<-|[]]. unfold fused_step in Step.
    match type of Step with (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] end.
    + destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
    + assert (No : forall s q p, proven_access s h q p = None).
      { intros. destruct h; try contradiction; try reflexivity.
        destruct o; try contradiction. destruct k; reflexivity. }
      unfold fused_inst in Step. repeat match type of Step with
      | (match proven_access ?s ?a ?q ?p with _ => _ end) = _ => destruct (proven_access s a q p) eqn:Access
      | (if ?x then _ else _) = _ => destruct x
      | (match ?v with _ => _ end) = _ => destruct v
      end; try discriminate; try contradiction.
      all: rewrite No in Access; discriminate.
Qed.

Definition effect i pi := match i with
  | Let _ _ (Alloc _) _ => pi = PInst (FPlain i)
  | LocalAlloc x _ => pi = PAbi [AInitializeLocal x]
  | Call _ (Global _) _ => exists acts t r args, pi = PAbi acts /\ In (AInvoke t r args) acts
  | _ => False end.

Lemma planned_effect xs pi i : planned xs pi -> In i xs -> changes i -> xs = [i] /\ effect i pi.
Proof.
  intros (fi & sy & payload & reads & F & L) Here Kind.
  destruct (separate _ _ _ F Here Kind) as [-> ->]. split; [reflexivity|].
  destruct i; try contradiction.
  - destruct o; try contradiction. destruct k; injection L as <-; reflexivity.
  - destruct callee; try contradiction. cbn [lower_inst] in L.
    destruct (call_symbol_signature _ _); [|discriminate].
    destruct (direct_target _ _ _) as [t|]; [|discriminate].
    destruct (fast_result _) as [[res dst]|]; [|discriminate]. injection L as <-.
    cbn [effect]. destruct (small_copy _ _ _ _); eexists _,t,res,(fast_args args); split; [reflexivity|simpl; auto|reflexivity|simpl; auto].
  - injection L as <-. reflexivity.
Qed.

Lemma selected_effect xs e i : selected_chunk xs e -> In i xs -> changes i ->
  xs = [i] /\ exists ix pi, e = EPlain ix pi /\ effect i pi.
Proof.
  intros Pick Here Kind. destruct Pick as [ys ix pi P|ys zs reads ix pi qi e P Q Step].
  - destruct (planned_effect _ _ _ P Here Kind) as [-> E]. split; [reflexivity|eauto].
  - apply in_app_iff in Here. destruct Here as [Y|Z].
    + destruct (planned_effect _ _ _ P Y Kind) as [_ E].
      destruct i; try contradiction; [destruct o|destruct callee|]; try contradiction;
        cbn [effect] in E; try destruct E as (? & ? & ? & ? & E & _); subst pi; discriminate.
    + destruct (planned_effect _ _ _ Q Z Kind) as [_ E].
      destruct i; try contradiction; [destruct o|destruct callee|]; try contradiction;
        cbn [effect] in E; try destruct E as (? & ? & ? & ? & E & _); subst qi;
        unfold try_fuse_flight in Step; repeat match type of Step with
        | (match ?v with _ => _ end) = _ => destruct v
        end; discriminate.
Qed.

(** Counting source instructions locates the selected operation even
    when an earlier operation consumed more than one instruction. *)
Lemma at_offset xs es pre i post : covers selected_chunk xs es -> xs = pre ++ i :: post -> changes i ->
  exists k ix pi, nth_error es k = Some (EPlain ix pi) /\
    preceding (firstn k es) = length pre /\ effect i pi.
Proof.
  intro Cover. revert pre. induction Cover as [|ys e rest es Pick Tail IH]; intros pre Eq Kind.
  - destruct pre; discriminate.
  - symmetry in Eq. apply app_eq_app in Eq as (mid & [[Left Right]|[Left Right]]).
    + destruct (IH mid Right Kind) as (k & ix & pi & N & Count & E).
      exists (S k),ix,pi. split; [exact N|]. split; [|exact E].
      change (source_count e + preceding (firstn k es) = length pre).
      now rewrite Count, <- (selected_length _ _ Pick), Left, length_app.
    + destruct mid as [|h mid].
      * rewrite app_nil_r in Left. subst pre. destruct (IH [] (eq_sym Right) Kind) as (k & ix & pi & N & Count & E).
        exists (S k),ix,pi. split; [exact N|]. split; [|exact E].
        change (source_count e + preceding (firstn k es) = length ys).
        now rewrite Count, Nat.add_0_r, (selected_length _ _ Pick).
      * injection Right as <- _. assert (Here : In i ys) by (rewrite Left; apply in_or_app; right; now left).
        destruct (selected_effect _ _ _ Pick Here Kind) as [One (ix & pi & -> & E)].
        exists 0,ix,pi. split; [reflexivity|]. split; [|exact E].
        destruct pre; [reflexivity|]. rewrite One in Left. injection Left as _ Bad.
        destruct pre; discriminate.
Qed.

Lemma join_groups gs xs es : Forall interval gs -> covers selected_chunk xs es ->
  covers selected_chunk (prepared_insts (flat_map source gs) ++ xs) (flat_map chosen gs ++ es).
Proof.
  intros Groups End. induction Groups as [|g gs First More IH]; [exact End|].
  cbn [flat_map]. unfold prepared_insts. rewrite flat_map_app, <- !app_assoc.
  unfold interval,prepared_insts in First. induction First; [exact IH|].
  rewrite <- app_assoc. constructor; assumption.
Qed.

(** The jump can absorb a comparison and one arithmetic operation.
    Neither of them can change the region table. *)
Lemma hidden_safe es j out ej i : changes i -> branch_form es j out ej ->
  forall tail, es = tail ++ out -> forall ix pi, In (EPlain ix pi) tail -> ~ effect i pi.
Proof.
  intros Kind Branch. destruct Branch; intros tail Eq ix pi Here.
  - apply (app_inv_tail es [] tail) in Eq. subst. contradiction.
  - apply (app_inv_tail es [EPlain i0 (PInst (FPlain (Let d W (Cmp c k) [x;y])))] tail) in Eq.
    subst tail. destruct Here as [Eq|[]]. injection Eq as _ <-.
    destruct i; try contradiction; [destruct o|destruct callee|]; try contradiction;
      cbn [effect]; first [intros (? & ? & ? & ? & Bad & _); discriminate | discriminate].
  - apply (app_inv_tail es [EPlain i0 (PInst (FPlain (Let d W (Cmp c k) [Tmp x;y])));
      EPlain j (PInst (FPlain (Let x h o args)))] tail) in Eq.
    subst tail. destruct Here as [Eq|[Eq|[]]]; injection Eq as _ <-; destruct i; try contradiction;
      [destruct o0|destruct callee| |destruct o0|destruct callee|]; try contradiction;
      cbn [effect]; try solve [intros (? & ? & ? & ? & Bad & _); discriminate | discriminate].
    intros Bad. injection Bad as _ _ Op _. subst o. destruct h; discriminate.
Qed.

Lemma visible pl b eb gs pre i post : aligned pl b eb gs ->
  b_insts b = pre ++ i :: post -> changes i ->
  exists k ix pi, nth_error (eb_insts eb) k = Some (EPlain ix pi) /\
    call_suffix b eb k = i :: post /\ effect i pi.
Proof.
  intros (_ & _ & Body & Code & _ & End & Groups) Src Kind.
  assert (Hidden : exists tail, covers selected_chunk (prepared_insts (residual b gs)) tail /\
    forall ix pi, In (EPlain ix pi) tail -> ~ effect i pi).
  { unfold ending in End. destruct (eb_jump eb).
    { exists []. rewrite (proj2 End). split; [constructor|contradiction]. }
    all: destruct End as (tail & C & Branch); exists tail; split; [exact C|];
      intros ix pi Here; apply (hidden_safe _ _ _ _ _ Kind Branch (rev tail) (rev_app_distr _ _) ix pi);
      exact (proj1 (in_rev _ _) Here). }
  destruct Hidden as (tail & C & Safe). pose proof (join_groups _ _ _ Groups C) as Cover.
  unfold prepared_insts in Cover. rewrite <- flat_map_app, <- Body, <- Code, Src, flat_map_app in Cover.
  assert (Head : prepared_insts (i::post) = i :: prepared_insts post /\ seek 0 (i::post) = i::post).
  { destruct i; try contradiction; [destruct o; try contradiction; destruct k|destruct callee; try contradiction|]; auto. }
  destruct (at_offset _ _ (prepared_insts pre) i (prepared_insts post) Cover
    ltac:(exact (f_equal (app (prepared_insts pre)) (proj1 Head))) Kind) as (k & ix & pi & N & Count & E).
  destruct (lt_dec k (length (eb_insts eb))) as [Lt|Ge].
  - rewrite nth_error_app1 in N by exact Lt. exists k,ix,pi. split; [exact N|]. split; [|exact E].
    rewrite firstn_app in Count. replace (k - length (eb_insts eb)) with 0 in Count by lia.
    rewrite firstn_O, app_nil_r, <- source_length in Count.
    unfold call_suffix. rewrite Count,Src,seek_app. exact (proj2 Head).
  - rewrite nth_error_app2 in N by lia. contradiction (Safe ix pi (nth_error_In _ _ N)).
Qed.

(** The original instructions cannot ask for fresh storage or call
    an external deallocator. This is the only place where we need
    the restriction on the families that selection accepts. *)
Definition internal md i := match i with
  | Let _ _ (Alloc _) _ | LocalAlloc _ _ => False
  | Call _ (Global name) _ => exists g, find_direct name md = Some (Defined g)
  | _ => True end.

Definition fixed_regions md := forall f, In (IFunc f) md ->
  variadic_func f = false /\ forall b, In b (fn_blocks f) -> forall i, In i (b_insts b) -> internal md i.

Theorem restricted_sites family md : all_in_family family md = true ->
  (forall x, family md x = true -> restricted md x) -> fixed_regions md.
Proof.
  intros All Restrict f Member. apply In_nth_error in Member as [idx At].
  assert (Piece : In (items_of (module_symbols md) idx (IFunc f)) (pieces md)).
  { apply numbered_in. exists idx,(IFunc f). split; [exact At|now left]. }
  unfold all_in_family in All. rewrite forallb_forall in All. pose proof (All _ Piece) as Valid.
  cbn [items_of] in Valid. destruct (setjmp_func f) eqn:S; [discriminate|].
  destruct (lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
  match type of Valid with context [match ?ctx with Some _ => Some (function_items _ _ _ _) | _ => _ end] =>
    destruct ctx as [rc|]; [|discriminate] end.
  assert (Ok : forall a, In (Item idx f pl rc a) (function_items idx f pl rc) -> restricted md (Item idx f pl rc a)).
  { intros a Here. apply Restrict. rewrite forallb_forall in Valid. exact (Valid _ Here). }
  split; [exact (Ok Entry (or_introl eq_refl))|].
  intros b B i I. assert (Kind : changes i \/ internal md i).
  { destruct i; try (right; exact Logic.I); [destruct o|destruct callee|]; first [left; exact Logic.I | right; exact Logic.I]. }
  destruct Kind as [Kind|Done]; [|exact Done]. apply In_nth_error in B as [n B].
  destruct (block_groups _ _ _ _ (lower_aligned _ _ _ Lower) B) as (eb & gs & Block & Align).
  apply in_split in I as (pre & post & Src).
  destruct (visible _ _ _ _ _ _ _ Align Src Kind) as (k & ix & pi & N & Suffix & Effect).
  assert (R : restricted md (Item idx f pl rc (Instruction n eb k (EPlain ix pi)))).
  { apply Ok. right. apply in_or_app. right. apply numbered_in. exists n,eb. split; [exact Block|].
    apply in_or_app. right. apply in_or_app. left. apply numbered_in. exists k,(EPlain ix pi). split; [exact N|now left]. }
  destruct i; try contradiction.
  - destruct o; try contradiction. cbn [effect] in Effect. subst pi. exact R.
  - destruct callee; try contradiction. destruct Effect as (acts & t & res & xs & -> & Invoke).
    destruct (proj2 R _ _ _ Invoke b B) as (r' & name & actual & tail & g & Call & Direct).
    rewrite Suffix in Call. injection Call as _ <- _ _. now exists g.
  - cbn [effect] in Effect. subst pi. exact (proj1 R _ eq_refl).
Qed.
