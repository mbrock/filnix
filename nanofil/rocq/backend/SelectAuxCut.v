(** A helper may change the heap before the processor saves its
    result. We separate the change in the retained objects from the
    writes to the caller's [[frame]]. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Machine Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectDriver
  SelectRuntime SelectInv SelectMap SelectMapKeep SelectAuxPrivate SelectLocalKeep SelectFragment SelectLocalHomes SelectMoves SelectRetained.
Import ListNotations.
Local Open Scope Z_scope.

Lemma grow w base u K m (K' : tracked) m' : mapped_slots w base K m u ->
  (forall x obj, K x -> object_region x (m_regions m) = Some obj ->
    K' x /\ exists next, object_region x (m_regions m') = Some next) ->
  (forall k i, handles K k i -> handles K' k i) -> mapped_slots w base K' m' u.
Proof.
  intros (Outer & Words & Rows & Cover) More Handles. split; [exact Outer|]. split.
  - intros p o Path i I. eapply classified_more; [intros; now split|exact More|exact Handles|exact (Words _ _ Path i I)].
  - split; [|exact Cover]. intros p o Path. destruct (Rows _ _ Path) as [Count Cells].
    split; [exact Count|]. intros i I. destruct (Cells i I) as (Good & Away & Items).
    split; [exact Good|]. split; [exact Away|]. cbn zeta. intros NZ j J.
    eapply classified_more; [intros; now split|exact More|exact Handles|exact (Items NZ j J)].
Qed.

Lemma prior_headers w md os rt (a : Amd64File.addresses rt (output_lines os)) c l s u v pl rc :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  active_frame w md os a c s l u -> SelectLocalState.live w md c l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> local_words rc (allocated_placement f pl rc) s u v ->
  headers f pl rc s v.
Proof.
  intros f sy State Alive Point Plan Ctx Words. eapply keep_headers; [|exact (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)|exact Words].
  eapply live_headers; [exact Alive|exact (here _ _ _ _ _ _ _ _ State)|exact Point|exact Plan|exact Ctx].
Qed.

Definition result_words md f pl rc s u v := local_objects f = [] \/
  headers f pl rc s u /\ untouched_words (lo_place (layout_of md) f) s u v.

(** A helper can change the heap and the result moves can overwrite
    temporaries. Both leave the local's shadow words in place. *)
Lemma result_homes w md os rt (a : Amd64File.addresses rt (output_lines os)) c l s u t v pl rc K ro next K' ro' :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  active_frame w md os a c s l u -> SelectRep.active md s next v ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  local_homes w md c l u K ro -> lf_fn (lc_frame next) = f ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall x n b, In (x,n) (local_objects f) -> lookup x (lf_locals (lc_frame l)) = Some (Some b) ->
    forall i, 0 <= i -> 8*i+8 <= n -> m_aux (lc_mem next) (addr b+8*i) = m_aux (lc_mem l) (addr b+8*i)) ->
  local_words rc (allocated_placement f pl rc) s u t -> untouched_words (lo_place (layout_of md) f) s t v ->
  (forall lw cap, home_lower w K (lc_mem l) ro u lw cap -> home_lower w K' (lc_mem next) ro' v lw cap) ->
  local_homes w md c next v K' ro'.
Proof.
  intros f sy State Active Plan Ctx Homes Fn Locals Aux Before After Move.
  refine (keep_homes _ _ _ _ _ _ _ _ _ _ _ s (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State))
    (SelectLocalState.active_base _ _ _ _ Active) Homes Fn Locals _ Aux Move).
  intros p' r P C _. fold f sy in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  split; [exact (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)|].
  unfold layout_of in After. cbn [allocated_layout lo_place] in After. unfold function_placement in After.
  fold sy in After. rewrite Plan,Ctx in After. intros d Safe Away Scratch.
  rewrite (After d (slot_align _ _ _ _ Safe) Away). now apply Before.
Qed.

Lemma registers w md c l u v K ro : bytes v = bytes u -> mapped v = mapped u ->
  get_reg Amd64Word.S64 RBP v = get_reg Amd64Word.S64 RBP u ->
  local_homes w md c l u K ro -> local_homes w md c l v K ro.
Proof.
  intros B M BP Homes.
  intros pl rc P C F y k d o e Y E T X i I. rewrite B,BP.
  eapply home_change; [exact (Homes pl rc P C F y k d o e Y E T X i I)|reflexivity|auto|auto|auto|].
  intros q Q. now rewrite B,M.
Qed.
