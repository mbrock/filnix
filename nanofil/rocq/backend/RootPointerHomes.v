(** The private [[frame]] holds local pointers, but the public adapter
    accounts for the objects they name. Saving a new pointer must leave
    those locals and their shadow words intact. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Machine Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectDriver
  SelectRuntime SelectInv SelectMap SelectMapKeep SelectAuxPrivate SelectLocalKeep SelectFragment SelectLocalHomes SelectMoves SelectRetained.
Import ListNotations.
Local Open Scope Z_scope.

Lemma prior_headers w md os rt (a : Amd64File.addresses rt (output_lines os)) c inner l s u v pl rc :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  active_frame w md os a inner s l u -> SelectLocalState.live w md c l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> local_words rc (allocated_placement f pl rc) s u v ->
  headers f pl rc s v.
Proof.
  intros f sy State Alive Point Plan Ctx Words. eapply keep_headers; [|exact (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)|exact Words].
  eapply live_headers; [exact Alive|exact (here _ _ _ _ _ _ _ _ State)|exact Point|exact Plan|exact Ctx].
Qed.

(** A helper can change the heap and the result moves can overwrite
    temporaries. Both leave the local's shadow words in place. *)
Lemma result_homes w md os rt (a : Amd64File.addresses rt (output_lines os)) c inner l s u t v pl rc K ro next K' ro' :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  active_frame w md os a inner s l u -> SelectRep.active md s next v ->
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
