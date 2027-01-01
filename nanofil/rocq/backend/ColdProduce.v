(** A helper picks the outcome and memory before the caller installs
    the result. We attach the atomic frame to that choice and keep it
    through the allocated return step. *)
From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate ExternalMachine Single.
From Backend Require Import Amd64Machine Amd64Flow Amd64File Located LocatedAllocation
  SelectTerms SelectRuntime SelectImport SelectLibrary SelectStack SelectDriver SelectImportResult
  OpenIR LinkedIR OpenLocated ColdLinked.
From Backend Require ProviderReply ColdAtomic PrivateHeap.
Import ListNotations.

Section Produce.
Variable extra : list ptr.
Variable L : links.
Local Abbreviation E := (framed extra L).

Definition leaf : OpenIR.effect := fun ge site xs m o t =>
  E_roots extra ge site xs m o t /\ ColdAtomic.frame extra ge xs m t.

Lemma helper ge site xs m o t s J ro u v : ProviderReply.helper s J ro m u t v ->
  E_roots extra ge site xs m o t -> accepted leaf ge site xs m o t.
Proof.
  intros (mid & _ & _ & _ & Change) Safe. split.
  - split; [exact Safe|]. intros p No x Cell Align.
    destruct Change as [[-> _]|(b & r & a & z & value & _ & _ & _ & _ & _ & _ & -> & _)]; reflexivity.
  - exact (E_safe_boundary _ _ _ _ _ _ (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Safe)).
Qed.

(** The provider proves this answer while it still has the store
    witness. A stopped helper has no output memory to frame. *)
Theorem answer w {rt code} (a : addresses rt code) ge site b xs m pc u F D v o t s J ro :
  let k := address_of a (S pc) in
  call_helper rt (symbol_name b) u = Some v ->
  library_delivery F (rebind w D) (invoke b xs m u k) k v site o t ->
  ProviderReply.helper s J ro m u t v -> E_roots extra ge site xs m o t ->
  library_answer w a ge leaf site b xs m pc u F D.
Proof.
  intros k Go Delivered Step Safe. unfold library_answer. cbv zeta. rewrite Go.
  exists o,t. exact (conj Delivered (helper _ _ _ _ _ _ _ _ _ _ _ Step Safe)).
Qed.

Lemma accept ge site xs m o t : L ge (site_name site) = None ->
  accepted leaf ge site xs m o t -> accepted E ge site xs m o t.
Proof.
  intros Miss [Reply Boundary]. split; [|exact Boundary]. exists O. cbn [depth]. now rewrite Miss.
Qed.

(** A caller can use the old receipt and the stronger history without
    picking a second result from the library contract. *)
Theorem success w {rt code} (a : addresses rt code) ge site b xs m pc u F D v :
  let k := address_of a (S pc) in
  L ge (site_name site) = None -> library_answer w a ge leaf site b xs m pc u F D ->
  call_helper rt (symbol_name b) u = Some v ->
  exists o t, library_delivery F (rebind w D) (invoke b xs m u k) k v site o t /\
    accepted E ge site xs m o t /\ accepted (E_link_roots extra L) ge site xs m o t.
Proof.
  intros k Miss Reply Go. unfold library_answer in Reply. cbv zeta in Reply. rewrite Go in Reply.
  destruct Reply as (o & t & Delivery & Safe). pose proof (accept _ _ _ _ _ _ Miss Safe) as A.
  exists o,t. split; [exact Delivery|]. split; [exact A|].
  exact (conj (linked extra L _ _ _ _ _ _ (proj1 A)) (proj2 A)).
Qed.

Lemma install md ge root l site xs m v o st e :
  let lo := layout_of md in let lf := lc_frame l in let pm := lo_place lo (lf_fn lf) in
  let old := view pm (lf_store lf) in
  open_lreachable E ge lo root l -> open_site ge (config_of lo l) site ->
  map_option (arg_x ge old) (site_args site) = Some xs ->
  accepted E ge site xs (lc_mem l) o m -> returned_env (site_result site) o old = Some e ->
  writes pm (result_names (site_result site)) old e (refresh (lf_store lf) v) st ->
  open_lreachable E ge lo root (resume_at l site m st).
Proof.
  intros lo lf pm old Path Site Args [Eff _] Bind Write. eapply rt_trans; [exact Path|].
  apply rt_step. exact (bind_import E md ge l site xs m v Site Args o st e Eff Bind Write).
Qed.

(** A compiled return uses the callee's own history. The largest
    crossing depth on that finite path suffices for the whole body. *)
Lemma deeper n k : (n <= k)%nat -> includes (depth extra L n) (depth extra L k).
Proof.
  revert k. induction n as [|n IH]; intros [|k] Le ge site xs m o t Run; try lia;
    cbn [depth] in Run |- *; destruct (L ge (site_name site)) as [[dst f]|]; try contradiction; try exact Run.
  destruct Run as (Name & Found & Body). split; [exact Name|]. split; [exact Found|].
  exact (lift_crossing _ _ (IH k ltac:(lia)) _ _ _ _ _ _ _ Body).
Qed.

Lemma finite dst c d : open_reachable E dst c d -> exists n, open_reachable (depth extra L n) dst c d.
Proof.
  intro Path. induction Path.
  - destruct H as [c d Step|c site xs o t e Site Args [n R] Bind].
    + exists O. now apply rt_step,open_core.
    + exists n. apply rt_step. eapply open_return; eassumption.
  - exists O. apply rt_refl.
  - destruct IHPath1 as [n A], IHPath2 as [k B]. exists (Nat.max n k). eapply rt_trans.
    + exact (lift_path _ _ (deeper _ _ (Nat.le_max_l n k)) _ _ _ A).
    + exact (lift_path _ _ (deeper _ _ (Nat.le_max_r n k)) _ _ _ B).
Qed.

Theorem compiled ge site xs m o t dst f : L ge (site_name site) = Some (dst,f) ->
  fn_name f = site_name site -> find_fn dst (site_name site) = Some (Semantics.Defined f) ->
  crossing E dst f site xs m o t -> E ge site xs m o t.
Proof.
  intros Link N F (ys & words & fr & fuel & ir & raw & Conv & Frame & Neg & Path & Post).
  destruct (finite _ _ _ Path) as [n Run]. exists (S n). cbn [depth]. rewrite Link.
  split; [assumption|]. split; [assumption|]. exists ys,words,fr,fuel,ir,raw. auto 6.
Qed.

Theorem cut md ge f xs m fuel init first l : valid md = Some true -> plain_module md ->
  no_dropped_reads md -> ge_module ge = md -> In (IFunc f) md ->
  starts (layout_of md) f xs m fuel init first -> open_lreachable E ge (layout_of md) first l ->
  exists last, open_reachable E ge init last /\ c_mem last = lc_mem l.
Proof.
  intros V Plain Reads Env Member Start Path.
  destruct (allocated_cut E md V Plain Reads _ _ _ _ _ _ _ Env Member Start _ Path) as (last & Run & Inv & _).
  exists last. split; [exact Run|now inversion Inv].
Qed.
End Produce.
