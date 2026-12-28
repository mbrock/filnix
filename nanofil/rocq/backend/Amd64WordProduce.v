(** The compiler can return an explanation alongside
    a function. It numbers the temporaries, runs register
    allocation and computes the live sets once for the
    whole graph. The listing is the ordinary allocated
    output. The explanation lets the checker test that
    listing without searching for an invariant. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64StaticUsesLines
  Amd64WordContract Amd64Survives Amd64AllocatedCollision Amd64Machine
  Amd64AuditOperand Amd64AuditClaims Amd64AuditInterface Amd64AuditSafety Amd64AuditArrival
  Amd64EmitAllocation Amd64EmitLiveness Amd64EmitEdges Amd64EmitListing
  Amd64EmitFunction Amd64WordSubset Amd64WordEvidence Amd64WordSelection
  Amd64WordBody Amd64WordIncoming Amd64WordEmitter Amd64WordCompiler Amd64WordRecognize.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Sharing the analysis

    An extracted program evaluates a function each time
    it is called. We put the two liveness maps and the
    label index outside the functions that read them. *)

Definition shared_context md f p pl tm rm :=
  let facts := native_facts md f in
  let labels := block_numbers pl in
  let live := reg_sets rm (numbered_blocks pl tm) in
  let save := retain rm (pointer_number tm p) in
  let live_in := fun l =>
    match nm_find l labels with
    | Some i => match live with Some (lin,_,_) => nset_at i lin | None => [] end
    | None => []
    end in
  let live_out := fun l =>
    match nm_find l labels with
    | Some i => match live with Some (_,lout,_) => nset_at i lout | None => [] end
    | None => []
    end in
  BodyContext
    (fun l => word_spans RCX RDX (facts l))
    (fun l => save (live_in l))
    (fun eb => save (names_to_tids tm (ejump_uses (eb_jump eb)) ++ live_out (eb_label eb))).


Lemma shared_context_eq md f p pl tm rm :
  shared_context md f p pl tm rm = body_context_for md f p pl tm rm.
Proof.
  unfold shared_context, body_context_for, header_live, jump_live, at_header, at_exit,
    live_at_jump. reflexivity.
Qed.

Definition shared_rows md f p pl rc tm rm :=
  let init := entry_plan f pl in
  let gen := word_producer rc p (shared_context md f p pl tm rm) in
  function_table rc gen pl init (entry_rows rc p f init).

Lemma shared_rows_eq md f p pl rc tm rm :
  shared_rows md f p pl rc tm rm = emitted_rows md f p pl rc tm rm.
Proof. unfold shared_rows. rewrite shared_context_eq. reflexivity. Qed.

Record explanation := Explanation {
  listing : list line;
  convention : interface;
  certificate : list (option knowledge)
}.

Definition accepts e :=
  let spec := convention e in
  arrival_table (bounds spec) (listing e) (symbol spec) (context spec) (certificate e).


(** ## Explaining an allocation

    We choose the frame flag by the same test as the
    emitter. The proof about arbitrary register maps
    covers both outcomes. *)

Definition chosen_context sy f pl cm ns rm :=
  let build := assigned_context sy f pl (rev' ns) cm rm in
  build (lines_reach_safepoint (reblocks_lines_acc (build true) (allocated_blocks pl) [])).

Definition explain_map md sy f p pl tm cm ns rm :=
  let rc := chosen_context sy f pl cm ns rm in
  Explanation (allocated_listing f pl rc) (from_plan pl (rc_cx rc))
    (shared_rows md f p pl rc tm rm).

Theorem explain_map_checked md sy f p pl tm cm ns count rm :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  Amd64WordBudget.fits_budget f -> lower_function sy f = Some pl ->
  numbering f = (tm,cm,ns,count) ->
  valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true ->
  accepts (explain_map md sy f p pl tm cm ns rm) = true.
Proof.
  intros Valid Fn Sub Fits Lower Numbers Alloc.
  unfold explain_map, accepts. cbn [listing convention certificate].
  rewrite shared_rows_eq.
  unfold chosen_context. exact (accepted_map_checked _ _ _ _ _ _ _ _ _ _ _
    Valid Fn Sub Fits Lower Numbers Alloc).
Qed.

Definition explain_plan md sy f p pl :=
  let '(tm,cm,ns,_) := numbering f in
  option_map (explain_map md sy f p pl tm cm ns) (choose_registers f pl tm cm).

Definition explain md sy f :=
  if native_word f then
    match fn_params f, lower_function sy f with
    | (P,p) :: _, Some pl => explain_plan md sy f p pl
    | _,_ => None
    end
  else None.

Lemma explained_context sy f pl :
  allocated_context sy f pl =
  let '(tm,cm,ns,_) := numbering f in
  option_map (chosen_context sy f pl cm ns) (choose_registers f pl tm cm).
Proof.
  unfold allocated_context. fold (numbering f).
  destruct (numbering f) as [[[tm cm] ns] count].
  fold (numbered_blocks pl tm) (parameters f tm) (choose_registers f pl tm cm).
  destruct (choose_registers f pl tm cm); reflexivity.
Qed.

Lemma explain_plan_listing md sy f p pl :
  option_map listing (explain_plan md sy f p pl) = function_code_allocated sy f pl.
Proof.
  rewrite allocation_listing, explained_context. unfold explain_plan.
  destruct (numbering f) as [[[tm cm] ns] count].
  destruct (choose_registers f pl tm cm); reflexivity.
Qed.


(** ## The ordinary compiler and the producer

    Projecting the lines of the result gives the original
    compiler, including the cases where it declines a plan.
    The second theorem identifies the interface and table
    for exactly the lines that the producer returned. *)

Theorem explain_listing md sy f :
  option_map listing (explain md sy f) =
  if native_word f then item_code_allocated sy (IFunc f) else None.
Proof.
  unfold explain. destruct (native_word f) eqn:Test; [|reflexivity].
  apply native_word_spec in Test as [_ [p Sub]].
  cbn [item_code_allocated]. rewrite (proj1 (supported_convention _ _ Sub)).
  destruct (lower_function sy f) as [pl|].
  - destruct (proj1 Sub) as (tail & -> & _); apply explain_plan_listing.
  - now destruct (proj1 Sub) as (tail & -> & _).
Qed.

Lemma explain_plan_eq md sy f p pl rc rows :
  word_parameters p (fn_params f) ->
  allocated_context sy f pl = Some rc -> certify md f pl rc = Some rows ->
  explain_plan md sy f p pl =
    Some (Explanation (allocated_listing f pl rc) (from_plan pl (rc_cx rc)) rows).
Proof.
  intros Params Built Produced. rewrite explained_context in Built.
  unfold certify in Produced. unfold explain_plan.
  destruct (numbering f) as [[[tm cm] ns] count].
  destruct (choose_registers f pl tm cm) as [rm|]; [|discriminate].
  injection Built as <-. cbn [option_map]. unfold explain_map. rewrite shared_rows_eq.
  destruct Params as (tail & One & _); rewrite One in Produced; now injection Produced as <-.
Qed.

Theorem explain_checked md sy f e :
  valid md = Some true -> In (IFunc f) md -> explain md sy f = Some e ->
  item_code_allocated sy (IFunc f) = Some (listing e) /\
  function_interface sy f = Some (convention e) /\
  accepts e = true.
Proof.
  intros Valid Fn Produced.
  pose proof (explain_listing md sy f) as Lines. rewrite Produced in Lines.
  unfold explain in Produced. destruct (native_word f) eqn:Test; [|discriminate].
  symmetry in Lines. split; [exact Lines|].
  apply native_word_spec in Test.
  destruct (ordinary_checked _ _ _ _ Valid Fn Test Lines)
    as (pl & rc & spec & rows & Lower & Built & Emit & Spec & Rows & Checked).
  destruct Test as [_ [p Sub]].
  rewrite Lower in Produced.
  pose proof (explain_plan_eq _ _ _ _ _ _ _ (proj1 Sub) Built Rows) as Same.
  assert (Result : explain_plan md sy f p pl = Some e).
  { destruct (proj1 Sub) as (tail & One & _); now rewrite One in Produced. }
  rewrite Same in Result. injection Result as <-.
  rewrite Spec. unfold function_interface, selected_emitter in Spec.
  rewrite Lower, (proj1 (supported_convention _ _ Sub)),
    (proj1 (word_plan _ _ _ _ _ Valid Fn Sub Lower)), Built in Spec.
  injection Spec as <-. split; [reflexivity|exact Checked].
Qed.


Corollary explained_safety md sy f code :
  valid md = Some true -> In (IFunc f) md -> native_word f = true ->
  item_code_allocated sy (IFunc f) = Some code ->
  exists e, explain md sy f = Some e /\ listing e = code /\
    function_interface sy f = Some (convention e) /\ accepts e = true /\
    safe_entry sy f (convention e) code.
Proof.
  intros Valid Fn Test Emit.
  pose proof (explain_listing md sy f) as Lines. rewrite Test, Emit in Lines.
  destruct (explain md sy f) as [e|] eqn:Produced; [|discriminate].
  injection Lines as <-.
  destruct (explain_checked _ _ _ _ Valid Fn Produced) as [_ [Spec Checked]].
  exists e. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Spec|]. split; [exact Checked|].
  exact (entry_permissions _ _ _ _ Spec (arrival_table_sound _ _ _ _ _ Checked)).
Qed.
