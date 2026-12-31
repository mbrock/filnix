(** The caller needs its stack intact when the other file returns.
    We check which bytes it protects just before the callee starts.
    They run from the byte above the new return address through the
    last byte of the caller's own return address. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks
  Amd64StaticUsesLines Amd64Survives Gimso Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory
  Amd64Procedure SelectRep SelectFootprint SelectRuntime PlainHandles SelectTerms SelectStubExample SelectNine
  SelectLinkExample SelectStack SelectRetained SelectContext SelectMap SelectMapOrigin
  SelectCrossEntry SelectCrossRun SelectCrossImage SelectCrossMap.
From Backend Require SelectImport.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectFramedSafety SelectCrossCut SelectCrossExample SelectMapStack.
From Backend Require SelectInv.
From Backend Require SelectCrossPair FunctionImage OverrideExample ImagePolicy OverrideReplay.
Section Request.
Variable choices : list havoc.
Definition at_call := snd (OverrideReplay.replay 19 choices).
Definition start := push_address at_call (sample_address 34).
Definition child := mkFunctionCall impl SelectNine.Body.nine [WInt 0] ArenaEntry.m start.
Definition result := snd (OverrideReplay.replay 35 choices).
Definition saved_bytes := Footprint (fun x => 131360 <= x < 131408) (fun _ _ => False).
Definition frame := Context input (lent call) (sample_address 34) [131360] saved_bytes (plain (fun _ => False))
  (fun _ => false) (arrays_of start) (args_of SelectNine.Body.nine).

Lemma image_bytes : forallb (fun x => (bytes start x =? image x) && (bytes result x =? image x)) fixed_bytes = true.
Proof. vm_compute. reflexivity. Qed.

Lemma retained_image v : v = start \/ v = result ->
  retained shared input ArenaEntry.m v (kept frame) (readonly frame) (arrays frame).
Proof.
  intros Which. assert (Bytes : forall x, fixed x \/ metadata shared x -> bytes v x = image x /\ mapped v x = true).
  { intros x X. pose proof (proj1 (forallb_forall _ _) image_bytes x (fixed_addresses _ X)) as Read.
    rewrite andb_true_iff,!Z.eqb_eq in Read. destruct Which as [->| ->]; split; try reflexivity; tauto. }
  constructor.
  - split; [split; [reflexivity|intros x X; apply Bytes; now left]|].
    intros x X. exact (proj1 (Bytes x (or_intror X))).
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros g Bad. contradiction.
  - intros t Map Change. constructor; intros; contradiction.
  - intros n g flag. discriminate.
  - intros x P b obj Bad. contradiction.
  - apply empty_shadows.
  - intros x X. apply Bytes. now right.
Qed.

Lemma pushed : entered frame shared child.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; reflexivity|].
  split; [reflexivity|]. split; [right; intros i [Bad|[]]; discriminate|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; easy|].
  split; [exact (retained_image _ (or_introl eq_refl))|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split; [intros p cap Bad; contradiction|].
  split; [apply plain_separated; intros x X b obj Bad; contradiction|]. split; [exact (initial_bytes _ _ _ caller_ready)|].
  destruct (initial_regions _ _ _ caller_ready) as [Fit Empty]. split; [exact Fit|]. split; [exact Empty|].
  split; [constructor; [reflexivity|constructor]|]. unfold packet_at. cbn zeta. apply paired_one. vm_compute. reflexivity.
Qed.

Lemma valid_stack : SelectImport.registration_valid shared input child frame saved_bytes.
Proof.
  split.
  - intros x X. change (131360 <= x < 131408) in X. split; [exact X|].
    change (~ (98304 <= x < 131360 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
  - split; [intros p cap Bad; contradiction|]. split; [intros x X n g flag; discriminate|].
    split; [intros p cap Bad; contradiction|]. split; [apply plain_separated; intros x X b obj Bad|split; intros i Bad]; contradiction.
Qed.

Lemma registered_stack : SelectImport.registered_at shared input child frame saved_bytes.
Proof.
  split; [exact valid_stack|]. split.
  - intro x. split; [intro X; right; exact (proj1 valid_stack x X)|].
    intros [Bad|[X _]]; [contradiction|exact X].
  - split; [intros x cap; change (False <-> False \/ False); tauto|].
    split; [intros b; change (False <-> False \/ False); tauto|].
    split.
    + intros i. split; [intros Bad; contradiction|intros [_ [Bad _]]; contradiction].
    + intros k i. split; [intros Bad|intros [_ Bad]]; contradiction.
Qed.

Lemma one_row : SelectCrossMap.rows shared md input start (top start).
Proof.
  assert (Plan : exists pl rc, lower_function (module_symbols md) SelectStubExample.Body.outer = Some pl /\
    allocated_context (module_symbols md) SelectStubExample.Body.outer pl = Some rc /\
    frame_link rc input = 131360 /\ at_slot input (SelectRep.depth rc) = 131360).
  { eexists. eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. repeat split. }
  destruct Plan as (pl & rc & Lower & Ctx & Link & Floor).
  replace (top start) with (frame_link rc input) by (rewrite Link; vm_compute; reflexivity).
  eapply local; [now left|exact Lower|exact Ctx|rewrite Link; discriminate| | |lia|].
  - eapply loaded_origin; [exact caller_ready|exact (linked_origins _ _ (runtime_ok _ (or_introl eq_refl)))|
      exact (metadata_intact _ _ _ _ _ _ _ (retained_image _ (or_introl eq_refl)))|now left|exact Lower|right; now left|].
    rewrite Link. vm_compute. reflexivity.
  - rewrite Floor. vm_compute. discriminate.
  - rewrite Link. replace (word_at start 131360) with (top input) by (vm_compute; reflexivity). constructor.
Qed.

Lemma outer_links v : surviving input v.
Proof. intros p o Link. assert (NZ : top input <> 0) by (induction Link; assumption). contradiction NZ. reflexivity. Qed.

Lemma slots v : v = start \/ v = result -> mapped_slots shared input (kept frame) ArenaEntry.m v.
Proof.
  intro Which. split; [intros x X; destruct Which as [->| ->]; reflexivity|].
  assert (Only : forall p o, frame_chain v (top_link input v) (word_at v (top_link input v+8)) p o -> p = 131360 /\ o = 32768).
  { intros p o Path. induction Path as [NZ|p o Path [-> _] NZ]; destruct Which as [->| ->];
      [split|split|exfalso; apply NZ|exfalso; apply NZ]; vm_compute; reflexivity. }
  split; [|split]; intros p o Path; destruct (Only _ _ Path) as [-> ->].
  - intros i I. destruct Which as [->| ->]; change (0 <= i < 0) in I; lia.
  - split; [destruct Which as [->| ->]; vm_compute; congruence|].
    intros i (_ & _ & I). destruct Which as [->| ->]; change (0 <= i < 0) in I; lia.
  - intros i (_ & _ & I). destruct Which as [->| ->]; change (0 <= i < 0) in I; lia.
Qed.

Lemma sources : argument_sources shared frame child.
Proof.
  split; [intros n p b|intros n p k i];
    cbn [child call_function call_arguments bindings SelectNine.Body.nine fn_params combine fold_left put lookup];
    destruct (name_eqb _ _); discriminate.
Qed.

Lemma caller_link v : v = start \/ v = result -> SelectInv.callers_linked shared input start v.
Proof.
  intros Which p o Path. assert (Only : p = 131360 /\ o = 32768).
  { induction Path as [NZ|p o Path [-> _] NZ]; destruct Which as [->| ->];
      [split|split|exfalso; apply NZ|exfalso; apply NZ]; vm_compute; reflexivity. }
  destruct Only as [-> ->]. split; [vm_compute; discriminate|]. split; [right; vm_compute; discriminate|].
  split; [exists (Some ("outer","c")); right; right; left; destruct Which as [->| ->]; vm_compute; reflexivity|].
  split; [left; vm_compute; discriminate|]. intro Nonzero. exfalso. apply Nonzero.
  destruct Which as [->| ->]; vm_compute; reflexivity.
Qed.

Lemma scan : context_slots shared input (kept frame) ArenaEntry.m start 131360.
Proof.
  set (v := start). assert (Back : backed call v) by (intros x X; reflexivity).
  assert (Range : limit input - stack_slack <= stack v <= stack input) by
    (vm_compute; split; discriminate).
  assert (Thread : tls v = tls input) by (vm_compute; reflexivity).
  assert (Which : v = start \/ v = result) by now left.
  destruct (cross_scan shared md call v _ _ (proj1 imported_return) caller_ready Back (outer_links v)
    (metadata_intact _ _ _ _ _ _ _ (retained_image v Which)) Range Thread one_row (slots _ Which)) as [[Shape _] _].
  split; [|exact (proj2 (slots _ Which))].
  replace (top_link input v) with (top v) by (change (top_link v v = top_link input v); unfold top_link; now rewrite Thread).
  rewrite <- Thread. unfold saved_origin in Shape. assert (NZ : (top v =? 0) = false) by
    (vm_compute; reflexivity). rewrite NZ in Shape.
  eapply lower_floor; [|exact Shape]. vm_compute. discriminate.
Qed.

Import SelectCrossPair FunctionImage OverrideExample ImagePolicy.
Lemma direct_request : direct_ask shared (pair source_id) call edge binding [WInt 0] ArenaEntry.m 33 at_call frame input saved_bytes symbol.
Proof.
  split; [reflexivity|]. split; [exact (proj1 (proj1 linked_table inner row eq_refl))|].
  do 3 (split; [reflexivity|]). split; [exists 135; repeat split|].
  split; [reflexivity|]. split; [vm_compute; lia|]. do 3 (split; [reflexivity|]).
  split; [vm_compute; discriminate|]. split.
  - split; [exact (caller_link _ (or_introl eq_refl))|]. split; [intros p cap Bad; contradiction|].
    split; [intros x X; exact X|exact scan].
  - split; [exact pushed|]. split; [|exact registered_stack].
    split; [exact (proj1 imported_return)|]. split; [exact caller_ready|].
    split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|].
    split; [exact (outer_links start)|]. split; [exact one_row|].
    split; [exact (proj1 (slots start (or_introl eq_refl)))|exact sources].
Qed.

End Request.

From Backend Require FileCuts.
Import SelectCrossPair FunctionImage OverrideExample ImagePolicy.

Lemma actual_call log u : reaches pair locate relocate source_id call log source_id 33 u ->
  FileCuts.pushable pair source_id 33 u /\ exists hs,
  offer pair locate units relocate shared SelectCrossPair.lookup source_id call 33 u (ins0 "call" [sym symbol])
    (delivery pair shared SelectCrossPair.lookup source_id 33 u edge binding [WInt 0] ArenaEntry.m (frame hs) saved_bytes).
Proof.
  intro Run. destruct (OverrideReplay.checkpoint _ _ _ Run eq_refl) as (hs & Eq & _).
  assert (State : at_call hs = u) by (exact (f_equal (@snd _ machine) Eq)).
  rewrite <- State. split.
  - split; [vm_compute; lia|]. split; [vm_compute; discriminate|vm_compute; reflexivity].
  - exists hs. eapply public_call; [exact redirects|exact (direct_request hs)].
Qed.
