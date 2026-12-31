(** The caller reaches its direct call before it could run the local
    thunk. The image binds that call to a helper that returns nine.
    No top theorem uses this route yet. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks
  Amd64StaticUsesLines Amd64Survives Gimso Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory
  Amd64Procedure SelectRep SelectFootprint SelectRuntime PlainHandles SelectTerms SelectStubExample SelectNine
  SelectLinkExample SelectStack SelectRetained SelectContext SelectMap SelectMapOrigin
  SelectCrossEntry SelectCrossRun SelectCrossImage SelectCrossMap SelectMapStack SelectFramedSafety
  SelectCrossCut LibraryPolarity.
From Backend Require SelectImport SelectCrossExample FunctionImage OverrideExample SelectInv LibraryMixed.
From Backend Require Import DeliveryDesign DeliveryProof DeliveryControl Returning.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition files (_ : Fin.t 1) := SelectCrossEdge.File md code run places env (fun _ => None).
Definition u := match SelectCrossRun.execute places 19 5 input with Some (_,s) => s | _ => input end.
Definition k := sample_address 34.
Definition direct_start := push_address u k.
Definition direct_child := SelectImport.invoke row [WInt 0] ArenaEntry.m u k.
Definition saved := Footprint (fun x => 131360 <= x < 131408) (fun _ _ => False).
Definition F := Context input (lent call) k [131360] saved (plain (fun _ => False))
  (fun _ => false) (arrays_of direct_start) (args_of SelectNine.Body.nine).
Lemma image_bytes : forallb (fun x => (bytes direct_start x =? image x)) fixed_bytes = true.
Proof. vm_compute. reflexivity. Qed.

Lemma retained_image :
  retained shared input ArenaEntry.m direct_start (kept F) (readonly F) (arrays F).
Proof.
  assert (Bytes : forall x, fixed x \/ metadata shared x -> bytes direct_start x = image x /\ mapped direct_start x = true).
  { intros x X. pose proof (proj1 (forallb_forall _ _) image_bytes x (fixed_addresses _ X)) as Read.
    rewrite Z.eqb_eq in Read. split; try reflexivity; tauto. }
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

Lemma pushed : entered F shared direct_child.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; reflexivity|].
  split; [reflexivity|]. split; [right; intros i [Bad|[]]; discriminate|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; easy|].
  split; [exact retained_image|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split; [intros p cap Bad; contradiction|].
  split; [apply plain_separated; intros x X b obj Bad; contradiction|]. split; [exact (initial_bytes _ _ _ caller_ready)|].
  destruct (initial_regions _ _ _ caller_ready) as [Fit Empty]. split; [exact Fit|]. split; [exact Empty|].
  split; [constructor; [reflexivity|constructor]|]. unfold packet_at. cbn zeta. apply paired_one. vm_compute. reflexivity.
Qed.

Lemma valid_stack : SelectImport.registration_valid shared input direct_child F saved.
Proof.
  split.
  - intros x X. change (131360 <= x < 131408) in X. split; [exact X|].
    change (~ (98304 <= x < 131360 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
  - split; [intros p cap Bad; contradiction|]. split; [intros x X n g flag; discriminate|].
    split; [intros p cap Bad; contradiction|]. split; [apply plain_separated; intros x X b obj Bad|split; intros i Bad]; contradiction.
Qed.

Lemma registered_stack : SelectImport.registered_at shared input direct_child F saved.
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

Lemma one_row : rows shared md input direct_start (top direct_start).
Proof.

  assert (Plan : exists pl rc, lower_function (module_symbols md) SelectStubExample.Body.outer = Some pl /\
    allocated_context (module_symbols md) SelectStubExample.Body.outer pl = Some rc /\
    frame_link rc input = 131360 /\ at_slot input (depth rc) = 131360).
  { eexists. eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. repeat split. }
  destruct Plan as (pl & rc & Lower & Ctx & Link & Floor).
  replace (top direct_start) with (frame_link rc input) by (rewrite Link; vm_compute; reflexivity).
  eapply local; [now left|exact Lower|exact Ctx|rewrite Link; discriminate| | |lia|].
  - eapply loaded_origin; [exact caller_ready|exact (linked_origins _ _ (runtime_ok _ (or_introl eq_refl)))|
      exact (metadata_intact _ _ _ _ _ _ _ retained_image)|now left|exact Lower|right; now left|].
    rewrite Link. vm_compute; reflexivity.
  - rewrite Floor. vm_compute; discriminate.
  - rewrite Link. replace (word_at direct_start 131360) with (top input) by (vm_compute; reflexivity). constructor.
Qed.

Lemma slots : mapped_slots shared input (kept F) ArenaEntry.m direct_start.
Proof.
  split; [intros x X; reflexivity|].
  assert (Only : forall p o, frame_chain direct_start (top_link input direct_start) (word_at direct_start (top_link input direct_start+8)) p o -> p = 131360 /\ o = 32768).
  { intros p o Path. induction Path as [NZ|p o Path [-> _] NZ];
      [split|exfalso; apply NZ]; vm_compute; reflexivity. }
  split; [|split]; intros p o Path; destruct (Only _ _ Path) as [-> ->].
  - intros i I. change (0 <= i < 0) in I; lia.
  - split; [vm_compute; congruence|].
    intros i (_ & _ & I). change (0 <= i < 0) in I; lia.
  - intros i (_ & _ & I). change (0 <= i < 0) in I; lia.
Qed.

Lemma caller_link : SelectInv.callers_linked shared input direct_start direct_start.
Proof.
  intros p o Path. assert (Only : p = 131360 /\ o = 32768).
  { induction Path as [NZ|p o Path [-> _] NZ];
      [split|exfalso; apply NZ]; vm_compute; reflexivity. }
  destruct Only as [-> ->]. split; [vm_compute; discriminate|]. split; [right; vm_compute; discriminate|].
  split; [exists (Some ("outer","c")); right; right; left; vm_compute; reflexivity|].
  split; [left; vm_compute; discriminate|]. intro Nonzero. exfalso. apply Nonzero.
  vm_compute; reflexivity.
Qed.

Lemma scan : context_slots shared input (kept F) ArenaEntry.m direct_start 131360.
Proof.
  assert (Back : backed call direct_start) by (intros x X; reflexivity).
  assert (Range : limit input - stack_slack <= stack direct_start <= stack input) by
    (vm_compute; split; discriminate).
  assert (Thread : tls direct_start = tls input) by (vm_compute; reflexivity).
  destruct (cross_scan shared md call direct_start _ _ (proj1 imported_return) caller_ready Back (outer_links direct_start)
    (metadata_intact _ _ _ _ _ _ _ retained_image) Range Thread one_row slots) as [[Shape _] _].
  split; [|exact (proj2 slots)].
  replace (top_link input direct_start) with (top direct_start) by (change (top_link direct_start direct_start = top_link input direct_start); unfold top_link; now rewrite Thread).
  rewrite <- Thread. unfold saved_origin in Shape. assert (NZ : (top direct_start =? 0) = false) by
    (vm_compute; reflexivity). rewrite NZ in Shape.
  eapply lower_floor; [|exact Shape]. vm_compute; discriminate.
Qed.
