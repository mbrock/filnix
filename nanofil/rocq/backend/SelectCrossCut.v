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

Definition saved_bytes := Footprint (fun x => 131312 <= x < 131408) (fun _ _ => False).
Definition frame := Context input (lent call) resume [131360] saved_bytes (plain (fun _ => False))
  (fun _ => false) (arrays_of start) (args_of SelectNine.Body.nine).

Definition region (lo : Z) (size : nat) := map (fun i => lo + Z.of_nat i) (seq 0 size).
Definition record_bytes (o info : Z) := (region o 8 ++ region (info+16) 4 ++ region (info+36) 8)%list.
Definition fixed_bytes := (region 32 4 ++ region 2048 16 ++ region 4080 40 ++
  flat_map (fun row => record_bytes (snd (fst row)) (snd row)) origins)%list.

Lemma within lo size x : lo <= x < lo + Z.of_nat size -> In x (region lo size).
Proof.
  intro H. apply in_map_iff. exists (Z.to_nat (x-lo)). rewrite in_seq. lia.
Qed.

Lemma fixed_addresses x : fixed x \/ metadata shared x -> In x fixed_bytes.
Proof.
  unfold fixed_bytes. rewrite !in_app_iff. intros [[X|X]|[X|[(p & info & (key & Row) & X)|[(n & b & Row & X)|(? & Bad & _)]]]].
  - left. apply within. exact X.
  - right. right. left. apply within. exact X.
  - right. left. apply within. exact X.
  - right. right. right. apply in_flat_map. exists (key,p,info). split; [exact Row|].
    unfold record_bytes. rewrite !in_app_iff. destruct X as [X|[X|X]];
      [left|right; left|right; right]; apply within; cbn; lia.
  - right. right. left. destruct (pin _ _ Row) as [_ ->]. apply within. unfold function_bytes in X. cbn. lia.
  - contradiction.
Qed.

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
  - intros x X. change (131312 <= x < 131408) in X. split; [exact X|].
    change (~ (98304 <= x < 131312 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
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

Lemma one_row v : v = start \/ v = result -> rows shared md input v (top v).
Proof.
  intro Which.
  assert (Plan : exists pl rc, lower_function (module_symbols md) SelectStubExample.Body.outer = Some pl /\
    allocated_context (module_symbols md) SelectStubExample.Body.outer pl = Some rc /\
    frame_link rc input = 131360 /\ at_slot input (depth rc) = 131360).
  { eexists. eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. repeat split. }
  destruct Plan as (pl & rc & Lower & Ctx & Link & Floor).
  replace (top v) with (frame_link rc input) by (rewrite Link; destruct Which as [->| ->]; vm_compute; reflexivity).
  eapply local; [now left|exact Lower|exact Ctx|rewrite Link; discriminate| | |lia|].
  - eapply loaded_origin; [exact caller_ready|exact (linked_origins _ _ (runtime_ok _ (or_introl eq_refl)))|
      exact (metadata_intact _ _ _ _ _ _ _ (retained_image _ Which))|now left|exact Lower|right; now left|].
    rewrite Link. destruct Which as [->| ->]; vm_compute; reflexivity.
  - rewrite Floor. clear -Which. destruct Which as [->| ->]; vm_compute; discriminate.
  - rewrite Link. replace (word_at v 131360) with (top input) by (destruct Which as [->| ->]; vm_compute; reflexivity). constructor.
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

Theorem child_ready : ready_at_link (rebind shared saved_bytes) dst child target.
Proof.
  eapply cross_ready with (o:=call) (src:=md) (F:=frame) (thread:=input) (caller_rt:=caller_rt);
    [vm_compute; reflexivity|exact caller_ready|apply runtime_ok; now left|exact image_link|reflexivity|reflexivity|
     vm_compute; easy|reflexivity|exact pushed|apply outer_links|apply one_row; now left|apply slots; now left|exact sources|exact registered_stack|apply leaf_sites].
Qed.
