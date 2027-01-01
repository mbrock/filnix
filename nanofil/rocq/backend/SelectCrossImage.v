(** We want to call a second function without changing the memory
    that the first one sees. The second function saves no pointers.
    We can point its [[origin]] records at words that already hold zero. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks
  Gimso Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectFootprint
  SelectRuntime PlainHandles SelectTerms SelectStubExample SelectNine SelectLinkExample SelectCrossEntry SelectCrossRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition origins := [(Some ("inner","c"),896,1024); (Some ("inner","n"),960,1280)] ++ sample_origins "outer" 112.
Definition image_world history := SelectRuntime.World (valid_call model) (borrows model) history
  (lock_state model) (getter_pair model) (data_cache model) origins 2064 (function_lower model)
  (outside_function model) (issued model) (fast_object model) (imported model) [] empty_frame (0,0).

(** Both files read the same origin records. Even when the caller
    never inspects the callee's counts, the loader must supply them. *)
Definition shared := image_world (fun v m => SelectStubExample.history v m /\
  forall x, metadata (image_world SelectStubExample.history) x -> bytes v x = image x).

Lemma runtime_ok rt : rt = caller_rt \/ rt = callee_rt -> honest shared rt.
Proof.
  intro Which. pose proof (SelectStubExample.linked SelectStubExample.fallback) as Old.
  constructor; try (unfold contract; intros; contradiction); try (intros; contradiction);
    try (intros ? ? _; destruct Which as [->| ->]; reflexivity);
    try (try unfold contract; try unfold atomic_update; intros; match goal with H : checked_input _ _ _ |- _ => apply checked_valid in H; contradiction end).
  - intros; discriminate.
  - intros n which o info [E|[E|[E|[E|[]]]]]; inversion E; subst; destruct Which as [->| ->]; split; reflexivity.
  - destruct Which as [->| ->]; reflexivity.
  - intros n b Row. destruct (pin _ _ Row) as [-> ->]. split; [destruct Which as [->| ->]; reflexivity|].
    intros v m [H _]. exact (proj2 (linked_functions _ _ Old inner 4096 eq_refl) v m H).
  - intros n sig e Row. change (fast_object model n = Some (sig,e)) in Row.
    cbn [fast_object model] in Row. destruct (name_eqb n inner) eqn:E; [|discriminate].
    apply term_eqb_eq in E. subst n. injection Row as <- <-.
    destruct (linked_fast _ _ Old inner 135 8193 eq_refl) as (b & g & Pin & _ & Rest).
    exists b,g. split; [exact Pin|]. split; [destruct Which as [->| ->]; reflexivity|].
    split; [exact (proj1 Rest)|]. intros v m [H _]. exact (proj2 Rest v m H).
  - intros n b v m I Row [H _]. destruct (pin _ _ Row) as [-> ->].
    destruct Which as [->| ->]; exact (external_get _ _ Old inner 4096 v m I Row H).
  - intros v m [H _]. destruct (linked_marking _ _ Old v m H) as (p & Label & Rest).
    exists p. split; [destruct Which as [->| ->]; exact Label|exact Rest].
Qed.

Lemma listed_image o info : listed shared o info -> o <> 0 /\ word_at input o = info.
Proof. intros (key & [E|[E|[E|[E|[]]]]]); injection E as A B C; subst; vm_compute; easy. Qed.

Lemma metadata_span x : metadata shared x ->
  896 <= x < 1324 \/ 2048 <= x < 2064 \/ 4080 <= x < 4120 \/ 29952 <= x < 36616.
Proof.
  intros [Free|[(o & info & (key & [E|[E|[E|[E|[]]]]]) & Range)|[(n & b & Found & Range)|(? & BadOpaque & _)]]]; try contradiction.
  { change (2064-16 <= x < 2064) in Free. lia. }
  all: try (injection E as A B C; subst; unfold sample_address in *; cbn in Range; lia).
  all: destruct (pin _ _ Found) as [_ ->]; unfold function_bytes in Range; lia.
Qed.

Lemma caller_ready : ready shared md call.
Proof.
  pose proof (proj1 admitted) as Old. constructor.
  - apply ready_admitted. split; [|exact (proj2 (initial_call _ _ _ Old))].
    split; [now left|]. exists spec,(Amd64AuditWorld.World input ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i [Bad|[]]; discriminate|now split]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [apply empty_callers; reflexivity|].
      split; [unfold public_packet; cbn zeta; apply paired_one; reflexivity|].
      split; [intros n g flag; discriminate|]. split; [|split; [apply empty_shadows|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]]].
      split.
      { intros f Member which Kind. destruct (proj1 (initial_origins _ _ _ Old) f Member which Kind) as (p & info & Listed & Counts).
        exists p,info. split; [right; right; exact Listed|exact Counts]. }
      split; [exact listed_image|]. intros x Meta. split; [reflexivity|].
      change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). pose proof (metadata_span _ Meta). lia.
  - split; [exact (initial_history _ _ _ Old)|intros; reflexivity].
  - exact (function_space _ _ _ Old).
  - exact (initial_bytes _ _ _ Old).
  - exact (initial_regions _ _ _ Old).
  - reflexivity.
  - exact (initial_data _ _ _ Old).
  - exact (initial_functions _ _ _ Old).
  - exact (initial_fast _ _ _ Old).
  - exact (initial_import _ _ _ Old).
  - exact (initial_imported_value _ _ _ Old).
  - intros v t m [Hist Image] Change. split; [|reflexivity]. split.
    + exact (proj1 (private_stable _ _ _ Old v t m Hist Change)).
    + intros x Meta. rewrite <- (Image x Meta). refine (proj1 (Change x _)).
      change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)).
      pose proof (metadata_span _ Meta). lia.
  - intros v t m K ro a b obj p z value [[Empty _] _] _ _ Found. rewrite Empty in Found. discriminate.
  - intros v t m K ro a b obj p ptr lw [[Empty _] _] _ _ _ Found. rewrite Empty in Found. discriminate.
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - exact (initial_cc _ _ _ Old).
  - apply empty_confined.
Qed.

Lemma no_data n : ~ copies_global dst n.
Proof. intros (g & b & d & [E|[]] & B & I). injection E as <-. destruct B as [<-|[]]. contradiction. Qed.
Lemma closed_leaf n : ~ outside_name dst n.
Proof. intros ((g & b & d & args & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction. Qed.

Lemma image_link : cross_file_entry shared dst call child.
Proof.
  split.
  - constructor.
    + intros n [Copy _]. contradiction (no_data _ Copy).
    + intros n lk a items l flags [Bad|[]]. discriminate.
    + intros f [E|[]] which Kind. injection E as <-.
      destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
        [left; reflexivity| |right; left; reflexivity|];
        intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split.
    + exact listed_image.
    + intros g i [E|[]] Found. injection E as <-. vm_compute in Found. injection Found as <-. vm_compute. easy.
  - split; [intros n g sig [[Copy _] _]; contradiction (no_data _ Copy)|].
    split; [intros n H; contradiction (closed_leaf _ H)|]. split; [intros n lk a items [Bad|[]]; discriminate|].
    split; [intros n [Copy _]; contradiction (no_data _ Copy)|]. split.
    { apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity. }
    split; [now left|]. split; [reflexivity|]. eexists. split; [vm_compute; reflexivity|]. split; [reflexivity|vm_compute; easy].
Qed.
