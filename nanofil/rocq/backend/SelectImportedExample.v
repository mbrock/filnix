(** An imported [[getter]] can return a published pointer without
    exporting the cache or the data label. We also run the same
    getter with an empty cache and let initialization run out of memory. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics.
From Nanofil Require IRNotation.
From Backend Require SelectGetterForm SelectDriver.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Checks Amd64Step Amd64AuditTransfer SelectRuntime SelectRep Gimso.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition getter := getter_symbol (name_text key).
Definition warm := set_reg S64 RAX 64 (set_reg S64 RDX 64 state).
Definition cold := ArenaEntry.s.
Definition link := mkLinkage (sample_symbol []) (fun name v =>
  if (String.eqb name getter && (word_at v 16 =? 64) && (word_at v 24 =? 64))%bool
  then Some v else None) (fun name _ => if String.eqb name getter then Some Exhausted else None).
Definition imports := World (fun name v => name = getter /\ (v = warm \/ v = cold))
  (fun _ _ _ => True) (represents_memory model) (fun _ _ => released) (fun _ => (64,64))
  table [] 2064 (fun _ => None) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [key] empty_frame (0,0).

Lemma row n g flag : imported_data imports n = Some (g,flag) -> n = key /\ g = Cache 16 64 /\ flag = false.
Proof.
  unfold imported_data. destruct (existsb _ _); [apply published_entry|discriminate].
Qed.

Example warm_and_cold : valid_call imports getter warm /\ borrows imports caller getter warm /\
  call_helper link getter warm = Some warm /\ published warm (Cache 16 64) /\
  valid_call imports getter cold /\ word_at cold 16 = 0 /\ call_helper link getter cold = None /\
  helper_stop link getter cold = Some Exhausted.
Proof. repeat split; auto. Qed.

Example linked : honest imports link.
Proof.
  constructor; try (unfold contract; intros; discriminate); try (intros ? ? _; reflexivity).
  - intros n g flag Found. destruct (published_entry _ _ _ Found) as (-> & -> & ->).
    split; [vm_compute; easy|]. split; [reflexivity|]. split; [reflexivity|].
    exists warm,warm,obj. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor; vm_compute; easy|easy].
  - intros n which o info [].
  - reflexivity.
  - intros n g flag Found. destruct (row _ _ _ Found) as (-> & -> & ->).
    intros name v t [_ [->| ->]] Call; [|discriminate]. change (Some warm = Some t) in Call. injection Call as <-.
    split; [split; [constructor; unfold kept_regs; auto|reflexivity]|].
    split; [auto|]. split; [intros K m ro arrays Hist [Auth _] Heap; split; [exact Hist|unfold keeps_heap; auto 8]|].
    repeat split.
  - intros v m [Map _]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|exact Map].
  - intros name Report v t [-> _]. unfold reporter in Report. repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - intros name Partial v t [-> _]. unfold partial in Partial. repeat destruct Partial as [Bad|Partial]; try discriminate. contradiction.
  - intros c name v t Input _ Call. apply checked_valid in Input as [-> [->| ->]]; [|discriminate]. change (Some warm = Some t) in Call. injection Call as <-.
    split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|]. split; [intros x Meta; auto|].
    split; [unfold frame_storage; repeat split|]. split; [reflexivity|].
    intros K m ro arrays Hist Next Cache Heap Meta Shadows. exists K,ro,arrays. auto 10.
  - intros c name v t _ _ _ _ x Bad. contradiction.
  - intros name v Input _ _. apply checked_valid in Input as [-> _]. exists Exhausted. reflexivity.
  - intros name v why Input _ Stop. apply checked_valid in Input as [-> _]. injection Stop as <-. now right.
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [Bad _]. discriminate.
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [Bad _]. discriminate.
  - intros name c v K m ro arrays [Bad _]. discriminate.
Qed.

(** A copy alone leaves the choice to the linker. A direct call to
    the same name rules out a data object before the program runs. *)
Import IRNotation.
Definition address_of_g := ir_fn{ "export" "address"() -> (RClass P) {
  @"start": %"p":P = Copy $"g" => ret %"p" } }.
Definition invoke_g := ir_fn{ "export" "invoke"() -> (RClass W) {
  @"start": call %"x":W = $"g"() => ret %"x" } }.

Example copy_only : let file := [IFunc address_of_g] in
  validated file /\ existsb (SelectGetterForm.fam_get file) (SelectDriver.items file) = true /\
  SelectGetterForm.imported_ok (IFunc invoke_g :: file) key = true /\
  ~ value_only_import (IFunc invoke_g :: file) key.
Proof. repeat split. intros (_ & _ & _ & _ & _ & _ & Bad). discriminate. Qed.
