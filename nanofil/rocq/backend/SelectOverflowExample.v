(** The caller can reach the public entry even when the callee has
    no room for its frame. We run the compiled entry with the stack
    pointer eight bytes above the limit and follow its overflow branch. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditInterface Amd64Compiled Amd64File
  Gimso SelectRep SelectHeap SelectRuntime.
Import ListNotations ArenaEntry.
Local Open Scope Z_scope.

(** Real stack addresses leave room for the subtraction in the entry
    check. The module's depth bound alone does not prevent wraparound
    when the caller has already crossed the limit. *)
Example wrapped_check :
  let floor := 32768 in let depth := 32736 in let sp := 32680 in
  depth + 24 <= floor /\ floor - stack_slack + 8 <= sp /\ sp mod 16 = 8 /\
  ~ depth + 24 <= sp + 16 /\ sp - 8 - depth <= floor < wrap S64 (sp - 8 - depth).
Proof. vm_compute. intuition discriminate. Qed.

Definition short_stack := set_reg S64 RSP 131080 s.
Definition request := mkFunctionCall (symbol spec) f [] m short_stack.

Example rejected_before : ~ FileCall.ready md request.
Proof.
  intros [T [[_ (i & env & Found & _ & _ & Machine & (_ & _ & Room & _) & _)] _]].
  change (Some spec = Some i) in Found. injection Found as <-.
  unfold sp in Room. rewrite <- Machine in Room. vm_compute in Room. discriminate.
Qed.

Example overflow {rt} (a : addresses rt listing) :
  exists v, amd64_stops a request (Procedure StackOverflow) v.
Proof.
  eexists. exists (fun _ _ _ => false),4%nat,9%nat. do 4 eexists. split.
  - eapply at_next with (pc:=8%nat). eapply at_next with (pc:=7%nat).
    eapply at_next with (pc:=6%nat). eapply at_next with (pc:=5%nat).
    apply at_entry. reflexivity.
    all: reflexivity.
  - repeat split; reflexivity.
Qed.

Fixpoint before_stop {rt} (a : addresses rt listing) fuel pc v : Prop :=
  match fuel with
  | O => False
  | S n => (pc <= 9)%nat /\ match nth_error listing pc with
    | Some (Label _) => before_stop a n (S pc) v
    | Some l => forall h, match file_step a h pc l v with
      | Some (Go j,t) => before_stop a n j t
      | Some (Halt (Escaped _),_) => False
      | _ => True end
    | None => False end
  end.

Lemma no_helper {rt} (a : addresses rt listing) pc v :
  amd64_reaches a request pc v -> (pc <= 9)%nat.
Proof.
  intros (hs & tick & Reach).
  assert (Path : exists fuel, before_stop a fuel pc v).
  { induction Reach as [pc Start|n pc u name _ [fuel IH] Here|n pc u op suf args t j _ [fuel IH] Here Go|
      n pc u op suf args why t j _ [fuel IH] Here Go Back].
    - change (Some 5%nat = Some pc) in Start. injection Start as <-.
      exists 5%nat. vm_compute. repeat constructor.
    - destruct fuel; [contradiction|]. cbn [before_stop] in IH. rewrite Here in IH. exists fuel. exact (proj2 IH).
    - destruct fuel; [contradiction|]. cbn [before_stop] in IH. rewrite Here in IH.
      specialize (proj2 IH (hs n pc)) as Step. rewrite Go in Step. now exists fuel.
    - destruct why; try discriminate. destruct fuel; [contradiction|]. cbn [before_stop] in IH. rewrite Here in IH.
      specialize (proj2 IH (hs n pc)) as Step. rewrite Go in Step. contradiction. }
  destruct Path as [[|fuel] Path]; [contradiction|exact (proj1 Path)].
Qed.

(** To make the stack check fail, we move the caller's stack pointer
    closer to the limit. We leave the heap and the thread record alone. *)
Example admitted_now : SelectRuntime.ready_all arena_world md request.
Proof.
  pose proof arena_ready as Old. split; [constructor|].
  - split; [|exact (proj2 (initial_call _ _ _ Old))].
    split; [now left|]. exists spec,(Amd64AuditWorld.World short_stack m (fun _ => false) (fun _ => CNone)).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|reflexivity]. split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|
        intro Bad; vm_compute in Bad; discriminate].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (SelectFootprint.plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [intros i Bad; contradiction|].
      split; [apply no_frames; [reflexivity|intros b obj Bad; contradiction]|].
      split; [intros n; exact I|].
      split; [intros n g flag; discriminate|]. split; [|split; [split; [intros lw b flag|intros lw n];
        intros (d & r & a & Bad & _); contradiction|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]]].
      destruct (initial_origins _ _ _ Old) as (Records & Listed & Space).
      split; [exact Records|]. split; [exact Listed|]. intros x Meta. split; [reflexivity|].
      pose proof (arena_meta _ Meta). change (~ (98304 <= x < 131080+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia.
  - pose proof (initial_history _ _ _ Old) as Hist. change (arena_history s m) in Hist. destruct Hist. now constructor.
  - intros n b x Bad. discriminate.
  - exact (initial_bytes _ _ _ Old).
  - exact (initial_regions _ _ _ Old).
  - reflexivity.
  - split; [intros n lk a items link flags [Bad|[]]; discriminate|intros; discriminate].
  - exact (initial_functions _ _ _ Old).
  - exact (initial_fast _ _ _ Old).
  - exact (initial_import _ _ _ Old).
  - exact (initial_imported_value _ _ _ Old).
  - intros v t mem Hist Change. split; [|reflexivity]. eapply arena_private; [|exact Hist|exact Change].
    change (above_arena short_stack). vm_compute. easy.
  - exact (payload_stable _ _ _ Old).
  - exact (pointer_stable _ _ _ Old).
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
  - intros rt code a pc l name v mem _ (outputs & Build & Eq & _) _ Reach Here Actual _ _ _.
    assert (Code : code = listing).
    { rewrite Eq. unfold listing. change (Amd64AuditCompiler.output_lines outputs =
        match force_pieces (module_code_allocated md) with
        | Some out => Amd64AuditCompiler.output_lines out | None => [] end). now rewrite Build. }
    clear Eq. subst code. pose proof (no_helper a pc v Reach) as Bound.
    do 10 (destruct pc as [|pc]; [injection Here as E; subst l;
      destruct Actual as [[_ Form]|[addr [Decode _]]]; discriminate|]). lia.
Qed.
