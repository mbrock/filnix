(** Two identity functions read the same XMM register at different
    precisions. The caller puts a nonzero bit above the low word so
    that using the wrong precision changes the return value. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64File Amd64Compiled
  Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Gimso SelectDriver
  SelectRuntime Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectFootprint.
From Backend Require SelectGetterExample SelectFamilies.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Body.
Import IRNotation.
Definition identity k := ir_fn{ "export" "f"(k %"x") -> (RClass k) { @"start": => ret %"x" } }.
End Body.
Import Body.
Definition md k := [IFunc (identity k)].
Definition emitted_code k := match force_pieces (module_code_allocated (md k)) with
  | Some out => output_lines out | None => [] end.
Definition listing := Eval vm_compute in fun k => match k with
  | Single => emitted_code Single | _ => emitted_code Double end.
Definition state := mkMachineState (regs ArenaEntry.s) (flags ArenaEntry.s) (bytes ArenaEntry.s)
  (mapped ArenaEntry.s) (x87 ArenaEntry.s) (fun r => match r with XMM0 => 4294967313 | _ => 0 end).
Definition spec k := match function_interface (module_symbols (md k)) (identity k) with
  | Some i => i | None => ArenaEntry.spec end.
Definition request k x := mkFunctionCall (symbol (spec k)) (identity k) [WInt x] ArenaEntry.m state.

(** The fast entry returns before the adapter can call a helper. *)
Lemma fast k x (K : k = Single \/ k = Double) {rt} (a : addresses rt (listing k)) pc v :
  returns_outside a (request k x) -> amd64_reaches a (request k x) pc v -> (pc <= 18)%nat.
Proof.
  destruct K as [->| ->]; eapply (SelectGetterExample.getter_only a (fun p => (p <= 18)%nat) 18 18 _ 14);
    try reflexivity; [vm_compute; repeat constructor|vm_compute; repeat constructor].
Qed.

Definition bits k := match k with Single => 17 | _ => 4294967313 end.
Lemma ready_identity k (K : k = Single \/ k = Double) :
  SelectRuntime.ready_all arena_world (md k) (request k (bits k)).
Proof.
  pose proof arena_ready as Old. split; [constructor; try solve [intro Bad; exfalso; now apply Bad]|].
  - apply ready_admitted. split; [|split; [destruct K as [->| ->]; constructor; [reflexivity|constructor|reflexivity|constructor]|]].
    2: { intros f i [E|[]] Found. injection E as <-. destruct K as [->| ->];
         vm_compute in Found; injection Found as <-; vm_compute; easy. }
    split; [now left|].
    exists (spec k), (Amd64AuditWorld.World state ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [destruct K as [->| ->]; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split.
    2: { split; [reflexivity|]. split; [destruct K as [->| ->]; intros i [Bad|[]]; discriminate|].
         destruct K as [->| ->]; now split. }
    assert (Bounds : bounds (spec k) = CallBounds 72 []) by (destruct K as [->| ->]; reflexivity).
    rewrite Bounds. split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split.
      { apply no_frames; [reflexivity|split; [intros kind i Bad; contradiction|split; intros; contradiction]]. }
      split; [destruct K as [->| ->]; unfold public_packet; cbn zeta; apply paired_one; reflexivity|].
      split; [intros n g flag; discriminate|]. split.
      2: { split; [|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]].
           split; [|split].
           3: { split; [intros kind i Bad|intros x (kind & i & Bad & _)]; contradiction. }
           1: intros lw b flag.
           2: intros lw n.
           all: intros (d & r & a & Bad & _); contradiction. }
      split; [|exact (proj2 (initial_origins _ _ _ Old))].
      intros f [E|[]] which Kind. injection E as Eq. subst f.
      destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
        [right; left; reflexivity| |right; right; left; reflexivity|];
        intros pl Lower; destruct K as [->| ->]; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split.
  - destruct (initial_history _ _ _ Old) as [Storage Data Used]. constructor; assumption.
  - intros n b x Bad. discriminate.
  - exact (initial_bytes _ _ _ Old).
  - exact (initial_regions _ _ _ Old).
  - reflexivity.
  - split; [intros n lk a items link flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n g sig (((f & b & d & [E|[]] & B & I) & _) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n ((h & b & d & args & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n ((h & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - exact (private_stable _ _ _ Old).
  - exact (payload_stable _ _ _ Old).
  - exact (pointer_stable _ _ _ Old).
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
  - intros rt code a pc l name v m _ (outputs & Build & Eq & _) Outside Reach Here Actual _ _ _.
    assert (Code : code = listing k).
    { transitivity (emitted_code k); [unfold emitted_code; now rewrite Build|destruct K as [->| ->]; reflexivity]. }
    clear Eq. subst code. pose proof (fast _ _ K a pc v Outside Reach) as Bound.
    assert (NoCalls : forallb (fun j => match nth_error (listing k) j with
      | Some line => andb (match helper_form line with Ins "call" None _ => false | _ => true end)
          (match file_decode (listing k) line with Some (Extra (Indirect _)) => false | _ => true end)
      | None => false end) (seq 0 19) = true) by (destruct K as [->| ->]; vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in NoCalls; [|apply in_seq; lia]. rewrite Here in NoCalls.
    apply Bool.andb_true_iff in NoCalls as [NoCalls NoIndirect].
    destruct Actual as [[_ Form]|[addr [Decode _]]].
    + rewrite Form in NoCalls. discriminate.
    + rewrite Decode in NoIndirect. discriminate.
Qed.

Example both_precisions : honest arena_world arena_link /\
  SelectRuntime.ready_all arena_world (md Single) (request Single 17) /\
  SelectRuntime.ready_all arena_world (md Double) (request Double 4294967313).
Proof. split; [exact arena_honest|]. split; apply ready_identity; auto. Qed.

(** Truncating the Double to the low word loses bit 32. *)
Example refused : ~ SelectRuntime.ready arena_world (md Double) (request Double 17).
Proof.
  intro Bad. destruct (initial_packet _ _ _ Bad) as (K & ro & Args).
  specialize (Args (TAtom "x")). change (Some (wrap S64 (xmm_bits state XMM0)) = Some 17) in Args.
  discriminate.
Qed.

(** The ninth floating argument arrives on the stack. Its result must
    agree with the register case even when the caller fills all eight lanes. *)
Module Spill.
Import IRNotation.
Definition ninth k := ir_fn{ "export" "ninth"(k %"a", k %"b", k %"c", k %"d", k %"e",
  k %"f", k %"g", k %"h", k %"i") -> (RClass k) { @"start": => ret %"i" } }.
End Spill.

Example compiled_entries : forall f, In f [identity Single; identity Double; Spill.ninth Single; Spill.ninth Double] ->
  validated [IFunc f] /\ covered SelectFamilies.family [IFunc f] /\
  exists code, compiles_to_amd64 [IFunc f] code.
Proof.
  intros f [<-|[<-|[<-|[<-|[]]]]].
  all: split; [vm_compute; reflexivity|].
  all: split; [|match goal with |- exists code, compiles_to_amd64 ?file code =>
    let os := eval vm_compute in (match force_pieces (module_code_allocated file) with Some xs => xs | None => [] end) in
    exists (output_lines os),os; vm_compute; now repeat split end].
  all: split; [intros g [E|[]]; injection E as <-; reflexivity|].
  all: split; [|vm_compute; reflexivity].
  all: intros g p r bs b i [E|[]]; injection E as <-; intros _ _ _ [B|[]]; subst b; intros [].
Qed.
