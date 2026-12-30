(** A return address must identify the listing that contains the next
    instruction. We check the addresses of both listings and their external
    calls. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64ProcedureLoop
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime.
From Backend Require SelectFree SelectLibrary ImageBinding.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma nocopy i n : ~ copies_global (program (pair i)) n.
Proof.
  destruct (either_file i) as [->| ->]; intros (f & b & d & [E|[]] & Block & Inst);
    injection E as <-; destruct Block as [<-|[]]; destruct Inst as [Bad|[]]; discriminate.
Qed.
Lemma build i : built (pair i).
Proof.
  pose proof (nocopy i) as No. destruct (either_file i) as [->| ->]; split; [vm_compute; reflexivity| |vm_compute; reflexivity|];
    split; [split|split|split|split].
  all: try solve [intros f [E|[]]; injection E as <-; reflexivity].
  all: try solve [intros f pl rc bs b j [E|[]] _ _ _ Block Inst; injection E as <-;
    destruct Block as [<-|[]]; destruct Inst as [<-|[]]; exact I].
  all: try solve [eexists; split; [vm_compute; reflexivity|now split]].
  all: apply function_environment; [exact No|]; split; [reflexivity|]; split; [intros s p Bad; contradiction|];
    intros x t r u Canon Step; destruct (free_res_frees x t r u Step) as [->|(_ & _ & _ & _ & _ & _ & Bytes & _)];
    [exact Canon|intro a; rewrite Bytes; apply Canon].
Qed.
Lemma local_line i x p : line_at (addr (pair i)) x = Some p -> locate x = Some (i,p).
Proof.
  intro At. unfold locate. destruct (either_file i) as [->| ->].
  - change (line_at caller x = Some p) in At. now rewrite At.
  - change (line_at target x = Some p) in At. rewrite At. destruct (line_at caller x) eqn:E; [|reflexivity].
    apply Amd64File.located in E as [L Eq]. apply Amd64File.located in At as [R Eq'].
    assert (Left : forallb (fun k => address_of caller k <? 32768) (seq 0 (List.length left_code)) = true)
      by (vm_compute; reflexivity).
    assert (Right : forallb (fun k => 32768 <=? address_of target k) (seq 0 (List.length right_code)) = true)
      by (vm_compute; reflexivity).
    apply forallb_forall with (x:=n) in Left; [|rewrite in_seq; lia].
    apply forallb_forall with (x:=p) in Right; [|rewrite in_seq; lia].
    rewrite Eq,Z.ltb_lt in Left. rewrite Eq',Z.leb_le in Right. lia.
Qed.
Lemma layout : placed pair locate units relocate.
Proof.
  split; [|intros; left; now apply local_line].
  intros x i p. unfold locate. destruct (line_at caller x) eqn:E.
  - intros [= <- <-]. exact E.
  - destruct (line_at target x) eqn:F; [|discriminate]. intros [= <- <-]. exact F.
Qed.
Definition weak_name := "pizlonatedFI250885634217_leaf".
Lemma weak i name p : weak_entry pair i name p -> i = src /\ name = weak_name /\ p = 158%nat.
Proof.
  intros (Member & _ & At).
  assert (Only : forall l, In l (code (pair i)) -> match l with
    | Dir (DWeak (LSym n)) => (if Fin.eq_dec i src then String.eqb n weak_name else false)
    | _ => true end = true).
  { apply forallb_forall. destruct (either_file i) as [->| ->]; vm_compute; reflexivity. }
  specialize (Only _ Member). destruct (Fin.eq_dec i src) as [->|]; [|discriminate].
  apply String.eqb_eq in Only. subst name. vm_compute in At. now injection At as <-.
Qed.
Lemma no_override i name j q : ~ overrides pair units i name j q.
Proof.
  intros (Ne & _ & (p & W) & Global & _). destruct (weak _ _ _ W) as [-> [-> _]].
  destruct (either_file j) as [->| ->]; [contradiction|].
  assert (Only : forall l, In l right_code -> match l with
    | Dir (DGlobl (LSym n)) => negb (String.eqb n weak_name) | _ => true end = true)
    by (apply forallb_forall; vm_compute; reflexivity).
  specialize (Only _ Global). discriminate.
Qed.
Lemma linked : image_linked pair locate units relocate.
Proof.
  apply ImageBinding.preserve; [intros i name; right; split; [apply no_override|reflexivity]|].
  intros i j name p q _ P Q. destruct (weak _ _ _ P) as [-> [_ ->]], (weak _ _ _ Q) as [-> [_ ->]]. reflexivity.
Qed.
Lemma unique : unique_line pair locate src 297.
Proof. split; [reflexivity|]. intros j Ne. destruct (either_file j) as [->| ->]; [contradiction|reflexivity]. Qed.
Lemma sites D i c : above (call_machine c) -> image_sites pair locate relocate (rebind shared D) i c.
Proof.
  intros Above log j p l name v t. cbn zeta. intros _ _ _ _ _ Here Actual _ [Site|[Data _]] _.
  2: { unfold data_getter in Data. cbn [rebind shared imported_data_names existsb] in Data. rewrite andb_false_r in Data. discriminate. }
  split; [|split; [exact Above|unfold ImageOrigin.lender; destruct (PacketRoot.adapter c); exact Above]].
  destruct Actual as [[Local [Form _]]|(a & _ & _ & Miss & Ext)].
  - assert (All : forall line, In line (code (pair j)) -> match local_call (code (pair j)) line,helper_form line with
      | None,Ins "call" None [OPlt (LSym s)] => existsb (String.eqb s)
        [promote_name;"filc_cc_args_check_failure";"filc_check_function_call_fail";"pizlonated_leaf"]
      | _,_ => true end = true) by (apply forallb_forall; destruct (either_file j) as [->| ->]; vm_compute; reflexivity).
    specialize (All _ (nth_error_In _ _ Here)). rewrite Local,Form in All.
    change (existsb (String.eqb name) [promote_name;"filc_cc_args_check_failure";"filc_check_function_call_fail";"pizlonated_leaf"] = true) in All.
    apply existsb_exists in All as (s & Names & E). apply String.eqb_eq in E. subst name.
    destruct Names as [<-|[<-|[<-|[<-|[]]]]]; [now left|right; unfold reporter; cbn; auto 8|right; unfold reporter; cbn; auto 8|].
    destruct Site as (_ & _ & _ & Bad). vm_compute in Bad. intuition discriminate.
  - destruct (either_file j) as [->| ->]; [|discriminate].
    remember (word_at v (effective_address a v)) as x in *.
    change (external_at caller x = Some name) in Ext.
    change ((if x =? 36224 then Some "pizlonatedFIP0_leaf" else None) = Some name) in Ext.
    destruct (Z.eqb_spec x 36224) as [->|]; discriminate.
Qed.
