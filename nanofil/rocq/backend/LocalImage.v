(** A call can leave its file even when the file defines the function.
    We compile both functions together and check that the processor
    stays in the file until the caller returns. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64ProcedureLoop
  Gimso SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  FunctionImage PacketFixture.
From Backend Require LinkedIR SelectLibrary SharedLayout ImageLines SameFileVariadic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import PacketImage PacketHeap PacketRuntime.
Definition together := [IFunc leaf; IFunc sender].
Definition listing := Eval vm_compute in emitted together.
Definition rows := Eval vm_compute in SharedLayout.sample_rows (loc 32768) listing O None.
Definition map0 := slots rows listing ltac:(vm_compute; reflexivity) (fun _ => None) ltac:(discriminate).
Example zero_width : assembled map0.
Proof. apply ImageLines.faithful. Qed.
Definition files (i : Fin.t 2) := if Fin.eq_dec i src then
  File together listing _ map0 (mkGenv together [] free_res) (fun _ => None) else A.
Definition unit (i : Fin.t 2) := if Fin.eq_dec i src then O else 1%nat.
Definition bind i := symbol_address (rt (files i)).
Definition where_at x := match line_at map0 x with
  | Some p => Some (src,p) | None => option_map (fun p => (dst,p)) (line_at caller x) end.
(** A trace counts only when the sender returns zero. Running out of
    steps or crossing a file boundary discards the entire trace. *)
Fixpoint visit n pc v : option (list nat) := match n with
  | O => None | S fuel => option_map (cons pc) (match nth_error listing pc with
    | Some (Label (LSym _)) => visit fuel (S pc) v
    | Some (Ins op suf args) => match FunctionImage.step files where_at bind src pc quiet (Ins op suf args) v with
      | Some (next i q None,t) => if Fin.eq_dec i src then visit fuel q t else None
      | Some (done (Procedure (Returned 0)),_) => Some []
      | _ => None end
    | _ => None end) end.
From Backend Require Import SelectFamilies SelectDriver ImageOutside.
Definition chosen := Eval vm_compute in List.filter (fam_variadic together) (items together).
Lemma pick x : In x (items together) -> fam_variadic together x = true -> In x chosen.
Proof.
  intros Member Pass.
  assert (List.filter (fam_variadic together) (items together) = chosen) as Eq by (vm_compute; reflexivity).
  rewrite <- Eq. exact (proj2 (filter_In (fam_variadic together) x (items together)) (conj Member Pass)).
Qed.
Lemma here name p : label_pc listing name = Some p -> (p < List.length listing)%nat ->
  local_binding files where_at unit bind src name.
Proof.
  intros Label Range. exists p. split; [exact Label|]. split; [exact Range|].
  split.
  - intros j q [Ne [Same _]]. destruct (either_file j) as [->| ->]; [contradiction|discriminate].
  - intros x (q & key & _ & _ & _ & _ & _ & _ & External & _). discriminate.
Qed.
Lemma binding D : SelectImport.variadic_link (rebind shared D) together map0 (TAtom "leaf") leaf.
Proof.
  exists 41040,41472,36224. split; [reflexivity|]. split; [apply generic|]. split.
  - intros pc Label. vm_compute in Label. injection Label as <-. reflexivity.
  - split; [reflexivity|]. intros v m (_ & Fix & _).
    destruct (read_fixed v 41472 Fix ltac:(lia) ltac:(lia)) as [M H]. split; [exact M|].
    intros pl pc Lower At. vm_compute in Lower. injection Lower as <-. vm_compute in At. injection At as <-. exact H.
Qed.
(** The sender selects the call to the leaf. The loaded function object
    and the private entry address satisfy the assumption for that call. *)
Example loaded_call D x : In x chosen ->
  SameFileVariadic.selected files unit bind (ImageViews.constant shared) src x = true /\
  SameFileVariadic.loader files (ImageViews.constant shared) src x /\
  named_binding files where_at unit bind (ImageViews.constant shared) src D x.
Proof.
  intro Member.
  assert (Pick : SameFileVariadic.selected files unit bind (ImageViews.constant shared) src x = true)
    by (destruct Member as [<-|[]]; vm_compute; reflexivity).
  split; [exact Pick|].
  enough (Load : SameFileVariadic.loader files (ImageViews.constant shared) src x).
  { split; [exact Load|now apply SameFileVariadic.binding]. }
  destruct Member as [<-|[]].
  intros ord eb off op idx d name sig args g Act Decode [Find _].
  vm_compute in Act. injection Act as <- <- <- <-. vm_compute in Decode. injection Decode as <- <- <- <- <-.
  change (Some (Semantics.Defined leaf) = Some (Semantics.Defined g)) in Find. injection Find as <-.
  exact (binding D).
Qed.
Example selected D : validated together /\ List.length chosen = 1%nat /\
  forall x, In x (items together) -> fam_variadic together x = true ->
    named_binding files where_at unit bind (ImageViews.constant shared) src D x.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  intros x Member Pass. exact (proj2 (proj2 (loaded_call D x (pick x Member Pass)))).
Qed.
(** The sender calls the thunk, which calls the getter and then the
    adapter. The body returns to the adapter, then control passes back
    through the thunk to the sender. *)
Definition milestones := [177;330;48;54;5;108;469;228]%nat.
Example returns : option_map (List.filter (fun p => existsb (Nat.eqb p) milestones))
  (visit 500 177 input) = Some milestones.
Proof. vm_compute. reflexivity. Qed.
