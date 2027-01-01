(** The checker rebuilds a caller and a generic-only target in one file.
    We vary the contents of the loaded object without changing the listing
    or the addresses assigned to its labels. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64ProcedureLoop Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage SelectIndirectLink
  SelectDriver SelectRep ImageViews Amd64Compiled Regs SelectFootprint Amd64Step.
From Backend Require FastPair PacketFixture ImageEnvironment MachineReplay SelectImport Sites Indirect
  NextChoice DirectManifest SelectFreeLink ImageBuild ImageLines SharedLayout Ownership ImageWords ObjectWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module I := ImageEnvironment.
Definition f := PacketFixture.fixed17.
Definition n := fn_name f.
Definition md := [IFunc FastPair.send; IFunc f].
Definition ls := Eval vm_compute in MachineReplay.listing md.
Definition i : Fin.t 1 := Fin.F1.
Definition rows := Eval vm_compute in SharedLayout.sample_rows (fun p => 32768 + 64 * Z.of_nat p) ls O None.
Definition symbols := Eval vm_compute in flat_map (fun p => match nth_error ls p with
  | Some (Label (LSym s)) => [(s,ImageLines.offset rows (S p))]
  | _ => [] end) (seq 0 (List.length ls)).
Definition pos s := match label_pc ls s with Some k => k | None => O end.
Definition base := Eval vm_compute in ImageLines.offset rows (pos (function_object_symbol (name_text n))) + 16.
Definition q := Eval vm_compute in pos (impl_symbol 0 (name_text n)).
Definition dst := Eval vm_compute in ImageLines.offset rows q.
Definition T := I.Table (fun _ => ("filc_free_singleton",2048)::("filc_current_marking_state",32)::symbols)
  [I.Row n (Some O) [] (I.Function base)] (fun _ _ n => n)
  (fun _ => None) (fun _ => false) (fun _ => []) 2064.
Definition src (_:nat) := md.
Definition text (_:nat) := ls.
Definition points (_:nat) := rows.
Example build : ImageBuild.check T 0 src text points 1 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw := ImageBuild.files T 0 src text points 1 build (fun _ _ => None) ImageBuild.inert (fun _ _ => None).
Lemma built_file : built (raw i).
Proof. apply ImageBuild.sound. intros r j b flag [<-|[]] Read. contradiction. Qed.
Definition W tag adapter := World (fun _ _ => False) (fun _ _ _ => False)
  (fun u _ => function_header u base /\ accessible S32 32 u = true /\
    accessible S64 (base+8) u = true /\ word_at u (base+8) = adapter /\
    accessible S64 (base+16) u = true /\ word_at u (base+16) = tag)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None)
  [] 2064 (I.lower T) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0).
Definition V tag adapter := @ImageViews.constant 1 (W tag adapter).
Definition providers := [(n,i)].
Definition files tag adapter := NextChoice.image raw (DirectManifest.owner providers) (V tag adapter).
Definition loc := Ownership.locate 1 points 0.
Definition rel (_:Fin.t 1) (_:string) : option Z := None.
Definition input tag adapter := set_reg S64 RCX base (set_reg S64 RDX base (set_bytes
  (write_at S64 (write_at S64 (write_at S64 (write_at S64 (bytes FastPair.input)
     (base-16) base) (base-8) (base+131*2^48)) (base+8) adapter) (base+16) tag) FastPair.input)).
Definition run tag adapter k := MachineReplay.replay (files tag adapter) loc rel k [] i 5 (input tag adapter).
Definition arm tag adapter := Sites.full raw (V tag adapter) providers loc (fun _ => false) T.
Definition accepts tag adapter := match force_pieces (module_code_allocated md) with
  | Some os => existsb (arm tag adapter i os) (items md) | _ => false end.
Example checks : accepts 0 dst = true /\ accepts 135 dst = true /\ accepts 0 0 = true /\
  label_pc ls (impl_symbol 0 (name_text n)) = Some q /\ address_of (addr (raw i)) q = dst /\
  function_check_res (env (raw i)) (mkPtr base (Fn n)) = Some ok.
Proof. vm_compute. repeat split. Qed.
Lemma pin name b : I.lower T name = Some b -> name = n /\ b = base.
Proof.
  change (option_map (fun r => ptr_addr (I.pointer r)) (I.named [I.Row n (Some O) [] (I.Function base)] name) = Some b -> name = n /\ b = base).
  unfold I.named. cbn [filter I.key]. destruct (name_eqb name n) eqn:Eq; [|discriminate].
  apply term_eqb_eq in Eq. intros [= <-]. auto.
Qed.
Lemma runtime tag adapter : honest (W tag adapter) (rt (raw i)).
Proof.
  constructor; try solve [unfold contract; intros; discriminate]; try solve [intros; discriminate]; try reflexivity.
  all: try solve [intros n which o info []].
  all: try solve [intros name b Pin; destruct (pin _ _ Pin) as [-> ->]; split; [vm_compute; reflexivity|]; intros v m H; exact (proj1 H)].
  all: try solve [intros v m H; exists 32; split; [vm_compute;reflexivity|]; split; [vm_compute; easy|exact (proj1 (proj2 H))]].
  all: try solve [intros c name v t H; contradiction (checked_valid _ _ _ H)].
  all: try solve [intros name v H; contradiction (checked_valid _ _ _ H)].
  all: try solve [intros name v why H; contradiction (checked_valid _ _ _ H)].
  all: try solve [unfold atomic_update; intros c v K m ro arrays b p H; contradiction (checked_valid _ _ _ H)].
  all: intros; contradiction.
Qed.
