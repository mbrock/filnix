(** The caller reads the signature before it chooses an entry. Even
    when the adapter address and signature are correct, the fast call
    can lead outside the file. The checker requires the loader to name
    the fast entry that the compiler emitted. The published theorems
    leave pointer calls disabled. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64ProcedureLoop Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage SelectIndirectLink
  SelectDriver SelectRep ImageViews Amd64Compiled Regs.
From Backend Require FastPair PacketFixture ImageEnvironment MachineReplay SelectImport Sites Indirect
  NextChoice DirectManifest SelectFreeLink Amd64Step.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module I := ImageEnvironment.
Definition f := FastPair.narrow.
Definition n := fn_name f.
Definition md := [IFunc FastPair.send; IFunc f].
Definition ls := Eval vm_compute in MachineReplay.listing md.
Definition i : Fin.t 1 := Fin.F1.
Definition T := I.Table (fun _ => []) [I.Row n (Some O) [] (I.Function 4096)] (fun _ _ n => n)
  (fun _ => None) (fun _ => false) (fun _ => []) 16.
Definition raw (_:Fin.t 1) := File md ls _ (FastPair.layout ls 16384 ltac:(vm_compute; split; discriminate || reflexivity))
  (I.image_env T O md) (fun _ => None).
Definition q := Eval vm_compute in match label_pc ls (".Lnarrow..generic") with Some k => k | None => O end.
Definition dst := address_of (addr (raw i)) q.
Definition W tag := I.view_of T O (World (fun _ _ => False) (fun _ _ _ => True)
  (fun u _ => Amd64Step.accessible S64 4104 u = true /\ word_at u 4104 = dst /\
                Amd64Step.accessible S64 4112 u = true /\ word_at u 4112 = tag)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None)
  [] 16 (fun _ => None) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0)).
Definition V tag := @ImageViews.constant 1 (W tag).
Definition providers := [(n,i)].
Definition files tag := NextChoice.image raw (DirectManifest.owner providers) (V tag).
Definition loc x := option_map (fun p => (i,p)) (line_at (addr (raw i)) x).
Definition rel (_:Fin.t 1) (_:string) : option Z := None.
Definition input tag := set_bytes (write_at S64 (write_at S64 (bytes FastPair.input) 4104 dst) 4112 tag) FastPair.input.
Definition run tag k := MachineReplay.replay (files tag) loc rel k [] i 5 (input tag).
Definition accepts v := match force_pieces (module_code_allocated md) with
  | Some os => existsb (Sites.full raw v providers loc (fun _ => false) T i os) (items md)
  | _ => false end.
Definition pass tag := accepts (V tag).
Example checks : validated md /\ compiles_to_amd64 md ls /\ pass 0 = false /\ pass 135 = false /\
  label_pc ls (".Lnarrow..generic") = Some q /\
  function_check_res (env (files 0 i)) (mkPtr 4096 (Fn n)) = Some ok.
Proof.
  split; [vm_compute;reflexivity|]. split; [apply MachineReplay.compiled; vm_compute; discriminate || reflexivity|].
  vm_compute. repeat split.
Qed.
(** The adapter address at offset eight stays fixed when we change
    the signature at offset sixteen. *)
Example old_words tag : Indirect.words raw (V tag) providers T.
Proof.
  intros a j name b g l p Low Owner Find Lab Pc u m Rep.
  change (option_map (fun r => ptr_addr (I.pointer r)) (I.named [I.Row n (Some O) [] (I.Function 4096)] name) = Some b) in Low.
  unfold I.named in Low. cbn [filter I.key] in Low. destruct (name_eqb name n) eqn:Eq; [|discriminate].
  apply term_eqb_eq in Eq. subst name. injection Low as <-. injection Owner as <-.
  change (Some (Semantics.Defined f) = Some (Semantics.Defined g)) in Find. injection Find as <-.
  change (Some (".Lnarrow..generic") = Some l) in Lab. injection Lab as <-.
  change (label_pc ls (".Lnarrow..generic") = Some p) in Pc.
  destruct checks as (_ & _ & _ & _ & Label & _). rewrite Label in Pc. injection Pc as <-.
  exact (conj (proj1 Rep) (proj1 (proj2 Rep))).
Qed.
Example missing : (exists need ws result, Abi.public_object f = Some (FastAndGeneric 135 need ws result)) /\
  fast_object (at_file (V 135) i) n = None /\ Sites.implementation raw (V 135) providers i i f = false /\
  match run 135 39 with Some (_,_,p,t) => nth_error ls p = Some SelectImport.fast_line /\
    represents_memory (at_file (V 135) i) t SelectFreeLink.empty /\
    get_reg S64 RSI t = 4096 /\ word_at t 4112 = 135 /\ word_at t 4104 = dst /\
    line_at (addr (raw i)) (word_at t 4096) = None | _ => False end.
Proof. split; [do 3 eexists; reflexivity|]. vm_compute. repeat split. Qed.

(** Changing just the address or just the signature spoils a correct
    registration. The second target has seventeen parameters, so it
    has no fast entry to register. *)
Definition entry := match label_pc ls (impl_symbol 135 (name_text n)) with
  | Some pc => address_of (addr (raw i)) pc | None => 0 end.
Definition table name fast := I.Table (fun _ => []) [I.Row name (Some O) [] (I.Function 4096)]
  (fun _ _ n => n) (fun _ => fast) (fun _ => false) (fun _ => []) 16.
Definition registered tag x := accepts (@ImageViews.constant 1 (I.view_of (table n (Some (tag,x))) O (W 135))).
Definition generic := [IFunc FastPair.send; IFunc PacketFixture.fixed17].
Definition listing := Eval vm_compute in MachineReplay.listing generic.
Definition only fast := let name := fn_name PacketFixture.fixed17 in let t := table name fast in
  let a := FastPair.layout listing 16384 ltac:(vm_compute; split; discriminate || reflexivity) in
  let file := File generic listing _ a (I.image_env t O generic) (fun _ => None) in
  let locate x := option_map (fun p => (i,p)) (line_at a x) in
  let view := @ImageViews.constant 1 (I.view_of t O (W 0)) in
  match force_pieces (module_code_allocated generic) with
  | Some os => existsb (Sites.full (fun _ => file) view [(name,i)] locate (fun _ => false) t i os) (items generic)
  | _ => false end.
Example registration : registered 135 entry = true /\ registered 135 (entry+1) = false /\
  registered 136 entry = false /\ only None = true /\ only (Some (135,entry)) = false.
Proof. vm_compute. repeat split. Qed.
