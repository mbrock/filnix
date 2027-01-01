(** A caller passes exactly one argument to a variadic function with
    one fixed parameter. The adapter reads its body slot even at this
    boundary. The two memories differ only at that slot. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64ProcedureLoop Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage SelectIndirectLink
  SelectDriver SelectRep ImageViews Amd64Compiled Regs SelectFootprint Amd64Step.
From Backend Require FastPair PacketFacts ImageEnvironment MachineReplay SelectImport Sites Indirect
  NextChoice DirectManifest SelectFreeLink ImageBuild ImageLines SharedLayout Ownership ImageWords ObjectWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module I := ImageEnvironment.
From Nanofil Require IRNotation.
Section Fixture.
Import IRNotation.
Definition f := ir_fn{ "export" "va"(L %"a") -> (RClass L) {
  @"entry": %"cursor" : P = VaArgs #8 => ret %"a"
} }.
End Fixture.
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
Definition cell := Eval vm_compute in ImageLines.offset rows (pos (impl_symbol 0 (name_text n) ++ ".body" )%string).
Definition target := Eval vm_compute in match Abi.lower_function (Abi.module_symbols md) f with
  | Some pl => ImageLines.offset rows (pos (impl_symbol (pl_sig pl) (name_text n))) | None => 0 end.
Definition W value := World (fun _ _ => False) (fun _ _ _ => False)
  (fun u _ => function_header u base /\ accessible S32 32 u = true /\
    accessible S64 (base+8) u = true /\ word_at u (base+8) = dst /\
    accessible S64 (base+16) u = true /\ word_at u (base+16) = 0 /\
    accessible S64 cell u = true /\ word_at u cell = value)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None)
  [] 2064 (I.lower T) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0).
Definition V value := @ImageViews.constant 1 (W value).
Definition providers := [(n,i)].
Definition loc := Ownership.locate 1 points 0.
Definition rel (_:Fin.t 1) (_:string) : option Z := None.
Definition input value := set_reg S64 RCX base (set_reg S64 RDX base (set_bytes
  (write_at S64 (write_at S64 (write_at S64 (write_at S64 (write_at S64 (bytes FastPair.input)
     (base-16) base) (base-8) (base+131*2^48)) (base+8) dst) (base+16) 0) cell value) FastPair.input)).
Definition arm value := Sites.full raw (V value) providers loc (fun _ => false) T.
Definition accepts value := match force_pieces (module_code_allocated md) with
  | Some os => existsb (arm value i os) (items md) | _ => false end.
From Backend Require Joint PacketManifest.
Definition all_ok value := Joint.checked_with raw (fun _ => O) (V value) providers loc rel
  (fun _ _ => None) (fun _ _ => false) (fun _ => false) (arm value) Joint.disabled.
Example checks : accepts 0 = true /\ accepts target = true /\ target <> 0 /\
  label_pc ls (impl_symbol 0 (name_text n)) = Some q /\ address_of (addr (raw i)) q = dst /\
  function_check_res (env (raw i)) (mkPtr base (Fn n)) = Some ok.
Proof. vm_compute. repeat split; discriminate. Qed.
Lemma pin name b : I.lower T name = Some b -> name = n /\ b = base.
Proof.
  change (option_map (fun r => ptr_addr (I.pointer r)) (I.named [I.Row n (Some O) [] (I.Function base)] name) = Some b -> name = n /\ b = base).
  unfold I.named. cbn [filter I.key]. destruct (name_eqb name n) eqn:Eq; [|discriminate].
  apply term_eqb_eq in Eq. intros [= <-]. auto.
Qed.
Lemma runtime value : honest (W value) (rt (raw i)).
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
Definition loaded value := ImageWords.targets raw loc (V value) providers (fun _ => false) T (arm value).
Lemma good value : ImageWords.headers raw loc (V value) providers (fun _ => false) T (arm value).
Proof.
  intros j os x Check b fast generic tag (k & name & g & l & p & Low & Own & Find & Lab & Pc & -> & Row).
  destruct (pin _ _ Low) as [-> ->]. injection Own as <-.
  change (Some (Semantics.Defined f) = Some (Semantics.Defined g)) in Find. injection Find as <-.
  change (Some (impl_symbol 0 (name_text n)) = Some l) in Lab. injection Lab as <-.
  destruct checks as (_ & _ & _ & Label & Addr & _).
  change (label_pc ls (impl_symbol 0 (name_text n)) = Some p) in Pc. rewrite Label in Pc. injection Pc as <-.
  change (fast = None /\ tag = 0) in Row. destruct Row as [-> ->].
  change (ObjectWords.header (W value) base None (address_of (addr (raw i)) q) 0). rewrite Addr.
  split; [vm_compute; discriminate|]. intros v m (_ & _ & A & B & C & D & _). now repeat split.
Qed.
From Backend Require Import SelectImport Amd64Procedure.
Definition arg := [Arg L (Tmp (TAtom "x"))].
Definition ret := CResult (TAtom "r") L.
Example accepts_var : validated md /\ compiles_to_amd64 md ls /\ all_ok 0 = true /\ all_ok target = true /\
  PacketManifest.providers_ok raw (fun _ => O) (V 0) providers loc rel = true /\
  represents_memory (W 0) (input 0) SelectFreeLink.empty /\ represents_memory (W target) (input target) SelectFreeLink.empty.
Proof. split; [vm_compute;reflexivity|]. split; [apply MachineReplay.compiled; vm_compute;discriminate || reflexivity|]. vm_compute;repeat split;discriminate. Qed.
Lemma no_body : ~ dynamic_links (W 0) md (addr (raw i)) (env (raw i)).
Proof.
  intro Bad. destruct (Bad eq_refl) as (_ & _ & _ & _ & Slot).
  pose proof (Slot n f base FastPair.send (ltac:(let b := eval cbv in (hd_error (fn_blocks FastPair.send)) in match b with Some ?b' => exact b' end))
    (TAtom "q") ret arg 135 eq_refl eq_refl eq_refl eq_refl (or_introl eq_refl) eq_refl (or_introl eq_refl)
    (or_intror (or_introl eq_refl)) eq_refl ltac:(discriminate) ltac:(vm_compute;lia)) as (b & At & Body).
  vm_compute in At. injection At as <-.
  destruct accepts_var as (_ & _ & _ & _ & _ & Rep & _).
  destruct (Body _ _ Rep) as [_ Word].
  specialize (Word _ _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
  vm_compute in Word. discriminate.
Qed.
Lemma relocated : loaded target.
Proof.
  split; [apply good|]. intros j os x Check A ord eb off op idx out p sig args size cells need results name b g Act Dec Low Own Find Var Long.
  destruct (pin _ _ Low) as [-> ->]. injection Own as <-.
  change (Some (Semantics.Defined f) = Some (Semantics.Defined g)) in Find. injection Find as <-.
  exists cell. split; [vm_compute;reflexivity|]. intros v m (_ & _ & _ & _ & _ & _ & Read & Word).
  split; [exact Read|]. intros pl pc Lower Label. rewrite Word.
  vm_compute in Lower. injection Lower as <-. vm_compute in Label. injection Label as <-. reflexivity.
Qed.
