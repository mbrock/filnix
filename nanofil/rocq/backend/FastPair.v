(** A caller sends an integer with a nonzero high half to a function
    in another file. The signature matches, but the callee reads only
    the low half. We replay the instructions that the compiler emits
    and compare the result with the linked IR execution. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine IRNotation.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEdge FunctionImage.
From Backend Require LinkedIR LinkedPacket SelectFreeLink Regs Amd64Compiled
  Amd64AuditCompiler ImageFold DirectManifest ImageExtended.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition send := ir_fn{ "export" "send"(P %"fn", L %"x") -> (RClass L) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : L = %"q"(L %"x") => ret %"r"
} }.
Definition narrow := ir_fn{ "export" "narrow"(W %"x") -> (RClass W) {
  @"entry": => ret %"x"
} }.
Definition src := [IFunc send].
Definition dst := [IFunc narrow].
Definition listing md := match Amd64Compiled.force_pieces (Regs.module_code_allocated md) with
  | Some os => Amd64AuditCompiler.output_lines os | _ => [] end.
Definition a := Eval vm_compute in listing src.
Definition b := Eval vm_compute in listing dst.
Definition site := mkCallSite (TAtom "entry") (CResult (TAtom "r") L) (fn_name narrow)
  [Arg L (Tmp (TAtom "x"))] [] (JRet (Tmp (TAtom "r"))).
Definition sig := 135.
Definition impl := impl_symbol sig "narrow".
Definition ip := Eval vm_compute in find (fun i => match nth_error a i with
  | Some l => if ImageFold.line_dec l fast_line then true else false | None => false end) (seq 0 (List.length a)).
Definition base pc := 8192 + Z.of_nat pc.
Definition runtime ls off := mkLinkage (fun n => option_map (fun i => off + Z.of_nat i) (label_pc ls n))
  (fun _ _ => None) (fun _ _ => None).
Definition layout (ls : list line) off (ok : 0 <= off /\ off + Z.of_nat (List.length ls) < size_modulus S64) :
  addresses (runtime ls off) ls.
Proof.
  refine (exact_addresses _ ls (fun i => off + Z.of_nat i)
    (fun x => if (off <=? x) && (x <? off + Z.of_nat (List.length ls)) then Some (Z.to_nat (x-off)) else None)
    _ _ (fun _ => None) _ _).
  - intros i I. lia.
  - intros x i. destruct (_ && _) eqn:E.
    + rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E. split; [intros [= <-]; lia|intros [I J]; f_equal; lia].
    + rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in E. split; [discriminate|lia].
  - discriminate.
  - intros n i H. cbn [runtime symbol_address]. now rewrite H.
Defined.
Definition ga := mkGenv src [(fn_name narrow,mkPtr 4096 (Fn (fn_name narrow)))] (fun _ _ => None).
Definition gb := mkGenv dst [] (fun _ _ => None).
Definition bind := Binding impl narrow gb.
Definition row n := if name_eqb n (fn_name narrow) then Some bind else None.
Definition link : LinkedIR.links := fun _ n => option_map (fun r => (environment r,callee r)) (row n).
Definition A := File src a _ (layout a 16384 ltac:(vm_compute; split; discriminate || reflexivity)) ga row.
Definition B := File dst b _ (layout b 8192 ltac:(vm_compute; split; discriminate || reflexivity)) gb (fun _ => None).
Definition i : Fin.t 2 := Fin.F1.
Definition j : Fin.t 2 := Fin.FS Fin.F1.
Definition files (z : Fin.t 2) := if Fin.eq_dec z i then A else B.
Definition locate x := match line_at (addr A) x with Some p => Some (i,p) | None =>
  option_map (fun q => (j,q)) (line_at (addr B) x) end.
Definition no_reloc (_:Fin.t 2) (_:string) : option Z := None.
Definition wide := 4294967303.
Definition data x := match x with
  | 4081 | 4089 => 16 | 4094 => 131 | 4096 => 5 | 4097 => 32 | 4112 => 135
  | 16544 => 4 | 16559 => 5 | 1040 | 1296 => 1 | _ => bytes ArenaEntry.s x end.
Definition input := set_reg S64 R8 wide (set_reg S64 RDX 4096 (set_reg S64 RCX 4096 (set_bytes data ArenaEntry.s))).
Definition entryname := impl_symbol 2529 "send".
Definition first := mkFunctionCall entryname send [WPtr (mkPtr 4096 (Fn (fn_name narrow)));WInt wide] SelectFreeLink.empty input.
Fixpoint replay (n:nat) log z pc v : option (list (@event 2) * Fin.t 2 * nat * machine) :=
  match n with O => Some (log,z,pc,v) | S fuel =>
  match nth_error (code (files z)) pc with
  | Some (Label (LSym _)) => replay fuel log z (S pc) v
  | Some (Ins op suf args) => match FunctionImage.step files locate no_reloc z pc (fun _ => false) (Ins op suf args) v with
    | Some (next z' q change,t) => replay fuel (match change with Some e => e::log | None => log end) z' q t
    | _ => None end
  | _ => None end end.
Definition run n := replay n [] i 5 input.
Definition u := match run 39 with Some (_,_,_,v) => v | _ => input end.
Definition p := match ip with Some pc => pc | None => O end.
Definition k := address_of (addr A) (S p).
Definition child := invoke bind [WInt 7] SelectFreeLink.empty u k.
Definition sent := call_machine child.
Local Abbreviation reached := (reaches files locate no_reloc i first).
Lemma sound n log z pc v : reached log z pc v -> forall l y q t,
  replay n log z pc v = Some (l,y,q,t) -> reached l y q t.
Proof.
  revert log z pc v. induction n as [|n IH]; intros log z pc v H l y q t; cbn [replay].
  - now intros [= <- <- <- <-].
  - destruct (nth_error _ _) as [[symb|fixed|op suf args|dir]|] eqn:Line; try discriminate.
    + destruct symb; try discriminate. apply IH. eapply FunctionImage.skip; eassumption.
    + destruct (FunctionImage.step _ _ _ _ _ _ _ _) as [[[j' q' change|why] u']|] eqn:Step; try discriminate.
      apply IH. eapply FunctionImage.execute; eassumption.
Qed.

Lemma compiled md : listing md <> [] -> Amd64Labels.unique_labels (listing md) = true ->
  compiles_to_amd64 md (listing md).
Proof.
  unfold compiles_to_amd64,listing. destruct (Amd64Compiled.force_pieces _) as [os|]; [|contradiction].
  intros _ U. exists os. auto.
Qed.

Lemma replayed n (P : list (@event 2) -> Fin.t 2 -> nat -> machine -> Prop) :
  (match run n with Some (l,z,q,t) => P l z q t | None => False end) ->
  exists l z q t, reached l z q t /\ P l z q t.
Proof.
  assert (Begin : reached [] i 5 input) by (apply begin_at; reflexivity).
  destruct (run n) as [[[[l z] q] t]|] eqn:E; [|contradiction].
  intro H. exists l,z,q,t. exact (conj (sound n _ _ _ _ Begin _ _ _ _ E) H).
Qed.
Definition hit l (z:Fin.t 2) (q:nat) t := match l with
  | [into a0 p0 v b0 n] => a0 = i /\ p0 = p /\ b0 = j /\ n = 5%nat /\ z = j /\ q = 5%nat /\
      get_reg S64 RDX v = wide /\ get_reg S64 RDX t = wide
  | _ => False end.
Definition resumed l (z:Fin.t 2) (q:nat) t := match l with
  | [back b1 a1 r v;into a0 p0 _ b0 n] => a0 = i /\ p0 = p /\ b0 = j /\ n = 5%nat /\
      b1 = j /\ a1 = i /\ r = S p /\ z = i /\ q = S p /\ get_reg S64 RDX v = 7 /\ get_reg S64 RDX t = 7
  | _ => False end.

(** The caller performs the pointer check and the comparison. The machine
    still carries all 64 bits at entry. The leaf reads EDX and returns
    seven in RDX to the instruction after the call. *)
Example two_files : validated src /\ validated dst /\ compiles_to_amd64 src a /\ compiles_to_amd64 dst b /\
  LinkedPacket.matched site narrow = true /\ DirectManifest.abi narrow (site_result site) (site_args site) = false /\
  direct_route link A B site bind 5 /\ nth_error a p = Some fast_line /\
  get_reg S64 RDX sent = wide /\ call_arguments child = [WInt 7] /\
  indirect_call_conv narrow (site_result site) (site_args site) [WInt wide] = Some (Converted [WInt 7] None) /\
  (exists l z q t, reached l z q t /\ hit l z q t) /\
  (exists l z q t, reached l z q t /\ resumed l z q t).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [apply (compiled src); vm_compute; discriminate || reflexivity|].
  split; [apply (compiled dst); vm_compute; discriminate || reflexivity|].
  split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [repeat split; reflexivity|].
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply (replayed 40 hit)|apply (replayed 52 resumed)]; vm_compute; now repeat split.
Qed.

Example linked : LinkedIR.accepted (LinkedIR.E_link link) ga site [WInt wide] SelectFreeLink.empty
    (Ret (WInt 7)) SelectFreeLink.empty.
Proof.
  split.
  - exists 1%nat. split; [reflexivity|]. split; [reflexivity|].
    exists [WInt 7],None. eexists. exists (-1). eexists. exists (Ret (WInt 7)).
    split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    split; [apply rt_step,OpenIR.open_core,step_next; reflexivity|]. repeat split; reflexivity.
  - intros R. constructor.
    + intro x. change (0 <= 0 < 256). lia.
    + exists [WInt 7]. vm_compute. repeat split; auto; discriminate.
    + exact R.
    + intros z r E. discriminate.
    + split; intros; discriminate.
Qed.

(** Neither builder admits this call. Changing the file views or the
    unit numbers cannot give the push a named explanation. *)
Lemma no_old units V l rest z caller D c : explains files locate units V link i first l rest z caller D c ->
  forall v, l <> [into i p v j 5].
Proof.
  intros H v ->. eapply ImageExtended.old_refuses; [| |exact H]; discriminate || reflexivity.
Qed.

Theorem old_impossible units V : ~ safe_execution files locate units no_reloc V link i first.
Proof.
  intro Safe. destruct two_files as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (l & z & q & t & R & Hit) & _).
  destruct (Safe _ _ _ _ R) as (_ & _ & (rest & caller & D & c & X) & _).
  destruct l as [|[a0 p0 v b0 n|] [|e l]]; try contradiction.
  destruct Hit as (-> & -> & -> & -> & _). exact (no_old _ _ _ _ _ _ _ _ X v eq_refl).
Qed.
