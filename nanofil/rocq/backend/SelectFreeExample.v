(** A caller passes a null pointer through the public thunk for free.
    The [[getter]] returns a function object whose fast entry lies
    outside this file. The library returns without touching the heap. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64AuditDecode Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld
  Amd64AuditTransfer Amd64AuditRegisters Amd64Checks Amd64Poll Amd64Published
  Gimso SelectRuntime Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory
  Amd64Procedure SelectRep SelectFootprint SelectTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Body.
Import IRNotation.
Definition outer := ir_fn{ "export" "outer"(W %"x") -> (RClass W) {
  @"start": => br %"x" ? "stop" : "invoke";
  @"stop": => ret %"x";
  @"invoke": call void $"free"(P #0) => ret %"x"
} }.
End Body.
Import Body.
Definition inner := free_name.
Definition md := [IFunc outer].
Definition code := Eval vm_compute in match force_pieces (module_code_allocated md) with
  | Some out => output_lines out | None => [] end.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) outer) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition env := mkGenv md [(free_name,mkPtr 4096 (Fn free_name))] free_res.

(** The linker places the object at 4080 and the fast entry at 8193.
    Only the entry needs an address outside the file's line table. *)
Definition image x := match x with
  | 4081 | 4089 => 16 | 4094 => 131 | 4096 => 1 | 4097 => 32 | 4112 => 41 | 4113 => 4
  | 33793 => 121 | 37633 => 136 | _ => bytes ArenaEntry.s x end.
Definition state x := mkMachine (fun r => match r with RDX => x | _ => regs ArenaEntry.s r end)
  (fun _ => false) image (fun _ => true).
Definition s := state 0.
Definition request := mkFunctionCall (symbol spec) outer [WInt 0] ArenaEntry.m s.
Definition fixed x := 32 <= x < 36 \/ 4080 <= x < 4120.
Definition history v m := m_regions m = [] /\ forall x, fixed x -> bytes v x = image x /\ mapped v x = true.
Definition model := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  history (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) (sample_origins "outer" 116) 2064
  (fun n => if name_eqb n inner then Some 4096 else None) (fun _ _ => False)
  (fun n => if name_eqb n inner then Some (1065,8193) else None) (fun n => name_eqb n inner) [] empty_frame (0,0).
Definition impl := impl_symbol 1065 "free".
Definition runtime (fallback : string -> machine -> option machine) := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (sample_address pc)
  | None => if String.eqb name "pizlonatedFO_free" then Some 4080 else
      if String.eqb name impl then Some 8193 else sample_symbol [] name end)
  (fun name v => if String.eqb name "pizlonated_free" then Some (set_reg S64 RDX 4096 (set_reg S64 RAX 4096 v)) else fallback name v)
  (fun name _ => if String.eqb name impl then Some Exhausted else None).
Definition index_of x := Z.to_nat ((x-4096)/256).
Definition link fallback : addresses (runtime fallback) code.
Proof.
  refine (exact_addresses (runtime fallback) code sample_address (fun x => if (Nat.ltb (index_of x) (List.length code) &&
    (sample_address (index_of x) =? x)) then Some (index_of x) else None) _ _
    (fun x => if x =? 8193 then Some impl else None) _ _).
  - intros pc Bound. change (pc < 201)%nat in Bound. change (0 <= sample_address pc < 18446744073709551616).
    unfold sample_address. lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold index_of. rewrite sample_inverse,Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - intros x n. destruct (Z.eqb_spec x 8193); [subst x|discriminate]. intro E. injection E as <-. now split.
  - intros name pc At. cbn [runtime symbol_address]. now rewrite At.
Defined.

Lemma pin n b : function_lower model n = Some b -> n = inner /\ b = 4096.
Proof.
  cbn [model function_lower]. destruct (name_eqb n inner) eqn:E; [|discriminate].
  apply term_eqb_eq in E. intro Eq. now injection Eq as <-.
Qed.

Lemma linked fallback : honest model (runtime fallback).
Proof.
  constructor; try (unfold contract; intros; contradiction); try (intros; contradiction);
    try (intros ? ? _; reflexivity);
    try (try unfold contract; try unfold atomic_update; intros; match goal with H : checked_input _ _ _ |- _ => apply checked_valid in H; contradiction end).
  - intros; discriminate.
  - intros n which o info [E|[E|[]]]; inversion E; subst; split; reflexivity.
  - reflexivity.
  - intros n b Row. destruct (pin _ _ Row) as [-> ->]. split; [reflexivity|]. intros v m [_ Keep].
    split; [vm_compute; easy|]. split; [reflexivity|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    split; [transitivity (read_at S64 image (4096-16)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    transitivity (read_at S64 image (4096-8)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity].
  - intros n sig entry Row. cbn [fast_object model] in Row. destruct (name_eqb n inner) eqn:E; [|discriminate].
    apply term_eqb_eq in E. subst n. injection Row as <- <-. exists 4096,0. split; [reflexivity|].
    split; [reflexivity|]. split; [vm_compute; easy|]. intros v m [_ Keep].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    split; [transitivity (read_at S64 image 4096); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    split; [transitivity (read_at S64 image (4096+16)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    transitivity (read_at S64 image (4096+8)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity].
  - intros n b v m _ Row _ _ _ _. destruct (pin _ _ Row) as [-> ->].
    exists (set_reg S64 RDX 4096 (set_reg S64 RAX 4096 v)). repeat split; try reflexivity.
    intros r Other. destruct r; try reflexivity; exfalso; apply Other; cbn; auto.
  - intros v m [_ Keep]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros i I. change (0 <= i < 4) in I. apply Keep. unfold fixed. lia.
Qed.

Lemma no_copy n : ~ local_value md n.
Proof.
  intros ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
  destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[]]. discriminate.
Qed.

Definition zero := state 0.

Lemma outer_entry (invoke : bool) : SelectRuntime.ready model md
  (mkFunctionCall (symbol spec) outer [WInt (if invoke then 0 else 7)] ArenaEntry.m (state (if invoke then 0 else 7))).
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [constructor; [destruct invoke; reflexivity|constructor]|]].
    2: { intros g i [E|[]] Found. injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World (state (if invoke then 0 else 7)) ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i [Bad|[]]; discriminate|destruct invoke; now split]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split.
      { apply no_frames; [reflexivity|split; [intros k i Bad; contradiction|split; intros; contradiction]]. }
      split; [unfold public_packet; cbn zeta; apply paired_one; destruct invoke; reflexivity|].
      split; [intros n g flag; discriminate|]. split.
      2: { split; [|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]].
           split; [|split].
           3: { split; [intros k i Bad|intros x (k & i & Bad & _)]; contradiction. }
           1: intros lw b flag.
           2: intros lw n.
           all: intros (d & r & a & Bad & _); contradiction. }
      split.
      { intros f [E|[]] which Kind. injection E as Eq. subst f.
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
          [left; reflexivity| |right; left; reflexivity|];
          intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split. }
      split.
      * intros o info (key & [E|[E|[]]]); injection E as A B C; subst; vm_compute; easy.
      * intros x Meta. split; [reflexivity|]. change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)).
        destruct Meta as [Free|[(o & info & (key & [E|[E|[]]]) & Range)|(n & b & Found & Range)]].
        -- change (2064-16 <= x < 2064) in Free. lia.
        -- injection E as A B C. subst. unfold sample_address in *. lia.
        -- injection E as A B C. subst. unfold sample_address in *. lia.
        -- destruct (pin _ _ Found) as [_ ->]. unfold function_bytes in Range. lia.
  - split; [reflexivity|intros; now split].
  - intros n b x Row Range. destruct (pin _ _ Row) as [_ ->].
    change (~ (98304 <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). unfold function_bytes in Range. lia.
  - exact (initial_bytes _ _ _ arena_ready).
  - exact (initial_regions _ _ _ arena_ready).
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n H. contradiction (no_copy n).
  - intros n g sig [H _]. contradiction (no_copy n).
  - intros n ((g & b & d & args & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Eq|[]]. injection Eq as _ <- _.
    split; [reflexivity|now exists 4096].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[]]. discriminate.
  - intros v t m [Region Keep] Change. split; [|reflexivity]. split; [exact Region|].
    intros x Fix. destruct (Change x) as [B M].
    + change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)). unfold fixed in Fix. lia.
    + rewrite B,M. exact (Keep x Fix).
  - intros v t m K ro arr b obj a z value [Region _] _ _ Found. rewrite Region in Found. discriminate.
  - intros v t m K ro arr b obj a p lw [Region _] _ _ _ Found. rewrite Region in Found. discriminate.
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.

Definition fallback (name : string) (v : machine) : option machine :=
  if String.eqb name impl && (reg64_at v RDX =? 0) && (Z.land (get_reg S8 RAX v) 1 =? 0)
  then Some v else None.
Fixpoint run (n pc : nat) (v : machine) : option (nat * machine) :=
  match n with
  | O => Some (pc,v)
  | S k => match nth_error code pc with
    | Some (Label (LSym _)) => run k (S pc) v
    | Some (Ins op suf args) => match file_step (link fallback) (fun _ => false) pc (Ins op suf args) v with
      | Some (Go j,t) => run k j t | _ => None end
    | _ => None end
  end.

From Backend Require Import SelectFree SelectFile.

Lemma library : free_links model (link fallback) md env.
Proof.
  intro Site. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [now exists 4096|]. split; [exists 8193; repeat split|].
  intros c K m ro arrays v p (_ & _ & _ & _ & _ & _ & Addr & Home & Hist & Heap & Auth & _).
  change (match (if (reg64_at v RDX =? 0) && (Z.land (get_reg S8 RAX v) 1 =? 0)
      then Some v else None) with
    | Some t => SelectFree.returns model c K m ro arrays v p t
    | None => exists stop, Some Exhausted = Some stop /\ stops_at m v p stop end).
  destruct (_ && _) eqn:Test; [|exists Exhausted; split; [reflexivity|now left]].
  rewrite andb_true_iff,!Z.eqb_eq,Addr in Test. destruct Test as [Zero Bit].
  exists m. split.
  - cbn [free_res]. rewrite Zero. destruct Home as [[[Root _]|(b & obj & _ & _ & _ & E & _)]|[(n & E & _)|(k & i & E & _)]].
    + inversion Root; [reflexivity|apply null_free].
    + rewrite E. apply null_free.
    + now rewrite E.
    + now rewrite E.
  - split; [repeat split; reflexivity|]. split; [exact Bit|]. split; [reflexivity|].
    split; [rewrite Zero; split; [unfold header_write; contradiction|reflexivity]|]. split.
    + unfold borrowed_storage. cbn zeta. split; [reflexivity|]. split; [reflexivity|].
      split; [auto|]. split; [reflexivity|]. split; [intros; now split|].
      split; [unfold frame_storage,same_word; intros; repeat split; reflexivity|].
      split; [reflexivity|]. unfold cache_effect. change (may_publish model implementation) with false.
      intros; now split.
    + split; [intros; now split|]. split; [exact Hist|]. split; [exact Heap|].
      split; [exact Auth|]. split; [intros; now split|].
      split; [auto|]. split; [auto|]. split; auto.
Qed.

Definition before := match run 55 5 s with Some (_,v) => v | None => s end.
Definition null := mkPtr 0 CNone.

Example transfer : validated md /\ SelectRuntime.ready model md request /\ honest model (runtime fallback) /\
  required md /\ free_links model (link fallback) md env /\
  option_map fst (run 55 5 s) = Some 173%nat /\
  offered model request (plain (fun _ => False)) ArenaEntry.m (fun _ => false) (fun _ => 0) before null /\
  read_at S64 (bytes before) (reg64_at before RSI) = 8193 /\
  call_helper (runtime fallback) impl before = Some before /\ option_map fst (run 1 173 before) = Some 174%nat.
Proof.
  split; [vm_compute; reflexivity|]. split; [exact (outer_entry true)|]. split; [apply linked|].
  split.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros lk align items [Bad|[]]; discriminate|].
    exists outer. eexists. exists (Const 0). split; [now left|].
    split; [right; right; left; reflexivity|]. split; [now left|reflexivity].
  - split; [exact library|]. split; [vm_compute; reflexivity|]. split.
    2: { split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
         change (fallback impl before = Some before). unfold fallback.
         assert (Test : String.eqb impl impl && (reg64_at before RDX =? 0) &&
           (Z.land (get_reg S8 RAX before) 1 =? 0) = true) by (vm_compute; reflexivity).
         now rewrite Test. }
    split; [vm_compute; easy|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|]. split; [vm_compute; easy|].
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    split; [|split].
    + assert (Low : reg64_at before RCX = 0) by (vm_compute; reflexivity).
      rewrite Low. left. left. split; [apply EmptyRoot|now left].
    + split; [reflexivity|]. intros x Range.
      assert (Check : forallb (fun i => (bytes before (Z.of_nat i) =? image (Z.of_nat i)) && mapped before (Z.of_nat i))
        (seq 32 4 ++ seq 4080 40) = true) by (vm_compute; reflexivity).
      rewrite forallb_forall in Check. specialize (Check (Z.to_nat x) ltac:(rewrite in_app_iff,!in_seq; unfold fixed in Range; lia)).
      now rewrite Z2Nat.id, andb_true_iff,Z.eqb_eq in Check by (unfold fixed in Range; lia).
    + split; [constructor; intros; contradiction|]. split; [intros k i Bad; contradiction|]. split.
      * intros x X b obj Bad. contradiction.
      * split; intros x Bad; exact (False_rect _ Bad).
Qed.

(** Free leaves the bytes in place. A second pointer to the same
    object can no longer read them because the object now has size zero. *)
Definition region end_ life := mkMem (fun _ => 42) [mkRegion (Oid 64 O) end_ Heap life] (fun _ => Obj (Oid 64 O)) (fun _ => None).
Definition physical upper flags := mkMachine (fun _ => 64) (fun _ => false)
  (fun x => if x =? 48 then upper else if x =? 62 then flags
    else if (48 <=? x) && (x <? 64) then 0 else 42) (fun _ => true).

Example release : free_res (WPtr (mkPtr 64 (Obj (Oid 64 O)))) (region 80 Live) = Some (ok,region 64 Freed) /\
  writes (physical 80 0) (physical 64 4) 64 /\
  free_res (WPtr (mkPtr 64 (Obj (Oid 64 O)))) (region 64 Freed) = Some (RTrap DoubleFree,region 64 Freed) /\
  free_res (WPtr (mkPtr 65 (Obj (Oid 64 O)))) (region 80 Live) = Some (RTrap InvalidFree,region 80 Live) /\
  access_res (region 64 Freed) 64 (aux_at (region 64 Freed) 64) 1 Read 1 = Some (RTrap OutOfBounds).
Proof.
  split; [reflexivity|]. split; [|repeat split]. split; [intros; vm_compute; easy|].
  intros x _ Other. cbn [physical mkMachine bytes]. rewrite (proj2 (Z.eqb_neq x 48) ltac:(lia)),
    (proj2 (Z.eqb_neq x 62) ltac:(lia)). reflexivity.
Qed.

Definition redirected := set_reg S64 RDX 64 (set_reg S64 RCX 2064 s).
Example diagnostic : stops_at (region 64 Freed) redirected (mkPtr 64 (Obj (Oid 64 O))) (FailedFreeGlobal 2064) /\
  ~ runtime_trap (region 80 Live) redirected (FailedFreeGlobal 2064) DoubleFree /\
  stops_at (region 64 Freed) (set_reg S64 RDX 65 redirected) (mkPtr 65 (Obj (Oid 64 O))) (FailedFreeGlobal 2064).
Proof.
  split; [|split].
  - right. exists DoubleFree. split; [reflexivity|]. right. repeat split; try (vm_compute; easy).
    exists (Oid 64 O). now split.
  - intros (_ & _ & _ & _ & base & Bad & _). cbn [region m_regions object_region r_id] in Bad.
    destruct (oid_eqb (Oid 64 O) base); discriminate.
  - right. exists InvalidFree. split; [reflexivity|]. right. repeat split; try (vm_compute; easy).
    exists (Oid 64 O). now split.
Qed.

From Backend Require SelectFamilies SelectDriver SelectImport.

(** The caller needs no import table. The library contract supplies
    the one external function that its thunk invokes. *)
Example covered_call : SelectDriver.covered SelectFamilies.family md /\
  SelectImport.links OpenIR.E_safe model (fun _ => None) (runtime fallback) code (link fallback) md env.
Proof.
  split.
  - split; [intros g [E|[]]; injection E as <-; reflexivity|].
    split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
    intros _ _ _ [<-|[<-|[<-|[]]]]; [intros []|intros []|intros [<-|[]]; exact I].
  - split.
    + split; [split; discriminate|]. intros n f b d args (_ & _ & _ & _ & _ & Other) [E|[]] B I. injection E as <-.
      destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Eq|[]]. injection Eq as _ <- _. discriminate.
    + split; [apply SelectImport.unresolved; reflexivity|]. split; [split; discriminate|]. split; [exact library|].
      intros n g (Found & Var & _). unfold md in Found. cbn [find_direct] in Found.
      destruct (name_eqb _ _) in Found; [injection Found as <-; discriminate|discriminate].
Qed.
