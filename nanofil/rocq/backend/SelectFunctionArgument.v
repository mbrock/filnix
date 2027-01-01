(** A C function can test a pointer for null without knowing whether it
    points to data or code. We pass a function [[capability]] to the
    compiled null test and check that its [[lower]] agrees with the linker. *)

From Stdlib Require Import List ZArith String Lia.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64AuditDecode Amd64AuditDecodeProof Amd64File Amd64Poll Amd64Compiled Amd64AuditCompiler
  Amd64AuditInterface Amd64AuditWorld Amd64Aux SelectHeap Amd64AuditTransfer Amd64Published.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Gimso SelectDriver SelectFamilies SelectPair SelectRuntime
  Amd64NativeHeap Amd64Checks Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectFootprint.
From Backend Require PlainHandles.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The IR can pass a function pointer to [is_null]. The example also
    checks that the validator accepts the function and that the proof
    covers every instruction in its body. *)
Example ir_accepts_function_argument n :
  validated pointer_branch /\ covered family pointer_branch /\
  exists f fr, pointer_branch = [IFunc f] /\
    call_frame f [WPtr (mkPtr 4096 (Fn n))] = Some fr.
Proof.
  split; [exact (proj1 (SelectPair.recognized _ (or_introl eq_refl)))|].
  split; [exact (proj2 (paired_covered _ (or_introl eq_refl)))|].
  eexists. eexists. split; reflexivity.
Qed.

(** The linker puts two function objects at different addresses. Both
    have valid headers. The processor returns the second lower in RCX,
    so changing just the IR function name must invalidate the result. *)
Module FunctionReturn.
Definition f := TAtom "f"%string.
Definition g := TAtom "g"%string.
Definition functions n := if name_eqb n f then Some 4096 else if name_eqb n g then Some 8192 else None.
Definition header bytes b := write_at S64 (write_at S64 bytes (b-16) b) (b-8) (b + 131 * 2^48).
Definition state sp := mkMachine (fun r => match r with RSP => sp | RCX => 8192 | RDX => 123 | _ => 0 end)
  (fun _ => false) (header (header (fun _ => 0) 4096) 8192) (fun _ => true).
Import IRNotation.
Definition echo := ir_fn{ "export" "echo"(P %"x") -> (RClass P) { @"entry": => ret %"x" } }.
Definition request := mkFunctionCall "echo"%string echo [WPtr (mkPtr 123 (Fn g))] ArenaEntry.m (state 256).
Definition returns n := FileCall.result functions request (Returned 0) (state 264)
  (Ret (WPtr (mkPtr 123 (Fn n)))) ArenaEntry.m.
End FunctionReturn.
Import FunctionReturn.

Example same_lower : function_header (state 264) 4096 /\ returns g.
Proof.
  split; [vm_compute; repeat split; easy|].
  split.
  - exists (plain (fun _ => False)),(fun _ => false),(fun _ => 0). split.
    + constructor; intros; contradiction.
    + split; [reflexivity|]. split; [reflexivity|]. right. left. exists g. split; [reflexivity|].
      vm_compute; repeat split; easy.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros r _; destruct r; reflexivity|]. split; reflexivity.
Qed.

Example different_lower : ~ returns f.
Proof. intros (_ & _ & _ & _ & _ & _ & Pin). discriminate Pin. Qed.

(** ## A caller with a function pointer

    A caller can pass the pointer directly or save it in a field for
    later. The direct call puts the address in RDX and the lower in
    RCX. The store puts the lower in the object's [[aux]] array. *)
Module Argument.
Definition target := TAtom "is_null".
Definition table n := if name_eqb n target then Some 4096 else None.
Definition fn := match pointer_branch with IFunc x :: _ => x | _ => ArenaEntry.f end.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols pointer_branch) fn) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition listing := Eval vm_compute in
  match force_pieces (module_code_allocated pointer_branch) with
  | Some out => output_lines out | None => [] end.
Definition obj := mkRegion (Oid 64 O) 72 Heap Live.
(** The getter example below also installs a fast address and a signature.
    The plain argument example leaves those words and the table empty. *)
Section Image.
Variable enabled : bool.
Definition image_for x := match x with
  | 32 => 1 | 48 => 72 | 56 => 96 | 136 => 2 | 1040 | 1296 => 1
  | 4081 | 4089 => 16 | 4094 => 131 | 4097 => if enabled then 32 else 0
  | 4112 => if enabled then 9 else 0 | _ => bytes ArenaEntry.s x end.
Definition state_for := mkMachine (fun r => match r with RDX | RCX => 4096 | _ => regs ArenaEntry.s r end)
  (fun _ => false) image_for (fun _ => true).
Definition arg := WPtr (mkPtr 4096 (Fn target)).
Definition call_for := mkFunctionCall (symbol spec) fn [arg] ArenaEntry.m state_for.
Definition fixed x := 32 <= x < 36 \/ 56 <= x < 64 \/ 4080 <= x < 4120.
Definition history_for v m := (forall b r, object_region b (m_regions m) = Some r -> b = Oid 64 O /\ r = obj) /\
  forall x, fixed x -> bytes v x = image_for x /\ mapped v x = true.
Definition barrier := "filc_store_barrier_for_lower_slow".
Definition model_for := SelectRuntime.World (fun n _ => n = poll_helper \/ n = barrier) (fun _ _ _ => True)
  history_for (fun _ _ => released) (fun _ => (0,0)) (fun _ => None)
  [(Some ("is_null","c"),896,1024);(Some ("is_null","n"),960,1280)] 2064 table
  (fun _ => False) (fun _ _ => False)
  (fun n => if (enabled && name_eqb n target)%bool then Some (9,8192) else None) (fun _ => false) [] empty_frame (0,0).
End Image.
Definition model := model_for false.
Definition s := state_for false.
Definition c := call_for false.
Definition image := image_for false.
Definition runtime := mkLinkage (fun n => if String.eqb n "pizlonatedFO_is_null" then Some 4080 else
    if String.eqb n (impl_symbol 9 "is_null") then Some 8192 else sample_symbol (origin_table model) n)
  (fun n v => if (String.eqb n poll_helper || String.eqb n barrier)%bool then Some v else None)
  (fun _ _ => None).
End Argument.
Import Argument.

Lemma pin n b : function_lower model n = Some b -> n = target /\ b = 4096.
Proof.
  change (table n = Some b -> n = target /\ b = 4096). unfold table. destruct (name_eqb n target) eqn:E; [|discriminate].
  apply term_eqb_eq in E. intro Eq. now injection Eq as <-.
Qed.

Section Images.
Variable enabled : bool.
Let image := image_for enabled.
Let model := model_for enabled.
Let c := call_for enabled.
Let s := state_for enabled.

Lemma image_header v m : history_for enabled v m -> function_header v 4096.
Proof.
  intros [_ Keep]. split; [vm_compute; easy|]. split; [reflexivity|].
  split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
  split; [transitivity (read_at S64 image (4096-16)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
  split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
  transitivity (read_at S64 image (4096-8)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity].
Qed.

Lemma linked_image : honest model runtime.
Proof.
  constructor; try (unfold contract; intros; discriminate); try (intros ? ? _; reflexivity).
  - intros n which o info [E|[E|[]]]; inversion E; subst; split; reflexivity.
  - reflexivity.
  - intros b Bad. contradiction.
  - intros n b Found. destruct (pin _ _ Found) as [-> ->]. split; [reflexivity|exact image_header].
  - intros n sig entry Row. change ((if (enabled && name_eqb n target)%bool then Some (9,8192) else None) = Some (sig,entry)) in Row.
    destruct enabled; [|discriminate]. cbn [andb] in Row. destruct (name_eqb n target) eqn:N; [|discriminate].
    apply term_eqb_eq in N. subst n. injection Row as <- <-. exists 4096,0. split; [reflexivity|].
    split; [reflexivity|]. split; [vm_compute; easy|]. intros v m [_ Keep].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    split; [transitivity (read_at S64 (image_for true) 4096); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    split; [transitivity (read_at S64 (image_for true) (4096+16)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    transitivity (read_at S64 (image_for true) (4096+8)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity].
  - intros v m [_ Keep]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros i I. change (0 <= i < 4) in I. apply Keep. unfold fixed. lia.
  - intros K v t _ Call. injection Call as E. subst t. split.
    + split; [constructor; unfold kept_regs; auto|reflexivity].
    + intros m ro arrays Hist [Auth _] Heap. split; [exact Hist|]. unfold keeps_heap; auto 8.
  - intros v t _ Call. injection Call as E. subst t. split.
    + split; [constructor; unfold kept_regs; auto|reflexivity].
    + intros K m ro arrays Hist [Auth _] Heap. split; [exact Hist|]. unfold keeps_heap; auto 8.
  - intros name Report v t [Eq|Eq]; subst name; repeat destruct Report as [Bad|Report]; try discriminate; contradiction.
  - intros name Partial v t [Eq|Eq]; subst name; repeat destruct Partial as [Bad|Partial]; try discriminate; contradiction.
  - intros caller name v t Input _ Call. apply checked_valid in Input as [Eq|Eq]; subst name; injection Call as E; subst t.
    all: split; [auto|]; split; [auto|]; split; [auto|]; split; [auto|]; split; [intros x Meta; auto|];
      split; [unfold frame_storage; repeat split|]; split; [reflexivity|]; intros n g flag Entry; discriminate.
  - intros caller name v t _ _ _ _ x Bad. contradiction.
  - intros name v Input. apply checked_valid in Input as [Eq|Eq]; subst name; discriminate.
  - unfold atomic_update. intros caller v K m ro arrays b p [Bad|Bad]; discriminate.
  - unfold atomic_update. intros caller v K m ro arrays b p [Bad|Bad]; discriminate.
  - intros name caller v K m ro arrays [Bad|Bad]; discriminate.
Qed.

(** The nonzero address takes the second return. The generic adapter
    follows that return, so none of its calls can run. *)
Section Fast.
Context {rt} (a : addresses rt listing).
Fixpoint prefix (fuel pc : nat) (v : machine) : Prop :=
  match fuel with
  | O => False
  | S n => (pc <= 26)%nat /\ if Nat.eqb pc 26 then word_at v (stack v) = 0 else
    match nth_error listing pc with
    | Some (Label _) => prefix n (S pc) v
    | Some l => forall h, match file_step a h pc l v with
      | Some (Go j,t) => prefix n j t
      | Some (Halt (Escaped _),_) => False
      | _ => True end
    | None => False end
  end.

Lemma fast_argument pc v : returns_outside a c -> amd64_reaches a c pc v -> (pc <= 26)%nat.
Proof.
  intros Outside (hs & tick & Reach).
  assert (Path : exists fuel, prefix fuel pc v).
  { induction Reach as [pc Start|n pc u name _ [fuel IH] Here|n pc u op suf args t j _ [fuel IH] Here Go|
      n pc u op suf args why t j _ [fuel IH] Here Go Back].
    - change (Some 5%nat = Some pc) in Start. injection Start as E. subst pc.
      exists 18%nat. vm_compute. repeat constructor.
    - destruct fuel; [contradiction|]. cbn [prefix] in IH.
      destruct (Nat.eqb_spec pc 26); [subst pc; discriminate|].
      rewrite Here in IH. exists fuel. exact (proj2 IH).
    - destruct fuel; [contradiction|]. cbn [prefix] in IH.
      destruct (Nat.eqb_spec pc 26).
      + subst pc. injection Here as E F G. subst op suf args. destruct IH as [_ Return].
        change (line_at a 0 = None) in Outside.
        cbn [file_step local_call helper_form extra_decode is_ret Amd64Procedure.procedure_step] in Go.
        destruct (accessible S64 (get_reg S64 RSP u) u); [|discriminate].
        unfold word_at, stack in Return. rewrite Return, Outside in Go. discriminate.
      + rewrite Here in IH. specialize (proj2 IH (hs n pc)) as Step. rewrite Go in Step. now exists fuel.
    - destruct why; try discriminate. destruct fuel; [contradiction|]. cbn [prefix] in IH.
      destruct (Nat.eqb_spec pc 26).
      + subst pc. injection Here as E F G. subst op suf args.
        cbn [file_step local_call helper_form extra_decode is_ret Amd64Procedure.procedure_step] in Go.
        destruct (accessible S64 (get_reg S64 RSP u) u); [|discriminate].
        destruct (line_at _ _); discriminate.
      + rewrite Here in IH. specialize (proj2 IH (hs n pc)) as Step. rewrite Go in Step. contradiction. }
  destruct Path as [[|fuel] Bound]; [contradiction|exact (proj1 Bound)].
Qed.
End Fast.

Lemma ready_image : SelectRuntime.ready_all model pointer_branch c.
Proof.
  split; [constructor; try solve [intro Bad; exfalso; now apply Bad]|].
  - apply ready_admitted. split; [|split; [constructor; [reflexivity|constructor]|]].
    2: { intros x i [E|[]] Found. injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|].
    exists spec, (Amd64AuditWorld.World s ArenaEntry.m (fun _ => false) (fun _ => Fn target)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i [Bad|[Bad|[]]]; discriminate|repeat split]]].
    split.
    + constructor.
      * vm_compute. easy.
      * reflexivity.
      * vm_compute. easy.
      * vm_compute. easy.
      * left. vm_compute. easy.
      * intros r [<-|[]]. right. exists target. now split.
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split.
      { apply PlainHandles.empty_callers; reflexivity. }
      split.
      { unfold public_packet. cbn zeta. apply paired_one. split; [reflexivity|].
        exists 4096. split; [reflexivity|]. right. left. exists target. split; [reflexivity|]. split; [reflexivity|].
        apply (image_header _ ArenaEntry.m). split; [intros b r Bad; discriminate|intros; now split]. }
      split; [intros n g flag; discriminate|]. split; [|split; [apply PlainHandles.empty_shadows|split; [intros x Meta b r Bad; contradiction|apply empty_registration]]].
      split.
      { intros x [E|[]] which Kind. injection E as Eq. subst x.
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
          [left; reflexivity| |right; left; reflexivity|];
          intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split. }
      split.
      * intros o info (key & [E|[E|[]]]); injection E as A B C; subst; vm_compute; easy.
      * intros x Meta. split; [reflexivity|]. change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)).
        destruct Meta as [Free|[(o & info & (key & [E|[E|[]]]) & Range)|[(n & b & Found & Range)|(b & Bad & _)]]]; try contradiction.
        -- change (2064-16 <= x < 2064) in Free. lia.
        -- injection E as A B C. subst. lia.
        -- injection E as A B C. subst. lia.
        -- destruct (pin _ _ Found) as [_ ->]. unfold function_bytes in Range. lia.
  - split; [intros b r Bad; discriminate|intros; now split].
  - intros n b x Found Range. destruct (pin _ _ Found) as [_ ->].
    change (~ (98304 <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). unfold function_bytes in Range. lia.
  - intro x. change (0 <= 0 < 256). lia.
  - split; intros b r Bad; discriminate.
  - reflexivity.
  - split; [intros n lk a items link flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[Bad|[]]]; discriminate.
  - intros n f sig (((g & b & d & [E|[]] & B & I) & _) & _). injection E as <-.
    destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[Bad|[]]]; discriminate.
  - intros n ((g & b & d & args & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[Bad|[]]]; discriminate.
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[Bad|[]]]; discriminate.
  - intros v t m [Region Keep] Change. split; [|reflexivity]. split; [exact Region|].
    intros x Fix. destruct (Change x) as [B M].
    + change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)). unfold fixed in Fix. lia.
    + rewrite B,M. exact (Keep x Fix).
  - intros v t m K ro arrays b r a z value [Region Keep] _ _ Found _ Lo Hi Map Write.
    destruct (Region _ _ Found) as [-> ->]. change (64 <= a) in Lo. change (a + Z.of_nat (size_bytes z) <= 72) in Hi.
    split; [|reflexivity]. split; [exact Region|]. intros x Fix. rewrite Write,Map.
    unfold write_at. rewrite write_bytes_outside by (unfold fixed in Fix; lia). exact (Keep x Fix).
  - intros v t m K ro arrays b r a p lw [Region Keep] Heap Auth Kb Found _ [Lo [Hi _]] _ _ _ _ _ Map Write.
    destruct (Region _ _ Found) as [-> ->]. change (64 <= a) in Lo. change (a+8 <= 72) in Hi.
    assert (Aux : arrays (Oid 64 O) = 96).
    { rewrite <- (proj2 (array_on _ _ _ _ _ Heap _ _ Kb Found)). unfold aux_address. cbv [Values.addr].
      rewrite (read_at_agree S64 _ image (64-8)); [reflexivity|].
      intros i Range. apply Keep. change (0 <= i < 8) in Range. unfold fixed. lia. }
    split; [|reflexivity]. split; [exact Region|]. intros x Fix. rewrite Write,Map,Aux. cbv [Values.addr].
    unfold write_at. rewrite !write_bytes_outside by (change (Z.of_nat (size_bytes S64)) with 8; unfold fixed in Fix; lia).
    exact (Keep x Fix).
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
  - intros rt code addrs pc l name v mem _ (outputs & Build & Eq & _) Outside Reach Here Actual _ _ _.
    assert (Code : code = listing).
    { rewrite Eq. change (output_lines outputs = match force_pieces (module_code_allocated pointer_branch) with
        | Some out => output_lines out | None => [] end). now rewrite Build. }
    clear Eq. subst code. pose proof (fast_argument addrs pc v Outside Reach) as Bound.
    do 27 (destruct pc as [|pc]; [injection Here as E; subst l;
      destruct Actual as [[_ Form]|[a [Decode _]]]; discriminate|]). lia.
Qed.
End Images.

Lemma fixed_header v m : history_for false v m -> function_header v 4096.
Proof. apply image_header. Qed.
Example linked_argument : honest model runtime.
Proof. exact (linked_image false). Qed.
Example ready_function_argument : SelectRuntime.ready_all model pointer_branch c.
Proof. exact (ready_image false). Qed.
