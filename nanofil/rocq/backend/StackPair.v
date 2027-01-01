(** The caller passes five integers to another file. The leaf returns
    the fifth integer, so the result depends on the stack argument. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks
  Gimso Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectFootprint
  SelectRuntime SelectTerms SelectCrossEdge FunctionImage ImageViews SelectCrossPair SelectRebind.
From Backend Require PlainHandles ImageEnvironment ImageBuild ImageLines Placement Resolution ResolutionControl
  SelectCrossImage Ownership DirectManifest DirectSafety DirectNarrow DirectGrants DirectBuild PacketRoot ImageExtended.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module Body.
Import IRNotation.
Definition outer := ir_fn{ "export" "outer"(W %"x") -> (RClass L) {
  @"start": call %"y" : L = $"inner"(L #1,L #2,L #3,L #4,L #57) => ret %"y"
} }.
Definition inner := ir_fn{ "export" "inner"(L %"a", L %"b", L %"c", L %"d", L %"e") -> (RClass L) {
  @"start": => ret %"e"
} }.
End Body.
Definition md := [IFunc Body.outer].
Definition source i := if Nat.eqb i 0 then md else [IFunc Body.inner].
Definition text i := match force_pieces (module_code_allocated (source i)) with
  | Some os => output_lines os | None => [] end.
Definition listing := Eval vm_compute in (text O,text 1%nat).
Definition lines i := if Nat.eqb i 0 then fst listing else snd listing.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) Body.outer) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition inner := TAtom "inner".
Definition image x := match x with
  | 4081 | 4089 => 16 | 4094 => 131 | 4096 => 1 | 4097 => 32 | 4112 => 15 | 4113 => 175 | 4114 => 32
  | 32769 => 117 | 36609 => 132 | _ => bytes ArenaEntry.s x end.
Definition state x := mkMachine (fun r => match r with RDX => x | _ => regs ArenaEntry.s r end)
  (fun _ => false) image (fun _ => true).
Definition s := state 0.
Definition request := mkFunctionCall (symbol spec) Body.outer [WInt 0] ArenaEntry.m s.
Definition fixed x := 32 <= x < 36 \/ 4080 <= x < 4120.
Definition history v m := m_regions m = [] /\ forall x, fixed x -> bytes v x = image x /\ mapped v x = true.
Definition model := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  history (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) SelectCrossImage.origins 2064
  (fun n => if name_eqb n inner then Some 4096 else None)
  (fun _ => False) (fun _ _ => False)
  (fun n => if name_eqb n inner then Some (2141967,8193) else None) (fun n => name_eqb n inner) [] empty_frame (0,0).
Definition impl := impl_symbol 2141967 "inner".

(** We keep the origin records at the addresses in the two-file example.
    The remaining lines need distinct addresses only for the link check. *)
Definition position a := match a with
  | 88 => 29952 | 98 => 32768 | 101 => 33792 | 111 => 36608
  | 1029 => 8193 | 1087 => 4080 | 1097 => 1024 | 1107 => 896 | 1110 => 1280 | 1120 => 960
  | _ => 50000 + a end.
Definition points i := map (fun r => (Z.to_pos (position (Z.pos (fst r))),snd r)) (ResolutionControl.points lines i).
Definition labels i := map (fun r => (fst r,position (snd r))) (ResolutionControl.names lines i) ++
  [("filc_free_singleton",2048);("filc_current_marking_state",32)] ++
  if Nat.eqb i 0 then [(impl,8193);("pizlonatedFO_inner",4080);(".Linner..forigin_c",1024);
    (".Linner..origin_c",896);(".Linner..forigin_n",1280);(".Linner..origin_n",960)]
  else [(".Louter..forigin_c",29952);(".Louter..origin_c",32768);(".Louter..forigin_n",33792);(".Louter..origin_n",36608)].
Definition symbols := ImageEnvironment.Table labels [] (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 16.
Definition patch i := if Nat.eqb i 0 then [("pizlonatedFI2141967_inner",8193)] else [].
Definition helpers := ImageEnvironment.Helpers (fun name v => if String.eqb name "pizlonated_inner"
  then Some (set_reg S64 RDX 4096 (set_reg S64 RAX 4096 v)) else None) (fun _ _ => None).
Lemma accepted : ImageBuild.check symbols 0 source lines points 2 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw := ImageBuild.files symbols 0 source lines points 2 accepted (fun _ _ => None) helpers (fun _ _ => None).
Definition views := @ImageViews.constant 2 model.
Definition providers := [(inner,leaf_id)].
Definition files := DirectManifest.image raw views providers.
Definition units (_ : Fin.t 2) := O.
Definition locate := Ownership.locate 2 points 0.
Definition relocate i := Resolution.resolve symbols patch (Ownership.number 2 i).
Lemma pin n b : function_lower model n = Some b -> n = inner /\ b = 4096.
Proof.
  cbn [model function_lower]. destruct (name_eqb n inner) eqn:E; [|discriminate].
  apply term_eqb_eq in E. intro Eq. now injection Eq as <-.
Qed.

(** Each file sees the same function object. Its first word points to
    the leaf, and the signature word describes the five arguments. *)
Lemma linked idx : honest model (rt (files idx)).
Proof.
  constructor; try (unfold contract; intros; contradiction); try (intros; contradiction);
    try (intros ? ? _; destruct (either_file idx) as [->| ->]; reflexivity);
    try (try unfold contract; try unfold atomic_update; intros; match goal with H : checked_input _ _ _ |- _ => apply checked_valid in H; contradiction end).
  - intros; discriminate.
  - intros n which o info [E|[E|[E|[E|[]]]]]; inversion E; subst; destruct (either_file idx) as [->| ->]; split; reflexivity.
  - destruct (either_file idx) as [->| ->]; reflexivity.
  - intros n b Row. destruct (pin _ _ Row) as [-> ->]. split; [destruct (either_file idx) as [->| ->]; reflexivity|]. intros v m [_ Keep].
    split; [vm_compute; easy|]. split; [reflexivity|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    split; [transitivity (read_at S64 image (4096-16)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    transitivity (read_at S64 image (4096-8)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity].
  - intros n sig entry Row. cbn [fast_object model] in Row. destruct (name_eqb n inner) eqn:E; [|discriminate].
    apply term_eqb_eq in E. subst n. injection Row as <- <-. exists 4096,0. split; [reflexivity|].
    split; [destruct (either_file idx) as [->| ->]; reflexivity|]. split; [vm_compute; easy|]. intros v m [_ Keep].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    split; [transitivity (read_at S64 image 4096); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    split; [transitivity (read_at S64 image (4096+16)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    transitivity (read_at S64 image (4096+8)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity].
  - intros n b v m _ Row _ _ _ _. destruct (pin _ _ Row) as [-> ->].
    exists (set_reg S64 RDX 4096 (set_reg S64 RAX 4096 v)). repeat split; try reflexivity.
    intros r Other. destruct r; try reflexivity; exfalso; apply Other; cbn; auto.
  - intros v m [_ Keep]. exists 32. split; [destruct (either_file idx) as [->| ->]; reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros i I. change (0 <= i < 4) in I. apply Keep. unfold fixed. lia.
Qed.

Lemma no_copy n : ~ local_value md n.
Proof.
  intros ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
  destruct B as [<-|[]]; try contradiction. destruct I as [Bad|[]]. discriminate.
Qed.

(** The caller starts with an empty heap. We check that it can find
    the other function and read the stack before it makes the call. *)
Lemma root_ready : SelectRuntime.ready model md request.
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [constructor; [reflexivity|constructor]|]].
    2: { intros g i [E|[]] Found. injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World s ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i [Bad|[]]; discriminate|now split]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split.
      { apply PlainHandles.empty_callers. reflexivity. }
      split; [unfold public_packet; cbn zeta; apply paired_one; reflexivity|].
      split; [intros n g flag; discriminate|]. split; [|split; [apply PlainHandles.empty_shadows|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]]].
      split.
      { intros f [E|[]] which Kind. injection E as Eq. subst f.
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
          [right; right; left; reflexivity| |right; right; right; left; reflexivity|];
          intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split. }
      split.
      * intros o info (key & [E|[E|[E|[E|[]]]]]); injection E as A B C; subst; vm_compute; easy.
      * intros x Meta. split; [reflexivity|]. change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)).
        destruct Meta as [Free|[Origin|[(n & b & Found & Range)|(b & Bad & _)]]]; try contradiction.
        -- change (2064-16 <= x < 2064) in Free. lia.
        -- pose proof (SelectCrossImage.metadata_span x (or_intror (or_introl Origin))). lia.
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
    destruct B as [<-|[]]; try contradiction. destruct I as [Eq|[]]. injection Eq as _ <- _.
    split; [reflexivity|now exists 4096].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[]]; try contradiction. destruct I as [Bad|[]]. discriminate.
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
(** The import resolves to the other file. Check the actual machine
    state at that entry, before the leaf reads its first stack slot. *)
Definition arrived := exists p u v,
  reaches files locate relocate source_id request [into source_id p u leaf_id 5] leaf_id 5 v /\
  accessible S64 (stack v+8) v = true /\ word_at v (stack v+8) = 57.
Fixpoint follow (fuel pc : nat) v : Prop := match fuel with
  | O => False
  | S n => match nth_error (code (files source_id)) pc with
    | Some (Label (LSym _)) => follow n (S pc) v
    | Some (Ins op suf args) => match step files locate relocate source_id pc (fun _ => false) (Ins op suf args) v with
      | Some (next j q None,t) => j = source_id /\ follow n q t
      | Some (next j q (Some e),t) => j = leaf_id /\ q = 5%nat /\ match e with into i _ _ k r => i = source_id /\ k = leaf_id /\ r = 5%nat /\
        accessible S64 (stack t+8) t = true /\ word_at t (stack t+8) = 57 | _ => False end
      | _ => False end
    | _ => False end end.
Lemma follow_sound fuel pc v : reaches files locate relocate source_id request [] source_id pc v ->
  follow fuel pc v -> arrived.
Proof.
  revert pc v. induction fuel as [|n IH]; intros pc v Run; cbn [follow]; [contradiction|].
  destruct (nth_error _ _) as [[name|fixed|op suf args|dir]|] eqn:At; try contradiction.
  - destruct name; try contradiction. intro Path. eapply IH; [eapply skip; eassumption|exact Path].
  - destruct (step _ _ _ _ _ _ _ _) as [[[j q [e|]|why] t]|] eqn:Step; try contradiction.
    + destruct e as [i r u k a|]; [|intros (_ & _ & Bad); contradiction]. intros (-> & -> & -> & -> & -> & Slot). exists r,u,t. split; [|exact Slot].
      exact (FunctionImage.execute files locate relocate source_id request [] source_id pc v op suf args _ leaf_id 5 _ t Run At Step).
    + intros [-> Path]. apply (IH q t); [|exact Path].
      exact (FunctionImage.execute files locate relocate source_id request [] source_id pc v op suf args _ source_id q None t Run At Step).
Qed.
Example entered_leaf : arrived.
Proof. refine (follow_sound 48 5 s _ _); [apply begin_at; reflexivity|vm_compute; repeat split]. Qed.

Lemma services : direct_services files locate views.
Proof.
  intros i l name A Member Local Form. left.
  assert (Check : forallb (fun x => match local_call (code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym key)] => match symbol_address (rt A) key with
      | Some y => match locate y with None => true | Some _ => false end
      | None => true end
    | _,_ => true end) (code A) = true).
  { unfold A. destruct (either_file i) as [->| ->]; vm_compute; reflexivity. }
  apply forallb_forall with (x:=l) in Check; [|exact Member]. rewrite Local,Form in Check.
  cbn [ins0 plt] in Check. intros x E. rewrite E in Check. destruct (locate x); easy.
Qed.

(** The only helper that returns sets two registers. It leaves the
    stack mapped, and neither file borrows space for a helper call. *)
Lemma stack_law : DirectBuild.stack_contract symbols helpers request.
Proof.
  intros n u v _ Answer. cbn [helpers ImageEnvironment.answer] in Answer.
  destruct (String.eqb _ _); [injection Answer as <-; exact (fun H => H)|discriminate].
Qed.
Lemma no_loans : DirectGrants.grants files views request.
Proof.
  intros i c n v m w st Member.
  assert (Empty : DirectGrants.names (files i) w = []) by (unfold w; destruct (either_file i) as [->| ->]; vm_compute; reflexivity).
  rewrite Empty in Member. contradiction.
Qed.

(** The same program that reaches the fifth argument satisfies the
    safety theorem for every execution from this entry. *)
Theorem safe : ImageExtended.safe_extended files locate units relocate views
  (DirectManifest.lookup raw views providers) source_id request.
Proof.
  refine (DirectBuild.finite symbols 0 source lines points 2 accepted (fun _ _ => None) helpers
    ResolutionControl.same patch [] views providers source_id request _ _ _ _ _ _ services
    (linked source_id) root_ready _ _ _ stack_law _
    (DirectGrants.guarded _ _ _ _ _ (DirectGrants.routed _ _ _ _ _ no_loans))).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intros r i b flag Bad. contradiction.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intros v m [Empty _] K ro arrays Heap Issued x X. split; [|split].
    + intros b obj B Found. rewrite Empty in Found. discriminate.
    + intros lw cap (b & r & a & B & Found & _). rewrite Empty in Found. discriminate.
    + intros (h & i & Held & _). contradiction (Issued h i Held).
  - intros i D c _. apply honest_rebind; [constructor; intros; contradiction|exact (linked i)].
Qed.
