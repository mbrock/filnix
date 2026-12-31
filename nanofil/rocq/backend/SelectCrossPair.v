(** The caller invokes a leaf that returns nine. The two files share
    the leaf's function object, but they assign disjoint addresses to
    their instructions. We check the link for every admitted call. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64ProcedureLoop
  Gimso SelectRuntime SelectRep SelectRebind SelectRetained SelectContext SelectFramed SelectFramedSafety
  SelectImportPacket SelectImport SelectCrossEntry SelectCrossProtect SelectCrossEdge SelectCrossLinks
  SelectNine SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossCut SelectCrossExample.
From Backend Require LinkedIR LinkedRows SelectCrossLeaf SelectFamilies.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition leaf_env := mkGenv dst [] free_res.
Definition binding := Binding impl SelectNine.Body.nine leaf_env.
Definition imports n := if name_eqb n inner then Some binding else None.
Definition source_id : Fin.t 2 := Fin.F1.
Definition leaf_id : Fin.t 2 := Fin.FS Fin.F1.

Lemma either_file (i : Fin.t 2) : i = source_id \/ i = leaf_id.
Proof.
  refine (Fin.caseS' i (fun j => j = source_id \/ j = leaf_id) (or_introl eq_refl) _).
  intro k. right. refine (Fin.caseS' k (fun j => Fin.FS j = leaf_id) eq_refl _).
  apply Fin.case0.
Qed.

Definition pair (i : Fin.t 2) := if Fin.eq_dec i source_id then File md code caller_rt caller env imports
  else File dst listing callee_rt target leaf_env (fun _ => None).
Definition lookup : LinkedIR.links := fun _ n => if name_eqb n inner then Some (leaf_env,callee binding) else None.

Lemma environments : LinkedRows.environments lookup.
Proof.
  intros ge n other f. unfold lookup. destruct (name_eqb n inner); [|discriminate].
  intros [= <- <-]. split; [reflexivity|]. split; [intros s p Bad; contradiction|].
  intros x m r t Canon Step. destruct (free_res_frees x m r t Step) as [->|(_ & _ & _ & _ & _ & _ & Bytes & _)];
    [exact Canon|]. intro a. rewrite Bytes. apply Canon.
Qed.

Lemma files_good i : good (pair i).
Proof.
  destruct (either_file i) as [->| ->].
  - destruct imported_return as (Valid & Built & _ & Env & _).
    split; [exact Valid|]. split; [exact outside_covered|]. split; [exact Built|].
    apply function_environment.
    + intros n (g & b & d & [E|[]] & B & I). injection E as <-.
      destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[]]. discriminate.
    + exact (environment_base _ _ _ Env).
  - destruct built as (Valid & Built & Cover). split; [exact Valid|]. split; [exact Cover|]. split; [exact Built|].
    apply function_environment; [exact no_data|]. split; [reflexivity|].
    exact (proj2 (environments env inner leaf_env (callee binding) eq_refl)).
Qed.

Lemma disjoint : separated_code pair.
Proof.
  assert (Apart : forall x p, line_at target x = Some p -> line_at caller x = None).
  { intros x p E. apply Amd64File.located in E as [Bound <-].
    assert (All : forallb (fun i => match line_at caller (addr i) with None => true | _ => false end)
      (seq 0 (List.length listing)) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=p) in All; [|rewrite in_seq; lia].
    change (line_at caller (addr p) = None). destruct (line_at caller (addr p)); [discriminate|reflexivity]. }
  intros i j Ne x p E. destruct (either_file i) as [->| ->]; destruct (either_file j) as [->| ->];
    try contradiction; [|exact (Apart x p E)]. change (line_at target x = None).
  destruct (line_at target x) as [q|] eqn:At; [|reflexivity].
  change (line_at caller x = Some p) in E. rewrite (Apart x q At) in E. discriminate.
Qed.

Lemma rows D : linked_imports (rebind shared D) md caller env imports.
Proof.
  split.
  - intros n b. unfold imports. destruct (name_eqb n inner) eqn:E; [|discriminate].
    apply term_eqb_eq in E. subst n. intros [= <-]. split; [exact (proj1 (proj1 linked_table inner row eq_refl))|].
    repeat split; try discriminate.
    { exact (proj1 (proj2 (proj2 (proj2 (proj1 linked_table inner row eq_refl))))). }
    exists 135,8193. split; [reflexivity|]. split; [reflexivity|].
    apply same_entry. repeat split; discriminate.
  - intros n f b d args _ [E|[]] B I. injection E as <-.
    destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Eq|[]]. injection Eq as <- <- <-.
    exists binding,135,8193. repeat split; [now left|].
    eexists. split; [vm_compute; reflexivity|]. split; [reflexivity|vm_compute; easy].
Qed.

(** Dispatch runs the leaf for the length of its fast path. The caller
    resumes only if the leaf returns to the instruction after the call. *)
Lemma dispatched D xs m u : dispatches (rebind shared D) (pair source_id) (pair leaf_id) binding u resume
  (invoke binding xs m u resume).
Proof.
  split; [intro Bad; contradiction|].
  change (call_helper (SelectCrossEdge.rt (pair source_id)) (symbol_name binding) u) with (dispatch impl u).
  unfold dispatch. rewrite String.eqb_refl.
  destruct (execute target 12 5 (push_address u resume)) as [[[j|[why| | | | |]] v]|] eqn:Run; try reflexivity.
  destruct why as [x| | ]; try reflexivity. destruct (Z.eqb_spec x resume); [subst x|reflexivity].
  refine (executed target (invoke binding xs m u resume) 12 5 _ 0 (Halt (Procedure (Returned resume))) v _ Run).
  apply at_entry. reflexivity.
Qed.

Lemma leaf_entry D origin xs m u k :
  let c := invoke binding xs m u k in
  ready (rebind shared D) md origin -> 64 <= stack (call_machine c) ->
  cross_file_entry (rebind shared D) dst origin c.
Proof.
  intros c Ready Low.
  pose proof (initial_history _ _ _ Ready) as [_ Image].
  destruct (initial_call _ _ _ Ready) as [[_ (spec & state & _ & _ & _ & Init & (_ & _ & _ & Bound & _) & _)] _].
  rewrite <- Init in Bound. unfold stack_slack in Bound.
  split.
  - constructor.
    + intros n [Copy _]. contradiction (no_data _ Copy).
    + intros n lk a items l flags [Bad|[]]. discriminate.
    + intros f Member which Kind.
      destruct (records _ _ _ _ (proj1 image_link) f Member which Kind) as (o & info & Listed & Counts).
      exists o,info. split; [exact Listed|]. intros pl Plan. specialize (Counts pl Plan).
      assert (Same : forall off, In off [16;36;40] ->
        read_at S32 (bytes (call_machine origin)) (info+off) = read_at S32 (bytes input) (info+off)).
      { intros off Off. apply read_at_agree. intros i I. change (0 <= i < 4) in I.
        apply Image. right. left. exists o,info. split; [eexists; exact Listed|].
        destruct Off as [<-|[<-|[<-|[]]]]; lia. }
      unfold origin_counts. rewrite (Same 16 ltac:(simpl; auto)),(Same 36 ltac:(simpl; auto)),(Same 40 ltac:(simpl; auto)). exact Counts.
    + exact (proj1 (proj2 (initial_origins _ _ _ Ready))).
    + intros g i [E|[]] Found. injection E as <-. vm_compute in Found. injection Found as <-.
      change (72 <= limit (call_machine origin)). lia.
  - split; [intros n g sig [[Copy _] _]; contradiction (no_data _ Copy)|].
    split; [intros n H; contradiction (closed_leaf _ H)|]. split; [intros n lk a items [Bad|[]]; discriminate|].
    split; [intros n [Copy _]; contradiction (no_data _ Copy)|]. split.
    { apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity. }
    split; [now left|]. split; [reflexivity|].
    destruct image_link as (_ & _ & _ & _ & _ & _ & _ & _ & abi & Plan & Label & _).
    exists abi. split; [exact Plan|]. split; [exact Label|].
    change (function_interface (module_symbols dst) SelectNine.Body.nine = Some abi) in Plan.
    vm_compute in Plan. injection Plan as <-.
    change (8 <= 72 <= stack (call_machine c) + 16). lia.
Qed.

Lemma stack_laws i D origin : ready (rebind shared D) (program (pair i)) origin ->
  stack_space (rebind shared D) origin /\ overflow_backed (rebind shared D) origin.
Proof.
  intro Ready. split.
  - intros v m [[Empty _] _] K ro arrays Heap Auth x X. split; [|split].
    + intros b obj B Found. rewrite Empty in Found. discriminate.
    + intros lw cap (b & r & a & B & Found & _). rewrite Empty in Found. discriminate.
    + intros (k & j & Held & _). contradiction (Auth k j Held).
  - intros v m H x X. destruct (either_file i) as [->| ->]; destruct (proj1 (proj1 (initial_call _ _ _ Ready))) as [E|[]];
      injection E as Eq; unfold stack_end in X; rewrite <- Eq in X; change
        (stack (call_machine origin)+8 <= x < stack (call_machine origin)+8+8*0) in X; lia.
Qed.

Theorem routed : routing pair shared lookup.
Proof.
  intros i D origin A w [_ [[Ready _] _]]. destruct (stack_laws i D origin Ready) as [Space Overflow].
  split.
  - unfold A. destruct (either_file i) as [->| ->]; [exact (rows D)|]. split; [intros; discriminate|].
    intros n f b d args H. contradiction (closed_leaf _ H).
  - split.
    + intros (_ & _ & _ & _ & f & b & src & Member & Block & Inst & _).
      unfold A in *. destruct (either_file i) as [->| ->]; destruct Member as [E|[]]; injection E as <-.
      * destruct Block as [<-|[<-|[<-|[]]]]; try contradiction. destruct Inst as [Bad|[]]. discriminate.
      * destruct Block as [<-|[]]. contradiction.
    + split.
      { intros n g (Find & _ & f & b & d & args & Member & Block & Inst).
        unfold A in *. destruct (either_file i) as [->| ->]; destruct Member as [E|[]]; injection E as <-.
        - destruct Block as [<-|[<-|[<-|[]]]]; try contradiction. destruct Inst as [Eq|[]].
          injection Eq as _ <- _. discriminate.
        - destruct Block as [<-|[]]. contradiction. }
      split; [unfold A; destruct (either_file i) as [->| ->]; apply SelectLibrary.ordinary_links;
        [reflexivity|SelectFamilies.closed_values|reflexivity|SelectFamilies.closed_values]|].
      split; [exact Space|]. split; [exact Overflow|].
      intros site b xs m pc u F thread D' k c W [[Resolved [Here [[out Jump] [_ [Room [_ [_ [Enter Source]]]]]]]] Reg].
      destruct Resolved as (Row & _ & _ & _ & _ & _ & _ & _ & Args & _ & _ & _ & _ & (_ & key & Target & _) & _).
      unfold c,k,W,w,A in *. destruct (either_file i) as [->| ->]; [|discriminate].
      change (imports (site_name site) = Some b) in Row. unfold imports in Row.
      destruct (name_eqb (site_name site) inner) eqn:Name; [|discriminate]. injection Row as <-.
      assert (PC : pc = 166%nat).
      { assert (Only : forallb (fun i => match nth_error code i,nth_error code (S i) with
          | Some (Ins "call" _ [OInd _]),Some (Ins "jmp" _ _) => Nat.eqb i 166
          | _,_ => true end) (seq 0 (List.length code)) = true) by (vm_compute; reflexivity).
        change (SelectCrossEdge.code (pair source_id)) with code in Here,Jump.
        apply forallb_forall with (x:=pc) in Only.
        - rewrite Here,Jump in Only. now apply Nat.eqb_eq.
        - rewrite in_seq. split; [lia|]. apply nth_error_Some. rewrite Here. discriminate. }
      change (external_at caller (word_at u (get_reg S64 RSI u)) = Some key) in Target.
      cbn [caller link exact_addresses external_at] in Target.
      destruct (Z.eqb_spec (word_at u (get_reg S64 RSI u)) 8193) as [Read|Bad]; [|discriminate].
      subst pc. left. exists leaf_id. split; [discriminate|].
      split; [exists 5%nat; rewrite Read; reflexivity|].
      split; [exists SelectNine.Body.nine; split; [now left|symmetry; now apply term_eqb_eq]|].
      split.
      * split; [unfold lookup; rewrite Name; reflexivity|]. split; [reflexivity|]. exists 5%nat.
        split; [reflexivity|]. split; [reflexivity|]. symmetry. exact Read.
      * assert (Low : 64 <= stack (push_address u resume)).
        { destruct (initial_call _ _ _ Ready) as [[_ (spec & state & _ & _ & _ & Init & (_ & _ & _ & Limit & _) & _)] _].
          rewrite <- Init in Limit. unfold stack_slack in Limit.
          destruct Source as (_ & _ & Base & _). destruct Enter as (_ & _ & _ & _ & _ & Same & _).
          rewrite Base in Same. rewrite Same in Room.
          destruct (site_args site) as [|[cl val] [|arg rest]]; try discriminate. injection Args as Eq. subst cl.
          change (limit (call_machine origin) <= stack (push_address u resume) + 2 * 0 + 16 + 40) in Room. lia. }
        split; [exact (leaf_entry D origin xs m u resume Ready Low)|]. split.
        -- apply honest_rebind; [constructor; intros; contradiction|].
           apply honest_rebind; [constructor; intros; contradiction|apply runtime_ok; now right].
        -- split; [apply SelectCrossLeaf.any_sites; [reflexivity|exact (Z.le_trans 8 64 _ ltac:(lia) Low)]|].
           exact (dispatched D xs m u).
Qed.

(** The caller reaches the indirect instruction with the same argument
    and return address as in [two_files]. Its only external targets are
    the getter and the leaf, neither of which is a runtime helper. *)
Lemma first_call : SelectCrossLinks.admitted shared (pair source_id) call.
Proof.
  split; [apply runtime_ok; now left|]. split; [|reflexivity]. split; [exact caller_ready|].
  change (sites_for shared md call caller).
  intros pc l name v m _ _ Outside Reach Here Actual _ [(_ & _ & _ & Kind)|[Listed _]].
  2: { unfold data_getter in Listed. rewrite Bool.andb_true_iff in Listed. destruct Listed as [_ Bad]. discriminate. }
  destruct Actual as [[Local Form]|(p & _ & _ & _ & Target)].
  - assert (Inside : In pc route).
    { assert (Found : existsb (Nat.eqb pc) route = true).
      { refine (SelectGetterExample.getter_only caller (fun j => existsb (Nat.eqb j) route = true) 43 28 call 67 pc v
        eq_refl eq_refl eq_refl _ Outside Reach).
        vm_compute. repeat constructor. }
      apply existsb_exists in Found as (j & InRoute & Eq). apply Nat.eqb_eq in Eq. now subst j. }
    assert (Only : forallb (fun i => match nth_error code i with
      | Some line => match local_call code line,helper_form line with
        | None,Ins "call" None [OPlt (LSym n)] => String.eqb n "pizlonated_inner"
        | _,_ => true end
      | None => false end) route = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in Only; [|exact Inside].
    rewrite Here,Local,Form in Only. apply String.eqb_eq in Only. subst name. vm_compute in Kind. intuition discriminate.
  - cbn [caller link exact_addresses external_at] in Target. destruct (_ =? _); [|discriminate]. injection Target as <-.
    vm_compute in Kind. intuition discriminate.
Qed.

Lemma request : ask shared (pair source_id) call edge binding [WInt 0] ArenaEntry.m 166 at_call frame input saved_bytes.
Proof.
  split; [|exact registered_stack]. split; [|exact (proj2 actual_offer)].
  unfold resolved. cbn zeta. do 9 (split; [reflexivity|]). split; [exists 135; now split|].
  do 3 (split; [reflexivity|]). split; [apply same_entry|]; repeat split; vm_compute; discriminate.
Qed.

Example leaf_reached : linked_reachable pair shared source_id call leaf_id saved_bytes child 5 start.
Proof.
  refine (nested pair shared source_id call source_id leaf_id empty_frame call 166 at_call edge binding [WInt 0] ArenaEntry.m
    frame input saved_bytes 5 start _ _ _ request _).
  - apply root. destruct two_files as (_ & _ & _ & _ & _ & Reach & _). exact Reach.
  - exists 5%nat. reflexivity.
  - exists SelectNine.Body.nine. split; [now left|reflexivity].
  - exists quiet,O. apply at_entry. reflexivity.
Qed.

(** This example keeps the caller's thunk and excludes links where
    a definition in the same unit [exports the matching signature](https://filnix.org/stream/b-2026-12-29-weak-thunk-override.html). *)
Example pair_safe i D c pc v : linked_reachable pair shared source_id call i D c pc v ->
  let A := pair i in recognised (SelectCrossEdge.code A) pc /\ amd64_can_step (SelectCrossEdge.addr A) pc v /\
  exists ir, ir_reaches (LinkedIR.E_link lookup) (SelectCrossEdge.env A) c ir /\ forall access,
    amd64_attempts (SelectCrossEdge.addr A) pc v access ->
    owns FileCall.owned (SelectCrossEdge.rt A) (SelectCrossEdge.code A) c ir v access \/ capability_permits ir access.
Proof.
  refine (linked_safety pair shared lookup source_id call files_good _ environments disjoint routed first_call i D c pc v).
  intro j. destruct (either_file j) as [->| ->]; reflexivity.
Qed.
