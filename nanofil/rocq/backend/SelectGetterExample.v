(** A function writes one byte to a published global and returns its
    address. We follow its compiled call into the [[getter]] and back
    to the caller, then compare the machine store with the IR store. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64Poll
  Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks
  Amd64GetterCache SelectTerms SelectRep Gimso SelectHeap SelectFootprint SelectRuntime SelectCall.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Fetch.
Import IRNotation.
Definition f := ir_fn{ "export" "f"() -> (RClass P) { @"start":
  %"p":P = Copy $"g"; %"q":A = (Check 0 1 Write 1) %"p"; store Wb [%"q" + 0] <- #1 => ret %"p" } }.
End Fetch.
Import Fetch.
Definition md := [IFunc f; IData key LLocal 16 [Zero 16]].
Definition output := Eval vm_compute in
  match force_pieces (module_code_allocated md) with Some os => os | None => [] end.
Definition code := Eval vm_compute in output_lines output.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) f) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition c := mkFunctionCall (symbol spec) f [] memory state.

Example validated : Validate.valid md = Some true.
Proof. vm_compute. reflexivity. Qed.

Lemma compiled : compiles_to_amd64 md code.
Proof. exists output. vm_compute. easy. Qed.

(** Each return has a different destination. The getter returns to
    line 23, while the function returns outside the file. *)
Definition inside pc := (5 <= pc <= 47 \/ 163 <= pc <= 169)%nat.
Lemma in_getter pc : ((163 <=? pc) && (pc <=? 169))%nat = true -> inside pc.
Proof. rewrite andb_true_iff, !Nat.leb_le. now right. Qed.
Section Returns.
Context {rt listing} (a : addresses rt listing) (allowed : nat -> Prop) (outer inner : nat).
Context (resume : Z).
Fixpoint follows (fuel pc : nat) (v : machine) : Prop :=
  match fuel with
  | O => False
  | S n => allowed pc /\
    if Nat.eqb pc outer then word_at v (stack v) = resume else
    if Nat.eqb pc inner then line_at a (word_at v (stack v)) = Some 23%nat /\
      follows n 23 (set_reg S64 RSP (stack v + 8) v) else
    match nth_error listing pc with
    | Some (Label _) => follows n (S pc) v
    | Some l => forall h, match file_step a h pc l v with
      | Some (Go j,t) => follows n j t
      | Some (Halt (Escaped _),_) => False | _ => True end
    | None => False end
  end.
End Returns.

Section Path.
Context {rt} (a : addresses rt code).
Local Abbreviation path := (follows a inside 47 169 0).

Lemma instruction n pc v op suf args : inside pc -> Nat.eqb pc 47 = false -> Nat.eqb pc 169 = false ->
  nth_error code pc = Some (Ins op suf args) ->
  (forall h, match file_step a h pc (Ins op suf args) v with
    | Some (Go j,t) => path n j t | Some (Halt (Escaped _),_) => False | _ => True end) -> path (S n) pc v.
Proof. intros I N R At Step. split; [exact I|]. now rewrite N,R,At. Qed.

Lemma skip_label n v : path n 20 v -> path (S n) 19 v.
Proof. intro Rest. split; [unfold inside; lia|exact Rest]. Qed.

Lemma resume_path n v : word_at v (stack v) = address_of a 23 ->
  path n 23 (set_reg S64 RSP (stack v + 8) v) -> path (S n) 169 v.
Proof.
  intros R N. split; [apply in_getter; reflexivity|]. split; [|exact N].
  rewrite R. eapply (Amd64File.returns_to _ _ a 22); [reflexivity|vm_compute; lia].
Qed.

Local Ltac advance :=
  eapply instruction; [unfold inside; lia|reflexivity|reflexivity|reflexivity|intro];
  match goal with |- context [file_step _ _ _ _ ?v] => let u := fresh "u" in set (u := v) end.

Local Ltac origin_step Origin :=
  cbn [file_step local_call helper_form extra_decode is_ret procedure_step];
  match goal with |- context [flow_step ?r _ (Ins _ _ [_; OReg ?dst]) ?u] =>
    change (flow_step r _ _ u) with (symbolic_address r ".Lf..origin_c" dst u) end;
  unfold symbolic_address; rewrite Origin.

Lemma onward fuel pc v j (next : havoc -> machine) : inside pc ->
  (pc =? 47)%nat = false -> (pc =? 169)%nat = false ->
  (forall h, match nth_error code pc with
    | Some (Ins op suf args) => file_step a h pc (Ins op suf args) v = Some (Go j,next h)
    | _ => False end) -> (forall h, path fuel j (next h)) -> path (S fuel) pc v.
Proof.
  intros I N R Step Rest. split; [exact I|]. rewrite N,R.
  destruct (nth_error code pc) as [[name|fixed|op suf args|dir]|]; try exact (False_rect _ (Step (fun _ => false))).
  intro h. rewrite Step. apply Rest.
Qed.

Lemma cache_path v : honest model rt ->
  accessible S64 16 v = true -> accessible S64 24 v = true ->
  word_at v 16 = 64 -> word_at v 24 = 64 -> word_at v (stack v) = address_of a 23 ->
  (forall first second, path 25 23 (set_reg S64 RSP (stack v + 8)
    (cache_test 64 (cache_test 64 (Amd64GetterCache.cache_pair 64 v) first) second))) -> path 32 163 v.
Proof.
  intros H Map Map' Left Right Return Resume. unfold word_at in Left,Right.
  destruct (linked_data _ _ H key (Cache 16 64) false eq_refl) as (First & Second & _).
  change (linked_word rt ".LpizlonatedGP_g" 0 = Some 16) in First.
  change (linked_word rt ".LpizlonatedGP_g" 8 = Some 24) in Second.
  set (pair := Amd64GetterCache.cache_pair 64 v).
  eapply onward with (j:=164%nat) (next:=fun _ => set_reg S64 RAX 64 v); [apply in_getter; reflexivity|reflexivity|reflexivity| |].
  { intro h. change (Amd64File.extra_step a h 163 (LoadLinked ".LpizlonatedGP_g" 0 RAX) v =
      Some (Go 164,set_reg S64 RAX 64 v)). unfold Amd64File.extra_step. now rewrite First,Map,Left. }
  intros _. eapply onward with (j:=165%nat) (next:=fun _ => pair); [apply in_getter; reflexivity|reflexivity|reflexivity| |].
  { intro h. change (Amd64File.extra_step a h 164 (LoadLinked ".LpizlonatedGP_g" 8 RDX) (set_reg S64 RAX 64 v) =
      Some (Go 165,pair)). unfold Amd64File.extra_step. rewrite Second.
    change (accessible S64 24 (set_reg S64 RAX 64 v)) with (accessible S64 24 v).
    change (bytes (set_reg S64 RAX 64 v)) with (bytes v). now rewrite Map',Right. }
  intros _. eapply onward with (j:=166%nat) (next:=cache_test 64 pair); [apply in_getter; reflexivity|reflexivity|reflexivity|intro; reflexivity|].
  intro first. set (t := cache_test 64 pair first).
  eapply onward with (j:=167%nat) (next:=fun _ => t); [apply in_getter; reflexivity|reflexivity|reflexivity|intro; reflexivity|].
  intros _. eapply onward with (j:=168%nat) (next:=cache_test 64 t); [apply in_getter; reflexivity|reflexivity|reflexivity|intro; reflexivity|].
  intro second. eapply onward with (j:=169%nat) (next:=fun _ => cache_test 64 t second);
    [apply in_getter; reflexivity|reflexivity|reflexivity|intro; reflexivity|].
  intros _. apply resume_path; [exact Return|exact (Resume first second)].
Qed.

Lemma start_path : honest model rt -> path 50 5 state.
Proof.
  intro H. pose proof (linked _ _ a ".Lf..origin_c" 121 eq_refl) as Origin.
  do 11 advance. origin_step Origin. do 3 advance. apply skip_label.
  do 2 advance. origin_step Origin. advance.
  apply cache_path; [exact H|reflexivity|reflexivity|reflexivity|reflexivity| |].
  - exact (saved_address a u15 23 ltac:(vm_compute; lia)).
  - intros first second. vm_compute. repeat constructor.
Qed.

End Path.

Lemma getter_only {rt listing} (a : addresses rt listing) allowed outer inner call fuel0 pc v :
  label_pc listing (call_label call) = Some 5%nat ->
  nth_error listing outer = Some (ins0 "ret" []) -> nth_error listing inner = Some (ins0 "ret" []) ->
  follows a allowed outer inner (word_at (call_machine call) (stack (call_machine call))) fuel0 5 (call_machine call) ->
  returns_outside a call -> amd64_reaches a call pc v -> allowed pc.
Proof.
  intros Entry Outer Inner Init Outside (hs & tick & Reach).
  unfold returns_outside in Outside.
  assert (Path : exists fuel, follows a allowed outer inner (word_at (call_machine call) (stack (call_machine call))) fuel pc v).
  { induction Reach as [pc Start|n pc u name _ [fuel IH] Here|n pc u op suf args t j _ [fuel IH] Here Go|
      n pc u op suf args why t j _ [fuel IH] Here Go Back].
    - rewrite Entry in Start. injection Start as <-. now exists fuel0.
    - destruct fuel; [contradiction|]. cbn [follows] in IH.
      destruct (Nat.eqb_spec pc outer); [subst pc; rewrite Outer in Here; discriminate|].
      destruct (Nat.eqb_spec pc inner); [subst pc; rewrite Inner in Here; discriminate|].
      rewrite Here in IH. exists fuel. exact (proj2 IH).
    - destruct fuel; [contradiction|]. cbn [follows] in IH. destruct IH as [_ Step].
      destruct (Nat.eqb_spec pc outer).
      + subst pc. rewrite Outer in Here. injection Here as E F G. subst op suf args.
        cbn [file_step local_call helper_form extra_decode is_ret procedure_step] in Go.
        destruct (accessible S64 (get_reg S64 RSP u) u); [|discriminate].
        unfold word_at, stack in Step. rewrite Step, Outside in Go. discriminate.
      + destruct (Nat.eqb_spec pc inner).
        * subst pc. rewrite Inner in Here. injection Here as E F G. subst op suf args. destruct Step as [Word Rest].
          cbn [file_step local_call helper_form extra_decode is_ret procedure_step] in Go.
          destruct (accessible S64 (get_reg S64 RSP u) u); [|discriminate].
          unfold word_at, stack in Word. rewrite Word in Go. injection Go as E F. subst j t. now exists fuel.
        * rewrite Here in Step. specialize (Step (hs n pc)). rewrite Go in Step. now exists fuel.
    - destruct why; try discriminate. destruct fuel; [contradiction|]. cbn [follows] in IH. destruct IH as [_ Step].
      assert (Ret : ins0 "ret" [] = Ins op suf args -> False).
      { clear Step. intros [= <- <- <-]. cbn [file_step local_call helper_form extra_decode is_ret procedure_step] in Go.
        destruct (accessible S64 (get_reg S64 RSP u) u); [|discriminate].
        match type of Go with context [line_at ?x ?y] => destruct (line_at x y) end; discriminate. }
      destruct (Nat.eqb_spec pc outer); [subst pc; rewrite Outer in Here; injection Here as <- <- <-; now destruct (Ret eq_refl)|].
      destruct (Nat.eqb_spec pc inner); [subst pc; rewrite Inner in Here; injection Here as <- <- <-; now destruct (Ret eq_refl)|].
      rewrite Here in Step. specialize (Step (hs n pc)). rewrite Go in Step. contradiction. }
  destruct Path as [[|fuel] Bound]; [contradiction|exact (proj1 Bound)].
Qed.

Lemma hit_only {rt} (a : addresses rt code) pc v : honest model rt -> returns_outside a c -> amd64_reaches a c pc v -> inside pc.
Proof.
  intro H. eapply (getter_only a inside 47 169 c 50); try reflexivity. now apply start_path.
Qed.

Lemma only_object b r : object_region b (m_regions memory) = Some r -> b = global_id 64 /\ r = obj.
Proof.
  cbn [memory m_regions object_region obj r_id]. destruct (oid_eqb (global_id 64) b) eqn:E; [apply oid_eqb_eq in E; intuition congruence|discriminate].
Qed.

Lemma initial_heap : heap memory (fun _ => false) (arrays_of state) state.
Proof.
  pose proof (proj2 (proj2 (proj2 (proj2 published_hit)))) as Heap. constructor.
  - intros b r. apply (headers_on _ _ _ _ _ Heap b r I).
  - intros b r d other. apply (disjoint_on _ _ _ _ _ Heap b r d other I I).
  - intros b r. apply (payload_on _ _ _ _ _ Heap b r I).
  - intros b r. apply (mapped_on _ _ _ _ _ Heap b r I).
  - intros b r Found. destruct (only_object _ _ Found) as [-> ->]. split; reflexivity.
  - intros b r Found x [Nonzero _]. destruct (only_object _ _ Found) as [-> ->]. contradiction Nonzero. reflexivity.
  - intros b r Found a _. destruct (only_object _ _ Found) as [-> ->]. reflexivity.
  - intros b r. apply (ends_aligned _ _ _ _ _ Heap b r I).
  - intros. reflexivity.
Qed.

Lemma hit_ready : ready_all model md c.
Proof.
  split; [constructor; try solve [intro Bad; exfalso; now apply Bad]|].
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i [E|[E|[]]] Found; [injection E as <-|discriminate].
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|].
    exists spec, (Amd64AuditWorld.World state memory (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor.
      * vm_compute. easy.
      * reflexivity.
      * vm_compute. easy.
      * vm_compute. easy.
      * left. vm_compute. easy.
      * intros r Bad. contradiction.
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      assert (Clear : forall x, reserved state x -> outside memory (arrays_of state) x).
      { intros x Range b r Found. destruct (only_object _ _ Found) as [-> ->].
        change (98304 <= x < 131400 + 8 \/ 128 <= x < 128 + 24 \/ 256 <= x < 768) in Range.
        split; [right; change (80 <= x); lia|intros [Bad _]; apply Bad; reflexivity]. }
      exists (SelectFootprint.plain (fun _ => True)). split.
      * intros t Map Change. apply heap_on_all. apply (heap_outside _ _ _ _ _ initial_heap Map).
        intros x Inside. eapply proj1. apply Change. intro Range. apply Inside,Clear.
        change (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768) in Range.
        change (98304 <= x < 131400 + 8 \/ 128 <= x < 128 + 24 \/ 256 <= x < 768). lia.
      * split; [intros x Range b r _; apply Clear; exact Range|].
        split.
        { apply no_frames; [reflexivity|]. split; [intros k i Bad; contradiction|]. split; [intros k i Bad; contradiction|].
          intros b r _ Found. destruct (only_object _ _ Found) as [-> ->].
          exact (registered model _ _ _ _ key (Cache 16 64) false eq_refl (proj1 (proj2 (proj2 (proj2 published_hit))))). }
        split; [intros n; exact I|].
        split; [exact (proj1 (proj2 (proj2 published_hit)))|].
        assert (High : forall x, metadata model x -> 896 <= x < 98304).
        { intros x [Free|[(o & info & (key' & [E|[E|[]]]) & Range)|[(n & d & Bad & _)|(d & Bad & _)]]];
            [change (2048 <= x < 2064) in Free; lia| | |discriminate|contradiction];
            injection E as A B C; subst; unfold sample_address in *; lia. }
        split.
        { split.
          - intros fn [E|[Bad|[]]] which Kind; [|discriminate]. injection E as Eq. subst fn.
            destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
              [left; reflexivity| |right; left; reflexivity|];
              intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split.
          - split; [intros o info (key' & [E|[E|[]]]); injection E as A B C; subst; vm_compute; easy|].
            intros x Meta. split; [reflexivity|]. specialize (High x Meta).
            change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia. }
        split.
        { split; [intros lw b flag|split; [intros lw name|split; [intros lw name|split; [intros k i Bad; contradiction|intros x (k & i & Bad & _); contradiction]]]]; intros (d & r & a & _ & Found & _ & NZ & _);
          destruct (only_object _ _ Found) as [-> ->]; exfalso; apply NZ; reflexivity. }
        split; [|apply empty_registration]. intros x Word b r _ Found. destruct (only_object _ _ Found) as [-> ->].
        split; [change (x < 48 \/ 80 <= x)|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; exfalso; apply Bad; reflexivity].
        destruct Word as [R|Meta|Frame|n g flag Entry Range|g Bad|u b r a lw Change D F P NZ].
        -- change (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768) in R. lia.
        -- specialize (High x Meta). lia.
        -- destruct Frame as (p & o & _ & HighP & Range). change (131400+8 <= p) in HighP.
           destruct Range as [[Range|(i & [Lo _] & Range)]|(q & Aux & Range)]; try lia.
           pose proof (storage_floor _ (131400+8) p o q (131400+8) (Z.le_refl _) ltac:(lia) Aux) as Low.
           change (131400+8 <= q) in Low. lia.
        -- destruct (published_entry _ _ _ Entry) as (_ & -> & _). cbn [address] in Range. lia.
        -- contradiction.
        -- destruct (only_object _ _ F) as [-> ->]. contradiction NZ. reflexivity.
  - do 4 (split; [reflexivity|]). intros x Range.
    exact (proj1 (payload_on _ _ _ _ _ (heap_on_all _ _ _ _ initial_heap) (global_id 64) obj I eq_refl x Range)).
  - intros n b x Bad. discriminate.
  - intro x. change (0 <= 0 < 256). lia.
  - split; intros b r Found; destruct (only_object _ _ Found) as [-> ->]; vm_compute; easy.
  - reflexivity.
  - split; [|exact (proj2 (proj1 published_hit))].
    intros n lk align items link flags [Bad|[Eq|[]]] Flags; [discriminate|].
    inversion Eq. subst. injection Flags as X Y. subst. exists (Cache 16 64). split; reflexivity.
  - intros n ((g & b & d & [E|[E|[]]] & B & I) & _ & h & Found); [injection E as <-|discriminate].
    destruct B as [<-|[]]. destruct I as [Eq|[Bad|[Bad|[]]]]; try discriminate. injection Eq as <- <-. discriminate.
  - intros n f sig (((g & b & d & [E|[E|[]]] & B & I) & _ & h & Found) & _); [injection E as <-|discriminate].
    destruct B as [<-|[]]. destruct I as [Eq|[Bad|[Bad|[]]]]; try discriminate. injection Eq as <- <-. discriminate.
  - intros n ((g & b & d & args & [E|[E|[]]] & B & I) & _); [injection E as <-|discriminate].
    destruct B as [<-|[]]. destruct I as [Bad|[Bad|[Bad|[]]]]; discriminate.
  - intros n ((g & b & d & [E|[E|[]]] & B & I) & Get & _); [injection E as <-|discriminate].
    destruct B as [<-|[]]. destruct I as [Eq|[Bad|[Bad|[]]]]; try discriminate. injection Eq as <- <-. discriminate.
  - intros v t m (Mark & Regions & Aux & Array & Data) Change. split; [|reflexivity]. split.
    { unfold accessible in *. rewrite all_mapped_spec in Mark |- *. intros i I. cbn in I.
      rewrite (proj2 (Change (32+i) ltac:(change (~ (98304 <= 32+i < 131400 \/ 128+16 <= 32+i < 128+24 \/ 256 <= 32+i < 768)); lia))). now apply Mark. }
    assert (Same : forall x, 56 <= x < 80 -> bytes t x = bytes v x).
    { intros x R. apply (proj1 (Change x ltac:(change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)); lia))). }
    split; [exact Regions|]. split; [exact Aux|]. split.
    + rewrite <- Array. unfold arrays_of,Amd64Aux.aux_address. f_equal. apply read_at_agree. intros i I. cbn in I. apply Same. cbn [addr global_id]. lia.
    + intros x Range. rewrite Same by lia. now apply Data.
  - intros v t m K ro arrays b r a z value (Mark & Regions & Aux & Array & Data) _ _ Found _ Lo Hi Map Write.
    rewrite Regions in Found. destruct (only_object _ _ Found) as [-> ->].
    split; [|reflexivity]. split; [unfold accessible; now rewrite Map|]. split; [exact Regions|]. split; [exact Aux|]. split.
    + rewrite <- Array. unfold arrays_of,Amd64Aux.aux_address. f_equal. apply read_at_agree.
      intros i I. cbn in I. rewrite Write. apply write_bytes_outside. lia.
    + intros x Range. rewrite Write, <- write_at_store_bytes. unfold write_at,write_bytes. now rewrite Data by assumption.
  - intros v t m K ro arrays b r a p lw (_ & Regions & _ & Array & _) Heap Auth Keep Found _ _ NZ.
    exfalso. apply NZ. rewrite <- (proj2 (array_on _ _ _ _ _ Heap b r Keep Found)).
    rewrite Regions in Found. destruct (only_object _ _ Found) as [-> ->]. exact Array.
  - apply flat_locals; [reflexivity|]. intros g [E|[E|[]]]; [|discriminate]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
  - intros rt listing a pc l name v m H (out & Build & Eq & _) Outside Reach Here Actual _ _ _.
    assert (Compiled : force_pieces (module_code_allocated md) = Some output) by (vm_compute; reflexivity).
    rewrite Compiled in Build. injection Build as E. subst out listing.
    pose proof (hit_only a pc v H Outside Reach) as Bound. unfold inside in Bound.
    assert (Sites : forallb (fun i => match nth_error code i with
      | Some line => match file_decode code line with Some (Extra (Indirect _)) => false | _ => true end &&
        match local_call code line, helper_form line with None, Ins "call" None [OPlt (LSym _)] => false | _, _ => true end
      | None => false end) (seq 5 43 ++ seq 163 7)%list = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in Sites; [|rewrite in_app_iff, !in_seq; lia].
    change (nth_error code pc = Some l) in Here. rewrite Here in Sites. apply andb_true_iff in Sites as [D F].
    destruct Actual as [[Local Form]|[arg [Decode _]]].
    + change (local_call code l = None) in Local. rewrite Local, Form in F. discriminate.
    + change (file_decode code l = Some (Extra (Indirect arg))) in Decode. rewrite Decode in D. discriminate.
Qed.

(** ## A concrete link and execution

    The linker must assign the cache and the header the addresses
    that the caller used when it initialized memory. Every other line
    gets a distinct address below the stack. *)
Definition addr pc := if Nat.eqb pc 158 then 16 else if Nat.eqb pc 151 then 48 else sample_address pc.
Definition index_of x := if x =? 16 then 158%nat else if x =? 48 then 151%nat else Z.to_nat ((x-4096)/256).
Definition rt := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (addr pc) | None => sample_symbol [] name end)
  (call_helper runtime) (helper_stop runtime).

Lemma inverse pc : index_of (addr pc) = pc.
Proof.
  unfold addr. destruct (Nat.eqb_spec pc 158), (Nat.eqb_spec pc 151); try subst pc; try reflexivity.
  unfold index_of. rewrite sample_inverse. destruct (Z.eqb_spec (sample_address pc) 16),
    (Z.eqb_spec (sample_address pc) 48); unfold sample_address in *; lia.
Qed.

Definition link : addresses rt code.
Proof.
  refine (exact_addresses rt code addr (fun x => if (Nat.ltb (index_of x) (List.length code) &&
    (addr (index_of x) =? x)) then Some (index_of x) else None) _ _ (fun _ => None) _ _).
  - intros pc Bound. change (pc < 186)%nat in Bound. change (0 <= addr pc < 18446744073709551616).
    unfold addr,sample_address. destruct (Nat.eqb pc 158), (Nat.eqb pc 151); lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff, Nat.ltb_lt, Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. rewrite inverse, Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - discriminate.
  - intros name pc At. cbn [rt symbol_address]. now rewrite At.
Defined.

Lemma linked_runtime : honest model rt.
Proof.
  constructor; try (unfold contract; intros; discriminate); try (intros ? ? _; reflexivity).
  - intros n g flag Found. destruct (published_entry _ _ _ Found) as (-> & -> & ->). vm_compute. easy.
  - intros n which o info [E|[E|[]]]; inversion E; subst; split; reflexivity.
  - reflexivity.
  - intros v m [Map _]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|exact Map].
  - exact (poll_ok _ _ warm_runtime).
  - intros name Report v t Eq. change (name = poll_helper) in Eq. subst name.
    repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - intros name Partial v t Eq. change (name = poll_helper) in Eq. subst name.
    repeat destruct Partial as [Bad|Partial]; try discriminate. contradiction.
  - exact (borrowed_ok _ _ warm_runtime).
  - exact (registered_ok _ _ warm_runtime).
  - intros name v Eq. apply checked_valid in Eq. change (name = poll_helper) in Eq. subst name. discriminate.
Qed.

Definition quiet (_ : nat) (_ : nat) : havoc := fun _ => false.
Fixpoint run (n pc : nat) (v : machine) : option (nat * machine) :=
  match n with
  | O => Some (pc,v)
  | S k => match nth_error code pc with
    | Some (Label (LSym _)) => run k (S pc) v
    | Some (Ins op suf args) => match file_step link (quiet O pc) pc (Ins op suf args) v with
      | Some (Go j,t) => run k j t | _ => None end
    | _ => None end
  end.

Lemma run_reaches n pc u tick j v : arrives link quiet (call_label c) state tick pc u ->
  run n pc u = Some (j,v) -> exists k, arrives link quiet (call_label c) state k j v.
Proof.
  revert pc u tick. induction n as [|n IH]; intros pc u tick Reach; cbn [run].
  - intro E. injection E as E F. subst j v. now exists tick.
  - destruct (nth_error code pc) as [l|] eqn:Here; [|discriminate].
    destruct l as [label|fixed|op suf args|dir]; try discriminate.
    + destruct label; try discriminate. eapply IH. eapply at_label; eassumption.
    + destruct (file_step _ _ _ _ _) as [[ [dst|why] t]|] eqn:Go; try discriminate.
      eapply IH. eapply at_next; eassumption.
Qed.

Theorem reached_hit : ready_all model md c /\ honest model rt /\ returns_outside link c /\
  exists u v, amd64_reaches link c 163 u /\ published u (Cache 16 64) /\
    run 7 163 u = Some (23%nat,v) /\ amd64_reaches link c 23 v /\
    reg64_at v RAX = 64 /\ reg64_at v RDX = 64.
Proof.
  split; [exact hit_ready|]. split; [exact linked_runtime|]. split; [reflexivity|].
  assert (Trace : match run 18 5 state with
    | Some (pc,u) => pc = 163%nat /\ published u (Cache 16 64) /\
      match run 7 163 u with
      | Some (j,v) => j = 23%nat /\ reg64_at v RAX = 64 /\ reg64_at v RDX = 64
      | None => False end
    | None => False end) by (vm_compute; easy).
  destruct (run 18 5 state) as [[pc u]|] eqn:Start; [|contradiction].
  destruct Trace as (E & Hit & Next). subst pc.
  destruct (run 7 163 u) as [[j v]|] eqn:Done; [|contradiction]. destruct Next as [E Pair]. subst j.
  assert (Entry : arrives link quiet (call_label c) state O 5 state) by (apply at_entry; reflexivity).
  destruct (run_reaches _ _ _ _ _ _ Entry Start) as [tick Arrive].
  exists u,v. split; [now exists quiet,tick|]. split; [exact Hit|]. split; [exact Done|].
  split; [exists quiet; exact (run_reaches _ _ _ _ _ _ Arrive Done)|exact Pair].
Qed.

(** The byte store at line 39 changes the value from zero to one.
    The history follows all sixteen bytes, so the new state cannot
    represent the old memory. *)
Theorem reached_store : ready_all model md c /\ honest model rt /\ returns_outside link c /\
  let m := store_bytes memory 64 1 1 in
  exists v, amd64_reaches link c 40 v /\ bytes state 64 = 0 /\ bytes v 64 = 1 /\
    represents_memory model v m /\ ~ represents_memory model v memory.
Proof.
  split; [exact hit_ready|]. split; [exact linked_runtime|]. split; [reflexivity|]. intro m.
  assert (Trace : match run 42 5 state with
    | Some (pc,v) => pc = 40%nat /\ bytes v 64 = 1 /\ accessible S32 32 v = true /\ arrays_of v (global_id 64) = 0 /\
      forallb (fun i => bytes v (Z.of_nat i) =? m_bytes m (Z.of_nat i)) (seq 64 16) = true
    | None => False end) by (vm_compute; easy).
  destruct (run 42 5 state) as [[pc v]|] eqn:Run; [|contradiction]. destruct Trace as (E & Byte & Mark & Array & Data). subst pc.
  exists v. split.
  - exists quiet. eapply run_reaches with (tick:=O); [apply at_entry; reflexivity|exact Run].
  - split; [reflexivity|]. split; [exact Byte|]. split.
    + split; [exact Mark|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Array|]. intros x Range.
      apply forallb_forall with (x:=Z.to_nat x) in Data; [|apply in_seq; lia].
      rewrite Z2Nat.id in Data by lia. now apply Z.eqb_eq.
    + intros (_ & _ & _ & _ & Old). specialize (Old 64 ltac:(lia)). rewrite Byte in Old. discriminate.
Qed.
