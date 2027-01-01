(** Both entry states use the same memory. Each file names the origins
    of its own function and protects the other file's records. *)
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
From Backend Require Import SelectGetterExample SelectImportedExample ViewFiles ViewHonest.
Definition fn j := if consumer j then address_of_g else ArenaEntry.f.
Definition spec1 := Eval vm_compute in match function_interface (module_symbols (md src)) (fn src) with
  | Some x => x | None => ArenaEntry.spec end.
Definition spec j := if consumer j then spec1 else ArenaEntry.spec.
Definition entry j := mkFunctionCall (symbol (spec j)) (fn j) [] memory state.
Lemma member j f : In (IFunc f) (md j) -> f = fn j.
Proof. both j; intros [E|Es]; try (injection E as <-; reflexivity); repeat destruct Es as [E|Es]; try discriminate; contradiction. Qed.
Lemma copied j n : copies_global (md j) n -> j = src /\ n = key.
Proof.
  intros (g & b & d & E & B & I). apply member in E. subst g. both j;
    destruct B as [<-|[]]; [destruct I as [Eq|[]]|contradiction]. injection Eq as <- <-. auto.
Qed.
Lemma local_none j n : ~ local_value (md j) n.
Proof. intros [Copy [Get _]]. destruct (copied _ _ Copy) as [-> ->]. discriminate. Qed.
Ltac rows_cases j E := destruct (keys _ _ _ E) as [->|[->|[->| ->]]]; both j; vm_compute in E; injection E as <- <-.
Lemma hit_ready j : ready (w j) (md j) (entry j).
Proof.
  constructor; try solve [intro Bad; exfalso; now apply Bad].
  - apply ready_admitted. split; [|split; [both j; constructor|]].
    2: { intros g i E Found. apply member in E. subst g. both j; vm_compute in Found; injection Found as <-; vm_compute; easy. }
    split; [both j; now left|].
    exists (spec j), (Amd64AuditWorld.World state memory (fun _ => false) (fun _ => CNone)).
    split; [both j; vm_compute; reflexivity|]. split; [reflexivity|]. split; [both j; reflexivity|]. split; [both j; reflexivity|].
    split; [|both j; (split; [reflexivity|split; [intros i Member; contradiction|exact I]])].
    split.
    + constructor.
      * both j; vm_compute; easy.
      * both j; reflexivity.
      * both j; vm_compute; easy.
      * both j; vm_compute; easy.
      * both j; left; vm_compute; easy.
      * both j; intros r Bad; contradiction.
    + split; [|both j; (split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]])].
      assert (Clear : forall x, reserved state x -> outside memory (arrays_of state) x).
      { intros x Range b r Found. destruct (only_object _ _ Found) as [-> ->].
        change (98304 <= x < 131400 + 8 \/ 128 <= x < 128 + 24 \/ 256 <= x < 768) in Range.
        split; [right; change (80 <= x); lia|intros [Bad _]; apply Bad; reflexivity]. }
      exists (plain (fun _ => True)). split.
      * intros t Map Change. apply heap_on_all. apply (heap_outside _ _ _ _ _ initial_heap Map).
        intros x Inside. eapply proj1. apply Change. intro Range. apply Inside,Clear.
        change (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768) in Range.
        change (98304 <= x < 131400 + 8 \/ 128 <= x < 128 + 24 \/ 256 <= x < 768). lia.
      * split; [intros x Range b r _; apply Clear; exact Range|].
        split.
        { apply no_frames; [reflexivity|]. split; [intros k i Bad; contradiction|]. split; [intros k i Bad; contradiction|].
          intros b r _ Found. destruct (only_object _ _ Found) as [-> ->].
          exact (registered (w j) _ _ _ _ key (Cache 16 64) false eq_refl (proj1 (proj2 (proj2 (proj2 published_hit))))). }
        split; [both j; intros n; exact I|].
        split.
        { intros n g flag E. rows_cases j E; (split; [reflexivity|split; [reflexivity|]]).
          1,2: intros _ _; repeat split; exists obj; repeat split.
          all: intros Bad; exfalso; apply Bad; reflexivity. }
        assert (High : forall x, metadata (w j) x -> 896 <= x < 98304).
        { intros x [Free|[(o & info & (key' & E) & Range)|[(n & d & Bad & _)|(? & Bad & _)]]];
            [change (2048 <= x < 2064) in Free; lia| |discriminate|contradiction].
          both j; destruct E as [E|[E|[E|[E|[]]]]]; injection E as A B C; subst; unfold sample_address in *; lia. }
        split.
        { split.
          - intros f E which Kind. apply member in E. subst f. both j;
              destruct Kind as [<-|[<-|[]]]; eexists; eexists; (split;
              [first [left; reflexivity|right; left; reflexivity]|intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split]).
          - split; [intros o info (key' & E); both j; destruct E as [E|[E|[E|[E|[]]]]]; injection E as A B C; subst; vm_compute; easy|].
            intros x Meta. split; [reflexivity|]. specialize (High x Meta).
            change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia. }
        split.
        { split; [intros lw b flag|split; [intros lw name|split; [intros lw name|split; [intros k i Bad; contradiction|intros x (k & i & Bad & _); contradiction]]]];
          intros (d & r & a & _ & Found & _ & NZ & _);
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
        -- rows_cases j Entry; cbn [address] in Range; lia.
        -- contradiction.
        -- destruct (only_object _ _ F) as [-> ->]. contradiction NZ. reflexivity.
  - do 4 (split; [reflexivity|]). intros x Range.
    exact (proj1 (payload_on _ _ _ _ _ (heap_on_all _ _ _ _ initial_heap) (global_id 64) obj I eq_refl x Range)).
  - intros n b x Bad. discriminate.
  - intro x. change (0 <= 0 < 256). lia.
  - split; intros b r Found; destruct (only_object _ _ Found) as [-> ->]; vm_compute; easy.
  - reflexivity.
  - split.
    + intros n lk align items link flags E Flags. both j; repeat destruct E as [Eq|E]; try contradiction; try discriminate;
        inversion Eq; subst; injection Flags as X Y; subst; eexists; split; reflexivity.
    + intros n g flag E x. rows_cases j E; cbn [address];
        match goal with |- ?a <= x < ?b -> _ => change (a <= x < b -> ~ (98304 <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768) /\
        ~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)); lia end.
  - intros n Bad. contradiction (local_none _ _ Bad).
  - intros n f sig [Bad _]. contradiction (local_none _ _ Bad).
  - intros n ((g & b & d & args & E & B & I) & _). apply member in E. subst g. both j; destruct B as [<-|[]]; [destruct I as [Bad|[]]; discriminate|contradiction].
  - intros n [Copy _]. destruct (copied _ _ Copy) as [-> ->]. left. exists (Cache 16 64),false,obj. repeat split.
  - intros v t m (Mark & Regions & Aux & Array & Data) Change. split; [|reflexivity]. split.
    { unfold accessible in *. rewrite all_mapped_spec in Mark |- *. intros i I. cbn in I.
      rewrite (proj2 (Change (32+i) ltac:(change (~ (98304 <= 32+i < 131400 \/ 128+16 <= 32+i < 128+24 \/ 256 <= 32+i < 768)); lia))). now apply Mark. }
    assert (Same : forall x, 56 <= x < 80 -> bytes t x = bytes v x).
    { intros x R. apply (proj1 (Change x ltac:(change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)); lia))). }
    split; [exact Regions|]. split; [exact Aux|]. split.
    + rewrite <- Array. unfold arrays_of,Amd64Aux.aux_address. f_equal. apply read_at_agree. intros i I. cbn in I. apply Same. change (56 <= 64-8+i < 80). lia.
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
  - apply flat_locals; [both j; reflexivity|]. intros g E. apply member in E. subst g. both j; reflexivity.
  - both j; apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.

Definition ge j := let b := if consumer j then 2192 else 2256 in
  mkGenv (md j) [(str,mkPtr b (object_cap (global_id b) true));
    (key,mkPtr 64 (object_cap (global_id 64) false))] (fun _ _ => None).
Lemma environment j : environment_of (md j) (rt j) (ge j).
Proof.
  constructor.
  - split; [reflexivity|]. split; [|intros x m r m' _ Bad; discriminate].
    intros s p [E|[E|[]]]; injection E as <- <-; both j; vm_compute; easy.
  - intros n lk a items l flags h E Flags H. both j; [destruct E as [Bad|[Eq|[]]]|destruct E as [Bad|[Eq|[Eq|[]]]]];
      try discriminate Bad; injection Eq as A B C D; subst; injection Flags as X Y; subst; vm_compute in H; injection H as <-; reflexivity.
  - intros n h Bad. contradiction (local_none _ _ Bad).
  - intros n b flag [Copy _] (u & t & r & Call & Base & _ & Header & _).
    destruct (copied _ _ Copy) as [-> ->]. change (Some warm = Some t) in Call. injection Call as <-.
    change (64 = b) in Base. subst b. pose proof (readonly_flag _ _ _ _ Header) as Flag.
    change (false = flag) in Flag. subst flag. reflexivity.
Qed.

(** The printer puts every label and symbolic operand in its own
    part. The reserve names occur in none of those parts. *)
Definition fresh j n := (forall lk a items, ~ In (IData n lk a items) (md j)) /\
  ~ copies_global (md j) n /\ forall s, In s [(".LpizlonatedGP_" ++ name_text n)%string;
    data_object_symbol (name_text n);getter_symbol (name_text n)] -> ~ In s (lines_parts (listing j)).
Lemma reserve j n : n = spare \/ (j = dst /\ n = lib) -> fresh j n.
Proof.
  intros H. split.
  - intros lk a items E. destruct H as [->|[-> ->]]; try (both j); repeat destruct E as [Eq|E]; try discriminate; contradiction.
  - split; [intro Copy; destruct (copied _ _ Copy) as [-> ->]; destruct H as [Bad|[Bad _]]; discriminate|].
    intros s S InS. assert (Test : forallb (fun t => negb (existsb (String.eqb t) (lines_parts (listing j))))
      [(".LpizlonatedGP_" ++ name_text n)%string;data_object_symbol (name_text n);getter_symbol (name_text n)] = true).
    { destruct H as [->|[-> ->]]; try (both j); vm_compute; reflexivity. }
    apply forallb_forall with (x:=s) in Test; [|exact S]. apply negb_true_iff in Test.
    assert (E : existsb (String.eqb s) (lines_parts (listing j)) = true) by (apply existsb_exists; exists s; now rewrite String.eqb_refl).
    congruence.
Qed.
Lemma distinct j n m x y : data_cache (w j) n = Some x -> data_cache (w j) m = Some y -> name_text n = name_text m -> n = m.
Proof. intros A B. destruct (keys _ _ _ A) as [->|[->|[->| ->]]]; destruct (keys _ _ _ B) as [->|[->|[->| ->]]]; congruence || discriminate. Qed.
