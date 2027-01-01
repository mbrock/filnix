(** The helpers change one lock byte and two cache words below the
    stack. The start helper accepts an origin that the caller already
    installed. It can stop if either word is nonzero. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
  SelectGetterExample SelectImportedExample FunctionImage ImageViews ViewFiles ViewHonest ViewReady ViewCold LockHeap LockPublish.
From Backend Require Import Amd64GetterCold Amd64AuditRegisters Amd64AuditTransfer.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma allowed_facts v : allowed v = true -> reg64_at v RDI = 128 /\ begin_pair v = pair /\
  word_at v 16 = 0 /\ word_at v 24 = 0 /\ bytes v 40 = 0 /\ 80 <= stack v /\
  80 <= top v /\ word_at v (top v+8) = reg64_at v RSI.
Proof.
  unfold allowed. rewrite !andb_true_iff,!Z.eqb_eq,!Z.leb_le. intros (((((((((A & B) & C) & D) & E) & F) & G) & _) & H) & I).
  split; [exact A|]. split; [unfold begin_pair; rewrite B,C; reflexivity|]. auto 8.
Qed.
Lemma clean v : coherent v released.
Proof. split; [constructor|]. split; [intros a H; contradiction|]. split; [auto|constructor]. Qed.
Lemma acquired v : cache_pair v pair 0 -> coherent v held.
Proof.
  intro P. split; [constructor; [easy|constructor]|]. split; [intros a A; exact A|].
  split; [discriminate|]. constructor; [split; [exact P|discriminate]|constructor].
Qed.
Lemma lock_return v : allowed v = true -> accessible S64 16 v = true -> accessible S64 24 v = true ->
  transition generation started v (start v).
Proof.
  intros A M N. destruct (allowed_facts _ A) as (R & P & X & Y & L & _).
  unfold transition,started,generation,lock. rewrite R,P,L. split; [apply clean|].
  split; [apply acquired; repeat split; assumption|]. left. split; [reflexivity|]. split; [easy|reflexivity].
Qed.
Lemma unlock_return v : reg64_at v RDI = 128 -> bytes v 40 = 1 -> cache_pair v pair 0 ->
  transition generation ended v (finish v).
Proof.
  intros R L P. unfold transition,generation,lock. rewrite R,L. split; [now apply acquired|].
  split; [apply clean|]. exists pair,[]. split; [reflexivity|]. split; [reflexivity|].
  constructor; [destruct P as (M & N & _); repeat split; assumption|constructor].
Qed.
Lemma helper i name v t : permit name v -> call_helper (rt i) name v = Some t ->
  (name = begin_name /\ allowed v = true /\ t = start v) \/ (name = end_name /\ t = finish v).
Proof.
  intros [[-> _]|(-> & R & _)].
  - change (call_helper (rt i) begin_name v) with (if allowed v then Some (start v) else None).
    destruct (allowed v) eqn:A; [intros [= <-]; left; auto|discriminate].
  - unfold rt. cbn [call_helper]. rewrite R. intros [= <-]. right. auto.
Qed.
Lemma footprint i name v t : permit name v -> call_helper (rt i) name v = Some t ->
  80 <= stack v /\ preserves v t /\ kept_regs v t caller_saved.
Proof.
  intros P Call. destruct (helper _ _ _ _ P Call) as [(_ & A & ->)|(-> & ->)].
  - destruct (allowed_facts _ A) as (_ & _ & _ & _ & _ & S & _). split; [exact S|]. split; [apply starts|].
    intros r Not. unfold start. rewrite get_set_reg_other by (intro E; subst r; apply Not; now left). reflexivity.
  - destruct P as [[Bad _]|(_ & _ & S & _)]; [discriminate|]. split; [exact S|]. split; [apply finishes|intros r _; reflexivity].
Qed.
Lemma convention_ok i name v t hole : permit name v -> call_helper (rt i) name v = Some t ->
  reg64_at v RDI = 128 -> thread_call 0 hole v t.
Proof.
  intros P C R. destruct (footprint _ _ _ _ P C) as (S & Kept & Reg). split.
  - constructor; [exact Reg|]. intros a [Low _]. apply (word _ _ Kept). unfold stack,reg64_at in *. lia.
  - apply (proj1 (word _ _ Kept (reg64_at v RDI + thread_top_frame) ltac:(rewrite R; vm_compute; easy))).
Qed.
Section Provider.
Variable packet : bool.
Variable imports : Fin.t 2 -> list name.
Local Abbreviation W := (world_for packet imports).
Lemma storage i D c name v t : high_frame D -> high (call_machine c) -> permit name v ->
  call_helper (rt i) name v = Some t -> borrowed_storage (W i D) c name v t.
Proof.
  intros DH H P Call. destruct (footprint _ _ _ _ P Call) as (S & Kept & Reg).
  pose proof (word _ _ Kept) as Same. destruct Kept as [Map E].
  pose proof (proj1 (proj2 H)) as Thread.
  split; [intros; now rewrite Map|]. split.
  - intros x Loan _ _. apply E. unfold high in H. unfold lent,cc,cc_at in Loan. cbn zeta in Loan. lia.
  - split.
    + intros _ _. change (coherent t (generation (bytes t) (tls (call_machine c))) /\ caches_apart (call_machine c) (generation (bytes t) (tls (call_machine c)))).
      rewrite Thread. destruct (helper _ _ _ _ P Call) as [(-> & A & ->)|(-> & ->)].
      * destruct P as [[_ [M N]]|[Bad _]]; [|discriminate]. destruct (allowed_facts _ A) as (_ & _ & X & Y & _).
        split; [apply acquired; repeat split; assumption|]. intros g [<-|[]] x Range. apply clear; [exact H|]. change (16 <= x < 16+16) in Range. lia.
      * split; [apply clean|intros g Bad; contradiction].
    + split; [intro Bad; exfalso; apply Bad; destruct P as [[-> _]|[-> _]]; simpl; auto|].
      split; [intros x Meta; split; [apply E; pose proof (metadata_high packet i D x Meta); lia|now rewrite Map]|].
      split.
      * split.
        -- intros o p a _ Low. split; [apply Same; lia|]. split; [intro; apply Same; lia|]. intros _ k [A _]. apply Same. lia.
        -- intros p o _ Low _ q Aux _. apply Same. exact (storage_floor v (stack v) p o q 48 ltac:(lia) ltac:(lia) Aux).
      * split; [apply (proj1 (Same (tls (call_machine c)) ltac:(lia)))|].
        destruct (helper _ _ _ _ P Call) as [(-> & A & ->)|(-> & ->)]; [|now apply publication].
        unfold cache_effect. change (may_publish (W i D) begin_name) with false. intros n g flag Entry x Range.
        split; [|reflexivity]. unfold start. cbn [set_reg set_bytes bytes]. destruct (Z.eqb_spec x 40) as [->|]; [|reflexivity].
        change (data_cache (w i) n = Some (g,flag)) in Entry. rows_cases i Entry; cbn [address] in Range; lia.
Qed.

(** Both files protect the same bytes. The consumer lists a library
    symbol as well, but neither file calls the library as a helper. *)
Theorem runtime_for i D symbols : let link := mkLinkage symbols (call_helper (rt i)) (helper_stop (rt i)) in
  high_frame D -> data_links (W i D) link -> origin_links (W i D) link ->
  symbols "filc_free_singleton" = Some 2048 -> symbols "filc_current_marking_state" = Some 32 ->
  (packet = true -> symbols "pizlonatedFO_address" = Some 40960) -> honest (W i D) link.
Proof.
  intros link DH Data Origins Free Mark Provider. constructor; try solve [intros; discriminate | unfold contract; intros v t [[Bad _]|[Bad _]]; discriminate];
    try (intros ? ? _; reflexivity).
  - exact Data.
  - exact Origins.
  - exact Free.
  - intros b Bad. contradiction.
  - intros n b Row. destruct (pin packet n b Row) as [P [-> ->]].
    split; [exact (Provider P)|intros v m H; rewrite P in H; exact (proj2 H)].
  - intros n g flag Found name v t [[Bad _]|[Bad _]]; unfold name,getter_symbol in Bad; discriminate.
  - intros v m Rep. destruct (underlying packet v m Rep) as [Map _]. exists 32. split; [exact Mark|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros k I. change (0 <= k < 4) in I. apply Map. lia.
  - intros v t P Call. destruct (helper i _ _ _ P Call) as [(_ & A & ->)|[Bad _]]; [|discriminate].
    destruct (allowed_facts _ A) as (R & _ & _ & _ & _ & _ & T & O).
    split; [exact (convention_ok _ _ _ _ _ P Call R)|]. split.
    + destruct P as [[_ [M N]]|[Bad _]]; [now apply lock_return|discriminate].
    + split.
      * intros _. rewrite (proj1 (word _ _ (starts v) (top v+8) ltac:(lia))). destruct (reg64_at v RSI =? 0); auto.
      * intros K m ro arr Hist [Auth _] Heap. exact (unchanged_heap packet imports i D v _ begin_name DH (starts v) K m ro arr Hist Auth Heap).
  - intros v t P Call. destruct (helper i _ _ _ P Call) as [[Bad _]|[_ ->]]; [discriminate|].
    pose proof P as Valid. destruct Valid as [[Bad _]|(_ & R & S & L & C)]; [discriminate|].
    split; [exact (convention_ok i _ _ _ _ P Call R)|].
    split; [now apply unlock_return|apply unchanged_heap; [exact DH|apply finishes]].
  - intros name Report v t [[-> _]|[-> _]]; unfold reporter in Report; repeat destruct Report as [Bad|Report]; try discriminate; contradiction.
  - intros name _ v t P Call. exact (proj2 (proj2 (footprint i _ _ _ P Call))).
  - intros c name v t Input H Call. exact (storage i D c _ _ _ DH H (checked_valid _ _ _ Input) Call).
  - intros c name v t Input _ Call _ x Priv. destruct (footprint i _ _ _ (checked_valid _ _ _ Input) Call) as (_ & [M E] & _).
    split; [apply E; specialize (DH x Priv); lia|now rewrite M].
  - intros name v Input _ Call. apply checked_valid in Input as [[-> _]|(-> & R & _)]; [exists Exhausted; reflexivity|].
    unfold link,rt in Call. cbn [call_helper] in Call. rewrite R in Call. discriminate.
  - intros name v why Input _ Stop. apply checked_valid in Input as [[-> _]|[-> _]]; [injection Stop as <-; now right|discriminate].
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [[Bad _]|[Bad _]]; discriminate.
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [[Bad _]|[Bad _]]; discriminate.
  - intros name c v K m ro arrays [[Bad _]|[Bad _]]; discriminate.
Qed.
End Provider.
Theorem runtime_by packet i D : high_frame D -> (packet = true -> i = dst) -> honest (configured packet i D) (rt i).
Proof.
  intros DH Provider. refine (runtime_for packet (imports_of V) i D (ViewFiles.symbols i) DH _ _ _ _ _).
  - intros n g flag E. change (data_cache (w i) n = Some (g,flag)) in E.
    pose proof (links i n g flag E) as L. rows_cases i E; destruct packet; exact L.
  - exact (linked_origins _ _ (honest_views i)).
  - exact (linked_singleton _ _ (honest_views i)).
  - both i; vm_compute; reflexivity.
  - intro P. rewrite (Provider P). reflexivity.
Qed.
Corollary runtime i D : high_frame D -> honest (W i D) (rt i).
Proof. intro H. apply runtime_by; [exact H|discriminate]. Qed.
