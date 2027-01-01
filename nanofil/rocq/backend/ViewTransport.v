(** A call can change the names of the registered globals without
    changing the words the collector reads. The same argument applies
    when a return restores the caller's view. *)
From Stdlib Require Import List ZArith.
From Backend Require Import Amd64Machine Amd64File SelectRuntime SelectTerms SelectRetained
  SelectContext SelectMap SelectFramedSafety SelectFileExit ImageViews.
From Backend Require SelectInv SelectImport SelectCrossMap PacketRoot.
Section Transfer.
Context {count : nat} (V : @views count) (D : footprint).
Local Abbreviation W i := (active_world V i D).

Lemma row i j n r : data_cache (W i) n = Some r -> exists k, data_cache (W j) k = Some r.
Proof. intro E. apply (proj1 (same_rows V i j r)). now exists n. Qed.
Lemma origin i j o p : listed (W i) o p -> listed (W j) o p.
Proof. exact (proj1 (same_origins V i j o p)). Qed.
Lemma meta i j x : metadata (W i) x -> metadata (W j) x.
Proof.
  intros [A|[(o & p & L & R)|B]]; [now left|right; left|right; now right].
  exists o,p. exact (conj (origin _ j _ _ L) R).
Qed.
Lemma protect i j s K m a v x : protected_word (W i) s K m a v x -> protected_word (W j) s K m a v x.
Proof.
  intros [R|M|F|n g flag E R|g P R|u b obj p lw C B O Pos A L No R].
  - now apply protect_reserved.
  - exact (protect_metadata _ _ _ _ _ _ _ (meta _ j _ M)).
  - now apply protect_frame.
  - destruct (row _ j _ _ E) as [k E']. eapply protect_data; eassumption.
  - eapply protect_pending; [exact P|exact R].
  - eapply protect_shadow; eassumption.
Qed.
Lemma keep i j s m v K ro a : retained (W i) s m v K ro a -> retained (W j) s m v K ro a.
Proof.
  intros [H L C S P A [Data [Fn [Opaque [Auth AwayH]]]] M]. constructor; [exact H|exact L|exact C|exact S| | | |].
  - intros n g flag E. destruct (row _ i _ _ E) as [k E']. exact (P k g flag E').
  - intros x X. exact (A x (protect _ i _ _ _ _ _ _ X)).
  - split.
    2: { split; [exact Fn|]. split; [exact Opaque|]. split; [exact Auth|]. intros x X Y. exact (AwayH x X (protect _ i _ _ _ _ _ _ Y)). }
    intros lw b flag R. destruct (Data lw b flag R) as [Free Live].
    split; [exact Free|]. intro Eq. destruct (Live Eq) as [Read [Away Rest]].
    split; [exact Read|]. split; [|exact Rest]. intros x Range X. exact (Away x Range (protect _ i _ _ _ _ _ _ X)).
  - intros x X. exact (M x (meta _ i _ X)).
Qed.
Lemma shape i j v t f h a : scan_shape (W i) v t f h a -> scan_shape (W j) v t f h a.
Proof.
  intros [Prefix Rows]. split; [exact Prefix|]. intros p o C.
  destruct (Rows p o C) as (A & B & E & F & G & H & L & Rest).
  exact (conj A (conj B (conj E (conj F (conj G (conj H (conj (origin _ j _ _ L) Rest))))))).
Qed.
Lemma trace i j K v o m b : traced (W i) K v o m b -> traced (W j) K v o m b.
Proof.
  intro T. induction T as [b (p & q & C & N & L & R)|b (p & q & C & N & L & R)|n g flag E P|b r a d t H IH B F Pos Cap Found Live].
  - apply direct. exists p,q. exact (conj C (conj N (conj (origin _ j _ _ L) R))).
  - apply auxiliary. exists p,q. exact (conj C (conj N (conj (origin _ j _ _ L) R))).
  - destruct (row _ j _ _ E) as [k E']. eapply SelectRuntime.registered; eassumption.
  - eapply through_shadow; eassumption.
Qed.

(** The two files share the same slots, arrays and shadow words.
    Only the names of their frame descriptors and caches can differ. *)
Lemma mark i j K v o m k id : marked (W i) K v o m k id -> marked (W j) K v o m k id.
Proof.
    intros [(x & q & Link & NZ & L & Rest)|
      [(x & q & Link & NZ & L & Rest)|(b & obj & x & Path & Rest)]].
    + left. exists x,q. exact (conj Link (conj NZ (conj (origin i j _ _ L) Rest))).
    + right. left. exists x,q. exact (conj Link (conj NZ (conj (origin i j _ _ L) Rest))).
    + right. right. exists b,obj,x. exact (conj (trace i j _ _ _ _ _ Path) Rest).
Qed.

Lemma sources i j F c : SelectCrossMap.argument_sources (W i) F c ->
  SelectCrossMap.argument_sources (W j) F c.
Proof.
  intros [Objects Handles]. split.
  - intros n p b A a l B C E K. exact (trace i j _ _ _ _ _ (Objects n p b A a l B C E K)).
  - intros n p k id A a l B C E K. exact (mark i j _ _ _ _ _ _ (Handles n p k id A a l B C E K)).
Qed.

(** The caller and callee use different names for globals. Changing
    views preserves the delivered memory itself, so the caller can
    still identify the objects the callee released. *)
Lemma transport_by i j run ge c pc v o t :
  compiled_by run (W i) ge c pc v o t -> compiled_by run (W j) ge c pc v o t.
Proof.
  intros (fr & fuel & ir & K & ro & a & Frame & Neg & Path & Nil & Final & Same & Drop & Out & Pc & Restore & Links & Words & Heap & Lock & Loan & Limit & (Scan & Cells & Aux) & Hold).
  exists fr,fuel,ir,K,ro,a. do 10 (split; [assumption|]). split.
  - intros p q C. destruct (Links p q C) as (A & B & L & Tail). exact (conj A (conj B (conj (origin _ j _ _ L) Tail))).
  - split; [exact Words|]. split; [exact (keep _ j _ _ _ _ _ _ Heap)|].
    split; [exact Lock|]. split; [exact Loan|]. split; [exact Limit|].
    split; [exact (conj (shape _ j _ _ _ _ _ Scan) (conj Cells Aux))|].
    destruct Hold as [[Bytes Slots Space Survive Pins Rows Handles] Room]. split; [|exact Room].
    constructor; [exact Bytes|exact Slots|exact Space|exact Survive|exact Pins|exact Rows|exact Handles].
Qed.

Definition transport i j E := transport_by i j (Gimso.ir_runs E).

Lemma returned i j E ge c why v o m : file_result E (W i) ge c why v o m -> file_result E (W j) ge c why v o m.
Proof.
  intros [Exit Run]. split; [exact Exit|]. intros pc Eq. destruct (Run pc Eq) as (t & Delivery & Rest).
  exists t. exact (conj (transport i j E ge c pc v o t Delivery) Rest).
Qed.

Lemma packet_returned i j E ge c why v o m :
  PacketRoot.result E (W i) ge c why v o m -> PacketRoot.result E (W j) ge c why v o m.
Proof.
  unfold PacketRoot.result. destruct (PacketRoot.adapter c); [|apply returned].
  destruct why; try exact (fun x => x).
  intros [Delivery Rest]. split; [|exact Rest].
  destruct Delivery as (fr & fuel & ir & K & ro & a & Frame & Neg & Path & Nil & Final & Same & Drop & Out & Pc & Restore & Links & Words & Heap & Lock & Loan & Limit & (Scan & Cells & Aux) & Hold).
  exists fr,fuel,ir,K,ro,a. do 10 (split; [assumption|]). split.
  - intros p q C. destruct (Links p q C) as (A & B & L & Tail). exact (conj A (conj B (conj (origin _ j _ _ L) Tail))).
  - split; [exact Words|]. split; [exact (keep _ j _ _ _ _ _ _ Heap)|].
    split; [exact Lock|]. split; [exact Loan|]. split; [exact Limit|].
    split; [exact (conj (shape _ j _ _ _ _ _ Scan) (conj Cells Aux))|].
    destruct Hold as [Bytes Slots Space Survive Pins Rows Handles].
    constructor; [exact Bytes|exact Slots|exact Space|exact Survive|exact Pins|exact Rows|exact Handles].
Qed.
End Transfer.
