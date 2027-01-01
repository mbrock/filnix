(** Four helper calls share one writable object. The thread's current
    [[frame]] publishes two roots, one for that object and one for the
    object that the stored pointer names. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics IRNotation.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64Flow Amd64Step Amd64NativeHeap Amd64Aux Amd64Published Amd64AuditTransfer Amd64AuditRegisters
  SelectTerms SelectHeap SelectFootprint SelectRep SelectRuntime BoxWitness.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Inductive event := Create | Overwrite | Miss | Hit.
Definition before e := match e with Create => Bare | Overwrite => First | _ => Second end.
Definition after e := match e with Create => First | Overwrite => Second | Miss => Second | Hit => Last end.
Definition cas e := match e with Miss | Hit => true | _ => false end.
Definition helper (compare : bool) := if compare then "filc_strong_cas_ptr_with_manual_tracking" else "filc_store_ptr_atomic_outline".
Definition wanted e := match e with Create => 16 | Overwrite => 32 | _ => 48 end.
Definition key e := match e with Create => 1 | Overwrite => 2 | Miss => 3 | Hit => 4 end.
Definition high x := match x with
  | 1025 => 129 | 1040 => 96 | 1041 => 144 | 1537 => 7 | 1808 => 2
  | 36864 => 48 | 36872 => 160 | 37016 => 173 | 36969 => 6 | 36976 => 64 | 36984 => 160 | _ => 0 end.
Definition state e (out : bool) := let h := if out then after e else before e in
  mkMachine (fun r => match r with
    | RSP => match e with Create => 36928 | _ => 36864 end | RBP => 36992 | RDI => 1024 | RSI => 64
    | RDX => if out then 160 else 64 | RAX => if out then value (before e) else 0
    | RCX => if cas e then 0 else wanted e
    | R8 => match e with Miss => 16 | Hit => 32 | _ => 160 end
    | R10 => value h | R11 => key e | _ => 0 end) (fun _ => false)
    (fun x => if x <? 160 then low h x else high x) (fun _ => true).
Definition input e := state e false.
Definition output e := state e true.
Definition decode v := match reg64_at v R10 with 0 => Bare | 16 => First | 32 => Second | _ => Last end.
Definition run v := match reg64_at v R11 with 1 => Create | 2 => Overwrite | 3 => Miss | _ => Hit end.
Definition link := mkLinkage (sample_symbol arena_origins) (fun _ v => Some (output (run v))) no_stops.
Definition valid n v := exists e, n = helper (cas e) /\ v = input e.
Definition frame := Footprint (fun x => 176 <= x < 184) (fun _ _ => False).
Definition lender := set_reg S64 RSP 37056 (input Create).
Definition w := World valid (fun c _ _ => call_machine c = lender)
  (fun v m => m = memory (decode v) /\ exists e out, v = state e out) (fun _ _ => released) (fun _ => (0,0)) (fun _ => None)
  arena_origins 2064 (fun _ => None) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] frame (16,32).

Lemma picture e (out : bool) : image (if out then after e else before e) (state e out).
Proof. split; [intros x R; cbn [state mkMachine bytes]; now rewrite (proj2 (Z.ltb_lt _ _) (proj2 R))|reflexivity]. Qed.
Lemma bounds : limit lender - stack_slack = 256 /\ tls lender = 1024 /\ stack lender = 37056.
Proof. repeat split. Qed.
Lemma safe_bytes h v u : image h v -> private_change lender v u ->
  forall x, 48 <= x < 160 -> bytes u x = low h x.
Proof.
  intros [B _] Change x X. rewrite <- B by assumption. apply Change.
  destruct bounds as [L [T S]]. unfold cc,cc_at. rewrite L,T,S. lia.
Qed.
Lemma shadow_value h v arrays b r a : image h v -> arrays id = array h ->
  object_region b (m_regions (memory h)) = Some r -> pointer_position (addr b) r a -> arrays b <> 0 ->
  let lw := resolved v (read_at S64 (bytes v) (arrays b + (a-addr b))) in
  (lw = 0 /\ aux_at (memory h) a = CNone) \/ (lw = 160 /\ aux_at (memory h) a = Obj target).
Proof.
  intros Im A F P NZ. destruct (source _ _ _ _ F P) as [-> ->]. rewrite A in NZ |- *.
  destruct h; [contradiction| | |]; destruct (pos _ P) as [->| ->]; unfold resolved;
    repeat rewrite (read _ _ Im) by (vm_compute; easy); first [left; split; reflexivity|right; split; reflexivity].
Qed.
Lemma outside h v K arrays x : image h v -> arrays id = array h ->
  48 <= x < 160 -> protected_word w lender K (memory h) arrays v x -> (K id -> K target) -> False.
Proof.
  intros Im A X Word Tgt.
  destruct bounds as [L [T S]].
  destruct Word as [R|Meta|Frame|n g flag Bad|g Bad|u d r a lw Change D G P NZ E Out Range].
  - unfold reserved,cc,cc_at in R. rewrite L,T,S in R. lia.
  - pose proof (arena_meta _ Meta). lia.
  - destruct Frame as (p & o & _ & High & [[Range|(i & [Lo _] & Range)]|(q & Aux & Range)]);
      try pose proof (storage_floor lender (stack lender+8) p o q 160 ltac:(lia) ltac:(lia) Aux); lia.
  - discriminate.
  - contradiction.
  - destruct (source _ _ _ _ G P) as [-> ->]. rewrite A in NZ,E.
    specialize (Tgt D). assert (R : forall a, 48 <= a -> a+8 <= 160 -> read_at S64 (bytes u) a = read_at S64 (low h) a).
    { intros z Lo Hi. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply (safe_bytes _ _ _ Im Change). lia. }
    destruct h; [contradiction| | |]; destruct (pos _ P) as [->| ->]; unfold resolved in E;
      repeat rewrite R in E by (vm_compute; easy).
    all: try (change (lw = 0) in E; lia).
    all: apply Out; exists target,other; change (lw = 160) in E; subst; repeat split; assumption.
Qed.
Lemma protected h v (K : SelectFootprint.tracked) arrays : image h v -> arrays id = array h -> K target -> ~ K gone ->
  protected_apart w lender K (memory h) arrays v.
Proof.
  intros Im A T N x Word b r B F. assert (Ex : ~ (48 <= x < 160)) by (intro X; exact (outside _ _ _ _ _ Im A X Word (fun _ => T))).
  split; [destruct (found _ _ _ _ N B F) as [[-> ->]|[-> ->]]; cbn [addr id target obj other r_end]; lia|]. split.
  - destruct (found _ _ _ _ N B F) as [[-> ->]|[-> ->]]; unfold in_array; rewrite ?A; cbn [addr id target obj other r_end]; destruct h; cbn [array]; lia.
  - intros a q Q. destruct (box _ _ _ _ _ _ Im A Q) as (_ & _ & ->). lia.
Qed.
Lemma apart h v (K : SelectFootprint.tracked) arrays : image h v -> arrays id = array h -> ~ K gone ->
  authorized w K -> separated frame K (memory h) arrays v.
Proof.
  intros Im A N Auth x X. split; [intros (k & i & Held & _); contradiction (Auth k i Held)|].
  intros b r B F. change (176 <= x < 184) in X.
  split; [destruct (found _ _ _ _ N B F) as [[-> ->]|[-> ->]]; cbn [addr id target obj other r_end]; lia|]. split.
  - destruct (found _ _ _ _ N B F) as [[-> ->]|[-> ->]]; unfold in_array; rewrite ?A; cbn [addr id target obj other r_end]; destruct h; cbn [array]; lia.
  - intros a q Q. destruct (box _ _ _ _ _ _ Im A Q) as (_ & _ & ->). lia.
Qed.
Lemma rules h K arrays v : image h v -> arrays id = array h -> authorized w K -> shadow_rules w lender K (memory h) arrays v.
Proof.
  intros Im A Auth. assert (Edge : forall lw cap, shadow_ref K (memory h) arrays v lw cap ->
    (lw = 0 /\ cap = CNone) \/ (lw = 160 /\ cap = Obj target)).
  { intros lw cap (b & r & a & _ & F & P & NZ & <- & <-). exact (shadow_value _ _ _ _ _ _ Im A F P NZ). }
  split; [|split; [|split]].
  2,3: intros lw n H; destruct (Edge _ _ H) as [[_ E]|[_ E]]; discriminate.
  2: { split; [exact Auth|]. intros x (k & i & Held & _). contradiction (Auth k i Held). }
  intros lw b flag Ref. destruct (Edge _ _ Ref) as [[_ E]|[-> E]]; destruct flag; try discriminate.
  injection E as E. subst b. split; [intros; contradiction|]. intro Eq. split; [unfold accessible; rewrite (proj2 Im); reflexivity|]. split.
  - intros x X Bad. exact (outside _ _ _ _ x Im A ltac:(lia) Bad (fun H => H)).
  - split; [intros x _ (k & i & Held & _); contradiction (Auth k i Held)|].
    split; [intros d cap H Ne; destruct (Edge _ _ H) as [[-> _]|[-> _]]; cbn [addr target] in *; lia|].
    split; [intros d r _ F; destruct (lookup _ _ _ F) as [[[-> _]|[-> _]]|[-> _]]; congruence || discriminate|].
    intros d f H. destruct (Edge _ _ H) as [[Bad _]|[_ D]]; [discriminate|destruct f; cbn [object_cap] in D; congruence].
Qed.
Lemma keeps h t n v K m ro arrays (J : SelectFootprint.tracked) next a' : next = memory h -> image h t ->
  maps h ro a' -> J target -> ~ J gone -> authorized w K -> authorized w J ->
  keeps_heap w K (loans w n v) v t m ro arrays J next ro a'.
Proof.
  intros -> Im Maps T N Old Auth. pose proof (proj1 (proj2 (proj2 Maps))) as A.
  split; [now apply heap_image|]. split; [exact Auth|]. split; [intros k i Held; contradiction (Old k i Held)|]. split.
  - intros c Loan _. change (call_machine c = lender) in Loan. rewrite Loan. now apply rules.
  - split; [intros c Loan _; change (call_machine c = lender) in Loan; rewrite Loan; now apply protected|].
    split; [intros c Loan _; now apply apart|]. intros c Loan _ u M Change.
    change (call_machine c = lender) in Loan. rewrite Loan in Change.
    apply heap_image; [split; [exact (safe_bytes _ _ _ Im Change)|now rewrite M,(proj2 Im)]|exact Maps|exact T|exact N|exact Auth].
Qed.

Lemma rooted_input e (K : SelectFootprint.tracked) : ~ K gone -> authorized w K ->
  rooted w K (input e) (word_at (input e) (top (input e)+8)) (memory (before e)).
Proof.
  intros N Auth. split; [exact Auth|]. split; [intros k i Held; contradiction (Auth k i Held)|].
  intros b r B F. apply direct.
  exists 36960,1536. split; [apply current; discriminate|]. split; [discriminate|].
  split; [exists None; now left|]. destruct (found _ _ _ _ N B F) as [[-> ->]|[-> ->]]; [exists 0|exists 1]; split; [vm_compute; easy|split; reflexivity|vm_compute; easy|split; reflexivity].
Qed.
Lemma thread e : thread_call (if cas e then 16 else 0) None (input e) (output e).
Proof.
  split; [constructor|reflexivity].
  - intros r N. destruct r; try reflexivity; exfalso; apply N; cbn; tauto.
  - intros a [Lo _]. split; [|reflexivity]. apply read_at_agree. intros i I.
    assert (Floor : 36864 <= reg64_at (input e) RSP) by (destruct e; vm_compute; easy).
    change (0 <= i < 8) in I. cbn [input output state mkMachine bytes].
    destruct (Z.ltb_spec (a+i) 160); [destruct (cas e); lia|reflexivity].
Qed.
