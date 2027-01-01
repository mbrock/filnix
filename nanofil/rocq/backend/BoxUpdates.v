(** The first store creates the array and its box. The next store
    reuses the box. Both comparisons return the old [[lower]], even
    though only one replaces the pointer. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics IRNotation.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64Flow Amd64Step Amd64NativeHeap Amd64Aux Amd64Published SelectTerms SelectHeap
  SelectFootprint SelectRep SelectRuntime BoxWitness BoxCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma home h (K : SelectFootprint.tracked) ro v : K target -> ro target = false ->
  home_lower w K (memory h) ro v 160 (Obj target).
Proof.
  intros T RO. left. left. split; [|right; exists target; now rewrite RO].
  pose proof (RegionRoot (memory h) ro target other ltac:(destruct h; reflexivity)) as N. now rewrite RO in N.
Qed.
Lemma identify h K ro arr v cap : heap_on K (memory h) ro arr v -> image h v -> authorized w K ->
  home_lower w K (memory h) ro v 160 cap -> K target /\ ro target = false /\ cap = Obj target.
Proof.
  intros Heap Im Auth [[[N Keep]|(b & r & F & Dead & _ & _ & _ & Bad & _)]|
    [(n & _ & Bad & _)|[(b & _ & _ & Bad & _)|(k & i & _ & _ & Held)]]].
  - inversion N; subst. match goal with H : object_region _ _ = Some _ |- _ =>
      destruct (lookup _ _ _ H) as [[[-> ->]|[-> ->]]|[-> ->]]; [discriminate| |discriminate] end.
    destruct Keep as [Bad|(i & Eq & T)]; [destruct (ro target); discriminate|].
    assert (i = target) by (unfold object_cap in Eq; destruct (ro target),(ro i); congruence). subst i.
    pose proof (readonly_flag _ _ _ _ (headers_on _ _ _ _ _ Heap target other T ltac:(destruct h; reflexivity))) as Flag.
    rewrite bytes_set_reg, (read _ _ Im) in Flag by (vm_compute; easy). assert (R : ro target = false) by (rewrite <- Flag; destruct h; reflexivity).
    now rewrite R.
  - discriminate.
  - discriminate.
  - contradiction.
  - contradiction (Auth k i Held).
Qed.
Lemma destination h b ro : access_res (memory h) 64 (object_cap b ro) 8 Write 8 = Some ok ->
  b = id /\ ro = false.
Proof.
  unfold access_res,object_cap. destruct ro; cbn [cap_access_res];
    destruct (object_region b (m_regions (memory h))) as [r|] eqn:F; try discriminate;
    destruct (lookup _ _ _ F) as [[[-> ->]|[-> ->]]|[-> ->]]; try discriminate; auto.
Qed.
Lemma admits cmp v : checked_input w (helper cmp) v -> exists e, cmp = cas e /\ v = input e.
Proof.
  intros H. destruct (checked_valid _ _ _ H) as (e & N & ->). exists e.
  destruct cmp, (cas e); try discriminate; auto.
Qed.
Lemma updates cmp : atomic_update w link cmp.
Proof.
  unfold atomic_update. intros c v K m ro arrays b p Input Loan _ Space _ [Hist _] [Auth _] Heap Keep _ Access _ Addr Lower.
  destruct (admits cmp v Input) as (e & -> & ->). change (m = memory (decode (input e))) in Hist.
  assert (D : decode (input e) = before e) by (destruct e; reflexivity). rewrite D in Hist. subst m.
  assert (Ex : ~ K gone).
  { intro Dead. change (call_machine c = lender) in Loan. rewrite Loan in Space.
    assert (R : reserved lender 37016) by (left; vm_compute; easy).
    pose proof (proj1 (Space 37016 (protect_reserved _ _ _ _ _ _ _ R) gone old_frame Dead ltac:(destruct e; reflexivity))) as Bad.
    vm_compute in Bad. intuition discriminate. }
  destruct (destination (before e) b (ro b) Access) as [-> RO].
  assert (A : arrays id = array (before e)).
  { rewrite <- (proj2 (array_on _ _ _ _ _ Heap id obj Keep ltac:(destruct e; reflexivity))). destruct e; reflexivity. }
  assert (L : (if cas e then word_at (input e) (stack (input e)+8) else reg64_at (input e) R8) = 160)
    by (destruct e; reflexivity).
  rewrite L in Lower. destruct (identify _ _ _ _ _ _ Heap (picture e false) Auth Lower) as (T & R & Cap).
  assert (P : p = mkPtr (wanted e) (Obj target)).
  { destruct p as [x cap]. cbn [ptr_addr ptr_cap] in Addr,Cap. rewrite Addr,Cap. destruct e; reflexivity. }
  assert (Call : forall n, call_helper link n (input e) = Some (output e)) by (destruct e; reflexivity).
  rewrite Call,A,P. split; [apply thread|]. split; [split; [destruct e; reflexivity|now exists e,true]|]. split.
  - intros x _ [Lo _] _. assert (Floor : 36864 <= stack (input e)) by (destruct e; vm_compute; easy).
    cbn [input output state mkMachine bytes]. destruct (Z.ltb_spec x 160); [destruct (cas e); lia|reflexivity].
  - split.
    1: { intro Compare. destruct e; try discriminate. all: split; [reflexivity|split; [reflexivity|]].
    + apply (home Second); [now left|exact R].
    + apply (home Last); [now left|exact R]. }
    exists 96. split; [discriminate|]. split; [intro NZ; destruct e; [contradiction|reflexivity|reflexivity|reflexivity]|].
    eapply (keeps (after e)); [destruct e; reflexivity|exact (picture e true)| |now left| |exact Auth|exact Auth].
    + split; [exact RO|]. split; [exact R|]. destruct e; split; reflexivity.
    + intros [Bad|(_ & Bad & _)]; [contradiction|destruct e; discriminate].
Qed.

Definition K := plain (fun i => i = id \/ i = target).
Lemma excluded : ~ K gone.
Proof. intros [Bad|Bad]; discriminate. Qed.
Definition ro (_ : oid) := false.
Definition arrays h (i : oid) := if oid_eqb i id then array h else 0.
Definition caller := mkFunctionCall "f" ir_fn{ "export" "f"() -> (RClass L) { @"start": => ret #2 } }
  [] initial lender.
Definition exercise e := let v := input e in let m := memory (before e) in
  let a := arrays (before e) in let n := helper (cas e) in let p := mkPtr (wanted e) (Obj target) in
  checked_input w n v /\ borrows w caller n v /\ reg64_at v RDI = tls (call_machine caller) /\
  protected_apart w (call_machine caller) K m a v /\ shadow_rules w (call_machine caller) K m a v /\
  represents_memory w v m /\ rooted w K v (word_at v (top v+8)) m /\ heap_on K m ro a v /\
  K id /\ object_region id (m_regions m) = Some obj /\ addr id = reg64_at v RDX /\
  access_res m (reg64_at v RSI) (object_cap id (ro id)) 8 Write 8 = Some ok /\
  (if cas e then reg64_at v RCX = 0 /\ accessible S64 (stack v) v = true /\ accessible S64 (stack v+8) v = true else True) /\
  ptr_addr p = (if cas e then word_at v (stack v) else reg64_at v RCX) /\
  home_lower w K m ro v (if cas e then word_at v (stack v+8) else reg64_at v R8) (ptr_cap p) /\
  private_heap (call_machine caller) K m ro a v /\ separated (registered_frame w) K m a v /\
  call_helper link n v = Some (output e) /\ represents_memory w (output e) (memory (after e)) /\
  keeps_heap w K (loans w n v) v (output e) m ro a K (memory (after e)) ro (arrays (after e)) /\
  atomic_pair (output e) 64 96 64 = (value (after e),160) /\ word_at (output e) 64 = value (after e) /\
  word_at (output e) 96 = 129 /\ (cas e = true -> reg64_at (output e) RAX = 32 /\ reg64_at (output e) RDX = 160).
Lemma actual e : exercise e.
Proof.
  assert (Auth : authorized w K) by (intros k i Held; contradiction).
  unfold exercise. cbn zeta. split.
  { unfold checked_input. destruct (String.eqb _ _) eqn:E; [destruct e; discriminate|]. exists e. auto. }
  split; [reflexivity|]. split; [reflexivity|]. split; [apply protected; [exact (picture e false)|reflexivity|now right|exact excluded]|].
  split; [apply rules; [exact (picture e false)|reflexivity|exact Auth]|]. split; [split; [destruct e; reflexivity|now exists e,false]|].
  split; [apply rooted_input; [exact excluded|exact Auth]|].
  split; [apply heap_image; [exact (picture e false)|repeat split|now right|exact excluded|exact Auth]|]. split; [now left|].
  split; [destruct e; reflexivity|]. split; [reflexivity|]. split; [destruct e; reflexivity|].
  split; [destruct e; repeat split|]. split; [destruct e; reflexivity|]. split; [destruct e; apply home; [now right|reflexivity|now right|reflexivity|now right|reflexivity|now right|reflexivity]|].
  split.
  { intros u M Change. apply heap_image; [|repeat split|now right|exact excluded|exact Auth]. split; [exact (safe_bytes _ _ _ (picture e false) Change)|now rewrite M]. }
  split; [apply apart; [exact (picture e false)|reflexivity|exact excluded|exact Auth]|]. split; [destruct e; reflexivity|].
  split; [split; [destruct e; reflexivity|now exists e,true]|]. split.
  { eapply keeps; [reflexivity|exact (picture e true)|repeat split|now right|exact excluded|exact Auth|exact Auth]. }
  destruct e; repeat split; try discriminate; reflexivity.
Qed.
