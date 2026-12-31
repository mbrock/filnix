(** The worker occupies the first slot of the reserve until it returns.
    Cleanup frees the address for reuse without reviving the pointer
    to the old object. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Validate ExternalMachine ExternalCalls Identity.
From Backend Require Import SelectFootprint LData LMachine OpenIR SelectLocalSpace InitialCaps LIR.
From Backend Require LinkedIR SelectRecursive SelectLocalFrame SelectBank History LocalEffect LocatedMemory SelectRuntime SelectLibraryLocals.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
(** The first write changes the global object without disturbing any region bounds. *)
Lemma bounds : regions_ok m29.
Proof.
  change (regions_ok (allocated m0 (local_req 8) lo)). apply grant_bounds; [|exact fresh0|vm_compute; easy|vm_compute; easy].
  split; intros d r E; rows E; cbn; try discriminate; lia.
Qed.
(** Only the worker owns the eight bytes that it reserved for its pointer. *)
Lemma exclusive x : lo <= x < lo+8 -> SelectLocalFrame.exclusive mw cell x.
Proof.
  intro X. split; [exists cell,(mkRegion cell (lo+8) Stack Live); now split|].
  intros d r E. change (object_region d [mkRegion cell (lo+8) Stack Live;mkRegion (Oid 4096 O) 4104 GlobalData Live;mkRegion (Oid 8192 O) 8200 GlobalData Live] = Some r) in E.
  rows E; try reflexivity; unfold lo in X; cbn; lia.
Qed.
(** A checked argument cannot authorize a write into an older stack object when all arguments have ordinary sources. *)
Lemma checked_store ge xs m arg a l h al off w v t b e x :
  sources_ok ge xs m -> In (WPtr arg) xs ->
  object_region b (m_regions m) = Some (mkRegion b e Stack Live) -> SelectLocalFrame.exclusive m b x ->
  op_res (Check l h Write al) Syntax.A [WPtr arg] m = Some (OpRes (RVal (WPtr a)) m) ->
  store_res w m (raw_address (ptr_addr a) off) (ptr_cap a) v = Some (ok,t) ->
  m_bytes t x = m_bytes m x /\ m_aux t x = m_aux m x.
Proof.
  intros (_ & _ & Args) Hit At Own C S. specialize (Args _ Hit).
  cbn [op_res op_res_int] in C. destruct (access_res _ _ _ _ _ _) as [[[]| |]|] eqn:E in C; try discriminate.
  injection C as Eq. subst a. eapply SelectLocalFrame.store_other; [exact Own| |exact S].
  intro Bad. unfold ordinary in Args. rewrite Bad in Args. destruct Args as (r & R & Kind).
  rewrite At in R. injection R as <-. contradiction.
Qed.
(** Neither the override nor its helper changes the saved pointer or its [[capability]]. *)
Lemma protection x : lo <= x < lo+8 -> SelectLocalFrame.exclusive m73 cell x /\
  m_bytes m73 x = m_bytes mw x /\ m_aux m73 x = m_aux mw x.
Proof.
  intro X. pose proof (checked_store gc [WPtr q] mw q q 0 8 8 0 Wl (WInt 29) m29 cell (lo+8) x
    (sources _ eq_refl eq_refl) (or_introl eq_refl) eq_refl (exclusive x X) eq_refl eq_refl) as [B U].
  destruct (LocalEffect.library_object gc ds [WPtr q] m29 RetVoid m73 cell (lo+8)
    (sources _ eq_refl eq_refl) bounds eq_refl exclusive library) as [_ Keep].
  destruct (Keep x X) as [Own [Bytes Aux]]. rewrite Bytes,Aux. auto.
Qed.
(** The same two writes respect every exclusive row that the caller may have suspended. *)
Lemma scoped cs : SelectLibraryLocals.scoped cs mw m73.
Proof.
  apply SelectLibraryLocals.scope_rows with (K:=plain (fun _ => False)); [tauto|].
  intros _ _ b n _ At Own. split; [exact At|]. intros i I.
  pose proof (checked_store gc [WPtr q] mw q q 0 8 8 0 Wl (WInt 29) m29 b (addr b+n) (addr b+i)
    (sources _ eq_refl eq_refl) (or_introl eq_refl) At (Own i I) eq_refl eq_refl) as [B U].
  assert (All : forall x, addr b <= x < addr b+n -> SelectLocalFrame.exclusive m29 b x).
  { intros x X. replace x with (addr b + (x - addr b)) by lia. exact (Own (x-addr b) ltac:(lia)). }
  destruct (LocalEffect.library_object gc ds [WPtr q] m29 RetVoid m73 b (addr b+n)
    (sources _ eq_refl eq_refl) bounds At All library) as [_ Keep].
  destruct (Keep (addr b+i) ltac:(lia)) as [Ex [Bytes Aux]]. rewrite Bytes,Aux. auto.
Qed.
(** The worker discharges its allocation debt when it invalidates its local on return. *)
Lemma paid w : History.paid w m0 out.
Proof.
  eapply History.finish with (u:=m73) (own:=own); [|reflexivity]. split.
  - exact (allocated_persists m0 (local_req 8) lo).
  - intros c ls _ Bank H S b n Start N R. exact (SelectBank.install _ _ _ _ _ (TAtom "cell") 8 lo (Bank H S b n Start N R)).
Qed.
(** The next call can draw on the original reserve in full. *)
Lemma refund : room (lo,hi) out budget.
Proof.
  eapply SelectBank.restore with (m:=m73) (ls:=own); [|reflexivity].
  exact (SelectBank.install _ _ _ _ _ (TAtom "cell") 8 lo (SelectBank.initially _ _ _ _ space)).
Qed.
(** A live object of size zero occupies its base address even though it contains no bytes. *)
Definition short_memory m x := mkMem (m_bytes m) (mkRegion (Oid x O) x Stack Live :: m_regions m) (m_aux m) (fun _ => None).
(** Placing that object at the final address leaves exactly one byte too little. *)
Lemma boundary m a h n : room (a,h) m n -> 0 < n ->
  room (a,h) (short_memory m (a+n-1)) (n-1) /\ ~ room (a,h) (short_memory m (a+n-1)) n.
Proof.
  intros (Pos & Align & Size & Fit & Empty) N. split.
  - do 4 (split; [first [assumption|lia]|]). intros x X d r E. cbn [short_memory m_regions object_region r_id] in E.
    destruct (oid_eqb (Oid (a+n-1) O) d) eqn:D.
    + apply oid_eqb_eq in D. subst d. left. cbn [addr]. lia.
    + exact (Empty x ltac:(lia) d r E).
  - intros (_ & _ & _ & _ & H). set (last := Oid (a+n-1) O).
    assert (At : object_region last (m_regions (short_memory m (a+n-1))) = Some (mkRegion last (a+n-1) Stack Live)).
    { cbn [short_memory m_regions object_region r_id]. fold last. rewrite (proj2 (oid_eqb_eq last last) eq_refl). reflexivity. }
    specialize (H (a+n-1) ltac:(lia) last _ At eq_refl). cbn [last addr] in H. lia.
Qed.
(** The concrete reserve distinguishes the worker's full request from the shorter one. *)
Example short : room (lo,hi) (short_memory m0 (lo+budget-1)) (budget-1) /\ ~ room (lo,hi) (short_memory m0 (lo+budget-1)) budget.
Proof. exact (boundary _ _ _ _ space ltac:(vm_compute; easy)). Qed.
(** The worker cannot offer the entire reserve while it still holds the first slot. *)
Example occupied : ~ room (lo,hi) mw budget.
Proof.
  intros (_ & _ & _ & _ & H). specialize (H lo ltac:(unfold budget; lia) cell (mkRegion cell (lo+8) Stack Live) eq_refl eq_refl).
  change (lo < lo \/ lo < lo /\ lo+8 <= lo) in H. lia.
Qed.
(** Requiring every call to preserve all available space would exclude this worker. *)
Example old_offer w : SelectRuntime.local_space w = (lo,hi) -> SelectRuntime.stable w -> ~ SelectRuntime.preserves w m0 mw.
Proof. intros E S H. unfold SelectRuntime.preserves in H. rewrite E in H. apply occupied. apply H; [vm_compute; easy|exact S|unfold budget; lia|exact space]. Qed.
(** A fresh allocation at the old address admits the new pointer and traps the stale one. *)
Example reuse : fresh out (local_req 8) lo /\ let m := allocated out (local_req 8) lo in
  access_res m lo (Obj cell) 8 Read 8 = Some (RTrap OutOfBounds) /\ access_res m lo (Obj (new_id out lo)) 8 Read 8 = Some ok.
Proof. split; [eapply clean_fresh; [exact refund|unfold budget; lia|unfold budget; lia]|now split]. Qed.
