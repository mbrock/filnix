(** A caller knows which names it will use after a call. The callee
    only needs to know which stack bytes and [[root]] words to preserve.
    We pair each saved frame with its own link before discarding names,
    so recursive calls can suspend the same instruction twice. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Single.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64Survives Amd64StaticUsesLines Amd64AllocatedHome Located LocatedAllocation LocatedNeed
  Gimso SelectRep SelectStack SelectRuntime SelectRetained SelectTrace SelectDriver SelectCollect SelectFramed.
From Backend Require SelectCold SelectRoots SelectSuspended SelectLocalInit SelectLocalHomes.
Import ListNotations.
Local Open Scope Z_scope.

Definition slot_of md cs ls x cap := exists k lf pd link pl rc n p d,
  let f := lf_fn lf in let pm := lo_place (layout_of md) f in
  nth_error cs k = Some (lf,pd) /\ nth_error ls k = Some link /\
  Abi.lower_function (Abi.module_symbols md) f = Some pl /\ allocated_context (Abi.module_symbols md) f pl = Some rc /\
  In (n,P) (function_temps f) /\ needed f (lf_at lf) n /\ ~ In n (Single.result_names (pd_res pd)) /\
  read_temp pm (lf_store lf) n P = Some (WPtr p) /\ pm_lower pm n = HSlot d /\
  x = link + cx_base (rc_cx rc) - d /\ cap = ptr_cap p.

Definition projection md cs ls base s := Footprint (fun x => stack s + 8 <= x < stack base + 8) (slot_of md cs ls).

Definition aux_slot_of md (cs : list (lframe * Semantics.pending)) ls t q cap :=
  exists k lf pd link pl rc x n b obj root j,
  let f := lf_fn lf in
  nth_error cs k = Some (lf,pd) /\ nth_error ls k = Some link /\
  Abi.lower_function (Abi.module_symbols md) f = Some pl /\
  allocated_context (Abi.module_symbols md) f pl = Some rc /\
  In (x,n) (local_objects f) /\ lookup x (lf_locals lf) = Some (Some b) /\
  SelectLocalInit.storage rc x = Some (obj,root) /\ 0 <= j < ls_padded obj / 8 /\
  q = link + cx_base (rc_cx rc) - (ls_aux obj-8-8*j) /\
  cap = SelectLocalHomes.local_cap t b n j.

Definition claims D md cs ls t q cap :=
  roots D q cap \/ slot_of md cs ls q cap \/ aux_slot_of md cs ls t q cap.

Definition saved_row (cs : list (lframe * Semantics.pending)) b :=
  exists k lf pd x, nth_error cs k = Some (lf,pd) /\
    lookup x (lf_locals lf) = Some (Some b).

Definition local_projection md cs ls t base s := RegisteredFrame
  (fun x => stack s + 8 <= x < stack base + 8)
  (fun q cap => slot_of md cs ls q cap \/ aux_slot_of md cs ls t q cap)
  (fun _ => False) (saved_row cs).


Lemma projected_words w md base cs s v ls K m ro : chain md base cs s v ls ->
  Forall2 (waiting w md K m ro v) cs ls -> forall x cap, slot_of md cs ls x cap ->
  stack s + 8 <= x <= stack base /\ home_lower w K m ro v (word_at v x) cap.
Proof.
  intro Chain. induction Chain as [v|lf pd cs parent before u addr v ls pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Regs Keep Args Bounds Link].
  - intros _ x cap ([|k] & fr & next & p & plan & ctx & n & q & d & Bad & _); discriminate.
  - intros All x cap Slot. rewrite pushed_stack by lia.
    assert (Size : forall cs s ls, chain md base cs s v ls -> (length ls <= length cs)%nat).
    { intros cs' s links C. clear -C. induction C; [reflexivity|]. destruct (rc_framed rc); simpl; lia. }
    destruct (rc_framed rc) eqn:Framed.
    2: { pose proof (Size _ _ _ Chain). pose proof (Forall2_length All). simpl in *. lia. }
    inversion All as [|? ? ? ? Head Rest]; subst.
    destruct Slot as ([|k] & fr & next & p & plan & ctx & n & q & d & At & Pos & P & C & Class & Need & Skip & Read & Low & Eq & Cap).
    + injection At as <- <-. injection Pos as <-. unfold sy,f in *. rewrite Plan in P. injection P as <-.
      rewrite Ctx in C. injection C as <-. subst x cap. split; [|exact (Head _ _ Plan Ctx n q Class Need Skip Read d Low)].
      change (pm_lower (function_placement (Abi.module_symbols md) (lf_fn lf)) n = HSlot d) in Low.
      unfold function_placement in Low. rewrite Plan,Ctx in Low.
      destruct (home_slot _ _ _ n P d (or_intror (conj eq_refl (eq_sym Low)))) as [key Slot].
      specialize (Bounds (at_slot parent d) (or_introl (ex_intro _ key (ex_intro _ d (conj Slot eq_refl))))).
      pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)). unfold frame_link,at_slot in *. lia.
    + destruct (IH Rest x cap) as [Above Root]; [exists k,fr,next,p,plan,ctx,n,q,d; repeat split; assumption|].
      split; [lia|exact Root].
Qed.

(** When the callee returns, the caller can find each pointer it still
    needs in the saved slots, even if the collector ran during the call. *)
Lemma recover_words w md cs ls K m ro v : length cs = length ls ->
  (forall x cap, slot_of md cs ls x cap -> home_lower w K m ro v (word_at v x) cap) ->
  Forall2 (waiting w md K m ro v) cs ls.
Proof.
  revert ls. induction cs as [|[lf pd] cs IH]; intros [|link ls] Size All; try discriminate; constructor.
  - intros pl rc Plan Ctx n p Class Need Skip Read d Low. apply All.
    exists O,lf,pd,link,pl,rc,n,p,d. repeat split; assumption.
  - apply IH; [now injection Size|]. intros x cap (k & fr & next & p & plan & ctx & n & q & d & Rest).
    apply All. exists (S k),fr,next,p,plan,ctx,n,q,d. exact Rest.
Qed.

(** The collector must find the actual slot. Two different frames can
    hold the same pointer, so finding its value somewhere is not enough. *)
Definition registered w s ls F := forall x cap, roots F x cap ->
  (forall i, 0 <= i < 8 -> private F (x+i)) /\ accessible S64 x s = true /\
  exists link o i, In link ls /\ linked_frame s (saved_origin s) link o /\ o <> 0 /\
    listed w o (word_at s o) /\
    ((ordinary s (word_at s o) i /\ x = link+16+8*i) \/
     (aux_index s (word_at s o) i /\ let arr := word_at s (link+16+8*i) in
      arr <> 0 /\ exists j, 0 <= j < word_at s arr /\ x = arr+8+8*j)).

(** A thunk can move the stack pointer below the suspended caller's
    return address. The collector still follows the same chain and
    reads the pointer slots in the current machine. *)
Theorem projected_trace w md rt c l cs entry s ls K ro arrays :
  let base := call_machine c in
  validated md -> plain_module md -> no_dropped_reads md -> ready w md c -> honest w rt -> backed c s ->
  chain md base cs entry s ls -> stack s <= stack entry -> top s = top entry ->
  Forall2 (SelectSuspended.caller md rt s) cs ls ->
  limit base - stack_slack + 8 <= stack s -> retained_on w md c l s K ro arrays ->
  Forall2 (waiting w md K (lc_mem l) ro s) cs ls -> registered w s ls (projection md cs ls base s).
Proof.
  intros base Valid Plain Reads Ready Honest Map Chain Below HeadEq Callers Low Heap All x cap Slot.
  pose proof (proj1 (projected_words _ _ _ _ _ _ _ _ _ _ Chain All x cap Slot)) as Bounds.
  split; [intros i I; change (stack s + 8 <= x+i < stack base + 8); lia|].
  assert (Links : forall q, In q ls -> linked_frame s (saved_origin s) q (word_at s (q+8))).
  { pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. destruct ls as [|p ls]; [intros q Q; contradiction|].
    destruct Prefix as [Eq [NZ Rest]]. change (top entry = p) in Eq. rewrite <- HeadEq in Eq. subst p.
    assert (Head : linked_frame s (saved_origin s) (top s) (word_at s (top s+8))).
    { unfold saved_origin. destruct (top s =? 0) eqn:Zero.
      - apply Z.eqb_eq in Zero. contradiction.
      - now apply current. }
    intros q [<-|Q]; [exact Head|]. eapply older; eassumption. }
  destruct Slot as (k & fr & pd & p & pl & rc & n & ptr & d & At & Pos & Lower & Context & Class & Need & Skip & Read & AtSlot & -> & _).
  assert (Member : nth_error (map fst cs) k = Some fr) by now rewrite nth_error_map,At.
  destruct (suspended_word w md rt c cs entry s ls (saved_origin s) Valid Plain Reads Ready Map Chain Callers
    ltac:(fold base; lia) Links k fr n Member Class Need) as (q & Index & Root).
  rewrite Pos in Index. injection Index as <-.
  destruct Root as (pl' & rc' & o & which & i & parent & off & Fn & Plan & Ctx & Link & Kind & Symbol &
    Base & Home & Eq & Range & Access & _).
  rewrite Lower in Plan. injection Plan as <-. rewrite Context in Ctx. injection Ctx as <-.
  change (pm_lower (function_placement (Abi.module_symbols md) (lf_fn fr)) n = HSlot d) in AtSlot.
  rewrite AtSlot in Home. injection Home as <-.
  destruct (proj1 (initial_origins _ _ _ Ready) _ Fn which ltac:(simpl in Kind |- *; tauto)) as (addr & info & Entry & Counts).
  destruct (linked_origins _ _ Honest _ _ _ _ Entry) as [Addr _]. rewrite Symbol in Addr. injection Addr as <-.
  assert (Listed : listed w o info) by (eexists; exact Entry).
  destruct (proj1 (proj2 (initial_origins _ _ _ Ready)) _ _ Listed) as [Nonzero Value].
  rewrite <- Value in Listed. specialize (Counts _ Lower). rewrite <- Value in Counts.
  destruct (SelectCold.slot_counts _ _ _ _ _ (metadata_at _ _ _ _ _ _ _ _ Heap) Listed
    (loaded_index _ _ _ _ _ Counts Range)) as [Same Ordinary].
  rewrite <- Same in Listed. replace (p + cx_base (rc_cx rc) - d) with (p+16+8*i) by (unfold frame_link,at_slot in *; lia).
  split; [exact Access|]. exists p,o,i. split; [eapply nth_error_In; exact Pos|].
  exact (conj Link (conj Nonzero (conj Listed (or_introl (conj Ordinary eq_refl))))).
Qed.
