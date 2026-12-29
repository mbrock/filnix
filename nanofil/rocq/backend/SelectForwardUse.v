(** The raw instruction reads a check result, but the processor uses
    the pointer that supplied it. If a path will read that pointer
    again before replacing it, the allocator must still keep it. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Semantics Validate Walk Dominance Invariant Single.
From Backend Require Import Plan Regs Fuse EmitInst LocatedAllocation LocatedLive LocatedNeed LocatedFuse SelectLayout SelectWindows SelectAccessSource.
Import ListNotations.

Fixpoint reads_before p xs j later := match xs with
  | [] => existsb (name_eqb p) (jump_uses j) || later
  | i::rest => existsb (name_eqb p) (inst_uses i) ||
      (negb (existsb (name_eqb p) (map fst (inst_temp_defs i))) && reads_before p rest j later)
  end.

Lemma local_use f b p xs j later D : ready f D (Exec b xs j) ->
  reads_before p (filter unlocated xs) j later = true ->
  (later = true -> ready f (fun _ => True) (Exec b [] j) -> needed f (Exec b [] j) p) -> needed f (Exec b xs j) p.
Proof.
  revert D. induction xs as [|i xs IH]; intros D Ready Use NextUse.
  - apply orb_true_iff in Use as [Use|Use].
    + apply operand. apply existsb_exists in Use as (n & In & Eq). apply name_eqb_true in Eq. now subst.
    + apply NextUse; [exact Use|]. inversion Ready; subst. eapply exec_ready; eauto. split; auto.
  - assert (Step : existsb (name_eqb p) (inst_uses i) ||
        (negb (existsb (name_eqb p) (map fst (inst_temp_defs i))) && reads_before p (filter unlocated xs) j later) = true).
    { destruct i; exact Use. }
    apply orb_true_iff in Step as [Now|Later].
    + apply operand. apply existsb_exists in Now as (n & In & Eq). apply name_eqb_true in Eq. now subst.
    + apply andb_true_iff in Later as [Kept Read].
      eapply carry; [exact Ready|apply instr| |].
      * apply (IH (fun _ => True)); [|exact Read|exact NextUse]. inversion Ready as [| |blk k ins Found Reach Suffix Bound Scope]; subst.
        destruct (skipn_cons _ _ _ _ _ Suffix) as (_ & Tail & Next).
        eapply exec_ready with (k:=S k); [exact Found|exact Reach|exact Tail|exact Next|split; auto].
      * intro Def. apply negb_true_iff in Kept. apply Bool.diff_false_true, eq_trans with
          (existsb (name_eqb p) (map fst (inst_temp_defs i))); [symmetry; assumption|].
        apply existsb_exists. exists p. split; [assumption|now apply name_eqb_true].
Qed.

(** Each incoming edge can read a different [[phi]] operand. We test
    the edge before skipping a block that we have already searched.
    Each block adds at most two edges to the work list. *)
Definition outgoing (l : name) j := map (fun t => (l,edge_label t)) (jump_targets j).

Definition phi_reads pred p ph := match ph with Phi _ _ pairs =>
  match lookup pred pairs with Some (Tmp n) => name_eqb p n | _ => false end end.

Fixpoint search_edges f dom p fuel seen todo := match fuel,todo with
  | S n,(pred,l)::rest =>
      match find_block l (fn_blocks f) with
      | None => search_edges f dom p n seen rest
      | Some b => existsb (phi_reads pred p) (b_phis b) ||
          (if is_reachable dom l && negb (existsb (name_eqb l) seen) &&
              negb (existsb (name_eqb p) (map phi_name (b_phis b))) then
             let xs := filter unlocated (b_insts b) in let j := b_jump b in
             reads_before p xs j false || search_edges f dom p n (l::seen)
               (if reads_before p xs j true then outgoing l j ++ rest else rest)
           else search_edges f dom p n seen rest)
      end
  | _,_ => false end.

Lemma on_edge f l j p D t : ready f D (Exec l [] j) -> In t (outgoing l j) ->
  needed f (Enter (snd t) (Some (fst t))) p -> needed f (Exec l [] j) p.
Proof.
  intros R H. apply in_map_iff in H as (dst & <- & Edge). intro N.
  eapply carry; [exact R|exact (branch _ _ _ _ Edge)|exact N|easy].
Qed.

(** The allocator cannot overwrite the pointer if a later block
    still reads it. We trace the path back from that read and check
    that no instruction along the way replaces the pointer. *)
Lemma search_sound f p fuel seen todo (goal : Prop) : search_edges f (fn_doms f) p fuel seen todo = true ->
  (forall t, In t todo -> needed f (Enter (snd t) (Some (fst t))) p -> goal) -> goal.
Proof.
  revert seen todo. induction fuel as [|n IH]; intros seen [|[pred l] rest] Use Back; try discriminate.
  assert (Tail : forall t, In t rest -> needed f (Enter (snd t) (Some (fst t))) p -> goal)
    by (intros t I; apply (Back t (or_intror I))).
  cbn [search_edges] in Use. destruct (find_block l (fn_blocks f)) as [b|] eqn:Found; [|exact (IH _ _ Use Tail)].
  specialize (Back (pred,l) (or_introl eq_refl)). cbn [fst snd] in Back.
  apply orb_true_iff in Use as [Phi|Use].
  - apply existsb_exists in Phi as ([d k pairs] & InPhi & Test). cbn [phi_reads] in Test.
    destruct (lookup pred pairs) as [[x| |]|] eqn:Arg; try discriminate. apply name_eqb_true in Test. subst x.
    apply Back. eapply LocatedNeed.source; eauto.
  - destruct (_ && _)%bool eqn:Open in Use; [|exact (IH _ _ Use Tail)].
    apply andb_true_iff in Open as [Both Keep]. apply andb_true_iff in Both as [Reach _].
    pose proof (proj2 (find_block_in _ _ _ Found)) as Label. subst l.
    assert (Start : ready f (fun _ => True) (Exec (b_label b) (b_insts b) (b_jump b))).
    { eapply exec_ready with (k:=0%nat); [exact Found|exact Reach|reflexivity|lia|split; auto]. }
    assert (Here : needed f (Exec (b_label b) (b_insts b) (b_jump b)) p -> goal).
    { intro Need. apply Back. eapply carry with (D:=fun _ => True).
      - constructor; [exact Reach|split; auto|unfold incoming; auto].
      - apply header; exact Found.
      - exact Need.
      - intro Def. apply negb_true_iff in Keep. apply Bool.diff_false_true, eq_trans with
          (existsb (name_eqb p) (map phi_name (b_phis b))); [symmetry; assumption|].
        apply existsb_exists. exists p. split; [assumption|now apply name_eqb_true]. }
    apply orb_true_iff in Use as [Local|More].
    + apply Here. eapply local_use; [exact Start|exact Local|discriminate].
    + eapply IH; [exact More|]. destruct (reads_before _ _ _ _) eqn:Pass; [|exact Tail].
      intros t Member Need. apply in_app_or in Member as [Edge|Old]; [|exact (Tail _ Old Need)].
      apply Here. eapply local_use; [exact Start|exact Pass|]. intros _ R. exact (on_edge _ _ _ _ _ _ R Edge Need).
Qed.

Definition path_use f b p xs j := reads_before p xs j false ||
  (reads_before p xs j true && search_edges f (fn_doms f) p (2 * S (length (fn_blocks f))) [] (outgoing b j)).

Lemma block_use f b p xs j D : ready f D (Exec b xs j) ->
  path_use f b p (filter unlocated xs) j = true -> needed f (Exec b xs j) p.
Proof.
  intros R Use. apply orb_true_iff in Use as [Local|Later].
  - eapply local_use; [exact R|exact Local|discriminate].
  - apply andb_true_iff in Later as [Pass Search]. eapply local_use; [exact R|exact Pass|].
    intros _ End. eapply search_sound; [exact Search|intro t; exact (on_edge _ _ _ _ _ t End)].
Qed.

(** The allocator counts selected instructions, while the IR also
    records source locations. Counting the original instructions in
    each preceding group gives the same suffix on both sides. *)
Definition forward_suffix b eb off :=
  skipn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b)).

Lemma forward_tail pl b eb off pre g post : aligned pl b eb (pre ++ g :: post) ->
  flat_map chosen pre = firstn off (eb_insts eb) ->
  forward_suffix b eb off = filter unlocated (source g ++ flat_map source post ++ residual b (pre ++ g :: post)).
Proof.
  intros (_ & _ & Body & _ & _ & _ & Groups) Prefix. apply Forall_app in Groups as [Earlier _].
  unfold forward_suffix. rewrite <- Prefix,(preceding_length _ Earlier),Body,flat_map_app,<- app_assoc,
    filter_app,skipn_app,skipn_all,Nat.sub_diag. cbn [skipn app flat_map]. now rewrite <- app_assoc.
Qed.

Lemma forward_group xs idx ac : selected_chunk (prepared_insts xs) (EPlain idx (PInst (FReused ac))) ->
  exists lead i trail, xs = lead ++ i::trail /\ prepared_insts lead = [] /\ prepared_insts trail = [] /\
    unlocated i = true /\ filter unlocated xs = [i].
Proof.
  intro Chunk. pose proof (selected_length _ _ Chunk) as Len. rewrite <- source_length in Len.
  change (length (filter unlocated xs) = 1%nat) in Len.
  destruct (split_locations xs) as (lead & tail & -> & Empty & Head).
  assert (Skip : filter unlocated lead = []).
  { apply length_zero_iff_nil. now rewrite source_length,Empty. }
  rewrite filter_app,Skip in Len. destruct tail as [|i tail]; [discriminate|].
  assert (Real : unlocated i = true) by (destruct i; try contradiction; reflexivity).
  cbn [filter] in Len. rewrite Real in Len. injection Len as Zero.
  exists lead,i,tail. split; [reflexivity|]. split; [assumption|]. split.
  - apply length_zero_iff_nil. now rewrite <- source_length.
  - split; [exact Real|]. apply length_zero_iff_nil in Zero. rewrite filter_app,Skip. cbn [filter]. now rewrite Real,Zero.
Qed.

(** The allocator remembers the pointer, but drops the name of the
    earlier [[check]]. We recover that name from the raw instruction
    that the allocator selected. *)
Lemma reused_raw xs idx ac p : selected_chunk xs (EPlain idx (PInst (FReused ac))) ->
  access_place ac = AtValue p -> exists q raw, xs = [raw] /\ proven_access Heap raw q (AtValue p) = Some ac.
Proof.
  intros Pick Place. inversion Pick as [ys i pi Plan|ys zs reads i pi qi e First Second FlightOK]; subst.
  - destruct Plan as (fi & sy & payload & reads & F & L).
    assert (Fi : fi = FReused ac).
    { unfold Abi.lower_inst in L. repeat match type of L with
      | (match ?v with _ => _ end) = _ => destruct v
      end; try discriminate; injection L as <-; reflexivity. }
    subst fi. inversion F as [single pr src rest fi take Step]; subst.
    unfold fused_step in Step. match type of Step with
    | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] end.
    + destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) eqn:Access in Step; [|discriminate].
      injection Step as <- <-. pose proof (proven_place _ _ _ _ Access) as Same. rewrite Place in Same.
      injection Same as <-. exists q,src. now split.
    + unfold fused_inst in Step. repeat match type of Step with
      | (if not_emitted ?v then _ else _) = _ => destruct (not_emitted v)
      | (match proven_access ?s ?j ?q ?v with _ => _ end) = _ => destruct (proven_access s j q v)
      | (match ?v with _ => _ end) = _ => destruct v
      end; discriminate.
  - unfold try_fuse_flight in FlightOK. repeat match type of FlightOK with
    | (match ?v with _ => _ end) = _ => destruct v end; discriminate.
Qed.

(** Preparation can change a check, but leaves its later uses alone.
    A raw operation therefore names the same proof before and after
    preparation. *)
Lemma original_reuse xs idx ac p : selected_chunk (prepared_insts xs) (EPlain idx (PInst (FReused ac))) ->
  access_place ac = AtValue p -> exists lead i trail q,
    xs = lead ++ i::trail /\ prepared_insts lead = [] /\ prepared_insts trail = [] /\
    filter unlocated xs = [i] /\ proven_access Heap i q (AtValue p) = Some ac.
Proof.
  intros Pick Place. destruct (forward_group _ _ _ Pick) as (lead & i & trail & -> & L & T & Real & Only).
  destruct (reused_raw _ _ _ _ Pick Place) as (q & raw & Eq & Proof).
  exists lead,i,trail,q. repeat split; try assumption.
  unfold prepared_insts in Eq,L,T. rewrite flat_map_app,L in Eq. cbn [flat_map app] in Eq. rewrite T,app_nil_r in Eq.
  destruct i; try discriminate; injection Eq as <-; try exact Proof.
  match goal with k : class |- _ => destruct k end; try exact Proof.
  unfold prepared_check in Proof. repeat match type of Proof with
    | context [match ?x with _ => _ end] => destruct x
    end; exact Proof || discriminate.
Qed.
