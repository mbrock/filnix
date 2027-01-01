(** A getter reads the name in a pointer copy. Inserting checks can
    replace other instructions by several new ones, but it cannot
    introduce such a copy. The predicate on names is arbitrary. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Transport.
From Backend Require Import Pizlonate TermCfg GetterChecks Amd64Compiled.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma mapped {X Y} (P : X -> Prop) (Q : Y -> Prop) f xs ys :
  (forall x y, P x -> f x = Some y -> Q y) -> Forall P xs -> map_option f xs = Some ys -> Forall Q ys.
Proof.
  intros Step All. revert ys. induction All as [|x xs H A IH]; intros ys E; cbn [map_option] in E.
  - injection E as <-. constructor.
  - destruct (f x) eqn:F; [|discriminate]. destruct (map_option f xs); [|discriminate].
    injection E as <-. constructor; [eapply Step; eassumption|now apply IH].
Qed.

Lemma filtered {X} (P : X -> Prop) f xs : Forall P xs -> Forall P (filter f xs).
Proof. intro H. induction H; [constructor|]. cbn. destruct (f x); auto. Qed.

Lemma folded {X Y} (P : X -> Prop) (Q : Y -> Prop) f xs init :
  (forall st x, Q st -> P x -> Q (f st x)) -> Forall P xs -> Q init -> Q (fold_left f xs init).
Proof. intros Step All. revert init. induction All; cbn; auto. Qed.

Definition in_block (P : term -> Prop) b := match b with
  | TApp _ [_;_;TList xs;_] => Forall P xs | _ => True end.
Definition entry (N P : term -> Prop) t := match t with
  | TApp f [n;_;_;_;TList bs] => String.eqb f "func" = true -> N n /\ Forall (in_block P) bs
  | TApp f [n;_;_;_] => String.eqb f "data" = true -> N n
  | TApp f [n;_;_] => String.eqb f "alias" = true -> N n
  | _ => True end.
Definition source N P t := match t with TApp _ [TList xs] => Forall (entry N P) xs | _ => True end.

Section Names.
Variable N : term -> Prop.
Definition original i := forall d n, dinst i = Some (Let d P Copy [Global n]) -> N n.
Definition result md := Forall (fun p => N (fst p) /\ Forall N (snd p)) (map symbols md).

Lemma inserted i access q : checked_access i = Some access -> Forall original (access q).
Proof.
  unfold checked_access. intro H. repeat match type of H with
  | (match ?v with _ => _ end) = _ => destruct v; try discriminate
  end; injection H as <-.
  all: repeat match goal with
  | |- context [if ?b then _ else _] => destruct b
  | |- Forall _ _ => constructor
  end; unfold original; intros d n E; cbn [check_sized check_inst raw_load raw_load_pointer raw_store
    raw_store_pointer check_local_inst dinst] in E;
    change (dclass (TAtom "a")) with (Some A) in E;
    change (dclass (TAtom "f")) with (Some F) in E;
    cbn [map_option dvalue tmp] in E;
    repeat match type of E with context [dvalue ?x] => destruct (dvalue x) end;
    repeat match type of E with (match ?v with _ => _ end) = _ => destruct v end; discriminate.
Qed.

Lemma flight i j : flight_inst i = Some j -> original j.
Proof.
  unfold flight_inst. intro H. repeat match type of H with
  | (match ?v with _ => _ end) = _ => destruct v; try discriminate
  end; injection H as <-; intros d n E; cbn [dinst] in E;
    repeat match type of E with (match ?v with _ => _ end) = _ => destruct v end; discriminate.
Qed.

Lemma inserted_list ns fuel xs n : Forall original xs ->
  Forall original (rev' (snd (fold_left (inst_step ns fuel) xs (n,[])))).
Proof.
  intro All. unfold rev'. rewrite <- rev_alt. apply Forall_rev.
  refine (folded _ (fun st => Forall original (snd st)) (inst_step ns fuel) _ (n,[]) _ All (Forall_nil _)).
  intros [k acc] i Good I. cbn [inst_step snd] in *.
  destruct (checked_access i) eqn:C.
  - destruct (fresh fuel ns k). cbn [snd]. rewrite rev_append_rev,Forall_app.
    split; [apply Forall_rev; now apply (inserted i)|exact Good].
  - destruct (flight_inst i) eqn:F; constructor; auto. now apply (flight i).
Qed.

Definition block_ok b := Forall N (reads b).
Lemma block_decode l ph xs j b : Forall original xs -> dblock (TApp "block" [l;ph;TList xs;j]) = Some b -> block_ok b.
Proof.
  intros All E. destruct ph; try discriminate. cbn [dblock] in E.
  destruct (map_option dphi _); [|discriminate]. destruct (map_option dinst xs) eqn:D; [|discriminate].
  destruct (djump j); [|discriminate]. injection E as <-. unfold block_ok,reads. cbn [b_insts].
  apply Forall_flat_map. refine (mapped _ _ _ _ _ _ All D).
  intros i t H T. unfold copy. repeat match goal with
  | |- Forall _ (match ?v with _ => _ end) => destruct v; try constructor
  end; [eapply H; exact T|constructor].
Qed.

Lemma blocks filc drop ns fuel idx xs : forall i n ys bs, Forall (in_block original) xs ->
  pizlonated_blocks filc drop ns fuel idx i n xs = Some ys -> map_option dblock ys = Some bs -> Forall block_ok bs.
Proof.
  induction xs as [|x xs IH]; intros i n ys bs All Run D.
  - injection Run as <-. injection D as <-. constructor.
  - inversion All as [|? ? H A]; subst. destruct x as [| |f [|l [|ph [|[| | |ins] [|j [|]]]]]|]; try discriminate.
  cbn [pizlonated_blocks] in Run. destruct (String.eqb f "block"); [|discriminate].
  cbn [in_block] in H. set (kept := if drop then filter (fun x => negb (is_loc x)) ins else ins) in *.
  assert (K : Forall original kept) by (unfold kept; destruct drop; auto using filtered).
  pose proof (inserted_list ns fuel kept n K) as G.
  destruct (fold_left _ kept _) as [m out] eqn:F. cbn [snd] in G.
  destruct filc; destruct (polled_jump _ _ _) eqn:J; try discriminate;
    destruct (pizlonated_blocks _ _ _ _ _ _ _ _) eqn:R; try discriminate; injection Run as <-;
    cbn [map_option] in D; destruct (dblock _) eqn:B; try discriminate;
    destruct (map_option dblock _) eqn:M; try discriminate; injection D as <-; constructor;
    [exact (block_decode _ _ _ _ _ G B)|eapply IH; eassumption|exact (block_decode _ _ _ _ _ K B)|eapply IH; eassumption].
Qed.

Definition decoded (o : option item) := match o with
  | Some it => N (fst (symbols it)) /\ Forall N (snd (symbols it)) | None => True end.

Lemma one filc drop t u o : entry N original t -> pizlonated_item filc drop t = Some u ->
  ditem u = Some o -> decoded o.
Proof.
  intros H Run D. destruct t as [| |f args|]; try discriminate. cbn [pizlonated_item] in Run.
  destruct (String.eqb f "func") eqn:F.
  - destruct args as [|n [|lk [|r [|ps [|[| | |bs] [|]]]]]]; try discriminate.
    destruct (H F) as [Name Body]. cbn [pizlonated_func] in Run.
    destruct (label_index _ _ _); [|discriminate]. destruct (pizlonated_blocks _ _ _ _ _ _ _ _) eqn:R; [|discriminate].
    injection Run as <-. cbn [ditem] in D. destruct (dfunc _ _ _ _ _) eqn:G; injection D as <-; [|split; auto].
    unfold dfunc in G. destruct (dret r); [|discriminate]. destruct (dlist ps); [|discriminate].
    destruct (map_option dparam _); [|discriminate]. cbn [dlist] in G.
    destruct (map_option dblock _) eqn:B; [|discriminate]. injection G as <-.
    split; [exact Name|]. cbn [symbols body snd fn_blocks]. apply Forall_flat_map. eapply blocks; eassumption.
  - destruct (String.eqb f "data") eqn:Data.
    + apply String.eqb_eq in Data. subst f. destruct args as [|n [|lk [|a [|xs [|]]]]]; try discriminate.
      injection Run as <-. destruct a,xs; try discriminate. cbn [ditem] in D.
      destruct (dlinkage _); [|discriminate]. destruct (map_option ddata_item _); [|discriminate].
      injection D as <-. split; [exact (H eq_refl)|constructor].
    + destruct (String.eqb f "alias") eqn:Alias; [|discriminate]. apply String.eqb_eq in Alias. subst f.
      destruct args as [|n [|lk [|a [|]]]]; try discriminate. injection Run as <-. injection D as <-.
      split; [exact (H eq_refl)|constructor].
Qed.

Theorem checked mode src md : source N original src -> checked_final mode src = Some md -> result md.
Proof.
  intros H E. unfold checked_final,pizlonate_module in E.
  destruct src as [| |f [|[| | |xs] [|]]|]; try discriminate. destruct (String.eqb f "module"); [|discriminate].
  set (filc := module_filc xs) in *. set (drop := negb (module_checked xs)) in *.
  destruct (map_option (pizlonated_item _ _) _) eqn:P; [|discriminate]. cbn [option_map decode_module] in E.
  destruct (map_option ditem _) eqn:D; [|discriminate]. injection E as <-.
  unfold result. rewrite checks,Forall_map,Forall_flat_map.
  assert (All : Forall decoded l0).
  { refine (mapped (fun u => exists t, entry N original t /\ pizlonated_item filc drop t = Some u) _ _ _ _ _ _ D).
    - intros u o (t & T & R) O. eapply one; eassumption.
    - refine (mapped _ _ _ _ _ _ (filtered _ _ _ H) P). intros t u T R. now exists t. }
  clear D. induction All as [|[it|] xs' O A IH]; constructor; auto.
Qed.

Lemma member md it : result md -> In it md -> N (fst (symbols it)) /\ Forall N (snd (symbols it)).
Proof. intros H I. apply (proj1 (Forall_forall _ _) H). now apply in_map. Qed.

Lemma copied md f b d n : result md -> In (IFunc f) md -> In b (fn_blocks f) ->
  In (Let d P Copy [Global n]) (b_insts b) -> N n.
Proof.
  intros H F B I. apply (proj1 (Forall_forall _ _) (proj2 (member _ _ H F))).
  cbn [symbols body snd]. apply in_flat_map. exists b. split; [exact B|].
  apply in_flat_map. eexists. split; [exact I|now left].
Qed.
End Names.
