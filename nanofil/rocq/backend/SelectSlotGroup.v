(** The private entry spills two stack words before the prologue
    clears roots. It moves the other arguments afterwards. Each group
    fills the roots assigned to its pointers and leaves the rest alone. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64AuditDecode SelectRep SelectInstall SelectImageBank
  SelectSlotInputs SelectSlotMoves.
From Backend Require SelectPacket SelectMixedWire.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition active mode w l := match mode,private_reg w l with
  | Some true,None | None,Some _ => false | _,_ => true end.

Local Lemma lines rc mode ws ls acc : group rc mode ws ls acc =
  rev acc ++ flat_map (fun wl => one rc mode (fst wl) (snd wl)) (combine ws ls).
Proof.
  revert ls acc. induction ws as [|w ws IH]; intros [|l ls] acc;
    try (destruct mode; cbn [group rtyped_incoming_acc rpublic_incoming_acc combine flat_map];
      unfold rev'; rewrite <- rev_alt,app_nil_r; reflexivity).
  replace (group rc mode (w::ws) (l::ls) acc) with
    (group rc mode ws ls (rev_append (one rc mode w l) acc)) by (destruct mode as [[|]|]; reflexivity).
  rewrite IH,rev_append_rev,rev_app_distr,rev_involutive,<- app_assoc. reflexivity.
Qed.

Section Run.
Context (md : Syntax.module) (f : func) (rc : rctx) (names : list string).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.

Local Lemma place n src im out :
  compute rc f names im (slot_store (rc_cx rc) src (KLower (KTmp n))) = Some out ->
  exists off r, slot (rc_cx rc) (KLower (KTmp n)) = Some off /\
    sized_register S64 (reg src) = Some r /\ out = put_slot im off (source_reg im r).
Proof.
  unfold slot_store,with_slot. destruct (slot _ _) as [off|]; [|discriminate].
  cbn [compute]. destruct (transfer _ _ _ _ _) as [mid|] eqn:T; [|discriminate].
  intro E. injection E as <-. destruct (store _ _ _ _ _ _ _ T) as (r & R & Eq). now exists off,r.
Qed.

Local Lemma through_stack i im out n :
  compute rc f names im (rincoming_word rc (LocStack i) (lower n)) = Some out ->
  exists off, slot (rc_cx rc) (KLower (KTmp n)) = Some off /\
    out = put_slot (put_reg im RAX (OldSlot (-(16+8*i)))) off (OldSlot (-(16+8*i))).
Proof.
  cbn [lower rincoming_word class_half compute]. unfold sixteen,eight.
  assert (Step : forall mid, transfer rc f names im (ins "mov" "q" [mem (16+8*i) "rbp";reg "rax"]) = Some mid ->
    mid = put_reg im RAX (OldSlot (-(16+8*i)))).
  { intros mid T. lazy -[fits_signed Z.add Z.mul move] in T. destruct (fits_signed _ _); [|discriminate].
    cbn [move read_source] in T. destruct (stack_arg _ _); [now injection T|discriminate]. }
  destruct (transfer _ _ _ _ _) as [mid|]; [|discriminate]. rewrite (Step mid eq_refl).
  intro Run. destruct (place n "rax" _ _ Run) as (off & r & S & E & ->).
  change (Some RAX = Some r) in E. injection E as <-. now exists off.
Qed.

Local Lemma bound mode n l xs im out : In (lower n,l) (packet f) ->
  live mode ((lower n,l)::xs) (registers im) -> active mode (lower n) l = true ->
  compute rc f names im (one rc mode (lower n) l) = Some out ->
  live mode xs (registers out) /\ exists off x, slot (rc_cx rc) (KLower (KTmp n)) = Some off /\
    from_location l = Some x /\ slots out = slots (put_slot im off x).
Proof.
  intros I Live. pose proof (tail_live _ _ _ _ _ Live) as Tail.
  pose proof (lane _ _ _ I) as Kind. unfold active,one.
  destruct l as [s|x|i].
  - destruct Kind as [_ [q Q]]. destruct mode as [[|]|]; try discriminate;
      intros _ Run; destruct (place n (reg64 s) im out Run) as (off & r & S & R & ->).
    all: split; [exact Tail|exists off,(source_reg im r); split; [exact S|]; split; [|reflexivity]].
    all: destruct Q as [E|[E|[E|[E|[]]]]]; injection E as A B; subst s q;
      cbv in R; injection R as <-; unfold source_reg;
      rewrite Live by (left; unfold public; auto); reflexivity.
  - destruct Kind as [Bad _]. discriminate.
  - destruct (private_reg _ _) as [s|] eqn:R,mode as [[|]|]; try discriminate; intros _ Run.
    { destruct (place n (reg64 s) im out Run) as (off & r & S & D & ->).
      split; [exact Tail|]. exists off,(source_reg im r). split; [exact S|]. split; [|reflexivity].
      cbn [private_reg lower class_half word_class] in R.
      destruct (Z.eqb_spec i 0) as [->|N]; [|destruct (Z.eqb_spec i 1) as [->|N']; [|discriminate]];
        injection R as <-; cbv in D; injection D as <-; unfold source_reg;
        rewrite Live by (right; split; [reflexivity|exists (lower n); split; [discriminate|cbn [In]; auto]]); reflexivity. }
    all: destruct (through_stack i im out n Run) as (off & S & ->); split.
    all: try (exists off,(OldSlot (-(16+8*i))); now split).
    all: intros r [P|[E _]]; try discriminate; destruct P as [->|[->|[->| ->]]]; apply Tail; left; unfold public; auto.
Qed.

(** Follow one root through a whole group. Either the group leaves
    it alone or a pointer argument supplies its new contents. If the
    group owns an argument for that root, it must perform the store. *)
Context (d : Z).
Hypothesis Apart : forall n, slot (rc_cx rc) (KTmp n) <> Some d.

Definition hit mode xs := exists n l, In (lower n,l) xs /\ active mode (lower n) l = true /\
  slot (rc_cx rc) (KLower (KTmp n)) = Some d.
Definition filled im := In d (skipped rc f) /\ supplied f (slots im d).

Local Lemma single mode w l xs im out : In (w,l) (packet f) -> ~ In l (map snd xs) ->
  live mode ((w,l)::xs) (registers im) -> compute rc f names im (one rc mode w l) = Some out ->
  live mode xs (registers out) /\ (filled out \/ (slots out d = slots im d /\ ~ hit mode [(w,l)])).
Proof.
  intros I Fresh Live Run. pose proof (tail_live _ _ _ _ _ Live) as Tail.
  assert (Shape : (exists k n, w = Wf k (SrcSlot (KTmp n))) \/ exists n, w = lower n).
  { apply in_combine_l in I. apply in_flat_map in I as ([k n] & _ & E).
    destruct k; cbn [fst snd In] in E; repeat destruct E as [<-|E]; try contradiction;
      first [left; do 2 eexists; reflexivity|right; exists n; reflexivity]. }
  destruct Shape as [(k & n & ->)|[n ->]].
  - destruct (payload rc f names d mode xs n (Apart n) k l im out Fresh Tail Run) as [H E].
    split; [exact H|right; split; [exact E|]]. intros (a & b & [Bad|[]] & _). discriminate.
  - destruct (active mode (lower n) l) eqn:A.
    + destruct (bound _ _ _ _ _ _ I Live A Run) as (H & off & x & S & X & Eq). split; [exact H|].
      destruct (Z.eqb_spec d off) as [<-|N].
      * left. split; [apply skip; now exists n,l|]. rewrite Eq. cbn [slots put_slot]. rewrite Z.eqb_refl.
        exact (delivered _ _ _ _ _ V M I X).
      * right. split; [rewrite Eq; cbn [slots put_slot]; now rewrite (proj2 (Z.eqb_neq _ _) N)|].
        intros (m & b & [E|[]] & _ & D). unfold lower in E. injection E as E1 E2. congruence.
    + assert (Empty : one rc mode (lower n) l = []) by
        (unfold active in A; unfold one; destruct (private_reg _ _),mode as [[|]|]; reflexivity || discriminate).
      rewrite Empty in Run. injection Run as <-. split; [exact Tail|right; split; [reflexivity|]].
      intros (m & b & [E|[]] & B & _). injection E as E1 E2. unfold lower in *. congruence.
Qed.

Lemma execute mode im out : live mode (packet f) (registers im) ->
  compute rc f names im (group rc mode (fast_params (fn_params f)) (inputs f) []) = Some out ->
  (forall r, public r -> registers out r = expected r) /\
  (filled out \/ (slots out d = slots im d /\ ~ hit mode (packet f))).
Proof.
  rewrite lines. cbn [app rev]. fold (packet f).
  assert (D : NoDup (map snd (packet f))).
  { unfold packet. pose proof (proj1 (layout f)) as U. revert U. generalize (inputs f).
    induction (fast_params (fn_params f)) as [|a ws IH]; intros [|l ls] U; constructor.
    - intro I. apply in_map_iff in I as ([a' b] & E & J). cbn in E. subst b. inversion U. now apply in_combine_r in J.
    - apply IH. now inversion U. }
  pose proof (incl_refl (packet f)) as Sub. revert D Sub im. generalize (packet f) at 1 2 4 5 6.
  induction l as [|[w l] xs IH]; intros D Sub im Live Run.
  - injection Run as <-. split; [intros; apply Live; now left|right; split; [reflexivity|]].
    intros (n & l & Bad & _). contradiction.
  - inversion D as [|? ? Fresh Rest]; subst. cbn [flat_map fst snd] in Run. rewrite append in Run.
    destruct (compute _ _ _ _ _) as [mid|] eqn:T; [|discriminate].
    destruct (single _ _ _ _ _ _ (Sub _ (or_introl eq_refl)) Fresh Live T) as [Next A].
    destruct (IH Rest (fun x X => Sub x (or_intror X)) mid Next Run) as [Bank B]. split; [exact Bank|].
    destruct B as [Good|[E Miss]]; [now left|]. destruct A as [Good|[F No]].
    + left. unfold filled. now rewrite E.
    + right. split; [congruence|]. intros (n & b & [Eq|I] & H).
      * apply No. exists n,b. split; [now left|exact H].
      * apply Miss. now exists n,b.
Qed.
End Run.
