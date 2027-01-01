(** A C function that calls [setjmp] may return, and later something may
    still hold the address of its buffer. A jump to that buffer must not
    continue the function, because its stack frame is gone. The model of C
    and the real runtime prevent this in different ways. The model keeps a
    table for each active function and throws the table away at the return.
    The runtime keeps no table. It finds a buffer by walking the linked list
    of stack frames, so a buffer disappears when its frame leaves the list.

    We compare the two records. Each entry of a table should have exactly one
    registered buffer, with the same identity, frame, hidden cell and place to
    continue, and no other buffer should be registered. We prove that this
    match survives a call, a return, a first or repeated [setjmp] and a jump.

    The contract of the runtime does not say what a return does to the
    buffers, because a return is compiled code and not a call of the runtime.
    The return therefore needs one more promise, [chain_law]. It says that the
    runtime finds its buffers through the list of frames. *)
From Stdlib Require Import List String ZArith Bool Lia Sorting.Sorted.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics Jumps.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine SetjmpContract.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Frames and their sites

    The model names a [setjmp] by the variable that receives its result. The
    machine names it by a hidden cell of the frame and by the address after
    the call. A [place] connects the two for one active function. *)
Record place := Place {
  at_frame : Z;            (** the address of the frame record *)
  low : Z;                 (** the stack pointer while the body runs *)
  upper : Z;               (** the end of the frame record with its roots *)
  cell : name -> Z;        (** the hidden cell of each [setjmp] *)
  resume_at : name -> Z;   (** the return address of each [setjmp] *)
  site : name -> Prop      (** the variables that name a [setjmp] *)
}.
Definition row := (table * place)%type.

(** Each hidden cell lies inside its own frame record and serves one call. *)
Definition well_formed p := low p <= at_frame p /\ at_frame p < upper p /\
  (forall d, site p d -> at_frame p < cell p d < upper p) /\
  (forall d e, site p d -> site p e -> cell p d = cell p e -> d = e).
Definition good_row (r : row) := well_formed (snd r) /\
  forall d h, In (d,h) (fst r) -> site (snd r) d /\ 0 < addr (token h).
(** The stack grows down. A younger frame ends before the stack of an older
    one begins. *)
Definition younger (q r : row) := upper (snd q) <= low (snd r).

(** ## The match between the tables and the registered buffers

    The list [rs] holds the active functions of one file with the newest
    first. Callers in other files may own buffers too, and [rest] collects
    them. They lie further up the stack. *)
Definition at_site thr p d z := th z = thr /\ owner z = at_frame p /\ slot z = cell p d /\
  pc z = resume_at p d /\ saved_regs z RSP = low p.
Definition paired thr p d h z := ident z = token h /\ at_site thr p d z.
Definition above z p := upper p <= saved_regs z RSP /\ upper p <= owner z /\ upper p <= slot z.
Record mirrors w thr (rest : destination -> Prop) (rs : list row) v : Prop := {
  ordered : StronglySorted younger rs;
  formed : Forall good_row rs;
  beyond : forall z r, rest z -> In r rs -> above z (snd r);
  foreign : forall z, rest z -> registered w v z;
  served : forall a p d h, In (a,p) rs -> In (d,h) a -> exists z, registered w v z /\ paired thr p d h z;
  known : forall z, registered w v z -> rest z \/ exists a p d h, In (a,p) rs /\ In (d,h) a /\ paired thr p d h z;
  one_address : forall y z, registered w v y -> registered w v z -> addr (ident y) = addr (ident z) -> y = z
}.

(** An entry has only one buffer, because a hidden cell names one buffer. *)
Theorem served_once w thr rest rs v a p d h : registry_law w -> mirrors w thr rest rs v ->
  In (a,p) rs -> In (d,h) a -> exists z, (registered w v z /\ paired thr p d h z) /\
    forall y, registered w v y /\ paired thr p d h y -> y = z.
Proof.
  intros L M R I. destruct (served _ _ _ _ _ M _ _ _ _ R I) as (z & Z & P). exists z. split; [auto|].
  intros y [Y Q]. apply (one_registered _ L v); [exact Y|exact Z|].
  destruct P as (_ & _ & _ & -> & _), Q as (_ & _ & _ & -> & _). reflexivity.
Qed.

Lemma frame_bounds r : good_row r -> low (snd r) <= at_frame (snd r) < upper (snd r).
Proof. intros [[A [B _]] _]. lia. Qed.
Lemma older_row r rs q : StronglySorted younger (r::rs) -> In q rs -> upper (snd r) <= low (snd q).
Proof. intros S I. apply StronglySorted_inv in S as [_ F]. exact (proj1 (Forall_forall _ _) F q I). Qed.

(** ## Calls and ordinary helpers

    A helper of the contract leaves the registry alone. Entering a function
    does too, and the new function starts with an empty table. *)
Theorem mirrors_quiet w thr rest rs v t : preserved w v t -> mirrors w thr rest rs v -> mirrors w thr rest rs t.
Proof.
  intros P [A B C D E F G]. constructor; try assumption.
  - intros z Z. apply P. auto.
  - intros a p d h R I. destruct (E _ _ _ _ R I) as (z & Z & Q). exists z. split; [now apply P|exact Q].
  - intros z Z. apply F. now apply P.
  - intros y z Y Z. apply G; now apply P.
Qed.
Theorem mirrors_enter w thr rest rs v t p : preserved w v t -> well_formed p ->
  (forall r, In r rs -> upper p <= low (snd r)) -> (forall z, rest z -> above z p) ->
  mirrors w thr rest rs v -> mirrors w thr rest (([],p)::rs) t.
Proof.
  intros P Ok Under Out M. apply (mirrors_quiet _ _ _ _ _ _ P) in M. destruct M as [A B C D E F G]. constructor.
  - constructor; [exact A|]. apply Forall_forall. intros r R. exact (Under r R).
  - constructor; [|exact B]. split; [exact Ok|intros d h []].
  - intros z r Z [<-|R]; [exact (Out z Z)|now apply C].
  - exact D.
  - intros a q d h [Eq|R] I; [injection Eq as <- <-; contradiction|eauto].
  - intros z Z. destruct (F z Z) as [O|(a & q & d & h & R & I)]; [now left|right]. exists a,q,d,h. split; [now right|exact I].
  - exact G.
Qed.

(** ## Returning from a frame

    The caller's buffers must stay and the buffers of the frame that ends
    must go. [departed] says so, and it names the frame by its address. Two
    active frames never have the same address, so the returning function
    loses its own buffers only. *)
Definition departed w v t p := forall z, registered w t z <-> registered w v z /\ owner z <> at_frame p.
Theorem mirrors_return w thr rest a p rs v t : departed w v t p ->
  mirrors w thr rest ((a,p)::rs) v -> mirrors w thr rest rs t.
Proof.
  intros Gone [A B C D E F G]. pose proof (Forall_inv B) as Head. pose proof (Forall_inv_tail B) as Tail.
  assert (Far : forall q, In q rs -> at_frame (snd q) <> at_frame p).
  { intros q Q. pose proof (older_row _ _ _ A Q) as U. pose proof (frame_bounds _ Head) as H. cbn [snd] in U,H.
    pose proof (frame_bounds _ (proj1 (Forall_forall _ _) Tail q Q)). lia. }
  constructor.
  - now apply StronglySorted_inv in A.
  - exact Tail.
  - intros z r Z R. apply C; [exact Z|now right].
  - intros z Z. apply Gone. split; [auto|]. pose proof (C z (a,p) Z (or_introl eq_refl)) as (_ & O & _).
    pose proof (frame_bounds _ Head). cbn [snd] in *. lia.
  - intros b q d h R I. destruct (E b q d h (or_intror R) I) as (z & Z & Q). exists z. split; [|exact Q].
    apply Gone. split; [exact Z|]. destruct Q as (_ & _ & -> & _). exact (Far _ R).
  - intros z Z. apply Gone in Z as [Z Ne]. destruct (F z Z) as [O|(b & q & d & h & [Eq|R] & I & Q)]; [now left| |].
    + injection Eq as <- <-. destruct Q as (_ & _ & O & _). contradiction.
    + right. now exists b,q,d,h.
  - intros y z Y Z. apply Gone in Y as [Y _], Z as [Z _]. now apply G.
Qed.
(** A function that never reached a [setjmp] has an empty table. Its return
    asks nothing new, as long as the registry stays the same. *)
Theorem mirrors_drop w thr rest p rs v t : preserved w v t ->
  mirrors w thr rest (([],p)::rs) v -> mirrors w thr rest rs t.
Proof.
  intros P M. refine (mirrors_return _ _ _ _ _ _ _ _ _ M). intro z. rewrite (P z). split; [intro Z; split; [exact Z|]|tauto].
  pose proof (Forall_inv (formed _ _ _ _ _ M)) as Head. apply frame_bounds in Head. cbn [snd] in Head.
  destruct (known _ _ _ _ _ M z Z) as [O|(a & q & d & h & [Eq|R] & I & Q)].
  - destruct (beyond _ _ _ _ _ M z _ O (or_introl eq_refl)) as (_ & U & _). cbn [snd] in U. lia.
  - injection Eq as <- <-. contradiction.
  - pose proof (older_row _ _ _ (ordered _ _ _ _ _ M) R) as U. cbn [snd] in U.
    pose proof (frame_bounds _ (proj1 (Forall_forall _ _) (formed _ _ _ _ _ M) _ (or_intror R))). cbn [snd] in *.
    destruct Q as (_ & _ & -> & _). lia.
Qed.
(** When the last function of the file returns, the buffers of other files
    are all that is left. *)
Corollary last_return w thr rest a p v t : departed w v t p -> mirrors w thr rest [(a,p)] v ->
  forall z, registered w t z <-> rest z.
Proof.
  intros Gone M. pose proof (mirrors_return _ _ _ _ _ _ _ _ Gone M) as N. intro z. split; [|apply (foreign _ _ _ _ _ N)].
  intro Z. destruct (known _ _ _ _ _ N z Z) as [O|(b & q & d & h & [] & _)]. exact O.
Qed.

(** ## Reaching a [setjmp], for the first time or again

    One visit takes four steps. The compiled code writes a new snapshot, the
    runtime returns the buffer, the code stores it for the program, and
    [_setjmp] fills it. The store between the two calls must leave the
    registration of the other sites alone.

    The model and the runtime each choose the identity of the buffer. Both
    look for an earlier buffer of the same call, the model in its table and
    the runtime in the hidden cell. The match between the two records makes
    them find the same one. *)
Definition visit w v pre t z loan m := exists c u, resaved w (slot z) v c /\ recreated w c u loan m z /\
  (forall y, slot y <> slot z -> (registered w pre y <-> registered w u y)) /\ captured w pre t z.
Definition chosen a d base epoch := match lookup d a with Some old => token old | None => Oid base epoch end.

Lemma lookup_in {A} d (l : list (name * A)) h : lookup d l = Some h -> In (d,h) l.
Proof.
  induction l as [|[n x] l IH]; cbn; [discriminate|]. destruct (name_eqb d n) eqn:E; [|auto].
  apply term_eqb_eq in E as ->. intro X. injection X as ->. now left.
Qed.
Lemma in_lookup {A} d (l : list (name * A)) h : In (d,h) l -> lookup d l <> None.
Proof.
  induction l as [|[n x] l IH]; cbn; [contradiction|]. intros [X|I]; [injection X as -> ->; unfold name_eqb; now rewrite term_eqb_refl|].
  destruct (name_eqb d n); [discriminate|auto].
Qed.
Lemma in_put {A} d (x : A) l n y : In (n,y) (put d x l) <-> (n = d /\ y = x) \/ (n <> d /\ In (n,y) l).
Proof.
  unfold put. cbn [In]. rewrite filter_In. cbn [fst]. split.
  - intros [E|[I B]]; [injection E as <- <-; now left|right]. split; [|exact I]. intros ->. unfold name_eqb in B. now rewrite term_eqb_refl in B.
  - intros [[-> ->]|[Ne I]]; [now left|right]. split; [exact I|]. unfold name_eqb. destruct (term_eqb d n) eqn:E; [|reflexivity].
    apply term_eqb_eq in E. now contradiction Ne.
Qed.

(** Only an entry of the running function for the same call can own a buffer
    in the cell of that call. *)
Lemma cell_owner w thr rest a p rs v d y : mirrors w thr rest ((a,p)::rs) v -> site p d ->
  registered w v y -> slot y = cell p d -> exists h, In (d,h) a /\ paired thr p d h y.
Proof.
  intros [A B C D E F G] S Y At. pose proof (Forall_inv B) as Head. destruct Head as [(Lo & Up & In1 & Inj) Names]. cbn [fst snd] in *.
  destruct (F y Y) as [O|(b & q & e & h & [Eq|R] & I & Q)].
  - destruct (C y (a,p) O (or_introl eq_refl)) as (_ & _ & Sl). cbn [snd] in Sl. specialize (In1 d S). lia.
  - injection Eq as <- <-. destruct (Names e h I) as [Se _]. pose proof Q as (_ & _ & _ & Sl & _).
    assert (e = d) as -> by (apply Inj; congruence). now exists h.
  - pose proof (older_row _ _ _ A R) as U. cbn [snd] in U. pose proof (proj1 (Forall_forall _ _) B _ (or_intror R)) as [(Lo' & _ & In2 & _) Names'].
    cbn [fst snd] in *. destruct (Names' e h I) as [Se _]. specialize (In2 e Se). specialize (In1 d S). destruct Q as (_ & _ & _ & Sl & _). lia.
Qed.

(** The identity that the runtime gives is the one that the model's rule
    [first] would use. At a repeated visit this is the old identity. At a
    first visit the address is one that the model allows, and the number is
    the model's next number. *)
Theorem same_choice w thr rest a p rs v pre t z loan m d : registry_law w -> mirrors w thr rest ((a,p)::rs) v ->
  visit w v pre t z loan m -> at_site thr p d z -> site p d ->
  ident z = chosen a d (addr (ident z)) (epoch m) /\ 0 < addr (ident z) /\
  (lookup d a = None -> vacant loan (heap m) (addr (ident z)) /\ forall y, registered w v y -> addr (ident y) <> addr (ident z)).
Proof.
  intros L M (c & u & (Off & Back & On) & (_ & Grant & _) & _) (_ & _ & Sl & _) S. unfold chosen.
  destruct (lookup d a) as [old|] eqn:Look.
  - destruct (served _ _ _ _ _ M a p d old (or_introl eq_refl) (lookup_in _ _ _ Look)) as (y & Y & Q).
    pose proof Q as (Idy & _ & _ & Sly & _). destruct (On y Y ltac:(congruence)) as (y' & Y' & Same & _ & _ & Sl' & _).
    pose proof (proj2 (proj1 (Forall_forall _ _) (formed _ _ _ _ _ M) _ (or_introl eq_refl)) d old (lookup_in _ _ _ Look)) as [_ Pos].
    assert (Id : ident z = token old).
    { destruct Grant as [(Empty & _)|(x & X & Slx & Idx & _)].
      - pose proof (occupied _ L _ _ Y') as Occ. rewrite <- Sl',Sly,<- Sl,Empty in Occ. rewrite <- Same,Idy in Occ. lia.
      - assert (x = y') as -> by (apply (one_registered _ L c); congruence). congruence. }
    split; [exact Id|]. split; [rewrite Id; exact Pos|discriminate].
  - assert (None_there : forall y, registered w v y -> slot y <> slot z).
    { intros y Y At. destruct (cell_owner _ _ _ _ _ _ _ _ _ M S Y ltac:(congruence)) as (h & I & _). exact (in_lookup _ _ _ I Look). }
    destruct Grant as [(_ & Gen & Vac & New)|(x & X & Slx & _)].
    + split; [destruct (ident z); cbn in *; now subst|]. split; [destruct Vac; lia|]. intros _. split; [exact Vac|].
      intros y Y. apply New. apply Off; [exact (None_there y Y)|exact Y].
    + destruct (Back x X Slx) as (o & O & _ & _ & _ & Slo & _). contradiction (None_there o O). congruence.
Qed.

(** After a visit, every other site has the buffers that it had before. *)
Lemma visit_registry w v pre t z loan m : visit w v pre t z loan m ->
  forall y, registered w t y <-> y = z \/ (registered w v y /\ slot y <> slot z).
Proof.
  intros (c & u & (Off & _) & (_ & _ & _ & _ & _ & _ & Rest & _) & Mid & Cap) y.
  destruct Cap as (_ & _ & _ & _ & _ & _ & _ & _ & Reg & _). rewrite Reg.
  destruct (Z.eq_dec (slot y) (slot z)) as [E|N]; [tauto|]. rewrite (Mid y N),(Rest y N),(Off y N). reflexivity.
Qed.
Theorem mirrors_visit w thr rest a p rs v pre t z loan m d e after : registry_law w -> mirrors w thr rest ((a,p)::rs) v ->
  visit w v pre t z loan m -> at_site thr p d z -> site p d ->
  mirrors w thr rest ((put d (Image (ident z) e after) a,p)::rs) t.
Proof.
  intros L M V At S. destruct (same_choice _ _ _ _ _ _ _ _ _ _ _ _ _ L M V At S) as (Id & Pos & New).
  pose proof (visit_registry _ _ _ _ _ _ _ V) as Reg. pose proof At as (_ & _ & Sl & _).
  assert (Own : forall y, registered w v y -> slot y = cell p d -> exists h, In (d,h) a /\ paired thr p d h y)
    by (intros; eapply cell_owner; eauto).
  destruct M as [A B C D E F G]. pose proof (Forall_inv B) as [Ok Names]. cbn [fst snd] in Ok,Names.
  assert (Foreign_cell : forall y q, rest y -> q = (a,p) -> slot y <> slot z).
  { intros y q O ->. destruct (C y (a,p) O (or_introl eq_refl)) as (_ & _ & U). cbn [snd] in U.
    destruct Ok as (_ & _ & R & _). specialize (R d S). lia. }
  assert (Apart : forall y, registered w v y -> slot y <> slot z -> addr (ident y) <> addr (ident z)).
  { intros y Y Ne Eq. unfold chosen in Id. destruct (lookup d a) as [old|] eqn:Look.
    - destruct (E a p d old (or_introl eq_refl) (lookup_in _ _ _ Look)) as (x & X & Q).
      pose proof Q as (Idx & _ & _ & Slx & _). apply Ne. rewrite (G y x Y X) by congruence. congruence.
    - exact (proj2 (New eq_refl) y Y Eq). }
  constructor.
  - apply StronglySorted_inv in A as [A1 A2]. constructor; [exact A1|exact A2].
  - constructor; [|exact (Forall_inv_tail B)]. split; [exact Ok|]. cbn [fst snd]. intros n h I. apply in_put in I as [[-> ->]|[_ I]]; [|exact (Names n h I)].
    split; [exact S|exact Pos].
  - intros y r O [<-|R]; [exact (C y (a,p) O (or_introl eq_refl))|apply C; [exact O|now right]].
  - intros y O. apply Reg. right. split; [auto|]. exact (Foreign_cell y _ O eq_refl).
  - intros b q n h [Eq|R] I.
    + injection Eq as <- <-. apply in_put in I as [[-> ->]|[Ne I]].
      * exists z. split; [apply Reg; now left|]. split; [reflexivity|exact At].
      * destruct (E a p n h (or_introl eq_refl) I) as (y & Y & Q). exists y. split; [|exact Q]. apply Reg. right. split; [exact Y|].
        intro X. apply Ne. destruct Ok as (_ & _ & _ & Inj). apply Inj; [exact (proj1 (Names n h I))|exact S|].
        destruct Q as (_ & _ & _ & Sy & _). congruence.
    + destruct (E b q n h (or_intror R) I) as (y & Y & Q). exists y. split; [|exact Q]. apply Reg. right. split; [exact Y|]. intro X.
      destruct (Own y Y ltac:(congruence)) as (g & _ & (_ & _ & Oy & _)). destruct Q as (_ & _ & Oq & _).
      pose proof (older_row _ _ _ A R) as U. pose proof (frame_bounds _ (proj1 (Forall_forall _ _) B _ (or_intror R))).
      pose proof (frame_bounds _ (Forall_inv B)). cbn [snd] in *. lia.
  - intros y Y. apply Reg in Y as [->|[Y Ne]].
    + right. exists (put d (Image (ident z) e after) a),p,d,(Image (ident z) e after). split; [now left|]. split; [apply in_put; now left|]. split; [reflexivity|exact At].
    + destruct (F y Y) as [O|(b & q & n & h & [Eq|R] & I & Q)]; [now left| |].
      * injection Eq as <- <-. right. exists (put d (Image (ident z) e after) a),p,n,h. split; [now left|]. split; [|exact Q].
        apply in_put. right. split; [|exact I]. intros ->. destruct Q as (_ & _ & _ & Sy & _). congruence.
      * right. exists b,q,n,h. split; [now right|auto].
  - intros y x Y X Eq. apply Reg in Y as [->|[Y Ny]]; apply Reg in X as [->|[X Nx]].
    + reflexivity.
    + contradiction (Apart x X Nx (eq_sym Eq)).
    + contradiction (Apart y Y Ny Eq).
    + now apply G.
Qed.

(** ## Jumping to an older frame

    A jump ends every frame below its target. The runtime compares the saved
    stack pointers, and the order of the frames turns this comparison into
    the model's search through the tables. *)
Theorem mirrors_jump w thr rest dropped a p rs v t z d h : mirrors w thr rest (dropped ++ (a,p)::rs) v ->
  In (d,h) a -> paired thr p d h z ->
  (forall y, registered w t y <-> registered w v y /\ saved_regs z RSP <= saved_regs y RSP) ->
  mirrors w thr rest ((a,p)::rs) t.
Proof.
  intros [A B C D E F G] I (_ & _ & _ & _ & _ & High) Trim. rewrite High in Trim.
  assert (A' : StronglySorted younger ((a,p)::rs) /\ forall r q, In r dropped -> In q ((a,p)::rs) -> younger r q).
  { clear -A. induction dropped as [|x l IH]; [split; [exact A|intros ? ? []]|]. apply StronglySorted_inv in A as [S All]. destruct (IH S) as [S' X].
    split; [exact S'|]. intros r q [<-|R] Q; [|auto]. apply (proj1 (Forall_forall _ _) All). apply in_or_app. now right. }
  destruct A' as [S Cross]. apply Forall_app in B as [Bl Br].
  assert (Keep : forall q, In q ((a,p)::rs) -> low p <= low (snd q)).
  { intros q [<-|Q]; [cbn; lia|]. pose proof (older_row _ _ _ S Q). pose proof (frame_bounds _ (Forall_inv Br)). cbn [snd] in *. lia. }
  constructor.
  - exact S.
  - exact Br.
  - intros y r O R. apply C; [exact O|apply in_or_app; now right].
  - intros y O. apply Trim. split; [auto|]. destruct (C y (a,p) O ltac:(apply in_or_app; right; now left)) as [X _].
    pose proof (frame_bounds _ (Forall_inv Br)). cbn [snd] in *. lia.
  - intros b q n g R J. destruct (E b q n g ltac:(apply in_or_app; now right) J) as (y & Y & Q). exists y. split; [|exact Q].
    apply Trim. split; [exact Y|]. destruct Q as (_ & _ & _ & _ & _ & ->). exact (Keep _ R).
  - intros y Y. apply Trim in Y as [Y Le]. destruct (F y Y) as [O|(b & q & n & g & R & J & Q)]; [now left|].
    apply in_app_or in R as [R|R]; [exfalso|right; now exists b,q,n,g].
    pose proof (Cross _ _ R (or_introl eq_refl)) as X. unfold younger in X. cbn [snd] in X.
    pose proof (frame_bounds _ (proj1 (Forall_forall _ _) Bl _ R)). cbn [snd] in *. destruct Q as (_ & _ & _ & _ & _ & Hq). lia.
  - intros y x Y X. apply Trim in Y as [Y _], X as [X _]. now apply G.
Qed.
(** A jump can also leave the file, because a caller in another file owns
    the buffer. Then no function of this file is left, and neither is any of
    its buffers. *)
Theorem jump_leaves w thr rest rs v t z : mirrors w thr rest rs v -> rest z ->
  (forall y, registered w t y <-> registered w v y /\ saved_regs z RSP <= saved_regs y RSP) ->
  forall y, registered w t y <-> rest y /\ saved_regs z RSP <= saved_regs y RSP.
Proof.
  intros M O Trim y. rewrite Trim. split; [|intros [Y Le]; split; [exact (foreign _ _ _ _ _ M y Y)|exact Le]].
  intros [Y Le]. split; [|exact Le]. destruct (known _ _ _ _ _ M y Y) as [Yes|(a & p & d & h & R & _ & Q)]; [exact Yes|exfalso].
  destruct (beyond _ _ _ _ _ M z _ O R) as [U _]. pose proof (frame_bounds _ (proj1 (Forall_forall _ _) (formed _ _ _ _ _ M) _ R)).
  cbn [snd] in *. destruct Q as (_ & _ & _ & _ & _ & E). lia.
Qed.

(** ## The same [setjmp] twice, and then a return

    A loop can reach one [setjmp] several times. The second visit keeps the
    identity and replaces the description, so one buffer is left for the
    call. When the function returns, that buffer goes too. *)
Theorem twice_then_return w thr rest a p rs d v pre1 t1 z1 L1 m1 v2 pre2 t2 z2 L2 m2 t : registry_law w ->
  mirrors w thr rest ((a,p)::rs) v -> site p d ->
  visit w v pre1 t1 z1 L1 m1 -> at_site thr p d z1 -> preserved w t1 v2 ->
  visit w v2 pre2 t2 z2 L2 m2 -> at_site thr p d z2 -> departed w t2 t p ->
  ident z2 = ident z1 /\ (forall y, registered w t2 y /\ slot y = cell p d <-> y = z2) /\
  mirrors w thr rest rs t /\ ~ registered w t z2 /\ (forall y, registered w t y -> addr (ident y) <> addr (ident z2)).
Proof.
  intros L M S V1 A1 P V2 A2 Gone.
  pose proof (fun e q => mirrors_visit _ _ _ _ _ _ _ _ _ _ _ _ _ e q L M V1 A1 S) as M1.
  specialize (M1 [] (Exec d [] JUnreachable)). apply (mirrors_quiet _ _ _ _ _ _ P) in M1.
  destruct (same_choice _ _ _ _ _ _ _ _ _ _ _ _ _ L M1 V2 A2 S) as (Id & _).
  pose proof (mirrors_visit _ _ _ _ _ _ _ _ _ _ _ _ _ [] (Exec d [] JUnreachable) L M1 V2 A2 S) as M2.
  assert (Here : registered w t2 z2) by (apply (visit_registry _ _ _ _ _ _ _ V2); now left).
  split; [|split; [|split; [exact (mirrors_return _ _ _ _ _ _ _ _ Gone M2)|split]]].
  - rewrite Id. unfold chosen,put. cbn [lookup]. unfold name_eqb at 1. now rewrite term_eqb_refl.
  - destruct A2 as (_ & _ & Sl & _). intro y. split; [|intros ->; auto].
    intros [Y At]. apply (one_registered _ L t2); [exact Y|exact Here|congruence].
  - intro Z. apply Gone in Z as [_ Ne]. destruct A2 as (_ & O & _). contradiction.
  - intros y Y Eq. apply Gone in Y as [Y Ne]. rewrite (one_address _ _ _ _ _ M2 _ _ Y Here Eq) in Ne.
    destruct A2 as (_ & O & _). contradiction.
Qed.

(** ## The steps of the model

    We now read the tables from a state of the model and show that each of
    its rules changes them in the way that the theorems above expect. *)
Definition tables s := map sites (active s).
Definition agrees w thr rest s rs v := map fst rs = tables s /\ mirrors w thr rest rs v.

(** The rule [follow] keeps the tables, adds an empty one at a call and drops
    the newest one at a return. *)
Lemma follow_tables s c t : follow s c = Continue t ->
  (List.length (older t) = List.length (older s) /\ tables t = tables s) \/
  (List.length (older t) = S (List.length (older s)) /\ tables t = [] :: tables s) \/
  (S (List.length (older t)) = List.length (older s) /\ exists a, tables s = a :: tables t).
Proof.
  unfold follow,tables,active. cbv zeta. destruct (Nat.compare_spec (List.length (c_callers c)) (List.length (older s))).
  - intro E. injection E as <-. left. split; reflexivity.
  - destruct (older s) as [|[q pd] l] eqn:O; [discriminate|]. intro E. injection E as <-. right. right. split; [reflexivity|]. eexists. reflexivity.
  - destruct (c_callers c) as [|[q pd] l]; [discriminate|]. intro E. injection E as <-. right. left. split; reflexivity.
Qed.
Theorem return_agrees w thr rest s a p rs v c t v' : agrees w thr rest s ((a,p)::rs) v ->
  follow s c = Continue t -> (List.length (older t) < List.length (older s))%nat ->
  departed w v v' p -> agrees w thr rest t rs v'.
Proof.
  intros [T M] F Less Gone. split; [|exact (mirrors_return _ _ _ _ _ _ _ _ Gone M)].
  destruct (follow_tables _ _ _ F) as [[E _]|[[E _]|[_ [b E]]]]; [lia|lia|]. rewrite E in T. now injection T.
Qed.
Theorem core_agrees w thr rest s rs v c t v' : agrees w thr rest s rs v ->
  follow s c = Continue t -> List.length (older t) = List.length (older s) ->
  preserved w v v' -> agrees w thr rest t rs v'.
Proof.
  intros [T M] F Same P. split; [|exact (mirrors_quiet _ _ _ _ _ _ P M)].
  destruct (follow_tables _ _ _ F) as [[_ E]|[[E _]|[E _]]]; [congruence|lia|lia].
Qed.
Theorem enter_agrees w thr rest s rs v c t v' p : agrees w thr rest s rs v ->
  follow s c = Continue t -> (List.length (older s) < List.length (older t))%nat ->
  preserved w v v' -> well_formed p -> (forall r, In r rs -> upper p <= low (snd r)) -> (forall z, rest z -> above z p) ->
  agrees w thr rest t (([],p)::rs) v'.
Proof.
  intros [T M] F More P Ok Under Out. split; [|exact (mirrors_enter _ _ _ _ _ _ _ P Ok Under Out M)].
  destruct (follow_tables _ _ _ F) as [[E _]|[[_ E]|[E _]]]; [lia| |lia]. cbn [map fst]. rewrite E. now f_equal.
Qed.
(** An ordinary instruction takes one of these three steps. *)
Lemma ordinary_follows ge s t : ordinary ge s = Continue t -> exists c, step ge (erase s) = Next c /\ follow s c = Continue t.
Proof.
  unfold ordinary. destruct (at_setjmp _); [discriminate|]. destruct (step ge (erase s)) as [c|o|q k|]; try discriminate; [eauto|].
  destruct o; cbn [finish fault]; try discriminate; destruct (invalidate_locals _ _); discriminate.
Qed.

(** The address that the runtime gives meets the model's own condition
    [grant], so the model can take the same step. *)
Theorem save_agrees w thr rest outer ge s a p rs v pre v' z d b k x tail j : registry_law w ->
  agrees w thr rest s ((a,p)::rs) v -> fr_at (running (current s)) = Exec b (Let d W (Setjmp k) [x;Const 0] :: tail) j ->
  visit w v pre v' z (borrowed outer s) (memory s) -> at_site thr p d z -> site p d ->
  grant outer s (addr (ident z)) /\ forall t, first ge s (addr (ident z)) = Continue t ->
    exists a' h, agrees w thr rest t ((a',p)::rs) v' /\ lookup d a' = Some h /\ token h = ident z.
Proof.
  intros L [T M] At V Site S. destruct (same_choice _ _ _ _ _ _ _ _ _ _ _ _ _ L M V Site S) as (Id & _ & New).
  unfold tables,active in T. cbn [map fst] in T. injection T as Ta Tr. subst a. split.
  - unfold grant. rewrite At. destruct (lookup d (sites (current s))); [exact I|]. exact (proj1 (New eq_refl)).
  - intros t. unfold first. cbv zeta. rewrite At. destruct (fr_doomed _); [discriminate|].
    destruct (value_x _ _ _ _) as [[|q|]|]; try discriminate.
    set (after := Exec b tail j). set (e := fr_env (running (current s))).
    pose proof (mirrors_visit _ _ _ _ _ _ _ _ _ _ _ _ _ e after L M V Site S) as M'.
    unfold chosen in Id.
    destruct (lookup d (sites (current s))) as [old|] eqn:Look; destruct (store_res _ _ _ _ _) as [[[| |] m]|]; try discriminate;
      intro E; injection E as <-; eexists _,(Image (ident z) e after).
    all: split; [split; [|exact M']|split; [unfold put; cbn [lookup]; unfold name_eqb; now rewrite term_eqb_refl|reflexivity]].
    all: unfold tables,active; cbn [map fst current older sites]; rewrite Tr; do 2 f_equal; now rewrite Id.
Qed.

Lemma unwind_tables i n a cs m fuel t : unwind i n a cs m fuel = Continue t -> exists dropped a0 l d h,
  a :: map fst cs = dropped ++ a0 :: l /\ In (d,h) (sites a0) /\ token h = i /\ tables t = sites a0 :: map sites l.
Proof.
  revert a m. induction cs as [|[q pd] l IH]; intros a m; cbn [unwind]; destruct (find _ (sites a)) as [[d h]|] eqn:Find.
  1,3: apply find_some in Find as [In Eq]; cbn [snd] in Eq; apply oid_eqb_eq in Eq; intro E; injection E as <-;
    exists [],a; eexists; exists d,h; split; [reflexivity|]; split; [exact In|]; split; [now symmetry|reflexivity].
  - destruct (invalidate_locals _ _); discriminate.
  - destruct (invalidate_locals _ _) as [m'|]; [|discriminate]. intro E. destruct (IH _ _ E) as (dr & a0 & r & d & h & Eq & Rest).
    exists (a::dr),a0,r,d,h. split; [cbn [map fst app]; now rewrite Eq|exact Rest].
Qed.
Lemma split_rows (rs : list row) (xs : list activation) dropped a0 l : map fst rs = map sites xs -> xs = dropped ++ a0 :: l ->
  exists before p rs', rs = before ++ (sites a0,p)::rs' /\ map fst rs' = map sites l /\ List.length before = List.length dropped.
Proof.
  intros T ->. revert rs T. induction dropped as [|x dr IH]; intros [|[a p] rs] T; try discriminate; cbn [app map fst] in T; injection T as Ta Tr.
  - subst a. exists [],p,rs. auto.
  - destruct (IH _ Tr) as (b & q & rs' & -> & R & N). exists ((a,p)::b),q,rs'. split; [reflexivity|]. split; [exact R|cbn; congruence].
Qed.
(** The runtime compares addresses and the model compares whole identities.
    When the model finds the buffer, the runtime finds the same one. *)
Theorem jump_agrees w thr rest s rs v t atcall i n m z v' : agrees w thr rest s rs v ->
  receive s atcall (JumpTo i n) m = Continue t -> registered w v z -> addr (ident z) = addr i ->
  (forall y, registered w v' y <-> registered w v y /\ saved_regs z RSP <= saved_regs y RSP) ->
  exists dropped a p rs', rs = dropped ++ (a,p)::rs' /\ owner z = at_frame p /\ ident z = i /\ agrees w thr rest t ((a,p)::rs') v'.
Proof.
  intros [T M] R Z Name Trim. cbn [receive] in R. destruct (unwind_tables _ _ _ _ _ _ _ R) as (dr & a0 & l & d & h & Split & I & Tok & Tt).
  destruct (split_rows rs (active s) dr a0 l T Split) as (b & p & rs' & -> & Tr & _).
  destruct (served _ _ _ _ _ M (sites a0) p d h ltac:(apply in_or_app; right; now left) I) as (y & Y & Q).
  assert (y = z) as -> by (apply (one_address _ _ _ _ _ M); [exact Y|exact Z|]; destruct Q as [-> _]; congruence).
  exists b,(sites a0),p,rs'. split; [reflexivity|]. split; [apply Q|]. split; [destruct Q; congruence|]. split.
  - cbn [map fst]. now rewrite Tt,Tr.
  - exact (mirrors_jump _ _ _ _ _ _ _ _ _ _ _ _ M I Q Trim).
Qed.
(** When the runtime has no buffer at the address, the model has none. *)
Theorem no_target w thr rest s rs v atcall i n m : agrees w thr rest s rs v ->
  (forall z, registered w v z -> addr (ident z) <> addr i) -> forall t, receive s atcall (JumpTo i n) m <> Continue t.
Proof.
  intros [T M] None_there t R. cbn [receive] in R. destruct (unwind_tables _ _ _ _ _ _ _ R) as (dr & a0 & l & d & h & Split & I & Tok & _).
  destruct (split_rows rs (active s) dr a0 l T Split) as (b & p & rs' & -> & _).
  destruct (served _ _ _ _ _ M (sites a0) p d h ltac:(apply in_or_app; right; now left) I) as (y & Y & [Id _]).
  apply (None_there y Y). congruence.
Qed.

(** ## What the runtime must promise about a return

    The real runtime has no list of buffers. When it looks for one, it starts
    at the thread's top frame and follows the links from each frame to its
    parent. At every frame it compares the hidden cells with the address. A
    buffer is therefore registered only while its frame is on the list.

    [chain_law] states this. The first field says that a registered buffer
    belongs to a frame on the list. The second says that the word which
    holds the top frame matters for nothing else. If only that word changes
    and the frame is on the list both before and after, then the buffer stays
    registered or stays unregistered. Whoever models the runtime owes this
    law, like the laws in SetjmpContract.v.

    A memory full of nonsense can also contain a list of frames. We do not
    ask the law about a list that runs below the address [ground], where no
    stack can be. The proof about a compiled function shows that its own list
    lies higher. *)
Definition top_word thr := thr + 16.
Definition linked_from v h p := exists o, SelectRuntime.frame_chain v h (rd v (h+8)) p o.
Definition on_list v thr := linked_from v (rd v (top_word thr)).
Definition grounded ground v thr := forall q, on_list v thr q -> ground <= q.
Definition only_top thr v t := forall x, x < top_word thr \/ top_word thr + 8 <= x -> bytes t x = bytes v x.
Record chain_law w thr ground : Prop := {
  listed_owner : forall v z, registered w v z -> on_list v thr (owner z);
  list_decides : forall v t z, only_top thr v t -> grounded ground v thr -> grounded ground t thr ->
    on_list v thr (owner z) -> on_list t thr (owner z) -> (registered w v z <-> registered w t z)
}.

(** The caller's frames lie above the returning frame and apart from the word
    that the return writes. *)
Definition parents_clear v thr p := forall q, linked_from v (rd v (at_frame p)) q ->
  at_frame p < q /\ (q+16 <= top_word thr \/ top_word thr + 8 <= q).

Lemma linked_moves v t h : (forall q, linked_from v h q -> rd t q = rd v q /\ rd t (q+8) = rd v (q+8)) ->
  forall q, linked_from v h q <-> linked_from t h q.
Proof.
  intros Same q. split; intros [o C].
  - assert (G : SelectRuntime.frame_chain t h (rd t (h+8)) q o /\ linked_from v h q); [|exists o; apply G].
    induction C as [Nz|q o C IH Nz].
    + assert (Here : linked_from v h h) by (eexists; constructor; exact Nz). destruct (Same _ Here) as [_ E]. rewrite <- E. split; [now constructor|exact Here].
    + destruct IH as [IH Here]. assert (Up : linked_from v h (rd v q)) by (eexists; eapply SelectRuntime.parent; eauto). split; [|exact Up].
      destruct (Same _ Here) as [E _], (Same _ Up) as [_ E']. unfold rd in *. rewrite <- E',<- E. apply SelectRuntime.parent with (o:=o); [exact IH|congruence].
  - induction C as [Nz|q o C IH Nz]; [eexists; constructor; exact Nz|].
    destruct (Same _ IH) as [E _]. unfold rd in *. rewrite E in Nz |- *. destruct IH as [o' C']. eexists. eapply SelectRuntime.parent; eauto.
Qed.
Lemma linked_head v h : h <> 0 -> forall q, linked_from v h q <-> q = h \/ linked_from v (rd v h) q.
Proof.
  intros Nz q. split.
  - intros [o C]. induction C as [_|q o C IH N]; [now left|right]. destruct IH as [->|[o' C']]; [eexists; now constructor|].
    eexists. eapply SelectRuntime.parent; eauto.
  - intros [->|[o C]]; [eexists; now constructor|]. induction C as [N|q o C [o' IH] N].
    + eexists. eapply (SelectRuntime.parent _ _ _ h); [now constructor|exact N].
    + eexists. eapply SelectRuntime.parent; eauto.
Qed.

(** The return writes the parent's address into the top word. This takes
    exactly the buffers of the returning frame away. *)
Theorem unlinked_departs w thr ground v t p : chain_law w thr ground -> at_frame p <> 0 -> ground <= at_frame p ->
  rd v (top_word thr) = at_frame p -> rd t (top_word thr) = rd v (at_frame p) -> only_top thr v t ->
  parents_clear v thr p -> departed w v t p /\ grounded ground t thr.
Proof.
  intros [On Dec] Nz Low Top Pop Only Clear.
  assert (Word : forall a, a+8 <= top_word thr \/ top_word thr + 8 <= a -> rd t a = rd v a).
  { intros a A. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Only. lia. }
  assert (Same : forall q, linked_from v (rd v (at_frame p)) q <-> linked_from t (rd v (at_frame p)) q).
  { apply linked_moves. intros q Q. destruct (Clear q Q) as [_ A]. split; apply Word; lia. }
  assert (Lt : forall q, on_list t thr q <-> linked_from v (rd v (at_frame p)) q) by (intro q; unfold on_list; rewrite Pop; symmetry; apply Same).
  assert (Lv : forall q, on_list v thr q <-> q = at_frame p \/ linked_from v (rd v (at_frame p)) q) by (intro q; unfold on_list; rewrite Top; now apply linked_head).
  assert (Gt : grounded ground t thr) by (intros q Q; apply Lt, Clear in Q; lia).
  assert (Gv : grounded ground v thr) by (intros q Q; apply Lv in Q as [->|Q]; [exact Low|apply Clear in Q; lia]).
  split; [|exact Gt]. intro z. split.
  - intro Z. pose proof (On _ _ Z) as T. pose proof (proj1 (Lt _) T) as C. split; [|pose proof (proj1 (Clear _ C)); lia].
    apply (Dec v t z Only Gv Gt); [apply Lv; now right|exact T|exact Z].
  - intros [Z Ne]. pose proof (On _ _ Z) as V. pose proof V as V'. apply Lv in V' as [E|C]; [contradiction|].
    apply (Dec v t z Only Gv Gt); [exact V|now apply Lt|exact Z].
Qed.

(** The registry also ignores the registers. The instructions after the
    unlinking restore the registers and leave memory alone, so they keep
    every buffer. *)
Lemma memory_decides w thr ground v t : chain_law w thr ground -> grounded ground v thr -> bytes t = bytes v -> preserved w v t.
Proof.
  intros [On Dec] Gv Same z. assert (Word : forall a, rd t a = rd v a) by (intro a; unfold rd,SelectRuntime.word_at; now rewrite Same).
  assert (Only : only_top thr v t) by (intros x _; now rewrite Same).
  assert (L : forall q, on_list v thr q <-> on_list t thr q).
  { intro q. unfold on_list. rewrite Word. apply linked_moves. intros; split; apply Word. }
  assert (Gt : grounded ground t thr) by (intros q Q; now apply Gv, L).
  split; intro Z; pose proof (On _ _ Z) as O.
  - apply (Dec v t z Only Gv Gt); [now apply L|exact O|exact Z].
  - apply (Dec v t z Only Gv Gt); [exact O|now apply L|exact Z].
Qed.
