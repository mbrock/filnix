(** One sequence of machine instructions can add an offset, check the
    resulting pointer and read or write memory. We find the original
    instructions so we can tell which check authorized the access,
    even when the compiler combined them in a [[flight]]. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Fuse EmitInst Regs SelectLayout SelectWindows Amd64Checks LocatedFuse Amd64FullCheck SelectRenew.
Import ListNotations.
Local Open Scope Z_scope.

Definition prepared_guard q p side n r al old := match side with
  | None => Let q A (Check 0 n r al) [p]
  | Some bd => Let q A (HalfCheck bd 0 n r al) [Tmp old;p] end.

(** Fusion accepts a heap check only when the next instruction
    uses its proof, the offset is zero and the processor can encode
    the size and alignment. *)
Lemma planned_check xs p side n r al ac :
  planned xs (PInst (FFused (Amd64Access.aligned_check side n r al) ac)) -> access_place ac = AtValue p ->
  exists q old raw, xs = [prepared_guard q p side n r al old;raw] /\
    proven_access Heap raw q (AtValue p) = Some ac /\ supported_check n al /\ access_offset ac = 0.
Proof.
  intros (fi & sy & payload & reads & F & L) Place.
  assert (Fi : fi = FFused (Amd64Access.aligned_check side n r al) ac).
  { unfold Abi.lower_inst in L. repeat match type of L with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection L as <- <-; reflexivity. }
  subst fi. inversion F as [single pr src rest fi take Step]; subst.
  unfold fused_step in Step. match type of Step with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] end.
  - destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
  - destruct side; cbn [Amd64Access.aligned_check] in Step; unfold fused_inst in Step; repeat match type of Step with
    | (match proven_access ?st ?raw ?q ?ptr with _ => _ end) = _ => destruct (proven_access st raw q ptr) eqn:Access
    | (if ?a && ?b then _ else _) = _ => destruct (a && b) eqn:Good
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Step; intros; subst.
    all: pose proof (proven_place _ _ _ _ Access) as Same; rewrite Place in Same; injection Same as <-.
    all: match goal with
      | |- context [Let ?q A (Check _ _ _ _) _] => exists q,q
      | |- context [Let ?q A (HalfCheck _ _ _ _ _) [Tmp ?old;_]] => exists q,old end.
    all: eexists; split; [reflexivity|]; split; [exact Access|];
      apply andb_true_iff in Good as [Emit Zero]; split; [|now apply Z.eqb_eq];
      cbn [emitted_check] in Emit; rewrite !andb_true_iff,!orb_true_iff,Z.ltb_lt,Z.leb_le,!Z.eqb_eq in Emit;
      unfold supported_check; lia.
Qed.

(** An ordinary access starts at the check itself. A fused flight
    starts one instruction earlier and uses its own result as the
    checked pointer. Both forms keep the same raw operation. *)
Lemma selected_check xs e prefix p side n r al ac :
  selected_chunk xs e -> access_place ac = AtValue p ->
  (match e with
   | EPlain _ pi => prefix = [] /\ pi = PInst (FFused (Amd64Access.aligned_check side n r al) ac)
   | EFlightFused _ _ d o args lw k a => side = None /\ prefix = [Flight d o args lw] /\
       k = mkKind n (rights_write r) al /\ a = ac
   end) ->
  exists q old raw, xs = prefix ++ [prepared_guard q p side n r al old;raw] /\
    proven_access Heap raw q (AtValue p) = Some ac /\ supported_check n al /\ access_offset ac = 0.
Proof.
  intros Pick Place Shape. destruct Pick as [ys i pi Plan|ys zs reads i pi qi e First Second FlightOK].
  - destruct Shape as [-> ->]. exact (planned_check _ _ _ _ _ _ _ Plan Place).
  - unfold try_fuse_flight in FlightOK. repeat match type of FlightOK with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate. injection FlightOK as <-.
    destruct Shape as (-> & -> & Kind & ->). injection Kind as -> Rights ->.
    assert (R : forall s, rights_write s = rights_write r -> s = r) by (intro s; destruct r,s; cbn; congruence).
    apply R in Rights. subst.
    rewrite (plain_chunk _ _ _ (ordinary _ i _ First)).
    destruct (planned_check _ _ None _ _ _ _ Second Place) as (q & old & raw & -> & Rest).
    exists q,old,raw. now split.
Qed.

(** How do we know that the load uses the pointer we just checked?
    The original instructions name the result of the check, even
    though the processor never saves it separately. *)
Lemma load_source raw q p d k t {off} : proven_access Heap raw q (AtValue p) = Some (ALoad d k t off (AtValue p)) ->
  raw = Let d k (RawLoad t off) [Tmp q].
Proof.
  unfold proven_access. intro E. repeat match type of E with
  | (if name_eqb ?x ?y then _ else _) = _ => destruct (name_eqb x y) eqn:Same
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E; intros; apply term_eqb_eq in Same; subst; reflexivity.
Qed.

(** The compiler can replace a [[renew]] with a check. We need to
    know whether it did so for this access, even if it changed other
    checks in the same block. *)
Definition source_check allow i :=
  match i with
  | Let _ A (Renew _ _ _ _ | RenewHull _ _ _ _) _ => allow
  | Let _ A (CheckAhead _ _ _ _ _ | RenewIf _ _ _ _ | CheckLimit _ _ _ _) _ => false
  | _ => true
  end.

Lemma source_head allow xs i tail : forallb (source_check allow) xs = true -> prepared_insts xs = i :: tail ->
  exists locs j rest, xs = locs ++ j :: rest /\ prepared_insts locs = [] /\
    forallb (source_check allow) rest = true /\ prepared_insts rest = tail /\
    source_check allow j = true /\ prepared_check j = i.
Proof.
  intros All Prep. destruct (split_locations xs) as (locs & rest & -> & Empty & Head).
  rewrite forallb_app in All. apply andb_true_iff in All as [_ All].
  unfold prepared_insts in Prep,Empty. rewrite flat_map_app, Empty in Prep.
  destruct rest as [|j rest]; [discriminate|]. apply andb_true_iff in All as [Keep All].
  assert (One : prepared_insts (j::rest) = prepared_check j :: prepared_insts rest)
    by (destruct j; try contradiction; reflexivity).
  change (prepared_insts (j::rest) = i::tail) in Prep. rewrite One in Prep.
  injection Prep as First Eq. exists locs,j,rest. repeat split; assumption.
Qed.

Lemma original_head allow xs i tail : forallb (source_check allow) xs = true -> prepared_insts xs = i :: tail ->
  (match i with Let _ A (Check _ _ _ _) _ => False | _ => True end) ->
  exists locs rest, xs = locs ++ i :: rest /\ prepared_insts locs = [] /\
    forallb (source_check allow) rest = true /\ prepared_insts rest = tail.
Proof.
  intros All Prep Other. destruct (source_head _ _ _ _ All Prep) as (locs & j & rest & -> & Empty & More & Tail & _ & <-).
  destruct (prepared_cases j) as [->|(q & lo & hi & r & al & args & Eq & _)]; [now exists locs,rest|].
  rewrite Eq in Other. contradiction.
Qed.

Definition original_guard q d side n r al prior :=
  let op := match side with
    | Some bd => HalfCheck bd 0 n r al
    | None => renewal_op n r al prior
    end in Let q A op (map Tmp prior ++ [Tmp d]).

Definition prior_count (side : option bound) (prior : list name) :=
  match side with Some _ => length prior = 1%nat | None => (length prior <= 2)%nat end.

Lemma renewal_head allow xs q d side n r al old tail : forallb (source_check allow) xs = true ->
  prepared_insts xs = prepared_guard q (Tmp d) side n r al old :: tail ->
  exists prior locs rest, xs = locs ++ original_guard q d side n r al prior :: rest /\ prepared_insts locs = [] /\
    forallb (source_check allow) rest = true /\ prepared_insts rest = tail /\
    prior_count side prior /\ (side = None -> prior <> [] -> allow = true).
Proof.
  intros All Prep. destruct side as [bd|].
  { destruct (original_head _ _ _ _ All Prep I) as (locs & rest & -> & Empty & More & Tail).
    exists [old],locs,rest. repeat split; auto; discriminate. }
  cbn [prepared_guard] in Prep. unfold prior_count. destruct (source_head _ _ _ _ All Prep) as (locs & j & rest & -> & Empty & More & Tail & Keep & Eq).
  destruct (prepared_cases j) as [Same|(q' & lo & hi & rights & align & args & Full & Change)].
  - rewrite Same in Eq. subst j. exists [],locs,rest. repeat split; auto; try lia; congruence.
  - rewrite Full in Eq. injection Eq; intros; subst. inversion Change; subst; try discriminate.
    all: match goal with
    | |- context [Let _ A (Renew _ _ _ _) [Tmp ?i;_]] => exists [i],locs,rest
    | |- context [Let _ A (RenewHull _ _ _ _) [Tmp ?i;Tmp ?h;_]] => exists [i;h],locs,rest
    end; repeat split; auto; cbn; lia.
Qed.

(** To find a particular check, we count the source instructions that
    precede it. A checked access and an indirect call each absorb a
    check. A [[flight]] can also absorb the address calculation. *)
Definition planned_count p := match p with
  | PInst (FFused _ _ | FCall _ _ _)
  | PAbi (_ :: _ :: ADispatch _ _ _ _ _ _ _ _ _ :: _) => 2%nat
  | _ => 1%nat end.

Definition source_count e := match e with
  | EPlain _ p => planned_count p
  | EFlightFused _ _ _ _ _ _ _ _ => 3%nat end.

Definition preceding es := fold_right (fun e n => (source_count e + n)%nat) 0%nat es.
Definition unlocated i := match i with Loc _ _ => false | _ => true end.

Definition original_at allow b eb off e := forallb (source_check allow)
  (firstn (source_count e) (skipn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b)))).

Lemma planned_length xs p : planned xs p -> length xs = planned_count p.
Proof.
  intros (fi & sy & payload & reads & F & L).
  assert (Count : length xs = match fi with FFused _ _ | FCall _ _ _ => 2%nat | _ => 1%nat end).
  { destruct F as [single pr i rest fi take E]. unfold fused_step in E.
    match type of E with (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] end.
    - destruct (_ && _) in E; [|discriminate]. destruct (proven_access _ _ _ _) in E; [|discriminate].
      injection E as <- <-. reflexivity.
    - unfold fused_inst in E. repeat match type of E with
      | (if not_emitted ?v then _ else _) = _ => destruct (not_emitted v)
      | (match proven_access ?s ?j ?q ?p with _ => _ end) = _ => destruct (proven_access s j q p)
      | (match ?v with _ => _ end) = _ => destruct v
      end; try discriminate; injection E as <- <-; reflexivity. }
  rewrite Count. unfold Abi.lower_inst in L. repeat match type of L with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection L as <-; try reflexivity.
  all: match goal with |- context [Abi.small_copy ?s ?f ?r ?args] => destruct (Abi.small_copy s f r args); reflexivity end.
Qed.

Lemma selected_length xs e : selected_chunk xs e -> length xs = source_count e.
Proof.
  intro Pick. destruct Pick as [ys i p Plan|ys zs reads i p q e P Q Step]; [now apply planned_length|].
  rewrite length_app,(planned_length _ _ P),(planned_length _ _ Q).
  unfold try_fuse_flight in Step. repeat match type of Step with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection Step as <-; reflexivity.
Qed.

(** Preparation discards source locations but replaces each rewritten
    check with exactly one instruction. We can therefore count in the
    prepared block and inspect the corresponding original instructions. *)
Lemma source_length xs : length (filter unlocated xs) = length (prepared_insts xs).
Proof.
  unfold prepared_insts. induction xs as [|i xs IH]; [reflexivity|].
  destruct i; cbn [filter unlocated flat_map app length]; now rewrite IH.
Qed.

Lemma preceding_length gs : Forall interval gs ->
  preceding (flat_map chosen gs) = length (filter unlocated (flat_map source gs)).
Proof.
  intros Groups. induction Groups as [|g gs I Groups IH]; [reflexivity|].
  cbn [flat_map]. rewrite filter_app,length_app,source_length,<- IH. unfold interval in I.
  induction I as [|xs e rest es Chunk Tail Step]; [reflexivity|].
  unfold preceding in *. cbn [app fold_right]. now rewrite length_app,(selected_length _ _ Chunk),Step,Nat.add_assoc.
Qed.

Lemma original_interval allow pl b eb pre g post e off :
  aligned pl b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [e] -> original_at allow b eb off e = true ->
  selected_chunk (prepared_insts (source g)) e /\ forallb (source_check allow) (source g) = true.
Proof.
  intros (_ & _ & Body & _ & _ & _ & Groups) Prefix One All.
  apply Forall_app in Groups as [Earlier Groups]. apply Forall_cons_iff in Groups as [Pick _].
  assert (Chunk : selected_chunk (prepared_insts (source g)) e).
  { unfold interval in Pick. rewrite One in Pick. inversion Pick as [|xs y rest ys C Tail Eq]; subst.
    inversion Tail; subst. now rewrite app_nil_r in *. }
  split; [exact Chunk|]. unfold original_at in All.
  rewrite <- Prefix,(preceding_length _ Earlier),Body,flat_map_app,<- app_assoc,filter_app,skipn_app,
    skipn_all,Nat.sub_diag in All. cbn [skipn app flat_map] in All.
  rewrite <- app_assoc,filter_app,<- (selected_length _ _ Chunk),<- source_length,firstn_app,firstn_all,Nat.sub_diag in All.
  cbn [firstn] in All. rewrite app_nil_r in All.
  revert All. generalize (source g). intros xs. induction xs as [|i xs IH]; [reflexivity|].
  destruct i; cbn [filter unlocated forallb]; try (rewrite !andb_true_iff; tauto); auto.
Qed.
