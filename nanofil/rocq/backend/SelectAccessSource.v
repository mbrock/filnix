(** One sequence of machine instructions can add an offset, check the
    resulting pointer and read or write memory. We find the original
    instructions so we can tell which check authorized the access,
    even when the compiler combined them in a [[flight]]. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Fuse EmitInst Regs SelectLayout SelectWindows Amd64Checks LocatedFuse Amd64FullCheck.
Import ListNotations.
Local Open Scope Z_scope.

(** Fusion accepts a full heap check only when the next instruction
    uses its proof, the offset is zero and the processor can encode
    the size and alignment. *)
Lemma planned_check xs p n r al ac :
  planned xs (PInst (FFused (Check 0 n r al) ac)) -> access_place ac = AtValue p ->
  exists q raw, xs = [Let q A (Check 0 n r al) [p];raw] /\
    proven_access Heap raw q (AtValue p) = Some ac /\ supported_check n al /\ access_offset ac = 0.
Proof.
  intros (fi & sy & payload & reads & F & L) Place.
  assert (Fi : fi = FFused (Check 0 n r al) ac).
  { unfold Abi.lower_inst in L. repeat match type of L with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection L as <- <-; reflexivity. }
  subst fi. inversion F as [single pr src rest fi take Step]; subst.
  unfold fused_step in Step. match type of Step with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] end.
  - destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
  - unfold fused_inst in Step. repeat match type of Step with
    | (match proven_access ?st ?raw ?q ?ptr with _ => _ end) = _ => destruct (proven_access st raw q ptr) eqn:Access
    | (if ?a && ?b then _ else _) = _ => destruct (a && b) eqn:Good
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Step; intros; subst.
    pose proof (proven_place _ _ _ _ Access) as Same. rewrite Place in Same. injection Same as <-.
    eexists _,_. split; [reflexivity|]. split; [exact Access|].
    apply andb_true_iff in Good as [Emit Zero]. split; [|now apply Z.eqb_eq].
    cbn [emitted_check] in Emit. rewrite !andb_true_iff,!orb_true_iff,Z.ltb_lt,Z.leb_le,!Z.eqb_eq in Emit.
    unfold supported_check. lia.
Qed.

(** An ordinary access starts at the check itself. A fused flight
    starts one instruction earlier and uses its own result as the
    checked pointer. Both forms keep the same raw operation. *)
Lemma selected_check xs e prefix p n r al ac :
  selected_chunk xs e -> access_place ac = AtValue p ->
  (match e with
   | EPlain _ pi => prefix = [] /\ pi = PInst (FFused (Check 0 n r al) ac)
   | EFlightFused _ _ d o args lw k a => prefix = [Flight d o args lw] /\
       k = mkKind n (rights_write r) al /\ a = ac
   end) ->
  exists q raw, xs = prefix ++ [Let q A (Check 0 n r al) [p];raw] /\
    proven_access Heap raw q (AtValue p) = Some ac /\ supported_check n al /\ access_offset ac = 0.
Proof.
  intros Pick Place Shape. destruct Pick as [ys i pi Plan|ys zs reads i pi qi e First Second FlightOK].
  - destruct Shape as [-> ->]. exact (planned_check _ _ _ _ _ _ Plan Place).
  - unfold try_fuse_flight in FlightOK. repeat match type of FlightOK with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate. injection FlightOK as <-.
    destruct Shape as (-> & Kind & ->). injection Kind as -> Rights ->.
    assert (R : forall s, rights_write s = rights_write r -> s = r) by (intro s; destruct r,s; cbn; congruence).
    apply R in Rights. subst.
    rewrite (plain_chunk _ _ _ (ordinary _ i _ First)).
    destruct (planned_check _ _ _ _ _ _ Second Place) as (q & raw & -> & Rest).
    exists q,raw. now split.
Qed.

(** How do we know that the load uses the pointer we just checked?
    The original instructions name the result of the check, even
    though the processor never saves it separately. *)
Lemma load_source raw q p d k t : proven_access Heap raw q (AtValue p) = Some (ALoad d k t 0 (AtValue p)) ->
  raw = Let d k (RawLoad t 0) [Tmp q].
Proof.
  unfold proven_access. intro E. repeat match type of E with
  | (if name_eqb ?x ?y then _ else _) = _ => destruct (name_eqb x y) eqn:Same
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E; intros; apply term_eqb_eq in Same; subst; reflexivity.
Qed.

(** Several different instructions can lead to the same machine code.
    For instance, the compiler can replace a [[renew]] with a check.
    We accept only blocks where we can still identify the original
    operation. Source locations do not affect that choice. *)
Definition original_check i :=
  match i with
  | Let _ A (CheckAhead _ _ _ _ _ | Renew _ _ _ _ | RenewHull _ _ _ _ |
             RenewIf _ _ _ _ | CheckLimit _ _ _ _) _ => false
  | _ => true
  end.

Lemma original_head xs i tail : forallb original_check xs = true -> prepared_insts xs = i :: tail ->
  exists locs rest, xs = locs ++ i :: rest /\ prepared_insts locs = [] /\
    forallb original_check rest = true /\ prepared_insts rest = tail.
Proof.
  intros All Prep. destruct (split_locations xs) as (locs & rest & -> & Empty & Head).
  rewrite forallb_app in All. apply andb_true_iff in All as [_ All].
  unfold prepared_insts in Prep,Empty. rewrite flat_map_app, Empty in Prep.
  destruct rest as [|j rest]; [discriminate|]. apply andb_true_iff in All as [Keep All].
  assert (Same : prepared_check j = j).
  { destruct (prepared_cases j) as [E|(q & lo & hi & r & al & args & _ & Change)]; [exact E|].
    inversion Change; subst; discriminate. }
  assert (One : prepared_insts (j::rest) = prepared_check j :: prepared_insts rest)
    by (destruct j; try contradiction; reflexivity).
  change (prepared_insts (j::rest) = i::tail) in Prep. rewrite One, Same in Prep.
  injection Prep as -> Eq. exists locs,rest. auto.
Qed.

(** A group that emits one instruction has one selected source
    interval. The block test therefore applies to that entire interval. *)
Lemma original_interval pl b eb pre g post e :
  aligned pl b eb (pre ++ g :: post) -> chosen g = [e] -> forallb original_check (b_insts b) = true ->
  selected_chunk (prepared_insts (source g)) e /\ forallb original_check (source g) = true.
Proof.
  intros (_ & _ & Body & _ & _ & _ & Groups) One All. split.
  - apply Forall_app in Groups as [_ Groups]. apply Forall_cons_iff in Groups as [Pick _].
    unfold interval in Pick. rewrite One in Pick. inversion Pick as [|xs y rest ys Chunk Tail Eq]; subst.
    inversion Tail; subst. now rewrite app_nil_r in *.
  - rewrite Body, flat_map_app in All. cbn [flat_map] in All. rewrite !forallb_app, !andb_true_iff in All. tauto.
Qed.
