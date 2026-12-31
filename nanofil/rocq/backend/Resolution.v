(** A direct call can bypass its local [[thunk]] when another file
    exports the implementation. We search every file in the same link
    unit for that definition. Names absent from the relocation table
    keep the address that the caller's symbol table assigns them. *)
From Stdlib Require Import List String ZArith Bool.
From Backend Require Import Asm Amd64ProcedureLoop Amd64Flow Amd64File
  ImageEnvironment SelectCrossEdge FunctionImage.
From Backend Require ImageFold ImageLines SelectImport.
From Backend Require Import Ownership.
From Backend Require ImageBuild Placement.
Import ListNotations.
Local Open Scope Z_scope.

Definition weak_name l := match l with Dir (DWeak (LSym s)) => [s] | _ => [] end.
Definition alias l := match l with
  | Dir (DSet (LSym s) (ELit (LSym t))) => [(s,t)] | _ => [] end.
Lemma alias_spec ls s t : In (s,t) (flat_map alias ls) <->
  In (Dir (DSet (LSym s) (ELit (LSym t)))) ls.
Proof.
  rewrite in_flat_map. split.
  - intros (l & H & E). destruct l as [| | |d]; try contradiction.
    destruct d; try contradiction. destruct s0; try contradiction. destruct e as [a|]; try contradiction.
    destruct a; try contradiction. destruct E as [E|[]]. injection E as -> ->. exact H.
  - intro H. eexists. split; [exact H|now left].
Qed.
Definition has ls l := if in_dec ImageFold.line_dec l ls then true else false.
Lemma has_spec ls l : has ls l = true <-> In l ls.
Proof. unfold has. destruct (in_dec _ _ _); intuition discriminate. Qed.
Definition eq_addr (x y : option Z) := match x,y with
  | Some a,Some b => Z.eqb a b | None,None => true | _,_ => false end.
Lemma eq_spec x y : eq_addr x y = true <-> x = y.
Proof. destruct x,y; cbn; try rewrite Z.eqb_eq; intuition congruence. Qed.

Section Image.
Variable T : ImageEnvironment.table.
Variable base : Z.
Variable listing : nat -> list line.
Variable points : nat -> ImageLines.rows.
Variable count : nat.
Variable units : nat -> nat.
Variable patches : nat -> list (string * Z).
Variable choose : Fin.t count -> Z -> option string.
Local Abbreviation id := (Fin.t count).
Let idx := number count.
Let ids := enumerate count.
Let body i := listing (idx i).
Let unit_of i := units (idx i).
Let global := locate count points base.
Let pc i p := base + ImageLines.offset (points (idx i)) p.
Definition resolve i s := match find (fun e => String.eqb s (fst e)) (patches i) with
  | Some (_,x) => Some x | None => symbol T i s end.
Let rel i := resolve (idx i).
Definition keys i := flat_map weak_name (body i) ++ map fst (patches (idx i)).
Definition weak i s := if has (body i) (Dir (DWeak (LSym s))) && has (body i) (Dir (DHidden (LSym s)))
  then label_pc (body i) s else None.
Definition targets i s := flat_map (fun j =>
  if negb (Fin.eqb i j) && Nat.eqb (unit_of i) (unit_of j) && has (body j) (Dir (DGlobl (LSym s))) then
    flat_map (fun st => if String.eqb s (fst st) then
      match label_pc (body j) (snd st) with Some q => [(j,q)] | _ => [] end else []) (flat_map alias (body j))
  else []) ids.
Definition misses i x := match ImageLines.lookup (points (idx i)) (x-base) with None => true | _ => false end.
Definition exclusive j q := let x := pc j q in
  match global x with Some (k,r) => Fin.eqb j k && Nat.eqb q r | None => false end &&
  forallb (fun k => Fin.eqb j k || misses k x) ids.
Definition ordinary i p x := if x =? pc i p then
  match global x with Some _ => true | None => false end else
  match global x, ImageBuild.helper T listing count choose i x with
  | None,Some key => negb (String.eqb key "_setjmp"%string) && forallb (fun j => misses j x) ids | _,_ => false end.
Definition test i s := match weak i s with
  | None => eq_addr (rel i s) (symbol T (idx i) s)
  | Some p => match rel i s with
    | None => false
    | Some x => match targets i s with
      | [] => ordinary i p x
      | [(j,q)] => (x =? pc j q) && exclusive j q
      | _ => false end && forallb (fun j => if Nat.eqb (unit_of i) (unit_of j) then
          match weak j s with Some _ => eq_addr (rel j s) (Some x) | None => true end else true) ids
    end end.
Definition check := forallb (fun i => unique (map fst (patches (idx i))) && forallb (test i) (keys i)) ids.

(** The checker visits only declared weak names and explicit relocations.
    Every other name takes the default branch by construction. *)
Lemma defaulted i s : ~ In s (keys i) -> weak i s = None /\ rel i s = symbol T (idx i) s.
Proof.
  intro Absent. split.
  - unfold weak. destruct (has _ _) eqn:W; [|reflexivity]. exfalso. apply Absent.
    apply in_or_app. left. apply in_flat_map. apply has_spec in W. eexists. split; [exact W|now left].
  - unfold rel,resolve. destruct (find _ _) as [[t x]|] eqn:F; [|reflexivity].
    apply find_some in F as [Hit Eq]. apply String.eqb_eq in Eq. exfalso. apply Absent.
    apply in_or_app. right. rewrite Eq. now apply in_map.
Qed.
Hypothesis Good : check = true.
Lemma inspected i s : test i s = true.
Proof.
  destruct (in_dec string_dec s (keys i)) as [InKeys|Missing].
  - pose proof (proj1 (forallb_forall _ _) Good i (full _ i)) as C.
    exact (proj1 (forallb_forall _ _) (proj2 (proj1 (andb_true_iff _ _) C)) s InKeys).
  - destruct (defaulted _ _ Missing) as [W R]. unfold test. rewrite W. now apply eq_spec.
Qed.

Variable source : nat -> Syntax.module.
Hypothesis Accepted : ImageBuild.check T base source listing points count = true.
Variable H : helpers.
Variable imports : id -> SelectImport.imports.
Let image := ImageBuild.files T base source listing points count Accepted choose H imports.
Let over := overrides image unit_of.
Let away := bound_outside image global unit_of rel.
Lemma entry_spec i s p : weak i s = Some p <-> weak_entry image i s p.
Proof.
  change (weak i s = Some p <-> In (Dir (DWeak (LSym s))) (body i) /\ In (Dir (DHidden (LSym s))) (body i) /\
    label_pc (body i) s = Some p).
  unfold weak. rewrite <- !has_spec. destruct (has _ _), (has _ _); cbn [andb]; intuition discriminate.
Qed.
Lemma target_spec i s p j q : weak i s = Some p ->
  (In (j,q) (targets i s) <-> over i s j q).
Proof.
  intro W. unfold targets. rewrite in_flat_map. split.
  - intros (k & _ & Hit). destruct (_ && _)%bool eqn:C; [|contradiction].
    rewrite !andb_true_iff, negb_true_iff, <-not_true_iff_false, Fin.eqb_eq, Nat.eqb_eq, has_spec in C.
    destruct C as [[Ne Unit] G]. apply in_flat_map in Hit as ([v u] & SetLine & Hit).
    cbn [fst snd] in Hit. destruct (String.eqb s v) eqn:E; [|contradiction].
    apply String.eqb_eq in E. subst v. destruct (label_pc _ _) eqn:F; [|contradiction].
    destruct Hit as [Eq|[]]. injection Eq as -> ->. split; [exact Ne|]. split; [exact Unit|].
    split; [exists p; now apply entry_spec|]. split; [exact G|]. exists u. split; [now apply alias_spec|exact F].
  - intros (Ne & Unit & _ & G & u & D & F). exists j. split; [apply full|].
    assert (C : negb (Fin.eqb i j) && Nat.eqb (unit_of i) (unit_of j) && has (body j) (Dir (DGlobl (LSym s))) = true).
    { rewrite !andb_true_iff, negb_true_iff, <-not_true_iff_false, Fin.eqb_eq, Nat.eqb_eq, has_spec. now repeat split. }
    rewrite C. apply in_flat_map. exists (s,u). split; [now apply alias_spec|].
    change (label_pc (body j) u = Some q) in F. cbn [fst snd]. rewrite String.eqb_refl,F. now left.
Qed.
Lemma miss i x : misses i x = true -> line_at (addr (image i)) x = None.
Proof.
  change (misses i x = true -> ImageLines.lookup (points (idx i)) (x-base) = None).
  unfold misses. destruct (ImageLines.lookup _ _); easy.
Qed.
Lemma single j q : exclusive j q = true -> unique_line image global j q.
Proof.
  unfold exclusive. rewrite andb_true_iff. intros [Own Rest]. split.
  - destruct (global (pc j q)) as [[k r]|] eqn:E; [|discriminate].
    rewrite andb_true_iff, Fin.eqb_eq, Nat.eqb_eq in Own. destruct Own as [-> ->]. exact E.
  - intros k Ne. apply miss. pose proof (proj1 (forallb_forall _ _) Rest k (full _ k)) as C.
    apply orb_true_iff in C as [Eq|M]; [now apply Fin.eqb_eq in Eq|exact M].
Qed.

Lemma agree i j s p q : unit_of i = unit_of j -> weak_entry image i s p -> weak_entry image j s q ->
  rel j s = rel i s.
Proof.
  intros U A B. apply entry_spec in A. apply entry_spec in B.
  pose proof (inspected i s) as C. unfold test in C. rewrite A in C.
  destruct (rel i s); [|discriminate]. apply andb_true_iff in C as [_ C].
  apply forallb_forall with (x:=j) in C; [|apply full].
  rewrite U,Nat.eqb_refl,B in C. now apply eq_spec.
Qed.

(** Without a unique override, the call either stays at the local
    address or enters a helper outside every file. We keep the lookup
    result so that another reader can distinguish these cases. *)
Lemma decide i s p : weak_entry image i s p ->
  (exists j q, over i s j q /\ unique_line image global j q /\ rel i s = Some (pc j q) /\
    forall k r, over i s k r -> k = j /\ r = q) \/
  ((forall j q, ~ over i s j q) /\ rel i s = Some (pc i p) /\ global (pc i p) <> None) \/
  exists x, away i s x.
Proof.
  intro Entry. pose proof (proj2 (entry_spec _ _ _) Entry) as W.
  pose proof (inspected i s) as C. unfold test in C. rewrite W in C.
  destruct (rel i s) as [x|] eqn:R in C; [|discriminate]. apply andb_true_iff in C as [C _].
  destruct (targets i s) as [|[j q] [|v rest]] eqn:E in C; try discriminate.
  - assert (No : forall k r, ~ over i s k r).
    { intros k r O. apply (target_spec _ _ _ _ _ W) in O. rewrite E in O. contradiction. }
    right. unfold ordinary in C. destruct (x =? pc i p) eqn:Here.
    + apply Z.eqb_eq in Here. subst x. left. split; [exact No|]. split; [exact R|].
      destruct (global _); discriminate.
    + apply Z.eqb_neq in Here. destruct (global x) eqn:M; [discriminate|].
      destruct (ImageBuild.helper _ _ _ _ _ _) as [key|] eqn:Key; [|discriminate].
      apply andb_true_iff in C as [Native C]. apply negb_true_iff, String.eqb_neq in Native.
      right. exists x,p,key. refine (conj Entry (conj No (conj R (conj Here (conj M (conj _ (conj Key Native))))))).
      intro k. apply miss. exact (proj1 (forallb_forall _ _) C k (full _ k)).
  - apply andb_true_iff in C as [Eq One]. apply Z.eqb_eq in Eq. subst x.
    left. exists j,q. split.
    + apply (target_spec _ _ _ _ _ W). rewrite E. now left.
    + split; [now apply single|]. split; [exact R|]. intros k r O.
      apply (target_spec _ _ _ _ _ W) in O. rewrite E in O. destruct O as [Eq|[]]. now injection Eq as -> ->.
Qed.

Theorem linked : image_linked image global unit_of rel.
Proof.
  split.
  - intros i s. destruct (weak i s) as [p|] eqn:W.
    + apply entry_spec in W. destruct (decide i s p W) as [O|[[No [R _]]|Out]].
      * now left.
      * right. left. split; [exact No|]. rewrite R. symmetry. exact (@Amd64File.linked _ _ (addr (image i)) s p (proj2 (proj2 W))).
      * right. right. exact Out.
    + right. left. split.
      * intros j q (_ & _ & [p E] & _). apply entry_spec in E. congruence.
      * pose proof (inspected i s) as C. unfold test in C. rewrite W in C. exact (proj1 (eq_spec _ _) C).
  - split.
    + intros i j s p q U A B I J X Y. pose proof (agree _ _ _ _ _ U A B) as E.
      destruct (decide _ _ _ A) as [(k & r & O & _)|[(_ & R & _)|[x Out]]];
        [contradiction (I k r O)| |contradiction (X x Out)].
      destruct (decide _ _ _ B) as [(k & r & O & _)|[(_ & S & _)|[x Out]]];
        [contradiction (J k r O)| |contradiction (Y x Out)].
      rewrite R,S in E. injection E as Eq. exact (eq_sym Eq).
    + intros i j s x q U (p & key & A & _ & R & _ & Miss & _) B.
      pose proof (agree _ _ _ _ _ U A B) as E. rewrite R in E.
      destruct (decide _ _ _ B) as [(k & r & _ & [Loc _] & S & _)|[(_ & S & Hit)|[y Out]]].
      * rewrite S in E. injection E as <-. change (global (pc k r) = Some (k,r)) in Loc. congruence.
      * rewrite S in E. injection E as <-. contradiction.
      * assert (Y : rel j s = Some y) by (destruct Out as (? & ? & _ & _ & Y & _); exact Y).
        rewrite Y in E. now injection E as <-.
Qed.

Theorem combined pairs :
  Placement.check T base source listing points count units resolve pairs = true ->
  library_sound T H -> (forall i, built (image i)) /\ placed image global unit_of rel /\
    image_linked image global unit_of rel.
Proof.
  intros Place Library. split; [exact (ImageBuild.sound _ _ _ _ _ _ Accepted choose H imports Library)|].
  split; [exact (Placement.placement _ _ _ _ _ _ _ _ _ Accepted choose H imports Place)|exact linked].
Qed.
End Image.
