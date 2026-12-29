(** A machine word can hold an address, an integer, or a pointer's
    [[lower]]. A move copies the cell as well as its bits. In particular,
    copying a lower preserves the address the collector left in the
    source slot, even after the program freed the object. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Located LocatedNeed SelectRep SelectFragment SelectMoves SelectPhiLiteral SelectMoveSchedule.
Import ListNotations.
Local Open Scope Z_scope.

Definition copied (st : store) o := match o with
  | Literal x => result x | Source _ g | SingleSource g => st g
  | SingleConstant n => CWord (WInt (wrap S32 n))
  | LowWord g => CNarrow (wrap S32 (match st g with CWord (WInt i) => i | _ => 0 end)) end.

Definition installed (st last : store) ops :=
  (forall h o, In (h,o) ops -> last h = copied st o) /\
  (forall h, ~ In h (map fst ops) -> last h = st h).

Lemma install st ops : NoDup (map fst ops) -> exists last, installed st last ops.
Proof.
  induction ops as [|[h o] tail IH]; intro Dist.
  - exists st. split; [intros g x []|reflexivity].
  - inversion Dist as [|? ? Fresh Rest]; subst. destruct (IH Rest) as (mid & Hit & Miss).
    destruct (replace_cell mid h (copied st o)) as (last & Other & New). exists last. split.
    + intros g x [Eq|InT]; [now injection Eq as <- <- |]. rewrite Other; [now apply Hit|].
      intros ->. exact (Fresh (in_map fst _ _ InT)).
    + intros g Free. rewrite Other; [apply Miss;intro I;apply Free;now right|intros ->;apply Free;now left].
Qed.

Lemma encoding pm rc s st u n k h : body pm rc s st u -> In (n,k) (pm_temps pm) ->
  occupies pm n k h -> physical_home h = true -> encodes (st h) (SelectMoves.bits s u h).
Proof.
  intros Rep T Occ Real. pose proof (body_homes _ _ _ _ _ Rep n k h T Occ) as H.
  destruct h; [exact (proj2 H)|exact (proj2 (proj2 (proj2 H)))|discriminate].
Qed.

Lemma full s u h : wrap S64 (SelectMoves.bits s u h) = SelectMoves.bits s u h.
Proof. destruct h; [apply wrap_small,get_reg_range|apply wrap_small,read_at_range|reflexivity]. Qed.

Definition licensed pm l s (st : store) u o :=
  (forall h, encodes (copied st o) (incoming s u h o)) /\
  (forall cap, copied st o = CCap cap -> o = Literal NullLower \/
    exists n ptr off, o = Source false (HSlot off) /\ In (n,P) (pm_temps pm) /\
      needed (lf_fn (lc_frame l)) (lf_at (lc_frame l)) n /\ read_temp pm st n P = Some (WPtr ptr) /\
      ptr_cap ptr = cap /\ pm_lower pm n = HSlot off).

Lemma literal_ok pm l s st u x : licensed pm l s st u (Literal x).
Proof.
  split; [intros h|intros cap E; destruct x as [[|] z|];discriminate || now left].
  pose proof (fits_cell x) as H. unfold bits in H. rewrite wrap_wider in H by (destruct (narrow x);cbn;lia). exact H.
Qed.

(** A single-precision number takes 32 bits, but its stack slot holds
    64 bits. When a [[phi]] copies the number, the processor clears
    the upper 32 bits so that the whole slot agrees with the value. *)
Lemma primary_ok pm l rc s st u n k x : body pm rc s st u -> In (n,k) (pm_temps pm) ->
  physical_home (pm_home pm n) = true -> read_temp pm st n k = Some x -> word_at_class k x = Some x ->
  licensed pm l s st u (primary k (pm_home pm n)).
Proof.
  intros Rep T Real Read Class. pose proof (encoding _ _ _ _ _ _ _ _ Rep T (or_introl eq_refl) Real) as Enc.
  unfold read_temp in Read. split.
  - intros h. destruct k; cbn [primary copied incoming class_eqb andb width]; try (rewrite full; exact Enc).
    + destruct (st (pm_home pm n)); try discriminate. cbn [encodes] in *.
      destruct (SelectHomes.same_home h (pm_home pm n)); rewrite wrap_narrower by (cbn;lia); exact Enc.
    + destruct (st (pm_home pm n)) as [[i| |]| |]; try discriminate; try contradiction.
      injection Read as <-. injection Class as Eq. cbn [encodes] in *. now rewrite Enc.
  - intros cap E. destruct k; cbn [primary copied] in E; rewrite E in Read; discriminate.
Qed.

Lemma finish_cells pm lo l rc s st last u v ops results : lo_place lo (lf_fn (lc_frame l)) = pm ->
  lf_store (lc_frame l) = st -> body pm rc s st u -> frame rc s v -> installed st last ops ->
  assigned_bits s u v ops -> (forall h o, In (h,o) ops -> licensed pm l s st u o) ->
  (forall n, In n results -> In (pm_lower pm n) (map fst ops)) ->
  (forall h o, In (h,o) ops -> (exists n k, In (n,k) (pm_temps pm) /\ pm_home pm n = h) \/
    exists n cap, pm_lower pm n = h /\ copied st o = CCap cap) ->
  body pm rc s last v /\ inherits st last /\ slot_flow lo s l u last v results.
Proof.
  intros Place Store Rep Frame [Hit Miss] [Bits Same] Good Defined Target.
  assert (Enc : forall h, aligned h -> encodes (st h) (SelectMoves.bits s u h) -> encodes (last h) (SelectMoves.bits s v h)).
  { intros h Al Old. destruct (in_dec home_dec h (map fst ops)) as [InH|Free].
    - apply in_map_iff in InH as ([g o] & Eq & I). cbn [fst] in Eq. subst h.
      rewrite (Hit _ _ I),(Bits _ _ I Al). exact (proj1 (Good _ _ I) g).
    - now rewrite (Miss _ Free),(Same _ Free Al). }
  split.
  - constructor; [|exact Frame]. intros n k h T Occ. pose proof (body_homes _ _ _ _ _ Rep n k h T Occ) as Old.
    destruct h as [r|d|]; [split; [exact (proj1 Old)|exact (Enc (HReg r) I (proj2 Old))]| |exact I].
    destruct Old as (K & D & Al & E). exact (conj K (conj D (conj Al (Enc (HSlot d) Al E)))).
  - split.
    + intros h cap Cell Nonnull. destruct (in_dec home_dec h (map fst ops)) as [InH|Free].
      * apply in_map_iff in InH as ([g o] & Eq & I). cbn [fst] in Eq. subst h. rewrite (Hit _ _ I) in Cell.
        destruct (proj2 (Good _ _ I) cap Cell) as [->|(n & ptr & off & -> & _)]; [now injection Cell as <- |now exists (HSlot off)].
      * exists h. now rewrite <- (Miss _ Free).
    + split.
      { intros d Al Away. rewrite Place in Away |- *.
        destruct (in_dec home_dec (HSlot d) (map fst ops)) as [InH|Free]; [|left; exact (Same _ Free Al)].
        apply in_map_iff in InH as ([g o] & Eq & I). cbn [fst] in Eq. subst g.
        rewrite (Hit _ _ I). destruct (Target _ _ I) as [(n & k & T & Addr)|Low]; [now elim (Away n k T Addr)|now right]. }
      intros n d cap Lower Al Cell. rewrite Place in Lower. destruct (in_dec home_dec (HSlot d) (map fst ops)) as [InH|Free].
      * apply in_map_iff in InH as ([g o] & Eq & I). cbn [fst] in Eq. subst g. rewrite (Hit _ _ I) in Cell.
        pose proof (Bits _ _ I Al) as Value. right. rewrite Place,Store.
        destruct (proj2 (Good _ _ I) cap Cell) as [->|(src & ptr & off & -> & T & Need & R & C & L)].
        -- right. injection Cell as <-. exact (conj eq_refl Value).
        -- left. exists src,ptr,off. cbn [incoming andb width] in Value. rewrite full in Value. auto 8.
      * left. split; [intro Def;apply Free;rewrite <- Lower;now apply Defined|exact (Same _ Free Al)].
Qed.
