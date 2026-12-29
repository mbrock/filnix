(** To swap two values, the processor must save one before it
    overwrites it. We check that each [[phi]] receives the value its
    source held before the first move. When a 32-bit value stays in
    its register, we make no assumption about the high bits. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Syntax Values Semantics.
From Backend Require Import Asm Layout Regs RegsProof Amd64Word Amd64Memory Amd64Machine Amd64File
  Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment
  SelectMoves SelectSpill SelectGoto SelectPhiLiteral SelectPhiBindings SelectMemoryALU SelectFlightInputs SelectMoveLine.
From Backend Require SelectHomes.
Import ListNotations.
Local Open Scope Z_scope.

(** A [[phi]] that narrows a long integer to a word needs a 32-bit
    move even when the allocator gives the two names the same home.
    Only a word that was already narrow can skip that move. *)
Inductive origin := Literal (x : literal) | Source (half : bool) (src : home) | LowWord (src : home)
  | SingleSource (src : home) | SingleConstant (n : Z).
Definition primary k h := match k with Single => SingleSource h | _ => Source (class_eqb k W) h end.
Definition loc h := match h with HReg r => PmReg r | HSlot d => PmSlot d | _ => PmCycleTmp end.
Definition move (op : home * origin) := let '(h,o) := op in match o with
  | Literal x => mkPMove (narrow x) false (loc h) (PsConst (number x))
  | SingleConstant n => mkPMove true false (loc h) (PsConst n)
  | LowWord src | SingleSource src => mkPMove true false (loc h) (PsLoc (loc src))
  | Source half src => mkPMove (half && negb (SelectHomes.same_home h src)) false (loc h) (PsLoc (loc src)) end.
Definition physical_home h := match h with HGhost _ _ => false | _ => true end.
Definition real (op : home * origin) := physical_home (fst op) &&
  match snd op with Source _ h | LowWord h | SingleSource h => physical_home h | _ => true end.

Definition schedule pm ops lines :=
  let ms := map move ops in
  forallb real ops && separate (map fst ops) && forallb (checked pm) lines &&
    (if same_lines lines (compile_pmoves ms) then true else false).

Lemma loc_eq h g : physical_home h = true -> loc h = loc g -> h = g.
Proof. destruct h,g; discriminate || congruence || (cbn;congruence). Qed.

Lemma well_formed ops u : forallb real ops = true -> NoDup (map fst ops) -> pmove_list_wf (snapshot u) (map move ops).
Proof.
  assert (Canon : pm_mach_canonical (snapshot u)).
  { intros [r|d|]; [apply get_reg_range|apply read_at_range|apply get_reg_range]. }
  induction ops as [|[h x] tail IH]; [intros;repeat split;auto;try constructor;apply Canon|].
  intros All Sep. apply andb_true_iff in All as [Ok Rest]. apply andb_true_iff in Ok as [H X].
  inversion Sep as [|? ? Fresh Dist]; subst. destruct (IH Rest Dist) as (_ & Unique & Spare & Valid).
  cbn [fst] in H,Fresh. split; [exact Canon|]. split.
  - cbn [map]. constructor; [|exact Unique]. intros Hit. apply in_map_iff in Hit as (mv & Eq & InM).
    apply in_map_iff in InM as ([g y] & <- & Member).
    apply Fresh. apply in_map_iff. exists (g,y). split; [|exact Member]. symmetry. apply loc_eq; [exact H|].
    destruct x,y; now symmetry.
  - destruct h as [r|d|],x as [a|half [q|e|]|[q|e|]|[q|e|]|z]; try discriminate.
    all: cbn [map loc_read_in_pmoves move loc pmv_src pm_loc_eqb]; split; [exact Spare|constructor; [|exact Valid]].
    all: unfold pmove_wf; cbn [move loc pmv_dst pmv_src pmv_src_w]; split; [discriminate|exact I || discriminate].
Qed.

Definition aligned h := match h with HSlot d => d mod 8 = 0 | HReg _ => True | _ => False end.
Definition incoming s u h o := match o with
  | Literal x => bits x
  | SingleConstant n => wrap S32 n
  | LowWord src | SingleSource src => wrap S32 (SelectMoves.bits s u src)
  | Source half src => wrap (width (half && negb (SelectHomes.same_home h src))) (SelectMoves.bits s u src) end.

Definition assigned_bits s u v ops :=
  (forall h o, In (h,o) ops -> aligned h -> SelectMoves.bits s v h = incoming s u h o) /\
  (forall h, ~ In h (map fst ops) -> aligned h -> SelectMoves.bits s v h = SelectMoves.bits s u h).

Lemma initial rc s u : frame rc s u -> follows s (snapshot u) u.
Proof.
  intros [BP _]. split; [intros [r| |];reflexivity|]. intros d _. cbn [snapshot pm_slot]. now rewrite BP.
Qed.

Lemma follows_bits s m u h : follows s m u -> aligned h -> pm_mach_env m (loc h) = SelectMoves.bits s u h.
Proof. intros [Regs Slots] Al. destruct h as [r|d|]; [exact (Regs (PrHReg r))|exact (Slots d Al)|contradiction]. Qed.

Lemma scheduled {rt code} (a : addresses rt code) c lo l sy f pl rc s u ops lines :
  let pm := allocated_placement f pl rc in
  allocated_context sy f pl = Some rc -> within c s -> frame rc s u -> frame_slots pm rc s u ->
  schedule pm ops lines = true ->
  trace a c lo l lines u (fun v => frame rc s v /\ mapped v = mapped u /\ local_bytes s u v /\ assigned_bits s u v ops).
Proof.
  intros pm Ctx Bounds Frame Free Check. unfold schedule in Check. cbn zeta in Check. rewrite !andb_true_iff in Check.
  destruct Check as [[[Real Sep] Good] Eq]. destruct (same_lines _ _) as [->|]; [|discriminate].
  pose proof (well_formed ops u Real (proj1 (separate_ok _ Sep))) as Wf.
  destruct (compile_pmoves_sound (fun _ => 0) _ _ Wf) as (last & Run & _ & Simul).
  pose proof (initial _ _ _ Frame) as Init. rewrite <- (app_nil_r (compile_pmoves _)).
  eapply trace_app; [exact (transfer_lines a c lo l pm rc s Bounds _ _ _ _ Frame Init (present_ok _ _ _ _ _ _ Ctx Free) Good Run)|].
  intros v (End & Map & Private & Final). split; [exact End|]. split; [exact Map|]. split; [exact Private|].
  assert (Read : forall h, aligned h -> SelectMoves.bits s v h =
      simul_pmoves (fun _ => 0) (pm_mach_env (snapshot u)) (map move ops) (loc h)).
  { intros h Al. rewrite <- (follows_bits _ _ _ _ Final Al). apply Simul. destruct h; discriminate || contradiction. }
  split.
  - intros h o I Al. rewrite Read by exact Al. unfold simul_pmoves.
    pose proof (find_pmove_dst_in _ _ (proj1 (proj2 Wf)) (in_map move _ _ I)) as Hit.
    replace (pmv_dst (move (h,o))) with (loc h) in Hit by now destruct o. rewrite Hit.
    apply forallb_forall with (x:=(h,o)) in Real; [|exact I].
    apply andb_true_iff in Real as [_ G]. destruct o as [x|half g|g|g|z]; [destruct x as [[|] n|];reflexivity| | | |reflexivity].
    all: assert (Src : pm_mach_env (snapshot u) (loc g) = SelectMoves.bits s u g) by
      (destruct g; try discriminate; [reflexivity|]; cbn [loc snapshot pm_mach_env pm_slot]; now rewrite (proj1 Frame)).
    all: unfold incoming; rewrite <- Src; cbn [move pmv_half pmv_src]; try reflexivity.
    destruct (half && _); reflexivity.
  - intros h Miss Al. rewrite Read by exact Al. unfold simul_pmoves. rewrite (proj2 (find_pmove_dst_none _ _)).
    + now apply follows_bits.
    + rewrite map_map. intros Hit. apply in_map_iff in Hit as ([g o] & Same & I). apply Miss. apply in_map_iff.
      exists (g,o). split; [|exact I]. symmetry. apply loc_eq; [destruct h;reflexivity || contradiction|destruct o;now symmetry].
Qed.
