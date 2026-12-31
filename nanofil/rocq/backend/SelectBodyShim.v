(** The public shim loads private arguments from the stack into RSI
    and RAX. The stack still holds the original words. We check that
    every [[lower]] in a register also keeps its original value. *)

From Stdlib Require Import List String ZArith Bool.
From Backend Require SelectLocalStart.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Plan Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64AuditWorld Located Gimso SelectRep SelectEntry SelectInstall SelectRetained.
Import ListNotations.
Local Open Scope Z_scope.

Definition unchanged_lower rs arg := match arg with
  | Pointer _ (LocReg short) => match sized_register S64 (reg (reg64 short)) with
    | Some r => movable r && same_source (rs r) (Original r)
    | None => false end
  | _ => true end.

Lemma incoming_same rt c rs v m ro src n addr low : before_setup rt c rs v ->
  forallb (fun entry => unchanged_lower rs (snd entry)) src = true ->
  lookup n src = Some (Pointer addr low) ->
  incoming (World v m ro (fun _ => CNone)) low = incoming (World (call_machine c) m ro (fun _ => CNone)) low.
Proof.
  intros [(Bytes & _ & SP & _) [_ Regs]] All Read.
  assert (Test : unchanged_lower rs (Pointer addr low) = true).
  { induction src as [|[key arg] rest IH]; [discriminate|].
    cbn [forallb snd] in All. apply andb_true_iff in All as [Head Tail].
    cbn [lookup] in Read. destruct (name_eqb n key).
    - now injection Read as ->.
    - now apply IH. }
  destruct low as [short|x|i]; [|reflexivity|].
  2: { change (Some (read_at S64 (bytes v) (get_reg S64 RSP v + 8 + 8*i)) =
      Some (read_at S64 (bytes (call_machine c)) (get_reg S64 RSP (call_machine c) + 8 + 8*i))). now rewrite Bytes,SP. }
  unfold incoming. cbn [unchanged_lower] in Test. destruct (sized_register _ _) as [r|]; [|reflexivity].
  apply andb_true_iff in Test as [Mov Eq]. apply same_source_eq in Eq.
  unfold root_word. cbn [option_map initial]. now rewrite (Regs r Mov),Eq.
Qed.

Lemma preserve w md f st b rt c rs v K m ro : variadic_func f = true ->
  before_setup rt c rs v -> forallb (fun entry => unchanged_lower rs (snd entry)) (body_sources f) = true ->
  SelectRuntime.metadata_kept w (call_machine c) v ->
  incoming_roots w md K m ro (call_machine c) (mkLFrame f st (SelectLocalStart.pending f) None (Enter b None)) ->
  incoming_roots w md K m ro v (mkLFrame f st (SelectLocalStart.pending f) None (Enter b None)).
Proof.
  intros Var Setup Test Meta Roots. unfold incoming_roots in *. cbn [lf_fn] in *. rewrite Var in Roots |- *.
  intros n InP. destruct (Roots n InP) as (addr & low & p & lw & Src & Read & Word & Root).
  exists addr,low,p,lw. split; [exact Src|]. split; [exact Read|]. split.
  - now rewrite (incoming_same _ _ _ _ _ _ _ _ _ _ Setup Test Src).
  - eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
Qed.

(** Moving an argument must preserve the bounds of a pointer as well
    as its address. We check that each pointer keeps its [[lower]]. *)
Lemma recover w md f st b rt c rs v K m ro : variadic_func f = true ->
  before_setup rt c rs v -> forallb (fun entry => unchanged_lower rs (snd entry)) (body_sources f) = true ->
  incoming_roots w md K m ro v (mkLFrame f st (SelectLocalStart.pending f) None (Enter b None)) ->
  incoming_roots w md K m ro (call_machine c) (mkLFrame f st (SelectLocalStart.pending f) None (Enter b None)).
Proof.
  intros Var Setup Test Roots. unfold incoming_roots in *. cbn [lf_fn] in *. rewrite Var in Roots |- *.
  intros n InP. destruct (Roots n InP) as (addr & low & p & lw & Src & Read & Word & Root).
  exists addr,low,p,lw. split; [exact Src|]. split; [exact Read|]. split.
  - now rewrite <- (incoming_same _ _ _ _ _ _ _ _ _ _ Setup Test Src).
  - eapply home_change; [exact Root|reflexivity|auto|auto|auto|].
    destruct Setup as [(Bytes & Map & _) _]. intros x _. now rewrite Bytes,Map.
Qed.
