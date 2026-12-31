(** The [[fast-generic-convention|adapter]] hands control to the private
    function after its prologue. The first instruction may be a copy
    that the compiler erased. The IR must execute that copy before we
    check which operands the next machine instruction can read. *)
From Stdlib Require Import List Bool Relations.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Located Gimso
  SelectTerms SelectRuntime SelectDriver SelectRouting SelectWindows SelectFamilies.
From Backend Require SelectInv.
From Backend Require OpenIR OpenLocated RootPosition RootKind RootPaths RootCut PacketRoot Ledger ProviderDelivery BufferEntry.
Import ListNotations.
Section Driver.
Variable E : OpenIR.effect.
Variable w : world.
Variable md : Syntax.module.
Variable os : list (list (list line)).
Context {rt:linkage} (a:addresses rt (output_lines os)) (ge:genv) (m:routing a).
Variable c : function_call.
Variable test : PacketRoot.adapter c = true.
Let sites := RootKind.support w md os a m.
Let cut := cuts os md.
Let run := run_by m (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md) cut.
Let current := RootCut.current w md os a ge true sites.

(** Each segment keeps the private [[frame]], the public IR path and
    the account of allocations since the public call. A pointer result
    can still owe its caller a move into the destination slot. *)
Definition state skip l p u := exists inner, current skip c inner l p u /\
  OpenLocated.open_reached E md ge c l /\ Ledger.account w (call_memory c) (lc_mem l).
Definition either d l p u := d = c /\ (exists x, site os md x l p) /\
  (state [] l p u \/ exists dest, state [dest] l p u).
Definition at_cut d l p u := d = c /\ cut p = true /\
  ((exists x, site os md x l p /\ fam_silent x = false /\ state [] l p u) \/
   (exists x dest, site os md x l p /\ state [dest] l p u)).

(** An erased copy leaves memory and the program counter unchanged.
    Each such step shortens the list of remaining instructions. *)
Definition silent := forall inner x l p u, site os md x l p ->
  current [] c inner l p u -> OpenLocated.open_reached E md ge c l -> fam_silent x = true ->
  exists y next, lreachable ge (layout_of md) l next /\ site os md y next p /\
    current [] c inner next p u /\ lc_mem next = lc_mem l /\ remaining next < remaining l.

(** We follow erased instructions until we find a machine operation.
    A pending pointer must finish its moves before we can do that. *)
Lemma settle : silent -> forall l p u, cut p = true -> either c l p u ->
  exists next, lreachable ge (layout_of md) l next /\ at_cut c next p u.
Proof.
  intros Step l p u Cut (_ & [x Site] & [Now|[d Pending]]).
  - assert (Advance : forall y t, site os md y t p -> state [] t p u -> ~ fam_silent y = false ->
      exists z next, lreachable ge (layout_of md) t next /\ site os md z next p /\
        state [] next p u /\ remaining next < remaining t).
    { intros y t At (inner & Cur & Path & Bank) Empty.
      destruct (Step inner y t p u At Cur Path (not_false_is_true _ Empty))
        as (z & next & More & Last & After & Mem & Less).
      exists z,next. split; [exact More|]. split; [exact Last|]. split; [|exact Less].
      exists inner. split; [exact After|]. split; [|now rewrite Mem].
      destruct Path as (fuel & init & first & Neg & Start & Prior). exists fuel,init,first.
      split; [exact Neg|]. split; [exact Start|]. eapply rt_trans; [exact Prior|now apply OpenLocated.lift_run]. }
    destruct (normalize_until os md ge (layout_of md) p (fun t => state [] t p u) remaining
      (fun y => fam_silent y = false) ltac:(intro y; destruct (Bool.bool_dec (fam_silent y) false); auto)
      Advance x l Site Now) as (y & next & Path & At & After & Active).
    exists next. split; [exact Path|]. split; [reflexivity|]. split; [exact Cut|]. left. now exists y.
  - exists l. split; [apply rt_refl|]. split; [reflexivity|]. split; [exact Cut|]. right. now exists x,d.
Qed.

(** The prologue already entered the first block. Its execution point
    rules out a second entry and identifies a cut in the listing. *)
Lemma include : silent -> forall l p u, RootPaths.executing l ->
  RootPosition.body E w md os a ge c test true sites [] c l p u ->
  exists next, lreachable ge (layout_of md) l next /\ at_cut c next p u.
Proof.
  intros Step l p u [_ Exec] (_ & [x Site] & inner & [Now|[_ (y & b & bs & st & fuel & base & resume & im & -> & _)]] & Path & Bank); [|contradiction].
  apply (settle Step l p u).
  - destruct Site as [X [_ [_ Match]]]. apply (cut_member os md x p X). unfold matches in Match. cbn zeta in Match.
    destruct (lf_at (lc_frame l)); try contradiction. destruct (action x); tauto.
  - split; [reflexivity|]. split; [now exists x|]. left. now exists inner.
Qed.

(** A call can return into the middle of an instruction. Only the
    result moves may start there. *)
Lemma position inner l p u : current [] c inner l p u -> item_start os md p \/ SelectInv.resume_suffix md os p.
Proof.
  intros [_ _ _ _ _ _ _ _ _ Phase _ _ _]. change (SelectInv.phase w md os a inner l p u) in Phase.
  destruct Phase as [child fr st cs fuel pc v _ _ _ _ (x & X & At & _)|l pc v _ _ Start|l pc v rc d Resume _ _|child f b st cs fuel pc v Entry].
  - left. now exists x.
  - now left.
  - now right.
  - destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & x & im & X & _ & At & _).
    left. now exists x.
Qed.

Definition handles skip (P:plan_item -> nat -> Prop) := forall x l p u inner, site os md x l p -> cut p = true -> reaches m c p u ->
  P x p -> current skip c inner l p u ->
  OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) -> run either c false l p u.

(** The driver settles every leaf before restarting. This keeps the
    proof of each instruction independent of the copies that follow. *)
Lemma again : silent -> handles [] (fun x _ => fam_silent x = false) -> (forall d, handles [d] (fun _ _ => True)) ->
  forall l p u, reaches m c p u -> at_cut c l p u -> run at_cut c false l p u.
Proof.
  intros Step Normal Pending l p u Reach (_ & Cut & State). eapply settle_by; [exact (settle Step)|].
  destruct State as [(x & X & Active & inner & Now & Path & Bank)|(x & d & X & inner & Now & Path & Bank)].
  - exact (Normal x l p u inner X Cut Reach Active Now Path Bank).
  - exact (Pending d x l p u inner X Cut Reach I Now Path Bank).
Qed.
End Driver.
