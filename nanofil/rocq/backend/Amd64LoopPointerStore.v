(** In an ordinary pointer store, the code that updates
    memory runs after two possible calls. We follow a write
    in the procedure trace back to the reload, then to the
    [[check]] that admitted this visit to the store.

    The helpers may clobber the scratch registers. We require
    the address and the [[lower]] bound to remain available
    in their allocated homes. The two writes then use the
    checked address and its offset from that lower bound. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Frame Amd64Flight
  Amd64Access Amd64Guarded Amd64Gimso Amd64Procedure Amd64ProcedureFlow Amd64LoopTrace
  Amd64LoopPredecessor Amd64LoopGuard Amd64LoopOperand Amd64StoreEffects
  Amd64LoopPointerEntry Amd64LoopPointerPath Amd64LoopPointerTransfer
  Amd64LoopPointerInvariant Amd64LoopPointerReload.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Finding the last entry

    The instructions from the reload through the write have
    no labels between them. Their distance in the trace is
    therefore exactly their distance in the assembly. *)

Local Lemma positions rt hs entry code s tr pc body j len out :
  loop_trace rt hs entry code s tr -> placed_at code pc body ->
  Forall instruction_only body -> len <= List.length body ->
  nth_error tr (j + len) = Some (Z.of_nat (pc + len),out) ->
  forall n i u, j <= n <= j + len -> nth_error tr n = Some (i,u) ->
    (Z.of_nat pc <= i <= Z.of_nat (pc + len))%Z.
Proof.
  intros Run Placed Lines. revert out.
  induction len as [|len IH]; intros out Bound Last n i u Range At.
  - replace n with (j + 0) in At by lia. rewrite Last in At. injection At as <- _. lia.
  - destruct (Nat.eq_dec n (j + S len)) as [->|Earlier].
    + rewrite Last in At. injection At as <- _. lia.
    + destruct (nth_error body len) as [l|] eqn:Here.
      2: { apply nth_error_None in Here. lia. }
      pose proof (Placed _ _ Here) as Line. apply nth_error_In in Here.
      rewrite Forall_forall in Lines. specialize (Lines _ Here).
      destruct l as [| |op suffix args|]; try contradiction.
      rewrite !Nat.add_succ_r in Last.
      destruct (loop_predecessor _ _ _ _ _ _ _ _ _ _ _ _ Run Last Line)
        as (k & input & Eq & Prev & _).
      injection Eq as <-. specialize (IH input ltac:(lia) Prev n i u ltac:(lia) At). lia.
Qed.

Local Lemma to_write rc p v address :
  Forall instruction_only (destinations rc p ++ write_setup rc v address).
Proof.
  apply Forall_app. split.
  - pose proof (destination_lines rc p) as Lines.
    rewrite Forall_forall in Lines |- *. intros l Member. exact (proj1 (Lines _ Member)).
  - pose proof (setup_path rc v address RAX (or_introl eq_refl)) as Path.
    induction Path; constructor; auto. exact I.
Qed.

Definition store_raw rc b index v p :=
  rraw_access rc b index (AStorePointer 0 v (AtValue (Tmp p)) Validate.store_effects).

Local Lemma find_reload rt hs entry pre rc b index v p address post s tr n out :
  let cx := rc_cx rc in
  let raw := store_raw rc b index v p in
  let code := pre ++ raw ++ post in
  let lo := List.length pre in
  let hi := lo + List.length raw in
  let pc := lo + List.length (prepare_lines cx b index v p) in
  let pos := lo + write_offset rc b index v p address in
  loop_trace rt hs entry code s tr ->
  nth_error tr n = Some (Z.of_nat pos,out) ->
  exists j first,
    j <= n /\ nth_error tr j = Some (Z.of_nat pc,first) /\
    stays_inside lo hi tr j n /\
    forall a base off,
      let start := at_event s tr j in
      let aux := read_at S64 (bytes start) (slot_address off start) in
      slots_laid_out cx -> frame_encodable cx -> slot cx KAux = Some off ->
      rooted rc p a base start ->
      ready_to_write a base aux (at_event s tr n).
Proof.
  intros cx raw code lo hi pc pos Run Seen.
  set (before := pre ++ prepare_lines cx b index v p).
  set (body := destinations rc p ++ write_setup rc v address).
  set (rest := if address then transfer_line WriteAddress :: post else writes ++ post).
  assert (Len : List.length before = pc) by (unfold before; now rewrite length_app).
  assert (Full : code = before ++ destinations rc p ++ source_moves rc v ++ writes ++ post).
  { unfold code, before, raw, store_raw. rewrite store_body. now rewrite <- !app_assoc. }
  assert (Split : code = before ++ body ++ rest).
  { rewrite Full. unfold body, write_setup, rest, writes. destruct address; now rewrite <- !app_assoc. }
  assert (Place : placed_at code pc body).
  { rewrite <- Len, Split. apply placed_in_piece. }
  assert (Index : pos = pc + List.length body).
  { unfold pos, pc, body, cx. rewrite write_offset_eq, length_app. lia. }
  assert (At : nth_error tr n =
    Some (Z.of_nat (List.length before + List.length (destinations rc p) +
      List.length (write_setup rc v address)),out)).
  { rewrite Index in Seen. unfold body in Seen. now rewrite length_app, Nat.add_assoc, <- Len in Seen. }
  pose proof Run as Run'. rewrite Full in Run'.
  destruct (write_reloaded rt hs entry before rc p v address post s tr n out Run' At)
    as (j & first & Count & First & Reload).
  rewrite Len in First.
  assert (Distance : n = j + List.length body).
  { unfold body. now rewrite length_app, Nat.add_assoc. }
  exists j,first. split; [lia|]. split; [exact First|]. split; [|exact Reload].
  assert (Start : lo < pc).
  { unfold pc, prepare_lines, pointer_store_effect, aux_of_lower. cbn [app List.length]. lia. }
  assert (End : pos < hi).
  { pose proof (transfer_position _ _ _ _ _ _ (write_site rc b index v p address)) as Line.
    assert (Bound : write_offset rc b index v p address < List.length raw)
      by (apply nth_error_Some; unfold raw, store_raw; now rewrite Line).
    unfold pos, hi. lia. }
  rewrite Distance, Index in Seen. rewrite Distance.
  intros m i u Range At'.
  pose proof (positions _ _ _ _ _ _ _ _ _ _ _ Run Place (to_write rc p v address)
    (Nat.le_refl _) Seen _ _ _ Range At'). lia.
Qed.

(** ## The destination after the guard

    The guard leaves the allocated homes untouched when it
    admits the store. We combine that fact with preservation
    through the branches and helper calls. *)

Local Lemma through_guard rt hs rc p a base c prefix raw failure size rights al m s t :
  guarded rt hs s prefix raw failure m a base c size rights al Validate.XPtr Write ->
  access_res m a c size rights al = Some ok ->
  run_flow rt hs prefix s = Some (None,t,[]) ->
  rooted rc p a base s -> rooted rc p a base t.
Proof.
  intros (u & [Map Reg] & Bytes & _ & _ & Branch) Pass Flow.
  rewrite Pass in Branch. rewrite (proj1 Branch) in Flow. injection Flow as <-.
  apply Amd64LoopPointerInvariant.same_homes; try assumption.
  - apply Reg; discriminate.
  - intros []; apply Reg; discriminate.
Qed.

Definition write_result (address : bool) a base aux s t :=
  if address then writes_word s t a R9
  else writes_word s t (wrap S64 (aux + wrap S64 (a - base))) RSI.

(** The address write goes to the checked pointer. The shadow
    write uses the same displacement from the array pointer
    found in the saved slot. This theorem leaves the choice of
    array to the allocation protocol. *)
Theorem store_authorized rt hs entry pre rc b index v p address side size rights al
    post s tr n out :
  let cx := rc_cx rc in
  let raw := store_raw rc b index v p in
  let prefix := guard_lines cx side size rights al in
  let code := pre ++ prefix ++ raw ++ post in
  let lo := List.length pre + List.length prefix in
  let hi := lo + List.length raw in
  let pc := lo + List.length (prepare_lines cx b index v p) in
  let pos := lo + write_offset rc b index v p address in
  let write := at_event s tr n in
  loop_trace rt hs entry code s tr ->
  single_entry code entry lo hi = true ->
  nth_error tr n = Some (Z.of_nat pos,out) ->
  nth_error code pos = Some (transfer_line (write_kind address)) /\
  exists k first j reload,
    k < j <= n /\
    nth_error tr k = Some (Z.of_nat lo,first) /\
    nth_error tr j = Some (Z.of_nat pc,reload) /\
    stays_inside lo hi tr (S k) n /\
    forall failure m a base c off,
      let start := guard_start k prefix in
      let u := at_event s tr start in
      let r := at_event s tr j in
      let aux := read_at S64 (bytes r) (slot_address off r) in
      guarded rt (flags_from hs start (List.length pre)) u prefix raw failure
        m a base c size rights al Validate.XPtr Write ->
      slots_laid_out cx -> frame_encodable cx -> slot cx KAux = Some off ->
      away_from_flight cx p KAux -> rooted rc p a base u ->
      keeps_destination rt (executed code s tr k j) rc p a base ->
      access_res m a c size rights al = Some ok /\
      authorized m c Validate.XPtr Write write /\
      ready_to_write a base aux write /\
      write_result address a base aux write out.
Proof.
  intros cx raw prefix code lo hi pc pos write Run Safe Seen.
  destruct (transfer_authorized rt hs entry pre rc b index _ _ _ side size rights al
    post s tr n out (write_site rc b index v p address) Run Safe Seen)
    as (Line & Effect & k & first & Before & At & Stay & Permit).
  fold cx raw prefix lo hi in At, Stay, Effect.
  split; [exact Line|].
  assert (Body : loop_trace rt hs entry ((pre ++ prefix) ++ raw ++ post) s tr)
    by (now rewrite <- app_assoc).
  pose proof Seen as Event. unfold pos, lo in Event. rewrite <- length_app in Event.
  destruct (find_reload rt hs entry (pre ++ prefix) rc b index v p address post s tr n out
    Body Event) as (j & reload & Earlier & Reload & Inside & Loaded).
  rewrite length_app in Reload, Inside. fold lo pc hi in Reload, Inside.
  assert (Order : k < j).
  { destruct (Nat.lt_ge_cases k j); [assumption|].
    specialize (Inside k _ _ (conj H Before) At). lia. }
  exists k,first,j,reload. split; [lia|]. split; [exact At|]. split; [exact Reload|].
  split; [exact Stay|].
  intros failure m a base c off start u r aux Guard L E Slot Apart Root Keep.
  specialize (Permit failure m a base c). fold prefix start u raw in Permit.
  replace (transfer_type (write_kind address)) with Validate.XPtr in Permit by (destruct address; reflexivity).
  replace (transfer_rights (write_kind address)) with Write in Permit by (destruct address; reflexivity).
  destruct (Permit Guard) as (_ & _ & Pass & A & _ & _ & Auth).
  split; [exact Pass|].
  destruct (visit_guard rt hs entry pre prefix (raw ++ post) s tr k first
    (guard_instructions _ _ _ _ _) (shared_guard _ _ _ _ _) Run At) as (_ & _ & Fall).
  pose proof (through_guard _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Guard Pass Fall Root) as Entry.
  assert (Placed : placed_at code lo raw).
  { unfold code, lo. rewrite (app_assoc pre prefix (raw ++ post)), <- length_app.
    apply placed_in_piece. }
  assert (Held : rooted rc p a base r).
  { unfold raw, store_raw in Placed. rewrite store_body in Placed.
    refine (through_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Placed
      (prepare_preserves _ _ _ _ _ _ _ _ _ L E Apart Keep) (store_straight _ _ _)
      (Nat.lt_le_incl _ _ Order) At _ (Nat.le_refl pc) Reload Entry).
    intros i q t Range Point. specialize (Stay i q t ltac:(lia) Point).
    unfold hi, raw, store_raw in Stay.
    rewrite store_body, length_app, Nat.add_assoc in Stay. exact Stay. }
  pose proof (Loaded a base off L E Slot Held) as Ready.
  fold write r aux in Ready. destruct Ready as (W & B & D & Offset).
  split.
  - unfold authorized in *. rewrite W, <- A. exact Auth.
  - split; [exact (conj W (conj B (conj D Offset)))|].
    fold write in Effect. destruct address; cbn [write_kind transfer_effect shadow_word] in Effect.
    + now rewrite W in Effect.
    + unfold shadow_word in Effect. now rewrite D, Offset in Effect.
Qed.
