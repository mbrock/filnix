(** After the last possible helper call, a pointer store
    loads its destination again. It subtracts the [[lower]]
    bound from the address to locate the shadow word.
    We follow the address, the lower bound and both parts
    of the shadow address to the two writes. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Frame Amd64Flight
  Amd64Procedure Amd64ProcedureFlow Amd64LoopTrace Amd64LoopGuard Amd64LoopOperand
  Amd64LoopPointerEntry Amd64LoopPointerPath Amd64LoopPointerTransfer
  Amd64LoopPointerAtomic Amd64LoopPointerInvariant Amd64AllocatedCheck
  Amd64Reload Amd64StoreEffects.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Computing the destinations

    The reload fetches the array pointer from a private frame
    slot. The next two instructions compute the offset in
    bytes, which is the same in both arrays. *)

Definition destinations rc p :=
  rflight_load rc (Tmp p) ++ slot_load (rc_cx rc) KAux "rdx" ++
    [ins "mov" "q" [reg "rax"; reg "r8"]; ins "sub" "q" [reg "rcx"; reg "r8"]].

Definition source_moves rc v := rlower_load rc v "rsi" ++ rload rc v L "r9".

Definition writes := [transfer_line WriteShadow; transfer_line WriteAddress].

Lemma before_writes_split rc b index v p :
  before_writes rc b index v p =
    prepare_lines (rc_cx rc) b index v p ++ destinations rc p ++ source_moves rc v.
Proof.
  unfold before_writes, prepare_lines, destinations, source_moves.
  cbn [flat_map]. rewrite app_nil_r. unfold rpointer_store_effect, pointer_store_effect.
  now rewrite <- !app_assoc.
Qed.

Lemma store_body rc b index v p :
  rraw_access rc b index (AStorePointer 0 v (AtValue (Tmp p)) Validate.store_effects) =
    prepare_lines (rc_cx rc) b index v p ++ destinations rc p ++ source_moves rc v ++ writes.
Proof.
  rewrite write_lines, before_writes_split. now rewrite <- !app_assoc.
Qed.

Definition ready_to_write a base aux t :=
  get_reg S64 RAX t = a /\ get_reg S64 RCX t = base /\
  get_reg S64 RDX t = aux /\ get_reg S64 R8 t = wrap S64 (a - base).

Lemma destinations_reload rt hs rc p a base s t off :
  let cx := rc_cx rc in
  let aux := read_at S64 (bytes s) (slot_address off s) in
  slots_laid_out cx -> frame_encodable cx -> slot cx KAux = Some off ->
  rooted rc p a base s ->
  run_flow rt hs (destinations rc p) s = Some (None,t,[]) ->
  ready_to_write a base aux t.
Proof.
  intros cx aux L E Slot [Frame Pair] Flow.
  destruct (allocated_flight_load rc s p a base hs L E Frame Pair)
    as (u & Run & A & B & Bytes & Map & Reg).
  assert (BP : regs u RBP = regs s RBP) by (apply Reg; discriminate).
  pose proof (frame_placed_preserved cx s u Frame BP Map) as U.
  assert (D : saved_aux cx u aux).
  { exists off. split; [exact Slot|]. unfold slot_address, aux. now rewrite BP, Bytes. }
  set (w := set_reg S64 RDX aux u).
  assert (Aw : get_reg S64 RAX w = a) by exact A.
  assert (Bw : get_reg S64 RCX w = base) by exact B.
  assert (Ok : exists t, run_check hs (destinations rc p) s = Some (None,t) /\
    ready_to_write a base aux t).
  { unfold destinations. rewrite run_check_app, Run, run_check_app.
    rewrite (saved_aux_load _ _ _ _ L E U D). fold w.
    match goal with
    | |- context [run_check ?h [ins "mov" "q" _; _] w] =>
        destruct (Amd64Reload.reload_offset w a base h Aw Bw) as (y & Step & Offset & Same & _)
    end.
    exists y. split; [exact Step|]. unfold ready_to_write. split.
    - unfold get_reg. now rewrite Same by discriminate.
    - split.
      + unfold get_reg. now rewrite Same by discriminate.
      + split; [|exact Offset].
        unfold get_reg. rewrite Same by discriminate. fold (get_reg S64 RDX w).
        unfold w. rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range. }
  destruct Ok as (v & Check & Result).
  rewrite (checked_flow _ _ _ _ _ Check) in Flow. now injection Flow as <-.
Qed.

(** ## Straight paths to publication

    The reload contains no labels. Even a placeholder for a
    missing slot cannot admit a jump through this sequence,
    since it has no successful step. *)

Definition simple_line l := instruction_only l /\ shared_line l /\ no_jump l.

Lemma destination_lines rc p : Forall simple_line (destinations rc p).
Proof.
  unfold destinations, rflight_load, rlower_load.
  cbn [lower_load rload class_half]. repeat rewrite Forall_app. repeat split.
  all: unfold slot_load, with_slot; repeat match goal with
       | |- context [match nm_find ?x ?m with _ => _ end] => destruct (nm_find x m)
       | |- context [match slot ?cx ?k with _ => _ end] => destruct (slot cx k)
       end.
  all: repeat first [apply Forall_cons | apply Forall_nil].
  all: unfold simple_line, shared_line, no_jump;
    split; [exact I|split; intros; first [reflexivity|discriminate]].
Qed.

Lemma store_straight rc p v :
  Forall no_jump (destinations rc p ++ source_moves rc v ++ writes).
Proof.
  apply Forall_app. split.
  - rewrite Forall_forall. intros l Member.
    pose proof (destination_lines rc p) as Lines. rewrite Forall_forall in Lines.
    exact (proj2 (proj2 (Lines l Member))).
  - unfold source_moves, writes. repeat rewrite Forall_app. repeat split.
    all: destruct v as [n|n|n]; cbn [rlower_load lower_load slot_load rload class_half load_const_reg].
    all: unfold slot_load, with_slot; repeat match goal with
         | |- context [match nm_find ?x ?m with _ => _ end] => destruct (nm_find x m)
         | |- context [match slot ?cx ?k with _ => _ end] => destruct (slot cx k)
         | |- context [if ?c then _ else _] => destruct c
         end.
    all: repeat first [apply Forall_cons | apply Forall_nil].
    all: intros rt havoc s action t Step; first [reflexivity|discriminate].
Qed.

Definition carried r := r = RAX \/ r = RCX \/ r = RDX \/ r = R8.

(** The address write follows the shadow write. Its path
    therefore includes the instruction that stores the new
    lower bound. *)
Definition write_setup rc v (address : bool) :=
  source_moves rc v ++ if address then [transfer_line WriteShadow] else [].

Definition write_kind (address : bool) := if address then WriteAddress else WriteShadow.

Lemma setup_path rc v address r :
  carried r -> address_path r (write_setup rc v address) r.
Proof.
  intro R. unfold write_setup, source_moves. rewrite <- app_assoc.
  assert (Other : r <> RSI /\ r <> R9)
    by (destruct R as [-> | [-> | [-> | ->]]]; split; discriminate).
  apply (Amd64LoopPointerAtomic.path_lower _ _ _ RSI); [reflexivity|exact (proj1 Other)|].
  apply (path_load _ _ _ "r9" R9); [auto|reflexivity|reflexivity|exact (proj2 Other)|].
  destruct address; [|constructor]. eapply path_move; [|constructor].
  intros rt h s u Step.
  change (match indexed_move true (LInt 0) "rdx" "r8" "rsi" s with
          | Some (dst,v',[]) => Some (Continue dst,v')
          | _ => None end = Some (Continue None,u)) in Step.
  unfold indexed_move in Step.
  destruct (indexed_address _ _ _ _) in Step; [|discriminate].
  change (sized_register _ _) with (Some RSI) in Step.
  destruct (accessible _ _ _) in Step; [|discriminate].
  now injection Step as <-.
Qed.

Definition write_offset rc b index v p (address : bool) :=
  let shadow := List.length (before_writes rc b index v p) in
  if address then S shadow else shadow.

Lemma write_site rc b index v p address :
  transfer_at rc b index (AStorePointer 0 v (AtValue (Tmp p)) Validate.store_effects)
    (write_offset rc b index v p address) (write_kind address).
Proof. destruct address; constructor. Qed.

Lemma write_offset_eq rc b index v p address :
  write_offset rc b index v p address =
    List.length (prepare_lines (rc_cx rc) b index v p) +
    List.length (destinations rc p) + List.length (write_setup rc v address).
Proof.
  unfold write_offset, write_setup. rewrite before_writes_split. destruct address;
    rewrite !length_app; cbn [List.length]; lia.
Qed.

(** ## The reload in the trace

    Each of the four register paths starts just after the
    subtraction. We locate that point by its distance from
    the write. We then run the preceding reload on the state
    where the destination still has its assigned home. *)

Theorem write_reloaded rt hs entry pre rc p v address post s tr n out :
  let body := destinations rc p in
  let setup := write_setup rc v address in
  let code := pre ++ body ++ source_moves rc v ++ writes ++ post in
  let pc := List.length pre in
  let pos := pc + List.length body + List.length setup in
  loop_trace rt hs entry code s tr ->
  nth_error tr n = Some (Z.of_nat pos,out) ->
  exists j first,
    n = j + List.length body + List.length setup /\
    nth_error tr j = Some (Z.of_nat pc,first) /\
    forall a base off,
      let cx := rc_cx rc in
      let start := at_event s tr j in
      let aux := read_at S64 (bytes start) (slot_address off start) in
      slots_laid_out cx -> frame_encodable cx -> slot cx KAux = Some off ->
      rooted rc p a base start ->
      ready_to_write a base aux (at_event s tr n).
Proof.
  intros body setup code pc pos Run Seen.
  set (tail := if address then transfer_line WriteAddress :: post else writes ++ post).
  assert (Split : code = (pre ++ body) ++ setup ++ tail).
  { unfold code, setup, write_setup, tail, writes. destruct address; now rewrite <- !app_assoc. }
  set (k := n - List.length setup).
  assert (Paths : forall r, carried r ->
     n = k + List.length setup /\
     (exists u, nth_error tr k = Some (Z.of_nat (pc + List.length body),u)) /\
     get_reg S64 r (at_event s tr n) = get_reg S64 r (at_event s tr k)).
  { intros r R. unfold pos, pc in Seen. rewrite <- length_app in Seen.
    destruct (path_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Run (setup_path rc v address r R) Split Seen)
      as (i & first & Count & At & Value).
    assert (Index : k = i) by (unfold k, setup; lia). rewrite Index.
    split; [exact Count|]. split; [exists first; now rewrite length_app in At|exact Value]. }
  destruct (Paths RAX (or_introl eq_refl)) as (Count & [u At] & A).
  assert (Inst : Forall instruction_only body /\ Forall shared_line body).
  { pose proof (destination_lines rc p) as Lines. fold body in Lines.
    rewrite Forall_forall in Lines. split; rewrite Forall_forall; intros l Member;
      specialize (Lines l Member); unfold simple_line in Lines; tauto. }
  destruct (preceding_instructions rt hs entry code s tr pc body k u Run
    (placed_in_piece pre body _) (proj1 Inst) (proj2 Inst) At)
    as (j & first & Count' & At' & Flow).
  exists j,first. split; [lia|]. split; [exact At'|].
  intros a base off cx start aux L E Slot Pair.
  unfold ready_to_write. rewrite A.
  rewrite (proj2 (proj2 (Paths RCX ltac:(unfold carried; auto)))).
  rewrite (proj2 (proj2 (Paths RDX ltac:(unfold carried; auto)))).
  rewrite (proj2 (proj2 (Paths R8 ltac:(unfold carried; auto)))).
  exact (destinations_reload _ _ _ _ _ _ _ _ _ L E Slot Pair Flow).
Qed.
