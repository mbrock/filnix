(** The first eight bytes of a scheduled [[check_ahead|check]]
    fit inside an object. The next eight do not. We run the
    allocated instructions for a checked IR function and follow
    the interpreter through the first load to the later store
    that forces the [[trap]]. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Runtime Validate.
From Backend Require Fuse.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Access Amd64Flow Amd64IR Amd64Pair
  Amd64ReusedCheck Amd64ReusedExamples Amd64AllocatedPair Amd64AllocatedAhead
  Amd64AllocatedExamples Amd64Deferred Amd64Frame Amd64Checks Amd64AllocatedLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition ahead_context :=
  let slots := nm_of_list [(key_term (KLower (KTmp (TAtom "p"))),24)] in
  let cx := mkCtx "ahead_store" slots nm_empty 48 40 nm_empty in
  let homes := nm_of_list [(TAtom "p",HR10); (TAtom "v",HR11)] in
  mkRCtx cx homes nm_empty [] false (module_symbols [IFunc ahead_store]).

Definition ahead_check := scheduled_test (TAtom "p") (TAtom "q") 16 Write 8 8.
Definition ahead_load := Let (TAtom "v") L (RawLoad LdL 0) [Tmp (TAtom "q")].
Definition last_store := RawStore Wb 15 (Const 255) (Tmp (TAtom "q")).
Definition ahead_return := JRet (Tmp (TAtom "v")).

Definition ahead_first := EPlain 0 (PInst (FFused (Check 0 16 Write 8)
  (ALoad (TAtom "v") L LdL 0 (AtValue (Tmp (TAtom "p")))))).
Definition ahead_second := EPlain 1 (PInst
  (FReused (AStore Wb 15 (Const 255) (AtValue (Tmp (TAtom "p")))))).
Definition ahead_lines := reinst_lines ahead_context (TAtom "entry").

(** The allocator keeps the pointer in `%r10` for the store.
    The preceding load would put its result in `%r11`. *)
Example allocated_ahead_code :
  Validate.valid [IFunc ahead_store] = Some true /\
  fn_blocks ahead_store =
    [mkBlock (TAtom "entry") [] [ahead_check; ahead_load; last_store] ahead_return] /\
  block_choices ahead_store = [[ahead_first; ahead_second]] /\
  exists pre post, allocated_function ahead_store =
    Some (pre ++ ahead_lines ahead_first ++ ahead_lines ahead_second ++ post).
Proof.
  split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|].
  set (code := match allocated_function ahead_store with Some ls => ls | _ => [] end).
  exists (firstn 14 code),
    (skipn (14 + List.length (ahead_lines ahead_first ++ ahead_lines ahead_second)) code).
  vm_compute. reflexivity.
Qed.

(** At address 4072 the root holds 8192. At 8176 the header
    holds 8208. The only nonzero payload bytes are 17 and 34. *)
Definition ahead_bytes (a : Z) :=
  if (a =? 4073) || (a =? 8177) then 32 else if a =? 8176 then 16 else
  if a =? 8200 then 17 else if a =? 8201 then 34 else 0.
Definition ahead_state :=
  mkMachine (fun g => match g with RBP => 4096 | R10 => 8200 | _ => 0 end)
    (fun _ => false) ahead_bytes
    (fun x => ((4048 <=? x) && (x <? 4096)) || ((8176 <=? x) && (x <? 8208))).
Definition ahead_memory :=
  mkMem ahead_bytes [mkRegion (global_id 8192) 8208 Heap Live] (fun _ => CNone).
Definition ahead_pointer := WPtr (mkPtr 8200 (Obj (global_id 8192))).
Definition ahead_env := [(TAtom "p",ahead_pointer)].
Definition bound_env := put (TAtom "q") ahead_pointer ahead_env.
Definition loaded_env := put (TAtom "v") (WInt (34 * 256 + 17)) bound_env.

(** We apply the general allocated load proof to these homes,
    object bytes and header. Its success postcondition is
    irrelevant because the wider check fails. *)
Local Lemma ahead_full_check ge cfg hs :
  let dst := failure_label_aligned (rc_cx ahead_context) 16 Write 8 in
  exists out post, allocated_pair_agrees ge cfg (TAtom "entry") [last_store]
    ahead_return ahead_env ahead_memory
    (aligned_test (TAtom "p") (TAtom "q") (TAtom "q") None 16 Write 8)
    ahead_load no_helpers hs ahead_context 0 ahead_state (Some (RTrap OutOfBounds)) dst
    out ahead_memory post.
Proof.
  intros dst. eexists. eexists.
  refine (allocated_load_pair ge cfg (TAtom "entry") [last_store] ahead_return ahead_env
    ahead_memory (TAtom "p") (TAtom "q") (TAtom "q") None (TAtom "v") no_helpers hs
    ahead_context 0 ahead_state 8200 8192 (Obj (global_id 8192)) (fun _ => False) (PmReg HR11)
    LdL L S64 16 Write 8 eq_refl _ _ eq_refl _ _ _ _ _ _ _).
  - unfold supported_check. lia.
  - cbn. lia.
  - split; [reflexivity|exact I].
  - intros k off. unfold slot, ahead_context. cbn [rc_cx cx_slots nm_of_list fold_left fst snd].
    rewrite nm_find_add, nm_find_empty. destruct (name_eqb _ _); [|discriminate].
    intro H. injection H as <-. cbn [cx_size]. split; [lia|reflexivity].
  - change (48 <= 2147483648). lia.
  - split; [change (48 <= 4096 < 2 ^ 64); lia|].
    intros a Range. change (4096 - 48 <= a < 4096) in Range.
    cbn [mapped ahead_state]. apply orb_true_iff. left.
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
  - split; [exists (PmReg HR10)|exists 24]; split; reflexivity.
  - apply (ObjectOperand _ _ _ _ _ (global_id 8192) (mkRegion (global_id 8192) 8208 Heap Live) false).
    + constructor; try reflexivity; try discriminate; cbn [addr global_id]; lia.
    + reflexivity.
    + split; [right; change (4096 <= 8192); lia|].
      intros a Range. cbn [r_end addr global_id] in Range. split.
      * cbn [mapped ahead_state]. apply orb_true_iff. right.
        rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
      * split; [reflexivity|]. cbn [m_bytes ahead_memory]. unfold ahead_bytes.
        repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia.
    + exact I.
  - discriminate.
Qed.

(** The object ends at 8208. The IR reads the word at 8200 and
    traps on the attempted byte store at 8215. The native code
    branches before the load, leaving the result register intact. *)
Example ahead_store_traps ge cfg hs :
  let start := at_code cfg (TAtom "entry") [ahead_check; ahead_load; last_store]
                 ahead_return ahead_env ahead_memory in
  let stop := deferred_code cfg (TAtom "entry") [last_store]
                ahead_return loaded_env ahead_memory OutOfBounds in
  let dst := failure_label_aligned (rc_cx ahead_context) 16 Write 8 in
  (exists t, run_flow no_helpers hs (ahead_lines ahead_first ++ ahead_lines ahead_second)
               ahead_state = Some (Some dst,t,[]) /\
    bytes t = bytes ahead_state /\ regs t R11 = regs ahead_state R11) /\
  reachable ge start stop /\ final ge stop (Trap (Early OutOfBounds)).
Proof.
  intros start stop dst.
  destruct (ahead_full_check ge cfg hs) as [out [post Pair]].
  pose proof (allocated_scheduled_pair ge cfg (TAtom "entry") [last_store] ahead_return
    ahead_env ahead_memory (TAtom "p") (TAtom "q") 16 Write 8 8 ahead_load
    no_helpers hs ahead_context 0 ahead_state 8200 (Obj (global_id 8192)) out ahead_memory
    post eq_refl eq_refl ltac:(lia) ltac:(discriminate) Pair
    nm_empty Fuse.proofs_empty) as Scheduled.
  assert (Fit : Runtime.objects_fit (m_regions ahead_memory)).
  { intros base r Region. cbn [ahead_memory m_regions object_region r_id] in Region.
    destruct (oid_eqb (global_id 8192) base) eqn:B; [|discriminate]. apply oid_eqb_eq in B. subst base.
    injection Region as <-. cbn [r_end addr global_id]. lia. }
  destruct (scheduled_forced_trap ge cfg (TAtom "entry") [] last_store [] ahead_return
    ahead_env ahead_memory (TAtom "p") (TAtom "q") 16 Write 8 8 ahead_load 8200 (Obj (global_id 8192))
    _ _ _ _ _ _ loaded_env ahead_memory (TAtom "q") (mkPtr 8200 (Obj (global_id 8192)))
    0 15 (Validate.XWidth Wb) OutOfBounds Scheduled eq_refl eq_refl eq_refl ltac:(lia) Fit
    eq_refl (ForceStore ge loaded_env (TAtom "q") 15 Wb (Const 255) W 255
               ltac:(discriminate) eq_refl eq_refl)
    eq_refl eq_refl eq_refl eq_refl ltac:(reflexivity)) as [_ [[t [Run [Bytes [_ Keep]]]] IR]].
  split; [|exact IR]. exists t. split.
  - apply flow_exit; [exact Run|reflexivity].
  - split; [exact Bytes|]. apply Keep; discriminate.
Qed.
