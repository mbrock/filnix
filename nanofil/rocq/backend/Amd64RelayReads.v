(** We prove that the two pointers share the
    argument's lower bound. We also count reads in
    the plan. These counts determine whether the
    emitter can combine the pointer addition with a
    check and the final comparison with the branch. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout Regs Amd64Survives
  Amd64PatchFuse Amd64PatchBlocks Amd64EmitReuse Amd64WordMoves
  Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64CopyLoop
  Amd64CopyFuse Amd64CopyLive Amd64CopyPlan Amd64CopyTouches Amd64CopyBlocks
  Amd64Overlay Amd64TwinWords Amd64Relay Amd64RelayFuse Amd64RelayPlan Amd64RelayTouches.
From Nanofil Require Import IRNotation.
From Backend Require Amd64RelayIndex.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma relay_args d ws : body_params (relay_program d ws) = copy_params.
Proof. unfold body_params. rewrite relay_fixed. reflexivity. Qed.

Lemma relay_no_setjmp d ws : setjmp_func (relay_program d ws) = false.
Proof.
  apply (Amd64RelayIndex.stage_no_jump d (relay_proof d) ws).
  unfold relay_proof. now destruct (d =? 0).
Qed.

Lemma relay_shared d ws :
  shared_flights (relay_program d ws) = [(TAtom "a",TAtom "p")].
Proof.
  unfold shared_flights. rewrite relay_no_setjmp.
  assert (Names : defined_names (fn_params (relay_program d ws))
      (fn_blocks (relay_program d ws)) = defined_names copy_params
      (fn_blocks (relay_program 0 []))).
  { unfold defined_names, relay_program, relay_body, relay_proof. destruct (d =? 0).
    all: cbn [relay_loop relay_trip relay_load second_check fn_params fn_blocks map flat_map
              b_phis b_insts app]; induction ws; [reflexivity|exact IHws]. }
  rewrite Names. clear Names. unfold relay_program, relay_body, relay_proof.
  destruct (d =? 0).
  all: cbn [relay_loop relay_trip fn_params fn_blocks relay_load b_insts fold_left app
            second_check flight_param_lowers_acc];
    induction ws; [reflexivity|exact IHws].
Qed.

Definition relay_numbering :=
  let f := relay_program 1 [] in
  number_func_blocks (fn_blocks f)
    (number_params copy_params (nm_empty, ZMap.empty class, [], O)).
Definition relay_tm := fst (fst (fst relay_numbering)).
Definition relay_cm := snd (fst (fst relay_numbering)).
Definition relay_rev := snd (fst relay_numbering).

Lemma same_numbers d ws st :
  number_func_blocks (fn_blocks (relay_program d ws)) st =
    number_func_blocks (fn_blocks (relay_program 1 [])) st.
Proof.
  unfold relay_program, relay_body, relay_proof.
  change (1 =? 0) with false. destruct (d =? 0).
  all: cbn [relay_loop relay_trip fn_blocks relay_load b_insts b_phis app number_func_blocks
            number_block_insts number_inst_defs inst_temp_defs second_check relay_write relay_use];
    induction ws; [reflexivity|exact IHws].
Qed.

Lemma relay_numbers d ws :
  let f := relay_program d ws in
  number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) =
      (relay_tm, relay_cm, relay_rev, 9%nat).
Proof.
  cbn zeta. rewrite relay_args, same_numbers.
  vm_compute. reflexivity.
Qed.

Fixpoint store_count to (ws : list destination) : Z :=
  match ws with
  | [] => 0
  | target :: rest =>
      match to,target with
      | Base,Base | Derived,Derived => store_count to rest + 1
      | _,_ => store_count to rest
      end
  end.

Lemma count_stores ws :
  0 <= store_count Base ws /\ 0 <= store_count Derived ws /\
  store_count Base ws + store_count Derived ws = Z.of_nat (List.length ws).
Proof. induction ws as [|[] ws IH]; cbn [store_count List.length]; lia. Qed.

(** ## Deciding when values have one reader

    The decrement feeds both the comparison and
    the [[phi]]. Only the branch reads the result
    of the comparison. The first store accounts
    for one use of the derived pointer. *)

Lemma bump_reads acc x n :
  name_reads n (bump_name_count acc x) =
    name_reads n acc + if name_eqb n x then 1 else 0.
Proof.
  unfold name_reads, bump_name_count. rewrite nm_find_add.
  destruct (name_eqb n x) eqn:Same.
  - apply term_eqb_eq in Same as ->. now destruct (nm_find _ _).
  - now rewrite Z.add_0_r.
Qed.

Lemma store_reads ws acc :
  let out := count_pinsts_reads (map PInst (map repeat_word ws ++ map FPlain copy_count)) acc in
  name_reads (TAtom "a") out = name_reads (TAtom "a") acc + store_count Derived ws /\
  name_reads (TAtom "next") out = name_reads (TAtom "next") acc + 1 /\
  name_reads (TAtom "more") out = name_reads (TAtom "more") acc.
Proof.
  revert acc. induction ws as [|to ws IH]; intro acc.
  - change (count_pinsts_reads _ acc) with
      (bump_name_count (bump_name_count acc (TAtom "i")) (TAtom "next")).
    cbn beta zeta. rewrite !bump_reads. cbn [store_count].
    rewrite !Z.add_0_r. repeat split.
  - set (after := bump_names_count (pinst_uses (PInst (repeat_word to))) acc).
    specialize (IH after). cbn [map app count_pinsts_reads]. fold after.
    destruct IH as (A & N & M). rewrite A,N,M. unfold after. destruct to.
    + change (pinst_uses _) with ([TAtom "y";TAtom "p"]).
      cbn [store_count bump_names_count]. rewrite !bump_reads, !Z.add_0_r. repeat split.
    + change (pinst_uses _) with ([TAtom "y";TAtom "a"]).
      cbn [store_count bump_names_count]. rewrite !bump_reads, !Z.add_0_r.
      change (name_eqb (TAtom "a") (TAtom "a")) with true. repeat split. lia.
Qed.

Theorem relay_reads d side ws :
  let reads := plan_read_counts_acc (relay_pblocks d side ws) nm_empty in
  name_reads (TAtom "a") reads = 1 + store_count Derived ws /\
  name_reads (TAtom "next") reads = 2 /\ name_reads (TAtom "more") reads = 1.
Proof.
  cbn [plan_read_counts_acc relay_pblocks relay_pinsts pb_insts pb_jump pb_phis
       relay_fused map count_pinsts_reads bump_names_count pjump_uses].
  match goal with
  | |- context [count_pinsts_reads _ ?acc] =>
      destruct (store_reads ws acc) as (A & N & M)
  end.
  change (jump_uses copy_branch) with [TAtom "more"].
  cbn [count_phis_reads bump_names_count] in A,N,M |- *.
  rewrite !bump_reads, A,N,M. rewrite !Z.add_0_r. repeat split.
Qed.
