(** When an [[access]] check fails, the backend sends the address,
    the [[lower]] bound and a description of the check to Fil-C's
    error reporter. Instructions that check the same size, rights
    and alignment share a failure block. We show that the backend
    emits the block and its description, then follow the branch to
    the call with all three arguments in registers.

    The proof stops at the call instruction. It assumes that the
    linker supplies the address of the [[origin]] and leaves the
    runtime's choice of diagnostic open. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Emit Amd64Word
  Amd64Memory Amd64Machine Amd64Flow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The shared blocks

    A function needs one failure block per kind of check. The
    backend collects these kinds by scanning the instructions of
    each block. Inserting a duplicate must preserve the first entry. *)

Local Lemma kinds_insert k x ks :
  In k (kind_insert x ks) <-> k = x \/ In k ks.
Proof.
  induction ks as [|y ys IH]; cbn [kind_insert In].
  - intuition congruence.
  - destruct (kind_eqb x y) eqn:E.
    + assert (x = y).
      { destruct x as [a w l], y as [b u m].
        unfold kind_eqb in E. cbn in E.
        rewrite !andb_true_iff, !Z.eqb_eq, Bool.eqb_true_iff in E. intuition congruence. }
      cbn [In]. intuition congruence.
    + destruct (kind_leb x y); cbn [In]; [intuition congruence|].
      rewrite IH. intuition congruence.
Qed.

(** Once an instruction contributes a kind, the remainder of either
    scan can only add to the collection. *)
Local Lemma kinds_fold {A : Type} k (step : list check_kind -> A -> list check_kind)
    (xs : list A) (found : A -> Prop) :
  (forall ks x, In k ks \/ found x -> In k (step ks x)) ->
  forall ks, In k ks \/ Exists found xs -> In k (fold_left step xs ks).
Proof.
  intros Add. induction xs as [|x xs IH]; intros ks [InKs|InXs].
  - exact InKs.
  - inversion InXs.
  - apply IH. left. apply Add. now left.
  - apply IH. inversion InXs; subst.
    + left. apply Add. now right.
    + now right.
Qed.

(** The scan includes the kind of every instruction that has one. *)
Lemma check_kind_present bs b pi k :
  In b bs -> In pi (pb_insts b) -> inst_check_kind pi = Some k ->
  In k (access_check_kinds bs).
Proof.
  intros Block Inst Kind. unfold access_check_kinds.
  eapply kinds_fold with
    (found := fun b => Exists (fun i => inst_check_kind i = Some k) (pb_insts b)).
  - intros ks blk H. eapply kinds_fold.
    2: { unfold jump_kinds. destruct (pb_jump blk); try exact H.
         rewrite kinds_insert. tauto. }
    intros ks' i Hi. destruct (inst_check_kind i) as [x|] eqn:E.
    + apply kinds_insert. intuition congruence.
    + intuition congruence.
  - right. apply Exists_exists. exists b. split; [exact Block|].
    apply Exists_exists. now exists pi.
Qed.

(** The same list supplies the executable failure blocks and their
    static descriptions. A check description contains the size,
    alignment and write bit followed by the source locations. *)
Theorem emitted_failure selected p b pi k :
  let cx := plan_ctx p in
  In b (pl_blocks p) -> In pi (pb_insts b) -> inst_check_kind pi = Some k ->
  (exists pre post, function_code selected p = pre ++ check_fail_block cx k ++ post) /\
  (exists pre post, function_code selected p = pre ++ check_origin (cx_name cx) k ++ post).
Proof.
  intros cx Block Inst Kind.
  pose proof (check_kind_present _ _ _ _ Block Inst Kind) as K.
  apply in_split in K as [left [right K]].
  unfold function_code, origins. fold cx. rewrite K, !flat_map_app.
  cbn [flat_map]. rewrite !app_assoc. split.
  - match goal with
    | |- context [?pre ++ check_fail_block cx k] => exists pre; generalize pre
    end.
    intro pre. rewrite <- !app_assoc. eexists. reflexivity.
  - match goal with
    | |- context [?pre ++ check_origin (cx_name cx) k] => exists pre; generalize pre
    end.
    intro pre. rewrite <- !app_assoc. eexists. reflexivity.
Qed.

(** ## Reaching the reporter

    The model follows a pending jump to the first matching label.
    Other blocks may lie between the failed check and its target.
    We show that the jump skips those blocks without executing their
    instructions or calling any helpers. *)

(** The linker supplies the address of the static check description. *)
Definition failure_origin rt cx k origin :=
  symbol_address rt (check_origin_label (cx_name cx) k) = Some origin /\
  0 <= origin < size_modulus S64.

(** The next instruction calls the error reporter through the
    procedure linkage table. The emitter places `ud2` after the call
    as a safeguard if the reporter returns. *)
Definition reaches_reporter rt hs code pending s call :=
  exists pre post,
    code = pre ++ [ins0 "call" [plt "filc_optimized_access_check_fail"]; ins0 "ud2" []]
               ++ post /\
    forward rt hs pre pending s = Some (None, call, []).

(** A preceding segment that produces no calls can leave a pending
    jump for the rest of the code. *)
Lemma reporter_continue rt hs xs ys pending dst s t call :
  forward rt hs xs pending s = Some (dst, t, []) ->
  reaches_reporter rt (advance hs xs) ys dst t call ->
  reaches_reporter rt hs (xs ++ ys) pending s call.
Proof.
  intros Run [pre [post [Eq More]]]. exists (xs ++ pre), post.
  split; [now rewrite Eq, app_assoc|].
  now rewrite forward_app, Run, record_empty.
Qed.

(** The address and lower bound arrive in the first two argument
    registers. The third receives the address of the description. *)
Definition reporter_state (s : machine) origin :=
  set_reg S64 RDX origin
    (set_reg S64 RSI (get_reg S64 RCX s)
      (set_reg S64 RDI (get_reg S64 RAX s) s)).

(** The block label and the origin label have different prefixes
    but share the same suffix. Matching a block therefore selects
    the right origin without decoding the printed suffix. *)
Local Lemma matching_origin cx x k :
  String.eqb (check_fail_label cx x) (check_fail_label cx k) = true ->
  check_origin_label (cx_name cx) x = check_origin_label (cx_name cx) k.
Proof.
  unfold check_fail_label, check_origin_label. intro E.
  repeat rewrite label_prefix in E. apply String.eqb_eq in E. now rewrite E.
Qed.

(** Both emitters pass the checked pointer and the origin to the
    reporter in the same three registers. A function without a
    linked frame links it before these moves. *)
Definition reporter_lines cx k :=
  [ins "mov" "q" [reg "rax"; reg "rdi"];
   ins "mov" "q" [reg "rcx"; reg "rsi"];
   ins "lea" "q" [rip (check_origin_label (cx_name cx) k); reg "rdx"];
   ins0 "call" [plt "filc_optimized_access_check_fail"];
   ins0 "ud2" []].

Lemma reporter_moves rt hs cx k s origin tail :
  failure_origin rt cx k origin ->
  reaches_reporter rt hs (reporter_lines cx k ++ tail) None s (reporter_state s origin).
Proof.
  intros [Link _].
  exists [ins "mov" "q" [reg "rax"; reg "rdi"];
          ins "mov" "q" [reg "rcx"; reg "rsi"];
          ins "lea" "q" [rip (check_origin_label (cx_name cx) k); reg "rdx"]], tail.
  split; [reflexivity|].
  set (u := set_reg S64 RDI (get_reg S64 RAX s) s).
  set (v := set_reg S64 RSI (get_reg S64 RCX s) u).
  assert (Load : flow_step rt (hs 2%nat)
      (ins "lea" "q" [rip (check_origin_label (cx_name cx) k); reg "rdx"]) v =
      Some (None, reporter_state s origin, [])).
  { change (symbolic_address rt (check_origin_label (cx_name cx) k) "rdx" v =
            Some (None, reporter_state s origin, [])).
    unfold symbolic_address. rewrite Link. reflexivity. }
  cbn [forward].
  assert (A : flow_step rt (hs 0%nat) (ins "mov" "q" [reg "rax"; reg "rdi"]) s =
              Some (None, u, [])) by reflexivity.
  assert (B : flow_step rt (hs 1%nat) (ins "mov" "q" [reg "rcx"; reg "rsi"]) u =
              Some (None, v, [])) by reflexivity.
  now rewrite A, B, Load.
Qed.

Local Lemma matching_block rt hs cx x k s origin tail :
  String.eqb (check_fail_label cx x) (check_fail_label cx k) = true ->
  failure_origin rt cx k origin ->
  reaches_reporter rt hs (check_fail_block cx x ++ tail)
    (Some (check_fail_label cx k)) s (reporter_state s origin).
Proof.
  intros E Link.
  change (reaches_reporter rt hs
    ([label (check_fail_label cx x)] ++ reporter_lines cx x ++ tail)
    (Some (check_fail_label cx k)) s (reporter_state s origin)).
  eapply reporter_continue with (dst := None) (t := s).
  - cbn [forward seek label]. now rewrite E.
  - apply reporter_moves. unfold failure_origin. now rewrite (matching_origin _ _ _ E).
Qed.

(** The scan placed the desired kind somewhere in the list. A
    pending branch ignores all instructions until a label matches. *)
Theorem failure_blocks_report rt hs cx ks k s origin tail :
  In k ks -> failure_origin rt cx k origin ->
  reaches_reporter rt hs (flat_map (check_fail_block cx) ks ++ tail)
    (Some (check_fail_label cx k)) s (reporter_state s origin).
Proof.
  intros K Link. revert hs. induction ks as [|x ks IH]; intro hs.
  - contradiction.
  - cbn [flat_map]. rewrite <- app_assoc.
    destruct (String.eqb (check_fail_label cx x) (check_fail_label cx k)) eqn:E.
    + now apply matching_block.
    + assert (Skip : avoids (check_fail_label cx k) (check_fail_block cx x) = true).
      { cbn [avoids check_fail_block forallb label]. now rewrite E. }
      eapply reporter_continue; [exact (forward_avoids rt hs _ _ s Skip)|].
      apply IH. destruct K as [->|K]; [now rewrite String.eqb_refl in E|exact K].
Qed.

(** The first argument is the failing address, which can be far
    outside the object. The second is the lower bound used in the
    comparison, including zero for a null capability. *)
Definition reporter_args (s call : machine) (a base origin : Z) :=
  get_reg S64 RDI call = a /\ get_reg S64 RSI call = base /\
  get_reg S64 RDX call = origin /\ bytes call = bytes s /\
  mapped call = mapped s /\ regs call RBP = regs s RBP /\ regs call RSP = regs s RSP.

Lemma reporter_state_args s origin :
  0 <= origin < size_modulus S64 ->
  reporter_args s (reporter_state s origin) (get_reg S64 RAX s) (get_reg S64 RCX s) origin.
Proof.
  intro Range. unfold reporter_args, reporter_state. repeat split.
  - rewrite !get_set_reg_other by discriminate.
    rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
  - rewrite get_set_reg_other by discriminate.
    rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
  - rewrite get_set_reg_same by reflexivity. now apply wrap_small.
Qed.
