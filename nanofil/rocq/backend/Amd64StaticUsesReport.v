(** We can print an index of all [[raw-access|raw accesses]]
    in the final module. Each row gives the source position,
    the kind of check, the first assembly line and the text
    of the corresponding instructions.

    The report uses the compiler's assembly printer. We keep
    the lines separate so that the reader can count positions
    in the procedure model, where a label also occupies a line. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Invariant.
From Backend Require Import Asm Plan Abi Layout Emit Regs Compile
  Amd64NativeSite Amd64ReusePosition Amd64StaticUsesMapped Amd64StaticUsesLookup
  Amd64SelectedAccess Amd64Survives Amd64StaticUsesIndex Amd64StaticUsesSelect
  Amd64StaticUsesLines Amd64StaticUsesMap.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ## The entries in a report

    An adjacent check can test a heap pointer, one of its
    bounds or a local object. A [[check_ahead|check ahead]]
    also establishes a fact for a later access. A separate
    use of that fact gets its own row. *)

Definition guard_name b k :=
  match pending_check (b_insts b) k with
  | Some (Let _ A (Check _ _ _ _) _) => "check"
  | Some (Let _ A (CheckAhead _ _ _ _ _) _) => "ahead"
  | Some (Let _ A (Renew _ _ _ _) _) => "renew"
  | Some (Let _ A (RenewHull _ _ _ _) _) => "renew_hull"
  | Some (Let _ A (RenewIf _ _ _ _) _) => "renew_if"
  | Some (Let _ A (CheckLimit _ _ _ _) _) => "check_limit"
  | Some (Let _ A (HalfCheck Lower _ _ _ _) _) => "lower"
  | Some (Let _ A (HalfCheck Upper _ _ _ _) _) => "upper"
  | Some (Let _ A (CheckLocal _ _ _ _ _) _) => "local"
  | None => "reused"
  | _ => "unknown"
  end.

Lemma known_guard sy md f pl code ordinal b k raw rest q x off need :
  mapped_access sy md f pl code ordinal b k raw rest q x off need ->
  guard_name b k <> "unknown".
Proof.
  unfold guard_name. intros Mapped.
  destruct Mapped as
    [j test v side n r al Pending _ _ Shape|j id start n r al test Pending|Pending];
    rewrite Pending; try discriminate.
  destruct Shape; try discriminate. destruct side; discriminate.
Qed.

Definition rendered_line (l : line) : string := String.concat "" (line_parts l []).

Definition operand_row md item ordinal b k :=
  match lookup_operand md item ordinal k with
  | None => []
  | Some (pc,body) => [(item,ordinal,k,guard_name b k,pc,map rendered_line body)]
  end.

Local Definition visit {X Y} (xs : list X) (rows : nat -> X -> list Y) :=
  flat_map (fun i => match nth_error xs i with Some x => rows i x | None => [] end)
    (seq O (List.length xs)).

Local Open Scope nat_scope.

(** ## Sharing the register assignment

    A direct lookup recomputes the plan and register assignment
    before locating one operand. A report asks about every
    operand in a function. We prepare a lookup once for the
    function and once for each block. *)

Local Definition no_lines (_ : nat) : option (nat * list line) := None.

(** The register emitter computes its context once per function
    and the starting line once per requested block. A function
    that uses setjmp follows the original stack lookup. *)
Local Definition block_lookup sy f pl : nat -> block -> nat -> option (nat * list line) :=
  if setjmp_func f then
    fun ordinal _ k => located_lines sy f pl ordinal k
  else
    match allocated_context sy f pl with
    | None => fun _ _ => no_lines
    | Some rc =>
        let reads := plan_reads pl in
        let ebs := allocated_blocks pl in
        let head := List.length (allocated_head f pl rc) in
        fun ordinal b =>
          match nth_error (pl_blocks pl) ordinal with
          | None => no_lines
          | Some pb =>
              let eb := build_eblock reads pb in
              let start := head + List.length (preceding_blocks rc ordinal ebs) in
              fun k =>
                let j := Z.of_nat (plan_index (b_insts b) k) in
                let before := before_index j (eb_insts eb) in
                match nth_error (eb_insts eb) (List.length before) with
                | None => None
                | Some ei =>
                    let emit := reinst_lines rc (eb_label eb) in
                    Some (start + S (List.length (flat_map emit before)), emit ei)
                end
          end
    end.

Local Lemma block_lookup_exact sy f pl ordinal b k :
  nth_error (fn_blocks f) ordinal = Some b ->
  block_lookup sy f pl ordinal b k = located_lines sy f pl ordinal k.
Proof.
  intro Block. unfold block_lookup.
  destruct (setjmp_func f) eqn:Stack; [reflexivity|].
  unfold located_lines. rewrite Block.
  rewrite Stack. destruct (allocated_context sy f pl) as [rc|].
  2: destruct (nth_error (pl_blocks pl) ordinal); reflexivity.
  cbn beta iota zeta.
  destruct (nth_error (pl_blocks pl) ordinal) as [pb|]; [|reflexivity].
  cbv zeta.
  destruct (nth_error (eb_insts _) _) as [ei|]; [|reflexivity].
  unfold allocated_prefix_at. rewrite !length_app. cbn [List.length].
  now rewrite Nat.add_assoc.
Qed.

Local Definition function_lookup sy f :=
  match lower_function sy f with
  | Some pl => block_lookup sy f pl
  | None => fun _ _ => no_lines
  end.

Local Definition report_row (item ordinal : nat) b k raw (get : nat -> option (nat * list line)) :=
  match Validate.raw_access raw with
  | None => []
  | Some _ =>
      match get k with
      | None => []
      | Some (pc,body) => [(item,ordinal,k,guard_name b k,pc,map rendered_line body)]
      end
  end.

(** OCaml evaluates an argument before making a call. We test
    for a raw access before computing a register assignment
    for the function or a starting line for the block. *)
Local Definition has_raw b :=
  existsb (fun i => match Validate.raw_access i with Some _ => true | None => false end)
    (b_insts b).

Local Definition item_rows sy (item : nat) (it : Syntax.item) :=
  match it with
  | IFunc f =>
      if existsb has_raw (fn_blocks f) then
        let locate := function_lookup sy f in
        visit (fn_blocks f) (fun ordinal b =>
          if has_raw b then
            let get := locate ordinal b in
            visit (b_insts b) (fun k raw => report_row item ordinal b k raw get)
          else [])
      else []
  | _ => []
  end.

Definition proof_map md := visit md (item_rows (module_symbols md)).

Definition proof_map_at (md : Syntax.module) item :=
  match nth_error md item with
  | Some it => item_rows (module_symbols md) item it
  | None => []
  end.

(** The reference implementation asks the original lookup
    about each instruction in turn. *)
Local Definition direct_map md :=
  visit md (fun item it =>
    match it with
    | IFunc f =>
        visit (fn_blocks f) (fun ordinal b =>
          visit (b_insts b) (fun k _ => operand_row md item ordinal b k))
    | _ => []
    end).

(** ## The meaning of a row

    A row belongs to the report precisely when the lookup
    succeeds at that source position. The location theorem
    then supplies the actual code and the evidence about
    the operand it uses. *)

Local Lemma visit_in {X Y} (xs : list X) (rows : nat -> X -> list Y) y :
  In y (visit xs rows) <-> exists i x, nth_error xs i = Some x /\ In y (rows i x).
Proof.
  unfold visit. rewrite in_flat_map. split.
  - intros (i & _ & Found). destruct (nth_error xs i) as [x|] eqn:At; [|contradiction].
    exists i,x. exact (conj At Found).
  - intros (i & x & At & Found). exists i. split.
    + apply in_seq. split; [lia|]. apply nth_error_Some. now rewrite At.
    + now rewrite At.
Qed.

Local Lemma visit_ext {X Y} (xs : list X) (left right : nat -> X -> list Y) :
  (forall i x, nth_error xs i = Some x -> left i x = right i x) ->
  visit xs left = visit xs right.
Proof.
  intro Same. unfold visit. apply flat_map_ext. intro i.
  destruct (nth_error xs i) as [x|] eqn:Here; [exact (Same i x Here)|reflexivity].
Qed.

Local Lemma index_skip {X} (xs : list X) k x :
  nth_error xs k = Some x -> exists tail, skipn k xs = x :: tail.
Proof.
  revert xs. induction k as [|k IH]; intros [|y ys] At; try discriminate At.
  - injection At as ->. now exists ys.
  - exact (IH ys At).
Qed.

Local Lemma guarded_rows {X} (guard : bool) (xs ys : list X) :
  (forall x, In x xs -> guard = true) ->
  xs = ys -> (if guard then xs else []) = ys.
Proof.
  intros Need <-. destruct guard; [reflexivity|].
  destruct xs as [|x xs]; [reflexivity|].
  discriminate (Need x (or_introl eq_refl)).
Qed.

(** The two reports agree on every module. This includes
    invalid instructions and functions the allocator rejects.
    The equality fixes the ordering and contents of every row. *)
Theorem proof_map_exact md : proof_map md = direct_map md.
Proof.
  unfold proof_map, direct_map. apply visit_ext. intros item [f| | | ] Fn; try reflexivity.
  cbn [item_rows]. apply guarded_rows.
  { intros y Member. apply visit_in in Member as (ordinal & b & Block & Member).
    destruct (has_raw b) eqn:Raw; [|contradiction].
    apply existsb_exists. exists b. split; [eapply nth_error_In; exact Block|exact Raw]. }
  apply visit_ext. intros ordinal b Block. apply guarded_rows.
  { intros y Member. apply visit_in in Member as (k & raw & At & Member).
    unfold report_row in Member. destruct (Validate.raw_access raw) eqn:Raw; [|contradiction].
    apply existsb_exists. exists raw. split; [eapply nth_error_In; exact At|now rewrite Raw]. }
  apply visit_ext. intros k raw At. destruct (index_skip _ _ _ At) as [tail Here].
  unfold report_row, operand_row, lookup_operand. rewrite Fn, Block, Here.
  destruct (Validate.raw_access raw); [|reflexivity].
  unfold function_lookup. destruct (lower_function _ _) as [pl|]; [|reflexivity].
  now rewrite (block_lookup_exact _ _ _ _ _ _ Block).
Qed.

Local Lemma first_in_part {X} (test : X -> bool) xs ys x :
  find test (xs ++ ys) = Some x ->
  find test xs = Some x \/ find test ys = Some x.
Proof.
  induction xs as [|a xs IH]; cbn [app find]; [now right|].
  destruct (test a); [now left|exact IH].
Qed.

Local Lemma first_in_group {X Y} (test : Y -> bool) (group : X -> list Y) xs y :
  find test (flat_map group xs) = Some y -> exists i, find test (group i) = Some y.
Proof.
  induction xs as [|i xs IH]; [discriminate|].
  cbn [flat_map]. intro First. apply first_in_part in First as [Here|Later].
  - now exists i.
  - exact (IH Later).
Qed.

(** A search for a particular item can skip every other
    function. Even if several rows match the test, it returns
    the first one in the original order. *)
Theorem find_in_item md item test :
  (forall i ordinal k tag pc text, test (i,ordinal,k,tag,pc,text) = true -> i = item) ->
  find test (proof_map_at md item) = find test (proof_map md).
Proof.
  intro Select.
  change (find test (proof_map_at md item) =
    find test (flat_map (proof_map_at md) (seq O (List.length md)))).
  destruct (find _ (flat_map _ _)) as [row|] eqn:Result.
  - destruct (first_in_group _ _ _ _ Result) as [i First].
    assert (i = item).
    { apply find_some in First as [Member Hit].
      unfold proof_map_at in Member.
      destruct (nth_error md i) as [[f| | | ]|]; try contradiction.
      cbn [item_rows] in Member. destruct (existsb _ _); [|contradiction].
      apply visit_in in Member as (ordinal & b & _ & Member).
      destruct (has_raw b); [|contradiction]. apply visit_in in Member.
      destruct Member as (k & raw & _ & Member).
      unfold report_row in Member. destruct (Validate.raw_access _); [|contradiction].
      destruct (function_lookup _ _ _ _ _) as [[pc body]|]; [|contradiction].
      destruct Member as [<-|[]]. now apply (Select _ _ _ _ _ _ Hit). }
    now subst i.
  - destruct (find test (proof_map_at md item)) as [row|] eqn:First; [|reflexivity].
    apply find_some in First as [Member Hit].
    exfalso. enough (test row = false) by congruence.
    apply (find_none _ _ Result). apply in_flat_map. exists item. split; [|exact Member].
    apply in_seq. split; [lia|]. apply nth_error_Some.
    intro Missing. unfold proof_map_at in Member. rewrite Missing in Member. contradiction.
Qed.

Theorem proof_map_sound md outputs item ordinal k tag pc lines :
  mapped_positions md outputs ->
  In (item,ordinal,k,tag,pc,lines) (proof_map md) ->
  exists f b raw rest q x off need body,
    raw_at md item ordinal k f b raw rest q x off need /\
    located_operand md outputs item ordinal k f b raw rest q x off need pc body /\
    tag = guard_name b k /\ tag <> "unknown" /\ lines = map rendered_line body.
Proof.
  intros Sites Row. rewrite proof_map_exact in Row. unfold direct_map in Row. apply visit_in in Row.
  destruct Row as (i & [g| | | ] & Fn & Row); try contradiction.
  apply visit_in in Row. destruct Row as (j & block & Block & Row).
  apply visit_in in Row. destruct Row as (m & op & _ & Row).
  unfold operand_row in Row.
  destruct (lookup_operand md i j m) as [[p body]|] eqn:Found; [|contradiction].
  destruct Row as [Same|[]]. injection Same as -> -> -> <- -> <-.
  destruct (lookup_sound _ _ _ _ _ _ _ Sites Found) as
    (f & b & raw & rest & q & x & off & need & At & Located).
  destruct At as (Fn' & Block' & Here & Raw).
  rewrite Fn in Fn'. injection Fn' as <-. rewrite Block in Block'. injection Block' as <-.
  exists g,block,raw,rest,q,x,off,need,body.
  split; [exact (conj Fn (conj Block (conj Here Raw)))|]. split; [exact Located|].
  destruct Located as (pl & code & _ & _ & _ & _ & Mapped).
  split; [reflexivity|]. split; [eapply known_guard; exact Mapped|reflexivity].
Qed.

Theorem proof_map_complete md outputs item ordinal k f b raw rest q x off need :
  mapped_positions md outputs ->
  raw_at md item ordinal k f b raw rest q x off need ->
  exists pc body,
    located_operand md outputs item ordinal k f b raw rest q x off need pc body /\
    In (item,ordinal,k,guard_name b k,pc,map rendered_line body) (proof_map md).
Proof.
  intros Sites At.
  destruct (lookup_complete _ _ _ _ _ _ _ _ _ _ _ _ _ Sites At)
    as (pc & body & Computed & Located).
  exists pc,body. split; [exact Located|].
  destruct At as (Fn & Block & Here & Raw). rewrite proof_map_exact. unfold direct_map.
  apply visit_in. exists item,(IFunc f). split; [exact Fn|].
  apply visit_in. exists ordinal,b. split; [exact Block|].
  apply visit_in. exists k,raw. split.
  - exact (proj1 (skipn_cons _ _ _ _ _ Here)).
  - unfold operand_row. rewrite Computed. left. reflexivity.
Qed.
