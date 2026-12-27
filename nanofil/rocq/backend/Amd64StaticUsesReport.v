(** We can print an index of all [[raw-access|raw accesses]]
    in a small final module. Each row gives the source position,
    the kind of check, the first assembly line and the text
    of the corresponding instructions.

    The report uses the compiler's assembly printer. We keep
    the lines separate so that the reader can count positions
    in the procedure model, where a label also occupies a line. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Invariant.
From Backend Require Import Asm Plan Abi Layout Emit Regs Compile
  Amd64NativeSite Amd64ReusePosition Amd64StaticUsesMapped Amd64StaticUsesLookup.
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

Definition proof_map md :=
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

Theorem proof_map_sound md outputs item ordinal k tag pc lines :
  mapped_positions md outputs ->
  In (item,ordinal,k,tag,pc,lines) (proof_map md) ->
  exists f b raw rest q x off need body,
    raw_at md item ordinal k f b raw rest q x off need /\
    located_operand md outputs item ordinal k f b raw rest q x off need pc body /\
    tag = guard_name b k /\ tag <> "unknown" /\ lines = map rendered_line body.
Proof.
  intros Sites Row. unfold proof_map in Row. apply visit_in in Row.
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
  destruct At as (Fn & Block & Here & Raw). unfold proof_map.
  apply visit_in. exists item,(IFunc f). split; [exact Fn|].
  apply visit_in. exists ordinal,b. split; [exact Block|].
  apply visit_in. exists k,raw. split.
  - exact (proj1 (skipn_cons _ _ _ _ _ Here)).
  - unfold operand_row. rewrite Computed. left. reflexivity.
Qed.
