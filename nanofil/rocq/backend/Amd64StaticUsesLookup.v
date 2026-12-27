(** We look up a [[raw-access|raw access]] by three numbers
    in the final IR. They count the module item, the block in
    the function, and the instruction in the block, all from
    zero. The result gives a line number in the function and
    the sequence of assembly lines that implements this access.

    The lookup computes the plan and line numbers. The proof
    connects the answer to the output of the compiler, including
    the case where two different occurrences emit identical
    instructions. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Compile
  Amd64LoopGuard Amd64StaticUsesMap Amd64StaticUsesMapped.
Import ListNotations.
Local Open Scope list_scope.

(** ## Looking up an instruction

    An instruction number counts every entry, including
    source locations and checks. The lookup rejects entries
    for which the [[validator]] sees no raw operand. *)

Definition lookup_operand (md : Syntax.module) item ordinal k : option (nat * list line) :=
  match nth_error md item with
  | Some (IFunc f) =>
      match nth_error (fn_blocks f) ordinal with
      | Some b =>
          match skipn k (b_insts b) with
          | raw :: _ =>
              match Validate.raw_access raw with
              | Some _ =>
                  let sy := module_symbols md in
                  match lower_function sy f with
                  | Some pl => located_lines sy f pl ordinal k
                  | None => None
                  end
              | None => None
              end
          | [] => None
          end
      | None => None
      end
  | _ => None
  end.

Definition raw_at md item ordinal k f b raw rest q x off need :=
  nth_error md item = Some (IFunc f) /\
  nth_error (fn_blocks f) ordinal = Some b /\
  skipn k (b_insts b) = raw :: rest /\
  Validate.raw_access raw = Some (q,x,off,need).

Definition located_operand md outputs item ordinal k f b raw rest q x off need pc body :=
  let sy := module_symbols md in
  exists pl code,
    nth_error outputs item = Some [code] /\
    lower_function sy f = Some pl /\
    located_lines sy f pl ordinal k = Some (pc,body) /\
    placed_at code pc body /\
    mapped_access sy md f pl code ordinal b k raw rest q x off need.

(** ## Agreement with compilation

    The compiler places an implementation at the computed
    line for every raw operand. Conversely, every successful
    lookup identifies such an operand and recovers its check
    or reuse evidence. *)

Theorem lookup_complete md outputs item ordinal k f b raw rest q x off need :
  mapped_positions md outputs ->
  raw_at md item ordinal k f b raw rest q x off need ->
  exists pc body, lookup_operand md item ordinal k = Some (pc,body) /\
    located_operand md outputs item ordinal k f b raw rest q x off need pc body.
Proof.
  intros Sites (Fn & Block & Here & Raw).
  destruct (Sites item f Fn) as (pl & code & Piece & Lower & Emit & All).
  destruct (All ordinal b k raw rest q x off need Block Here Raw) as
    ((pb & fi & pc & body & _ & _ & _ & _ & Lines & _ & Placed) & Mapped).
  exists pc,body. split.
  - unfold lookup_operand. now rewrite Fn, Block, Here, Raw, Lower.
  - exists pl,code. exact (conj Piece (conj Lower (conj Lines (conj Placed Mapped)))).
Qed.

Theorem lookup_sound md outputs item ordinal k pc body :
  mapped_positions md outputs ->
  lookup_operand md item ordinal k = Some (pc,body) ->
  exists f b raw rest q x off need,
    raw_at md item ordinal k f b raw rest q x off need /\
    located_operand md outputs item ordinal k f b raw rest q x off need pc body.
Proof.
  intros Sites Found. pose proof Found as Locate.
  unfold lookup_operand in Found.
  destruct (nth_error md item) as [[f| | | ]|] eqn:Fn; try discriminate.
  destruct (nth_error (fn_blocks f) ordinal) as [b|] eqn:Block; try discriminate.
  destruct (skipn k (b_insts b)) as [|raw rest] eqn:Here; try discriminate.
  destruct (Validate.raw_access raw) as [[[[q x] off] need]|] eqn:Raw; try discriminate.
  assert (At : raw_at md item ordinal k f b raw rest q x off need)
    by exact (conj Fn (conj Block (conj Here Raw))).
  destruct (lookup_complete _ _ _ _ _ _ _ _ _ _ _ _ _ Sites At)
    as (start & lines & Computed & Evidence).
  rewrite Locate in Computed. injection Computed as <- <-.
  exists f,b,raw,rest,q,x,off,need. exact (conj At Evidence).
Qed.
