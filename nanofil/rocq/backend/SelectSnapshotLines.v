(** The private call divides the adapter into two instruction windows.
    The first one passes the packet. The return address points to
    the second one, which releases the overflow slots. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitObject Amd64Machine Amd64File SelectRep
  SelectPacket SelectFastCall SelectGenericWords SelectReservation SelectSnapshotArgs
  SelectSnapshotLayout SelectSnapshotHeader SelectSnapshotJump SelectSnapshotRun SelectVariadicRoute.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition finish name res drop := tl (generic_entry_call res drop (name ++ ".done")) ++
  [ins "pop" "q" [reg "r13"];ins "pop" "q" [reg "r12"];ins "pop" "q" [reg "rbx"];ins0 "ret" []].

Lemma split_body name f need ws res v b m zs :
  let ps := fn_params f in let n := List.length ps in let k := List.length zs in
  variadic_func f = true -> Abi.public_object f = Some (GenericOnly need ws res) ->
  In (fn_ret f) [RVoid;RClass W;RClass L;RClass P] ->
  Forall2 (fetch v b m n) (params 0 ps) zs ->
  Abi.adapter_return (fn_ret f) = Some res /\ ar_return res = Registers /\
  ws = params 0 ps ++ hidden /\
  rest name need ws res = SelectSnapshotRun.lines k (firstn 4 ws) (firstn 4 (zs ++ [b;b])) (skipn 4 ws) (skipn 4 (zs ++ [b;b])) name ++
    finish name res (pop k) ++ short_args (name ++ ".short") need.
Proof.
  intros ps n k Var Obj Result Fetch. unfold Abi.public_object in Obj. cbn zeta in Obj.
  destruct (Abi.adapter_return _) as [r|] eqn:Return; [|discriminate].
  rewrite Var in Obj.
  injection Obj as _ <- <-. split; [reflexivity|].
  assert (Reg : ar_return r = Registers).
  { destruct Result as [E|[E|[E|[E|[]]]]]; rewrite <- E in Return; injection Return as <-; reflexivity. }
  split; [exact Reg|]. split; [reflexivity|].
  assert (Call : generic_entry_call r (pop k) (name ++ ".done") =
    indirect_line :: tl (generic_entry_call r (pop k) (name ++ ".done"))).
  { destruct Result as [E|[E|[E|[E|[]]]]]; rewrite <- E in Return; injection Return as <-; reflexivity. }
  destruct (packet_layout _ _ _ _ _ _ name Fetch) as (Drop & Stores & Loads & _).
  set (all := params 0 ps ++ hidden) in *.
  change (rest name need all r = SelectSnapshotRun.lines k (firstn 4 all) (firstn 4 (zs ++ [b;b])) (skipn 4 all) (skipn 4 (zs ++ [b;b])) name ++
    finish name r (pop k) ++ short_args (name ++ ".short") need).
  unfold rest,variadic_adapter,reservation in *. rewrite Reg.
  destruct (typed_locations all Registers) as [[ls ns] nx]. cbn [fst snd] in Drop,Stores,Loads. fold k in Drop,Stores.
  rewrite Drop,Stores,Loads,Call. unfold SelectSnapshotRun.lines,load,finish,jump,header.
  cbn [ret_buffer_reservation skipn app]. now rewrite <- !app_assoc.
Qed.
