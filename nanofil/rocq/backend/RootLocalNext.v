(** A local store changes the payload and sometimes the shadow of a
    stack object. Neither write changes which addresses the public
    call reserved or which frames remain on the stack. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AllocatedHome Located LocatedAllocation Gimso SelectRep SelectFragment SelectMoves
  SelectStack SelectReturn SelectLocalInit Amd64StaticUsesLines Amd64AuditCompiler Amd64File
  SelectDriver SelectInv SelectCopy SelectRetained SelectLocalPrivate SelectWindows.
From Backend Require RootCarry RootSaved RootPaths RootEntry RootCut SelectLocalState
  OpenLocated Ledger History SelectLocalApart PacketRoot SelectBank.
Import ListNotations.
Local Open Scope Z_scope.

Lemma advance E w md os {rt} (a : addresses rt (output_lines os)) ge c inner sites s l pc u next j v
    f pl rc st id size obj root :
  PacketRoot.adapter c = true -> RootCut.current w md os a ge true sites [] c inner l pc u ->
  OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  local_path ge (layout_of md) [] l next -> active_frame w md os a inner s l u ->
  active_frame w md os a inner s next v -> resident w md c next v -> SelectLocalState.live w md c next v ->
  frame_ready next -> item_start os md j -> lc_callers next = lc_callers l ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) -> lf_fn (lc_frame l) = f ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  layout_ok f pl rc id size = true -> storage rc id = Some (obj,root) ->
  body (allocated_placement f pl rc) rc s st u -> mapped v = mapped u ->
  (forall y, ~ SelectLocalApart.occupies s obj root y -> bytes v y = bytes u y) ->
  (forall r, get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  get_reg S64 RBP v = get_reg S64 RBP u -> stack v = stack u ->
  RootCut.current w md os a ge true sites [] c inner next j v /\
  OpenLocated.open_reached E md ge c next /\ Ledger.account w (call_memory c) (lc_mem next).
Proof.
  intros Test [Facts Outside Origin Program Path Replay Back Anchor _ _ _ _ Bank]
    Reach Account Full Active After Roots Alive Frame Begin CS Locals Fn Plan Ctx Layout Storage Image Map Bytes Reg BP SP.
  pose proof (area _ _ _ _ _ _ _ _ Active) as Area. rewrite Fn in Area.
  destruct (private_update _ _ _ _ _ _ _ _ _ _ _ Layout Storage (Area _ _ Plan Ctx) Image Bytes Reg BP SP) as (_ & Private & _).
  pose proof (RootCarry.setup _ _ _ _ _ _ Test _ Facts Anchor) as Setup.
  pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ (RootSaved.ready _ _ _ _ Setup))) as M.
  destruct (RootEntry.paths _ _ _ _ _ _ _ Program M Full Path Replay Reach) as (Later & Again & Open).
  destruct (RootPaths.frame _ _ _ _ _ _ _ _ Test Anchor (bounds_at _ _ _ _ _ _ _ _ Active)) as (_ & _ & Saved).
  pose proof (SelectForwardKeep.regions _ _ _ _ _ Full) as Same.
  split; [|exact (conj Open (Ledger.advance _ _ _ _ Account (History.same _ _ _ Same)))].
  constructor; try assumption.
  - unfold ImageOrigin.backed. now rewrite Map.
  - exact (Saved v Private).
  - auto.
  - left. split; [exact Begin|]. apply running; [exact Frame|now exists s|exact Begin].
  - unfold balance. rewrite Locals,CS. exact (SelectBank.change _ _ _ _ _ Bank Same).
Qed.
