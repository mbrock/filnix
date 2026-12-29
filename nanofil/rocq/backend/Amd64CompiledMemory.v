(** Which lines justify a memory operation in a compiled
    function? We use the position of the instruction in the
    final IR to find its assembly and the reason it can run.
    Identical instructions still occupy different ranges.

    Which pointer may the operation use? If no trap is pending,
    we match the operation's row in the map to the permission
    for the pointer it actually uses. Both compiler entry points
    give us proof that the [[validator]] accepted the IR.

    We follow IR executions in the interpreter's runtime, which never
    reuses an address. The [GIMSO] theorem in Gimso.v allows the heap
    allocator to reuse addresses. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate
  Walk Runtime Chain.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Checks Compile
  Amd64LoopGuard Amd64Compiled Amd64RawAuthority Amd64CompiledAccess
  Amd64NativeGuarantee Amd64StaticUsesMapped Amd64StaticUsesLookup
  Amd64StaticUsesReport Amd64StaticUsesReasons Amd64StaticUsesDisjoint
  Amd64ControlTargets Amd64LocalAccessSafety.
Import InterpHull.P.I.RM.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The row for a reached access

    Each output piece is a function, global object or declaration.
    We use the index of the function in the module and the index
    of the block in that function. The final index counts IR
    instructions in the block. *)

Definition authorized_rows md outputs :=
  forall globals main args initial m fuel s0 cfg s,
    let ge := mkGenv md globals InterpRuntime.free in
    let fr := c_frame cfg in
    let f := fr_fn fr in
    In (IFunc main) md -> call_frame main args = Some initial ->
    InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
    forall l raw rest j q x off need,
      fr_doomed fr = None -> fr_at fr = Exec l (raw :: rest) j ->
      Validate.raw_access raw = Some (q,x,off,need) ->
      exists v pp item ordinal b k pc lines code,
        raw_permission ge fr (c_mem cfg) q x off need v pp /\
        raw_at md item ordinal k f b raw rest q x off need /\
        b_label b = l /\ b_jump b = j /\
        In (item,ordinal,k,guard_name b k,pc,map rendered_line lines) (proof_map md) /\
        nth_error outputs item = Some [code] /\ placed_at code pc lines /\
        0 < List.length lines /\
        reported_reason md f code pc lines b k raw rest q x off need (guard_name b k).

Lemma locate_reached md outputs :
  authorized_runs md outputs -> mapped_positions md outputs ->
  authorized_rows md outputs.
Proof.
  intros Runs Sites globals main args initial m fuel s0 cfg s ge fr f Main Call Ready Run
    l raw rest j q x off need Clear At Raw.
  destruct (Runs globals main args initial m fuel s0 cfg s Main Call Ready Run
    l raw rest j q x off need Clear At Raw)
    as (item & pl & code & b & k & Item & _ & _ & _ & Block & Label & Here & Jump
      & v & pp & Permit & _).
  destruct (In_nth_error _ _ Block) as [ordinal Nth].
  assert (Position : raw_at md item ordinal k f b raw rest q x off need)
    by exact (conj Item (conj Nth (conj Here Raw))).
  destruct (proof_map_complete _ _ _ _ _ _ _ _ _ _ _ _ _ Sites Position)
    as (pc & lines & Located & Row).
  destruct (located_reason _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Located)
    as (body & Piece & Placed & Reason).
  exists v,pp,item,ordinal,b,k,pc,lines,body.
  split; [exact Permit|]. split; [exact Position|]. split; [exact Label|].
  split; [exact Jump|]. split; [exact Row|]. split; [exact Piece|].
  split; [exact Placed|]. split; [eapply reason_positive; exact Reason|exact Reason].
Qed.

(** ## What successful compilation gives us

    How can we tell two sites apart even if neither ever runs?
    The map lists their lines in program order without overlap,
    even in blocks we cannot reach. We check branch targets
    separately to protect labels inside the code for locals. *)

Record memory_guarantees md outputs : Prop := {
  access_proofs : access_guarantees md outputs;
  all_positions : mapped_positions md outputs;
  reached_positions : authorized_rows md outputs;

  ordered_ranges : forall item ordinal k tag pc text next k' tag' pc' text',
    In (item,ordinal,k,tag,pc,text) (proof_map md) ->
    In (item,next,k',tag',pc',text') (proof_map md) ->
    ordinal < next \/ ordinal = next /\ k < k' ->
    pc < pc' /\ pc + List.length text <= pc';

  protected_locals : forall item f code entry,
    nth_error md item = Some (IFunc f) ->
    nth_error outputs item = Some [code] ->
    checked_targets code entry = true ->
    exists pl, lower_function (module_symbols md) f = Some pl /\
      local_safety f pl code entry
}.

(** The optimizing frontend can ask for emission directly
    after the last IR pass. The same proof applies to any
    validated module whose allocated pieces all succeed. *)
Theorem validated_memory md outputs :
  Validate.valid md = Some true ->
  force_pieces (module_code_allocated md) = Some outputs ->
  memory_guarantees md outputs.
Proof.
  intros Valid Forced.
  pose proof (validated_attempts _ _ Valid Forced) as Facts.
  pose proof (validated_mapped_positions _ _ Valid Forced) as Sites.
  constructor.
  - exact Facts.
  - exact Sites.
  - exact (locate_reached _ _ (justified_runs _ _ Facts) Sites).
  - intros. eapply proof_map_disjoint; eassumption.
  - intros item f code entry Item Piece Check.
    destruct (Sites _ _ Item) as (pl & body & Output & Lower & Emit & _).
    rewrite Piece in Output. injection Output as <-.
    exists pl. split; [exact Lower|].
    exact (validated_local_safety _ _ _ _ _ _ Valid (nth_error_In _ _ Item) Lower Emit Check).
Qed.

Theorem compiled_memory mode source ps outputs :
  (compile_allocated_checks mode source = Pieces ps \/
    cc_allocated_checks mode source = Pieces ps) ->
  force_pieces ps = Some outputs ->
  exists md, final_module mode source = Some md /\
    ps = module_code_allocated md /\ memory_guarantees md outputs.
Proof.
  intros Build Forced.
  destruct (compiled_attempts _ _ _ _ Build Forced) as (md & Final & Same & Facts).
  exists md. split; [exact Final|]. split; [exact Same|].
  apply validated_memory; [exact (validated_output _ _ Facts)|].
  now rewrite <- Same.
Qed.
