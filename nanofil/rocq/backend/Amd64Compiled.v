(** The compiler produces assembly one piece at a time. Once
    every piece succeeds, we can find the lines for the function
    that contains a [[check]] we reached in the IR. We can recover
    that IR whichever way we asked the compiler to assign registers.

    Validation rules out [[unchecked]] steps in the IR. At a
    full or half check we also locate the native guard. Its
    execution starts with the pointer in the scratch registers
    and the object's header in machine memory.

    We follow IR executions in the interpreter's runtime, which never
    reuses an address. The [GIMSO] theorem in Gimso.v allows the heap
    allocator to reuse addresses. *)

From Stdlib Require Import List ZArith Bool Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Walk Runtime Chain.
From Nanofil Require Transport Validate ValidFast.
From Backend Require Import Asm Plan Abi Regs Checks Compile Amd64Access
  Amd64ReachedInteger Amd64Gimso.
From Backend Require Emit Copy Promote Pizlonate PizlonateSoundness ChecksProof Fuse.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Recovering the validated module

    How do we know the compiler checked the code we use here?
    It promotes values and propagates copies before
    [[pizlonate|pizlonation]], then decodes the module and runs
    the chosen check passes. We show that the version that always
    rechecks the result gives the same answer. *)

Definition checked_final mode copied :=
  let* checked := Pizlonate.pizlonate_module copied in
  let* md := Transport.decode_module checked in
  Some (checks_module mode md).

Definition final_module mode source :=
  let* promoted := Promote.promote_module source in
  let* copied := Copy.copy_module promoted in
  checked_final mode copied.

Lemma allocated_entry mode source ps :
  compile_allocated_checks mode source = Pieces ps ->
  cc_allocated_checks mode source = Pieces ps.
Proof.
  unfold compile_allocated_checks.
  destruct source as [| |f [|[| | |items] [|extra rest]]|]; try discriminate.
  repeat match goal with
  | |- (if ?cond then _ else _) = _ -> _ => destruct cond; try discriminate
  end. auto.
Qed.

(** The optimizing frontend has already performed promotion.
    It calls the second half of the same compiler directly. *)
Lemma checked_allocated_valid mode copied ps :
  checked_lines_allocated_checks mode copied = Pieces ps ->
  exists md, checked_final mode copied = Some md /\
    Validate.valid md = Some true /\ ps = module_code_allocated md.
Proof.
  unfold checked_lines_allocated_checks, checked_final.
  rewrite ChecksProof.checked_code_eq. unfold checked_code_with.
  destruct (Pizlonate.pizlonate_module copied) as [checked|]; [|discriminate].
  destruct (Transport.decode_module checked) as [md|]; [|discriminate].
  destruct (ValidFast.valid_fast md) as [[]|] eqn:Valid; try discriminate.
  rewrite ValidFast.valid_fast_eq in Valid.
  intro Good. exists (checks_module mode md). split; [reflexivity|].
  destruct mode; cbn beta iota zeta in *.
  1: injection Good as <-. exact (conj Valid eq_refl).
  all: match type of Good with
    | context [ValidFast.valid_fast ?result] =>
        destruct (ValidFast.valid_fast result) as [[]|] eqn:Accept;
          try discriminate Good
    end.
  all: rewrite ValidFast.valid_fast_eq in Accept; injection Good as <-;
       exact (conj Accept eq_refl).
Qed.

Lemma allocated_valid mode source ps :
  cc_allocated_checks mode source = Pieces ps ->
  exists md, final_module mode source = Some md /\
    Validate.valid md = Some true /\ ps = module_code_allocated md.
Proof.
  unfold cc_allocated_checks, promoted_code, final_module.
  destruct (Promote.promote_module source) as [promoted|]; [|discriminate].
  destruct (Copy.copy_module promoted) as [copied|]; [|discriminate].
  exact (checked_allocated_valid mode copied ps).
Qed.

(** ## Finding the emitted piece

    Each item contributes one piece at the same index as in
    the module. A function that calls setjmp keeps its stack
    implementation. Every other function uses the allocated
    code studied here. *)

Definition force_pieces (ps : list (unit -> option (list (list line)))) :=
  Plan.all_some (fun piece => piece tt) ps.

Local Lemma piece_at ps outputs index piece :
  force_pieces ps = Some outputs -> nth_error ps index = Some piece ->
  exists lines, piece tt = Some lines /\ nth_error outputs index = Some lines.
Proof.
  unfold force_pieces. revert outputs index.
  induction ps as [|p ps IH]; intros outputs index Done At.
  - destruct index; discriminate.
  - cbn [Plan.all_some] in Done. destruct (p tt) as [lines|] eqn:First; [|discriminate].
    destruct (Plan.all_some _ ps) as [rest|] eqn:Others; [|discriminate].
    injection Done as <-. destruct index as [|index].
    + injection At as <-. exists lines. now split.
    + exact (IH rest index eq_refl At).
Qed.

Lemma emitted_function_piece md outputs f index :
  let sy := module_symbols md in
  force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md index = Some (IFunc f) ->
  exists pl code, lower_function sy f = Some pl /\
    (if setjmp_func f then Some (Emit.function_code false pl)
     else function_code_allocated sy f pl) = Some code /\
    nth_error outputs index = Some [code].
Proof.
  intros sy Forced Here.
  assert (Piece : nth_error (module_code_allocated md) index =
    Some (item_piece_allocated sy (IFunc f))).
  { unfold module_code_allocated. rewrite nth_error_app1, nth_error_map.
    - rewrite Here. reflexivity.
    - rewrite length_map. apply nth_error_Some. rewrite Here. discriminate. }
  destruct (piece_at _ _ _ _ Forced Piece) as [lines [Built Position]].
  unfold item_piece_allocated, item_code_allocated in Built.
  destruct (lower_function sy f) as [pl|] eqn:Lower; [|discriminate Built].
  destruct (if setjmp_func f then Some (Emit.function_code false pl)
            else function_code_allocated sy f pl) as [code|] eqn:Emit; [|discriminate Built].
  injection Built as <-. exists pl,code. auto.
Qed.

Lemma function_piece md outputs f index :
  let sy := module_symbols md in
  force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md index = Some (IFunc f) -> setjmp_func f = false ->
  exists pl code, lower_function sy f = Some pl /\
    function_code_allocated sy f pl = Some code /\ nth_error outputs index = Some [code].
Proof.
  intros sy Forced Here Plain.
  destruct (emitted_function_piece _ _ _ _ Forced Here) as (pl & code & Lower & Emit & Lines).
  rewrite Plain in Emit. exists pl,code. exact (conj Lower (conj Emit Lines)).
Qed.

(** ## Reaching a check

    A module can pass validation without containing a single
    check. The interpreter cannot reach a check in that case.
    We use the plain execution invariant to recover the
    checked flag exactly where the native proof needs it. *)

Local Lemma sound_run ge st st' :
  mreachable ge st st' ->
  PizlonateSoundness.InterpPizlonateSound.S.GD.G.H.P.I.RM.mreachable ge st st'.
Proof.
  intro Run. induction Run as [st st' Step|st|st mid st' _ IH _ IH'].
  - apply rt_step. destruct Step; econstructor; eassumption.
  - apply rt_refl.
  - exact (rt_trans _ _ _ _ _ IH IH').
Qed.

Lemma checked_at_test md globals main args initial m fuel s0 cfg s
    l p q earlier side n rights al rest j :
  let ge := mkGenv md globals InterpRuntime.free in
  let test := aligned_test p q earlier side n rights al in
  In (IFunc main) md -> call_frame main args = Some initial ->
  mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
  fr_at (c_frame cfg) = Exec l (test :: rest) j ->
  Validate.module_checked md = true.
Proof.
  intros ge test Main Call Run At.
  destruct (Validate.module_checked md) eqn:Flag; [reflexivity|].
  assert (Start : PizlonateSoundness.plain_config md (mkConfig initial [] m fuel)).
  { split; [exact (PizlonateSoundness.plain_call_frame _ _ _ _ Main Call)|constructor]. }
  destruct (PizlonateSoundness.InterpPizlonateSound.plain_mreachable ge md
    (mkConfig initial [] m fuel,s0) (cfg,s)
    eq_refl Flag Start (sound_run _ _ _ Run)) as [[_ [_ Plain]] _].
  cbn [fst] in Plain. rewrite At in Plain. apply Forall_inv in Plain.
  destruct side; discriminate Plain.
Qed.

(** ## What successful compilation guarantees

    We start the [[interpreter]] at any defined function in
    ready memory. No reachable configuration takes an unchecked
    step. At a full or half check paired with a heap access at
    offset zero, the corresponding output piece contains the
    native guard for that access. *)

Definition safe_runs md outputs :=
  forall globals main args initial m fuel s0 cfg s,
    let ge := mkGenv md globals InterpRuntime.free in
    let fr := c_frame cfg in
    let f := fr_fn fr in
    let sy := module_symbols md in
    In (IFunc main) md -> call_frame main args = Some initial ->
    InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
    (forall why, step ge cfg <> Done (Unchecked why)) /\
    forall l rest j p q earlier side n rights al raw x need,
      let test := aligned_test p q earlier side n rights al in
      fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
      Validate.raw_access raw = Some (q,x,0,need) -> setjmp_func f = false ->
      exists index pl code ac,
        nth_error md index = Some (IFunc f) /\ nth_error outputs index = Some [code] /\
        lower_function sy f = Some pl /\ function_code_allocated sy f pl = Some code /\
        Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac /\
        at_reached_access sy cfg pl code l side n rights al ac
          (guarded_site ge cfg l (raw :: rest) j p q side n rights al ac x need).

Theorem validated_guards md outputs :
  Validate.valid md = Some true ->
  force_pieces (module_code_allocated md) = Some outputs ->
  safe_runs md outputs.
Proof.
  intros Valid Forced globals main args initial m fuel s0 cfg s ge fr f sy Main Call Ready Run.
  split.
  - intro why. exact (PizlonateSoundness.interp_valid_module_no_unchecked md globals
      main args initial m fuel s0 cfg s why Valid Main Call Ready (sound_run _ _ _ Run)).
  - intros l rest j p q earlier side n rights al raw x need test Clear At Raw Allocated.
    assert (Md : checked_module md).
    { split; [exact Valid|].
      exact (checked_at_test md globals main args initial m fuel s0 cfg s
        l p q earlier side n rights al (raw :: rest) j Main Call Run At). }
    destruct (reached_position md globals main args initial m fuel s0 cfg s l _ j
      Md Main Call Ready Run At) as [Fn _].
    destruct (In_nth_error _ _ Fn) as [index Item].
    destruct (function_piece _ _ _ _ Forced Item Allocated) as [pl [code [Lower [Emit Lines]]]].
    destruct (reached_guard md globals main args initial m fuel s0 cfg s l rest j
      p q earlier side n rights al raw x need sy pl code
      Md Main Call Ready Run Clear At Raw Lower Emit) as [ac [Select Guard]].
    exists index,pl,code,ac.
    exact (conj Item (conj Lines (conj Lower (conj Emit (conj Select Guard))))).
Qed.

(** The C entry point also accepts plain modules. Neither entry
    point needs an extra validity hypothesis about the input.
    Both use the same validated IR for all the emitted pieces. *)
Theorem compiled_guards mode source ps outputs :
  (compile_allocated_checks mode source = Pieces ps \/
    cc_allocated_checks mode source = Pieces ps) ->
  force_pieces ps = Some outputs ->
  exists md, final_module mode source = Some md /\
    Validate.valid md = Some true /\ ps = module_code_allocated md /\
    safe_runs md outputs.
Proof.
  intros Entry Forced.
  assert (Build : cc_allocated_checks mode source = Pieces ps).
  { destruct Entry as [Compile|Compile]; [now apply allocated_entry|exact Compile]. }
  destruct (allocated_valid _ _ _ Build) as [md [Final [Valid ->]]].
  exists md. split; [exact Final|]. split; [exact Valid|]. split; [reflexivity|].
  exact (validated_guards _ _ Valid Forced).
Qed.
