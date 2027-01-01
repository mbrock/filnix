(** The ordinary compiler can emit instructions that the AMD64 safety
    proof does not yet cover. The certified compiler withholds the entire
    listing unless the proof covers every action and the emitted labels
    are unique. It makes the same demands on the runtime, linker and
    caller as [SelectFamilies.safe]. *)

From Stdlib Require Import List Bool String.
From Nanofil Require Import Term Syntax Cfg Transport ValidFast.
From Nanofil Require IRNotation.
From Backend Require Import Asm Checks Compile Amd64Compiled Amd64AuditCompiler
  Amd64Labels Gimso SelectDriver SelectRep SelectReads.
From Backend Require ChecksProof Nfb SelectFamilies SelectRuntime SelectLibrary.

(** A candidate can come from any frontend. We run the [[validator]] on
    the final IR and check the labels on the very lines we return. *)
Definition checked md : option (list line) :=
  match valid_fast md with
  | Some true =>
      if plain_reads md && all_in_family SelectFamilies.family md then
        match force_pieces (Regs.module_code_allocated md) with
        | Some os => let code := output_lines os in
                     if unique_labels code then Some code else None
        | None => None end
      else None
  | _ => None end.

Definition certify {S : Type} (candidate : S -> option Syntax.module) src :=
  match candidate src with Some md => checked md | None => None end.

(** The witness is the module the frontend actually supplied. Safety
    does not say that this module implements the source program.

    A library can keep pointers to functions the program never names.
    The collector can trace such a pointer, but the single-file proof
    cannot follow a call through it. If the file dispatches through an
    unknown pointer, [SelectFamilies.dispatch_closed] requires the loader
    to register every function by name. The compiler cannot check this
    condition from the file alone. *)
Theorem safe {S : Type} (candidate : S -> option Syntax.module) src code E w table :
  (forall md, candidate src = Some md -> SelectFamilies.dispatch_closed w md) ->
  certify candidate src = Some code ->
  exists md, candidate src = Some md /\ validated md /\ covered SelectFamilies.family md /\
    compiles_to_amd64 md code /\
    memory_safe E (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
      (SelectLibrary.links E w table) (SelectFamilies.sites w) md code.
Proof.
  intro Registry. unfold certify. destruct (candidate src) as [md|]; [|discriminate].
  unfold checked. rewrite valid_fast_eq. destruct (Validate.valid md) as [[]|] eqn:V; try discriminate.
  destruct (_ && _) eqn:C; [|discriminate]. apply andb_true_iff in C as [P F].
  apply plain_ok in P as [A B].
  destruct (force_pieces _) as [os|] eqn:G; [|discriminate].
  destruct (unique_labels _) eqn:U; [|discriminate]. intros [= <-].
  assert (covered SelectFamilies.family md) as Cover by exact (conj A (conj B F)).
  assert (compiles_to_amd64 md (output_lines os)) as Built by (exists os; auto).
  exists md. split; [reflexivity|]. split; [exact V|]. split; [exact Cover|].
  split; [exact Built|exact (SelectFamilies.safe E w table md _ (Registry md eq_refl) V Cover Built)].
Qed.

(** The optimizing frontend has already propagated copies. Like the
    ordinary compiler, we validate the input to the check passes before
    running them. We pass their result directly to [checked]. *)
Definition copied (mode : checks_mode) (src : term) : option (list line) :=
  let* encoded := Pizlonate.pizlonate_module src in
  let* md := decode_module encoded in
  match valid_fast md with
  | Some true => checked (checks_module mode md)
  | _ => None end.

(** The other entry point also promotes locals and propagates copies. *)
Definition full (mode : checks_mode) (src : term) : option (list line) :=
  let* promoted := Promote.promote_module src in
  let* propagated := Copy.copy_module promoted in
  copied mode propagated.

(** We compare with the version of the ordinary compiler that always
    validates the result. [ChecksProof.checked_code_eq] justifies this
    comparison even when the ordinary compiler skips that check. *)
Lemma copied_output mode src code : copied mode src = Some code ->
  (exists ps, checked_lines_allocated_checks mode src = Pieces ps) /\
  certify (checked_final mode) src = Some code.
Proof.
  unfold copied, checked_lines_allocated_checks, certify, checked_final.
  rewrite ChecksProof.checked_code_eq. unfold checked_code_with.
  destruct (Pizlonate.pizlonate_module src) as [encoded|]; [|discriminate].
  destruct (decode_module encoded) as [md|]; [|discriminate].
  destruct (valid_fast md) as [[]|]; try discriminate.
  intro H. split; [|exact H]. unfold checked in H.
  destruct (valid_fast (checks_module mode md)) as [[]|] eqn:V; try discriminate.
  destruct mode; cbn beta iota zeta; rewrite ?V; eexists; reflexivity.
Qed.

(** The ordinary compiler returns delayed pieces. [compiles_to_amd64]
    says that forcing those same pieces yields the entire listing. *)
Definition certified_output E w table final ordinary code :=
  exists md, final = Some md /\ ordinary = Pieces (Regs.module_code_allocated md) /\
    validated md /\ covered SelectFamilies.family md /\ compiles_to_amd64 md code /\
    memory_safe E (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
      (SelectLibrary.links E w table) (SelectFamilies.sites w) md code.

Local Lemma same_output candidate (src : term) ordinary code E w table :
  (forall md, candidate src = Some md -> SelectFamilies.dispatch_closed w md) ->
  certify candidate src = Some code ->
  (exists ps, ordinary = Pieces ps) ->
  (forall ps, ordinary = Pieces ps -> exists md, candidate src = Some md /\
    validated md /\ ps = Regs.module_code_allocated md) ->
  certified_output E w table (candidate src) ordinary code.
Proof.
  intros Registry Done [ps O] Pin. destruct (Pin ps O) as (md & F & _ & ->).
  destruct (safe _ _ _ E w table Registry Done) as (m & M & Rest).
  rewrite F in M. injection M as <-. exists md. exact (conj F (conj O Rest)).
Qed.

Theorem copied_safe mode src code E w table :
  (forall md, checked_final mode src = Some md -> SelectFamilies.dispatch_closed w md) ->
  copied mode src = Some code ->
  certified_output E w table (checked_final mode src) (checked_lines_allocated_checks mode src) code.
Proof.
  intros Registry H. destruct (copied_output _ _ _ H) as [O C].
  exact (same_output _ _ _ _ E w table Registry C O (checked_allocated_valid mode src)).
Qed.

Theorem full_safe mode src code E w table :
  (forall md, final_module mode src = Some md -> SelectFamilies.dispatch_closed w md) ->
  full mode src = Some code ->
  certified_output E w table (final_module mode src) (cc_allocated_checks mode src) code.
Proof.
  intros Registry H. apply same_output; [exact Registry| | |exact (allocated_valid mode src)].
  all: unfold full in H; unfold certify, final_module, cc_allocated_checks, promoted_code;
    destruct (Promote.promote_module src) as [promoted|]; [|discriminate];
    destruct (Copy.copy_module promoted) as [propagated|]; [|discriminate];
    apply copied_output in H; tauto.
Qed.

Import ListNotations IRNotation.
Local Open Scope string_scope.

Example accepts_pointer : let src := Nfb.enc_module [IFunc ir_fn{ "export" "identity"(P %"p") -> (RClass P) {
  @"entry": => ret %"p"
} }] in match copied CMCombined src, full CMCombined src with
  | Some (_ :: _), Some (_ :: _) => true | _, _ => false end = true.
Proof. vm_compute. reflexivity. Qed.

(** The ordinary compiler emits the timestamp instruction with unique
    labels. Selection coverage alone rules it out here. *)
Example rejects_clock : let src := Nfb.enc_module [IFunc ir_fn{ "export" "ticks"(P %"p") -> (RClass W) {
  @"entry": (AsmFixed FxRdtsc [] [(GpA,TAtom "lo");(GpD,TAtom "hi")]) => ret %"lo"
} }] in
  match cc_allocated_checks CMCombined src, final_module CMCombined src with
  | Pieces ps, Some md => match force_pieces ps with
    | Some os => unique_labels (output_lines os) && plain_reads md &&
                 negb (all_in_family SelectFamilies.family md)
    | None => false end
  | _, _ => false end = true /\ copied CMCombined src = None /\ full CMCombined src = None.
Proof. vm_compute. now repeat split. Qed.
