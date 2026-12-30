(** A listing can have the right length and labels but contain the wrong
    instructions. We rerun the allocator and emitter for every file and
    compare all the lines. We also check the addresses that local labels
    and the [[getter]] table assign to those lines. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics Values Memory ValidFast.
From Nanofil Require Validate.
From Backend Require Import Asm Amd64Compiled Amd64AuditCompiler Amd64Labels
  Amd64ProcedureLoop ImageEnvironment SelectCrossEdge FunctionImage Gimso SelectReads.
From Backend Require ImageLines ImageFold ImageRows ImageGraft SelectImport Regs.
Local Open Scope Z_scope.

Definition replay md ls :=
  match valid_fast md with
  | Some true => plain_reads md &&
    match force_pieces (Regs.module_code_allocated md) with
    | Some os => ImageFold.equal ls (output_lines os) && unique_labels ls
    | None => false end
  | _ => false end.

Lemma compiled md ls : replay md ls = true -> validated md /\
  (LocatedAllocation.plain_module md /\ LocatedAllocation.no_dropped_reads md) /\
  compiles_to_amd64 md ls.
Proof.
  unfold replay. rewrite valid_fast_eq. destruct (Validate.valid md) as [[|]|] eqn:V; try discriminate.
  rewrite andb_true_iff. intros [Reads Emit].
  destruct (force_pieces _) as [os|] eqn:E; [|discriminate].
  apply andb_true_iff in Emit as [Same Labels]. apply ImageFold.eq_lines in Same as Eq.
  exact (conj V (conj (plain_ok md Reads) (ex_intro _ os (conj E (conj Eq Labels))))).
Qed.

Section Image.
Variable T : ImageEnvironment.table.
Variable base : Z.
Variable source : nat -> Syntax.module.
Variable listing : nat -> list line.
Variable points : nat -> ImageLines.rows.

Definition local i l := match l with
  | Label (LSym s) => match label_pc (listing i) s, symbol T i s with
    | Some p,Some x => x =? base + ImageLines.offset (points i) p
    | _,_ => false end
  | _ => true end.

(** The candidate check inspects only the table and the module. We can
    run it without providing implementations of the library functions. *)
Definition inert := Helpers (fun _ _ => None) (fun _ _ => None).
Definition check_file i := replay (source i) (listing i) &&
  ImageLines.checked (listing i) (points i) && forallb (local i) (listing i) &&
  match candidate T inert i (source i) with Some _ => true | None => false end.
Definition check count := (0 <=? base) && (base <? 2^48) && forallb check_file (seq 0 count).

Variable count : nat.
Hypothesis Accept : check count = true.
Let idx (i : Fin.t count) := proj1_sig (Fin.to_nat i).
Lemma small : 0 <= base < 2^48.
Proof.
  pose proof Accept as C. unfold check in C. rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt in C. exact (proj1 C).
Qed.
Lemma row_ok i : check_file (idx i) = true.
Proof.
  apply (proj1 (forallb_forall _ _) (proj2 (proj1 (andb_true_iff _ _) Accept))).
  apply in_seq. exact (conj (Nat.le_0_l _) (proj2_sig (Fin.to_nat i))).
Qed.
Lemma lines i : ImageLines.checked (listing (idx i)) (points (idx i)) = true.
Proof. pose proof (row_ok i) as C. unfold check_file in C. rewrite !andb_true_iff in C. tauto. Qed.
Lemma linked i n p : label_pc (listing (idx i)) n = Some p ->
  symbol T (idx i) n = Some (base + ImageLines.offset (points (idx i)) p).
Proof.
  intro Hit. destruct (ImageLines.on_label _ _ _ Hit) as (k & _ & At).
  pose proof (row_ok i) as C. unfold check_file in C. rewrite !andb_true_iff in C.
  pose proof (proj1 (forallb_forall _ _) (proj2 (proj1 C)) _ (nth_error_In _ _ At)) as L.
  unfold local in L. rewrite Hit in L. destruct (symbol _ _ _) as [x|]; [|discriminate].
  apply Z.eqb_eq in L. now subst x.
Qed.

(** We keep a proposed external helper only when the table assigns it
    that address and the file has no local definition of the name. *)
Variable choose : Fin.t count -> Z -> option string.
Definition helper i x := match choose i x with
  | Some s => match symbol T (idx i) s, label_pc (listing (idx i)) s with
    | Some y,None => if x =? y then Some s else None
    | _,_ => None end
  | None => None end.
Lemma valid i x s : helper i x = Some s ->
  symbol T (idx i) s = Some x /\ label_pc (listing (idx i)) s = None.
Proof.
  unfold helper. destruct (choose i x) as [t|]; [|discriminate].
  destruct (symbol T (idx i) t) as [y|] eqn:E; [|discriminate].
  destruct (label_pc _ t) eqn:F; [discriminate|].
  destruct (Z.eqb x y) eqn:G; [|discriminate]. apply Z.eqb_eq in G. intros [= <-]. now subst.
Qed.
Variable H : helpers.
Variable imports : Fin.t count -> SelectImport.imports.
Definition files i := let j := idx i in let r := runtime T (graft T H) j in
  File (source j) (listing j) r
    (ImageLines.build _ _ (lines i) base small r (helper i) (valid i) (linked i))
    (mkGenv (source j) (globals T j) free_res) (imports i).

Theorem sound : library_sound T H -> forall i, built (files i).
Proof.
  intros Sound i. pose proof (row_ok i) as C. unfold check_file in C. rewrite !andb_true_iff in C.
  destruct C as [[[Replay _] _] Table]. destruct (compiled _ _ Replay) as (V & P & E).
  refine (conj V (conj P (conj E _))). unfold candidate in Table.
  destruct (_ && _)%bool eqn:Ok; [|discriminate].
  assert (Coherent : coherent T = true) by (rewrite !andb_true_iff in Ok; tauto).
  apply (ImageRows.claim T _ (idx i) (source (idx i)) _ _ (ImageGraft.graft_sound T H Coherent Sound)).
  unfold candidate. now rewrite Ok.
Qed.
End Image.
