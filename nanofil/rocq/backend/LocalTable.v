(** The sender and its variadic callee share one file. We build the
    image from its table, check the loader's words and follow the
    call through the adapter until the sender returns. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64ProcedureLoop
  Gimso SelectRuntime SelectRep SelectImport SelectCrossEdge FunctionImage PacketFixture
  PacketImage PacketHeap PacketRuntime LocalImage SelectDriver SelectFamilies ImageViews.
From Backend Require Joint LocalRule ImageBuild ImageEnvironment Resolution Ownership Placement
  NextChoice DirectManifest DirectEntry PacketManifest ImageLines ImageServices.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition source (_:nat) := together.
Definition text (_:nat) := listing.
Definition points (_:nat) := LocalImage.rows.
Local Open Scope list_scope.
Definition symbols := Eval vm_compute in [("filc_free_singleton",2048);("filc_current_marking_state",32)] ++ flat_map (fun p => match nth_error listing p with
  | Some (Label (LSym n)) => [(n,ImageLines.offset LocalImage.rows (S p))]
  | _ => [] end) (seq 0 (List.length listing)).
(** The leaf keeps its addresses. The sender now follows it in the same
    file, so its two origin records move with the sender's code. *)
Definition local_origins := [(Some ("sender","c"),52352,51648); (Some ("sender","n"),53312,52608);
  (Some ("leaf","c"),42624,41920); (Some ("leaf","n"),43584,42880)].
Definition contents := write_at S64 (write_at S64 (write_at S32 (write_at S32 image 51664 1) 52624 1) 52352 51648) 53312 52608.
Definition machine_at data := mkMachine (regs input) (flags input) data (mapped input).
Definition call_at data := mkFunctionCall (call_label first) sender [null] m (machine_at data).
Definition view_at data := @ImageViews.constant 1 (world_at data 54000 local_origins).
Definition T := ImageEnvironment.Table (fun _ => symbols)
  [ImageEnvironment.Row (TAtom "leaf") (Some O) [] (ImageEnvironment.Function 41040)]
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => local_origins) 2064.
Definition runtime := ImageEnvironment.Helpers helper
  (fun n _ => if String.eqb n promote_name then Some Exhausted else None).
Definition root : Fin.t 1 := Fin.F1.
Definition choose (_:Fin.t 1) (_:Z) : option string := None.
Definition patches (_:nat) : list (string * Z) := [].
Definition units (_:Fin.t 1) := O.
Definition where_at := Ownership.locate 1 points 0.
Definition bind (i:Fin.t 1) := Resolution.resolve T patches (Ownership.number 1 i).
Definition V := view_at contents.
Example build : ImageBuild.check T 0 source text points 1 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw := ImageBuild.files T 0 source text points 1 build choose runtime (fun _ _ => None).
Example links : let resolve := symbol_address (rt (raw root)) in
  resolve "filc_current_marking_state" = Some 32 /\ resolve "filc_free_singleton" = Some 2048 /\
  resolve (origin_label "sender" "c") = Some 52352.
Proof. vm_compute. repeat split. Qed.
Lemma runtime_honest data D : high D -> read_at S64 data 41024 = 41040 ->
  read_at S64 data 41032 = 41040 + 131 * 2^48 ->
  honest (active_world (view_at data) root D) (rt (raw root)).
Proof.
  intros High Lower Upper.
  apply (ImageServices.extend _ (ImageEnvironment.symbol T O) helper
    (ImageEnvironment.answer (ImageEnvironment.graft T runtime)) (ImageEnvironment.stop runtime)).
  { intros s v [->|Report]; [reflexivity|].
    repeat destruct Report as [E|Report]; try contradiction; subst s; reflexivity. }
  2: { intros n g ro Bad. discriminate. }
  2: { intros n b v t _ Row (_ & Fix & _) _ _ _.
       destruct (PacketRuntime.pin D _ _ Row) as [-> ->].
       destruct (read_fixed_at v 41032 Fix ltac:(lia) ltac:(lia)) as [_ H].
       exists (ImageEnvironment.pair_result 41040 v). split.
       - change ((if word_at v 41032 =? 41040 + 131 * 2^48 then Some (ImageEnvironment.pair_result 41040 v) else None) =
           Some (ImageEnvironment.pair_result 41040 v)).
         rewrite H,Upper,Z.eqb_refl. reflexivity.
       - repeat split; try reflexivity. intros r Other. destruct r; try reflexivity; exfalso; apply Other; cbn; auto. }
  refine (runtime_at data 54000 local_origins _ D (ImageEnvironment.symbol T O) High _ eq_refl eq_refl eq_refl ltac:(lia) Lower Upper).
  - intros x [Free|[(o & info & (key & [E|[E|[E|[E|[]]]]]) & Range)|[(n & b & Pin & Range)|(b & Bad & _)]]]; try contradiction.
    { change (2064-16 <= x < 2064) in Free. lia. }
    all: try (injection E as A B C; subst; lia).
    destruct (PacketRuntime.pin D _ _ Pin) as [-> ->]. unfold function_bytes in Range. lia.
  - intros n which o info [E|[E|[E|[E|[]]]]]. all: inversion E; subst; split; reflexivity.
Qed.
Example honest_input : honest (at_file V root) (rt (raw root)) /\ represents_memory (at_file V root) (machine_at contents) m.
Proof.
  split; [apply (runtime_honest contents empty_frame); [intros x X; contradiction|reflexivity|reflexivity]|].
  split; [intros x _; reflexivity|]. split; [intros x _; now split|left; now split].
Qed.
Definition local view := LocalRule.arm raw units bind view [].
Definition checked view := Joint.checked_with raw units view [] where_at bind
  (fun _ _ => None) (fun _ _ => false) (fun _ => false).
Definition checks view c := [Resolution.check T 0 text points 1 (fun _ => O) patches choose;
  Placement.check T 0 source text points 1 (fun _ => O) (Resolution.resolve T patches) [];
  PacketManifest.providers_ok raw units view [] where_at bind;
  DirectEntry.check view c root together; checked view (local view) (local view)].
Example passes : checks V (call_at contents) = repeat true 5 /\ checked V (local V) Joint.disabled = false /\
  checked V Joint.disabled Joint.disabled = false.
Proof. vm_compute. repeat split. Qed.

Example loaded : LocalRule.targets_by raw units bind V [] (local V).
Proof.
  intros i os x A md w Build Member Enabled Hit ord eb off op idx d n sig args g b q body Act Dec Site Base Label Slot.
  destruct (PacketRuntime.pin empty_frame n b Base) as [-> ->].
  assert (E : i = root) by (refine (Fin.caseS' i (fun j => j = root) eq_refl _); apply Fin.case0).
  subst i. destruct Site as [Find _].
  change (Some (Semantics.Defined leaf) = Some (Semantics.Defined g)) in Find. injection Find as <-.
  vm_compute in Label. injection Label as <-. vm_compute in Slot. injection Slot as <-.
  split.
  { split; [exact (proj1 (generic empty_frame))|]. intros v t (_ & Fix & _).
    destruct (read_fixed_at v 41056 Fix ltac:(lia) ltac:(lia)) as [M H].
    destruct (read_fixed_at v 41048 Fix ltac:(lia) ltac:(lia)) as [N G]. exact (conj M (conj H (conj N G))). }
  intros v t (_ & Fix & _).
  destruct (read_fixed_at v 41472 Fix ltac:(lia) ltac:(lia)) as [M H]. split; [exact M|].
  intros pl pc Lower At. vm_compute in Lower. injection Lower as <-. vm_compute in At. injection At as <-. exact H.
Qed.
Fixpoint visit view n pc v : option (list nat) := match n with
  | O => None | S fuel => option_map (cons pc) (match nth_error listing pc with
    | Some (Label (LSym _)) => visit view fuel (S pc) v
    | Some (Ins op suf args) => match FunctionImage.step (NextChoice.image raw (DirectManifest.owner []) view) where_at bind root pc quiet (Ins op suf args) v with
      | Some (next i q None,t) => if Fin.eq_dec i root then visit view fuel q t else None
      | Some (done (Procedure (Returned 0)),_) => Some []
      | _ => None end
    | _ => None end) end.
Example taken : option_map (List.filter (fun p => existsb (Nat.eqb p) milestones))
  (visit V 500 177 (machine_at contents)) = Some milestones.
Proof. vm_compute. reflexivity. Qed.
