(** When the checker accepts a call through a function pointer, the
    loader must connect the registered addresses to the code it loaded.
    A file with no accepted pointer calls needs none of these facts. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64File Amd64Word Amd64ProcedureLoop
  SelectTerms SelectDriver SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews.
From Backend Require ImageEnvironment ImageBuild Ownership DirectManifest NextChoice BufferEntry Joint.
From Backend Require Provider OutsideRow Inventory Sites SelectDynamicForm SelectImportLane ImageWords.
From Backend Require Located SelectLiveness SelectReturn.
Local Open Scope Z_scope.
Module I := ImageEnvironment.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable V : @views count.
Variable providers : list (name * id).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Definition child_runtime := forall i j q D d child F thread,
  let w := active_world V i D in honest w (rt (files i)) ->
  label_pc (code (files j)) (call_label child) = Some q ->
  (registered_at w thread child F d \/ registered_generic w thread child F d) ->
  honest (active_world V j d) (rt (files j)).
Definition registry T := I.coherent T = true /\ forall i,
  env (files i) = I.image_env T (Ownership.number count i) (program (files i)).
(** Every file in the registered image uses the same deallocator. *)
Lemma registered_free T i : registry T -> ge_free (env (files i)) = Memory.free_res.
Proof. intros [_ Env]. rewrite Env. reflexivity. Qed.
Definition words := ImageWords.words raw V providers.
(** The service receives the result and arguments of this instruction.
    The loader cannot choose a different signature for a difficult site. *)
Definition outside {extra} T abort i x :=
  match SelectDriver.action x with
  | Instruction _ _ _ op => match SelectDynamicForm.decode op with
    | Some (_,out,_,tag,args,_,_,_,_) => let d := SelectImportLane.binding_of (context x) out in
      forall n b, Inventory.outside T n b ->
        let w := at_file V i in let sig := OutsideRow.object_tag w n in
        exists g selected generic key, OutsideRow.lookup w n = Some g /\
          OutsideRow.route tag sig = Some selected /\
          forall D, OutsideRow.row (OpenIR.E_roots extra) files locate i (active_world V i D) abort n b g generic key selected sig d args
    | None => False end
  | _ => False end.
Definition decoder := string -> machine -> Provider.refusal -> Prop.
(** An enabled call may inspect an unnamed function after pointer arithmetic
    has changed its address. Only the original address can pass the check
    and reach a dispatch for which the image supplies no target. *)
Definition clear i x :=
  let A := files i in let md := program A in
  forall ord eb off op idx d p sig args size cells need results D c st locals cs pt m fuel parent u addr lw cap K ro,
    SelectDriver.action x = Instruction ord eb off op -> instruction_at x ord eb off op pt ->
    SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) ->
    SelectLiveness.reached md (env A) c (Located.mkLConfig (Located.mkLFrame (fn x) st locals None pt) cs m fuel) ->
    SelectReturn.pair_input (context x) parent u (Tmp p) addr lw ->
    Term.lookup p (Located.view (Located.lo_place (layout_of md) (fn x)) st) = Some (WPtr (mkPtr addr cap)) ->
    home_lower (active_world V i D) K m ro u lw cap -> cap <> OpaqueFn addr.
Lemma clear_empty T i x :
  (forall b, outside_function (shared_world V) b -> In b (I.opaque_rows T)) ->
  I.opaque_rows T = nil -> clear i x.
Proof.
  intros Listed Empty. unfold clear. intros until ro. intros _ _ _ _ _ _ Root Eq. subst cap.
  destruct Root as [[[_ [E|(objid & E & _)]]|(objid & obj & _ & _ & _ & E & _)]|
    [(n & E & _)|[(objid & E & <- & Row & _)|(k & j & E & _)]]]; try discriminate;
    try solve [destruct (ro objid); discriminate].
  specialize (Listed lw Row). rewrite Empty in Listed. exact Listed.
Qed.
(** A pointer test may restrict the accepted sites further. Every site
    it accepts must pass the image check and have an outside service. *)
Definition requires_roots extra marks (abort:decoder) (ptr:id -> list (list (list line)) -> plan_item -> bool) :=
  (exists i os x, ptr i os x = true) -> exists T,
    child_runtime /\ registry T /\ (forall n, function_lower (shared_world V) n = I.lower T n) /\
    ImageWords.targets raw locate V providers marks T ptr /\ forall i os x, ptr i os x = true ->
      Sites.full raw V providers locate marks T i os x = true /\ outside (extra:=extra) T abort i x /\ clear i x.
Definition requires := requires_roots nil.
Lemma disabled {extra} marks abort : requires_roots extra marks abort Joint.disabled.
Proof. intros (i & os & x & Accepted). discriminate. Qed.
End Image.
Lemma build T base source listing points count (ok : ImageBuild.check T base source listing points count = true)
    choose H V providers (start:Fin.t count) :
  registry (ImageBuild.files T base source listing points count ok choose H (fun _ _ => None)) V providers T.
Proof.
  split; [|reflexivity]. pose proof (ImageBuild.row_ok _ _ _ _ _ _ ok start) as R.
  unfold ImageBuild.check_file in R. apply andb_true_iff in R as [_ R]. unfold I.candidate in R.
  destruct (_ && _)%bool eqn:Ok; [|discriminate]. rewrite !andb_true_iff in Ok. tauto.
Qed.
