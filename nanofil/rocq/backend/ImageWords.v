(** A call through a pointer can reach any registered function. The
    loader owes the adapter word even when a fast entry is available.
    The called function determines its own signature, independently
    of the signature that the caller requests. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64Compiled SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectImport ObjectWords.
From Backend Require DirectManifest NextChoice ImageEnvironment BufferEntry Sites SelectDynamicForm.
From Backend Require Import Amd64Procedure.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable V : @views count.
Variable providers : list (name * id).
Variable marks : id -> bool.
Variable T : ImageEnvironment.table.
Variable ptr : id -> list (list (list line)) -> plan_item -> bool.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Definition checked i os x := let md := program (files i) in
  force_pieces (module_code_allocated md) = Some os /\ In x (items md) /\ ptr i os x = true /\
  Sites.full raw V providers locate marks T i os x = true.
(** The adapter projection only needs its own label. The fast projection
    below takes the implementation label too, so it fixes all three words. *)
Definition entry j f t := option_map (address_of (addr (files j)))
  (label_pc (code (files j)) (impl_symbol t (name_text (fn_name f)))).
Definition needs (_:id) (_:plan_item) b fast generic tag := exists j n f l q,
  ImageEnvironment.lower T n = Some b /\ owner n = Some j /\
  find_fn (env (files j)) n = Some (Semantics.Defined f) /\ BufferEntry.label f = Some l /\
  label_pc (code (files j)) l = Some q /\ generic = address_of (addr (files j)) q /\
  match Abi.public_object f with
  | Some (FastAndGeneric t _ _ _) => fast = entry j f t /\ tag = t
  | Some (GenericOnly _ _ _) => fast = None /\ tag = 0
  | None => False end.
Definition headers := law (fun _ => shared_world V) checked needs.
(** A short packet reaches the argument-size reporter before the
    adapter reads its body slot. [EmitObject.variadic_object] also
    supplies this slot for large fixed functions. With enough arguments,
    the generic-only branch of [SelectDynamicForm.local_path] requires
    [variadic_func], so it rejects those fixed functions before we
    need the slot. *)
Definition bodies := forall i os x, checked i os x -> let A := files i in
  forall ord eb off op idx out p sig args size cells need results n b g,
  action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,out,p,sig,args,size,cells,need,results) ->
  ImageEnvironment.lower T n = Some b -> owner n = Some i ->
  find_fn (env A) n = Some (Semantics.Defined g) -> variadic_func g = true ->
  (List.length (fn_params g) <= List.length args <= 32)%nat ->
  exists slot, linked_word (rt A) (impl_symbol 0 (name_text n) ++ ".body") 0 = Some slot /\
    body (shared_world V) (program A) (addr A) n g slot.
Definition targets := headers /\ bodies.
Definition words := forall i j n b f l q, ImageEnvironment.lower T n = Some b -> owner n = Some j ->
  find_fn (env (files j)) n = Some (Semantics.Defined f) -> BufferEntry.label f = Some l ->
  label_pc (code (files j)) l = Some q -> forall u m, represents_memory (at_file V i) u m ->
  Amd64Step.accessible S64 (b+8) u = true /\ word_at u (b+8) = address_of (addr (files j)) q.
Lemma adapter i os x : checked i os x -> targets -> words.
Proof.
  intros Check [Load _] a j n b f l q Low Own Find Lab Pc v m Rep.
  assert (Demand : exists fast tag, needs i x b fast (address_of (addr (files j)) q) tag).
  { unfold BufferEntry.label in Lab. destruct (Abi.public_object f) as [[t need ws result|need ws result]|] eqn:Obj; [| |discriminate].
    - exists (entry j f t),t,j,n,f,l,q. unfold BufferEntry.label. rewrite Obj. auto 9.
    - exists None,0,j,n,f,l,q. unfold BufferEntry.label. rewrite Obj. auto 9. }
  destruct Demand as (fast & tag & D). destruct (Load i os x Check _ _ _ _ D) as [_ Read].
  destruct (Read v m Rep) as (_ & _ & A & Q). destruct fast; split; tauto.
Qed.
Lemma triple i os x j n b f l q t need ws result p : checked i os x -> targets ->
  ImageEnvironment.lower T n = Some b -> owner n = Some j ->
  find_fn (env (files j)) n = Some (Semantics.Defined f) -> BufferEntry.label f = Some l ->
  label_pc (code (files j)) l = Some q -> Abi.public_object f = Some (FastAndGeneric t need ws result) ->
  label_pc (code (files j)) (impl_symbol t (name_text (fn_name f))) = Some p ->
  header (shared_world V) b (Some (address_of (addr (files j)) p)) (address_of (addr (files j)) q) t.
Proof.
  intros Check [Load _] Low Own Find Lab Pc Obj Fast. apply (Load i os x Check).
  exists j,n,f,l,q. unfold entry. rewrite Obj,Fast. auto 9.
Qed.
End Image.
