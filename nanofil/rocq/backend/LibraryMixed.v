(** An absent compiled provider is not a library contract. Each reader
    must name a runtime entry and check the addresses that its [[thunk]]
    will use. A compiled provider never falls back to this table. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRuntime SelectFile SelectCrossEdge FunctionImage ImageViews OpenIR.
From Backend Require DirectManifest ImageLibrary SelectOutsideForm
  SelectPacket SelectImport SelectCrossLinks LinkedIR History ExitHistory SelectBank Ledger.
Local Open Scope string_scope.
Local Open Scope Z_scope.

From Backend Require PrivateHeap.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Record spec := Spec {
  signature : Z; getter : Z; destination : Z;
  result : ret_type; params : list class
}.
Definition key n r := impl_symbol (signature r) (name_text n).
Definition abi r d args :=
  (if DirectManifest.ret_dec (result r) (Abi.result_ret d) then true else false) &&
  (if list_eq_dec DirectManifest.class_dec (params r) (map SelectPacket.arg_class args) then true else false).

Section Routes.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable library : id -> name -> option spec.
Let files := DirectManifest.image raw V providers.
Let L := DirectManifest.lookup raw V providers.
Variable i : id.
Let A := files i.
Let w := at_file V i.

Definition exact_entry n r :=
  match find_fn (env A) n, fast_object w n, symbol_address (rt A) (getter_symbol (name_text n)),
        line_at (addr A) (destination r), external_at (addr A) (destination r), reporter_reason (key n r) with
  | None, Some (sig,dst), Some g, None, Some k, None =>
      external_target (env A) n && negb (is_free_name n) && Z.eqb sig (signature r) &&
      Z.eqb dst (destination r) && Z.eqb g (getter r) && String.eqb k (key n r) &&
      negb (String.eqb (key n r) "filc_optimized_access_check_fail")
  | _,_,_,_,_,_ => false end.

Definition runtime n sig d args := match library i n, Abi.call_signature d args with
  | Some r,Some tag => Z.eqb sig (signature r) && Z.eqb tag sig && abi r d args && exact_entry n r &&
      ImageLibrary.external_fast files locate i w n sig &&
      ImageLibrary.local_entry files i relocate (SelectOutsideForm.target n sig)
  | _,_ => false end.

Definition bound n sig d args r := let target := SelectOutsideForm.target n sig in
  library i n = Some r /\ DirectManifest.owner providers n = None /\
  L (env A) n = None /\ table A n = None /\ find_fn (env A) n = None /\
  external_target (env A) n = true /\ is_free_name n = false /\
  signature r = sig /\ Abi.call_signature d args = Some sig /\
  result r = Abi.result_ret d /\ params r = map SelectPacket.arg_class args /\
  fast_object w n = Some (sig,destination r) /\ locate (destination r) = None /\
  symbol_address (rt A) (getter_symbol (name_text n)) = Some (getter r) /\ locate (getter r) = None /\
  external_at (addr A) (destination r) = Some (key n r) /\
  SelectImport.entry_for (addr A) (destination r) (key n r) /\
  ImageLibrary.local_entry files i relocate target = true /\
  (forall j q, ~ overrides files units i target j q) /\
  (forall z, ~ bound_outside files locate units relocate i target z) /\
  forall j site, site_name site = n -> ~ SelectCrossLinks.defines (files j) site.

Lemma checked_runtime n sig d args : DirectManifest.owner providers n = None ->
  runtime n sig d args = true -> exists r, bound n sig d args r.
Proof.
  intros Miss. unfold runtime. destruct (library i n) as [r|] eqn:Named; [|discriminate].
  destruct (Abi.call_signature d args) as [tag|] eqn:Call; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[Tag Eq] Types] Exact] Outside] Here]. subst tag.
  destruct (ImageLibrary.routes files locate i w n sig units Outside) as
    ((dst & Fast & Out) & (g & Get & Gone) & No & Absent).
  unfold exact_entry in Exact. fold A in Get. rewrite Fast,Get in Exact.
  destruct (find_fn (env A) n) eqn:Find; [discriminate|].
  destruct (line_at _ _) eqn:Line; [discriminate|].
  destruct (external_at _ _) as [k|] eqn:Key; [|discriminate].
  destruct (reporter_reason _) eqn:Report; [discriminate|].
  rewrite !andb_true_iff,!negb_true_iff,!Z.eqb_eq,String.eqb_eq,String.eqb_neq in Exact.
  destruct Exact as [[[[[[Ext Free] _] Dst] Getter] Name] Fail]. subst dst g k.
  unfold abi in Types. apply andb_true_iff in Types as [Ret Args].
  destruct (DirectManifest.ret_dec _ _) in Ret; [|discriminate].
  destruct (list_eq_dec _ _ _) in Args; [|discriminate].
  assert (Empty : DirectManifest.binding_at raw V providers n = None).
  { unfold DirectManifest.binding_at. now rewrite Miss. }
  assert (Lookup : L (env A) n = None) by (unfold L,DirectManifest.lookup; now rewrite Find,Empty).
  assert (Row : table A n = None).
  { change (DirectManifest.imports_at raw V providers i n = None). unfold DirectManifest.imports_at.
    change (find_fn (env (raw i)) n = None) in Find. now rewrite Find,Empty. }
  assert (Entry : SelectImport.entry_for (addr A) (destination r) (key n r)).
  { split; [exact Line|]. exists (key n r). repeat split; assumption. }
  assert (Local : forall z, ~ bound_outside files locate units relocate i (SelectOutsideForm.target n sig) z).
  { intros z (p & k & (_ & _ & Lab) & _ & Rel & Diff & _).
    unfold ImageLibrary.local_entry in Here. rewrite Lab,Rel in Here. now apply Z.eqb_eq in Here. }
  exists r. unfold bound. repeat (first [assumption | split | symmetry; assumption]).
Qed.

End Routes.

(** A library may allocate and free objects. Its effect preserves the
    caller's reservations even when the region list changes. *)
Lemma through w (L : LinkedIR.links) ge site xs initial m o t : L ge (site_name site) = None ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) initial m -> (E_roots extra) ge site xs m o t ->
  LinkedIR.accepted (LinkedIR.E_link_roots extra L) ge site xs m o t /\ History.paid w m t /\
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) initial t /\ Ledger.account w initial t.
Proof.
  intros Miss Before Safe.
  pose proof (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Safe) as Small.
  assert (Accept : LinkedIR.accepted (LinkedIR.E_link_roots extra L) ge site xs m o t).
  { split; [exists O; exact (conj Miss Safe)|exact (LinkedIR.E_safe_boundary _ _ _ _ _ _ Small)]. }
  assert (Paid : History.paid w m t).
  { split; [exact (proj2 (LinkedIR.library_rows _ _ _ _ _ _ Small))|].
    intros c ls _ Spare High Stable lo n Start N Room.
    exact (SelectBank.library_reserved _ _ _ _ _ _ _ _ _ _ Small (Z.le_trans _ _ _ High Start)
      (Spare High Stable lo n Start N Room)). }
  pose proof (ExitHistory.returned _ _ _ _ _ _ _ _ _ Before Accept Paid) as After.
  exact (conj Accept (conj Paid (conj After (ExitHistory.account _ _ _ _ After)))).
Qed.

(** The helper returns once. Its reply must both preserve the caller's
    roots and supply the effect that resumes the linked program. *)
Record bridge (L : LinkedIR.links) (leaf linked : OpenIR.effect) : Prop := Bridge {
  forget : LinkedIR.includes leaf (E_roots extra);
  accept : forall ge site xs m o t, L ge (site_name site) = None ->
    LinkedIR.accepted leaf ge site xs m o t -> LinkedIR.accepted linked ge site xs m o t
}.

Lemma ordinary L : bridge L (E_roots extra) (LinkedIR.E_link_roots extra L).
Proof.
  split; [intros ? ? ? ? ? ? H; exact H|].
  intros ge site xs m o t Miss [Reply Bound]. split; [exists O; now split|exact Bound].
Qed.
End PrivateRoots.
