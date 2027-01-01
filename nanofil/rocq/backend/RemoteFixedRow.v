(** A fixed adapter needs a registered implementation and enough stack
    for the promoted arguments. We check its address against the word
    that the caller reads. Variadic functions have a separate check. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require PointerRuntime.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Procedure Amd64ProcedureLoop
  Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews
  ImageExtended Amd64StaticUsesLines.
From Backend Require DirectManifest NextChoice BufferedOrigin NativeEntry DirectEntry Ownership
  JointInvariant Indirect PointerBinding PointerPacket GenericMiss RemoteVariadic Sites BufferEntry
  FixedActivation Room FromMiss PointerChild SelectVariadicDepth SelectHomes.
Local Open Scope Z_scope.
Section Image.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable read : Z -> option Z.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.

(** This test covers only the fixed branch. A successful test says
    nothing about entering a variadic function. *)
Definition row i j args f := variadic_func f ||
  match function_lower (at_file V i) (fn_name f), BufferEntry.label f with
  | Some b, Some label => match label_pc (code (files j)) label with
    | Some q => Sites.implementation raw V providers i j f && Room.fits (program (files j)) f args &&
        RemoteVariadic.matches read (b+8) (address_of (addr (files j)) q)
    | None => false end
  | _,_ => false end.

(** A successful conversion rules out the short packet branch of the
    stack check. The promotion allowance then covers the two words
    that the fixed entry needs before it reserves its frame. *)
Lemma destination i p u j q D c how d a s cfg F ys words :
  RemoteVariadic.stable V read i ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a s cfg F ->
  indirect_call_conv (call_function a) (site_result s) (site_args s) (call_arguments a) = Some (Converted ys words) ->
  variadic_func (call_function a) = false -> row i j (site_args s) (call_function a) = true ->
  FixedActivation.target (active_world V j d) (files j) (BufferedOrigin.with_arguments a ys) /\
  Room.fits (program (files j)) (call_function a) (site_args s) = true.
Proof.
  intros Stable Ask Conv Fixed Test. pose proof (FromMiss.enough _ _ _ _ _ _ Conv) as Enough.
  destruct Ask as (_ & _ & _ & _ & _ & xs & f & label & sig & thread & _ & _ & _ & _ & _ & Lower & _ & _ & _ & _ & _ & _ &
    _ & _ & Name & Packet & Label & Pc & -> & _).
  cbn [call_function] in Fixed,Test,Enough.
  change (function_lower (at_file V i) (site_name s) = Some (get_reg S64 RSI u)) in Lower.
  rewrite <- Name in Lower. unfold row in Test. rewrite Fixed,Lower,Label,Pc in Test.
  cbn [orb] in Test. rewrite !andb_true_iff in Test. destruct Test as [[Impl Fits] Word].
  split; [|exact Fits]. split; [exact Lower|]. exists q. split; [exact Pc|]. split.
  - exact (Sites.headers raw V providers i j f _ q Impl (RemoteVariadic.load V read i Stable _ _ Word)).
  - unfold Room.fits in Fits. rewrite (proj2 (Nat.ltb_ge _ _) Enough) in Fits.
    destruct (Abi.lower_function _ _) as [pl|]; [|discriminate].
    destruct (allocated_context _ _ _) as [rc|] eqn:Ctx; [|discriminate].
    exists pl. split; [reflexivity|]. exists rc. split; [exact Ctx|].
    unfold BufferEntry.check in Packet. do 4 apply andb_true_iff in Packet as [Packet _].
    apply Nat.leb_le in Packet. destruct (SelectVariadicDepth.mixed_depth _ Packet) as (Pop & Alloc & _).
    apply Z.leb_le in Fits. unfold SelectVariadicDepth.promotion_depth in Fits.
    change (16 + stack_bytes (SelectHomes.stack_words f) + Z.max 0 (SelectRep.depth rc) <= stack_slack). lia.
Qed.

Variable start : id.
Variable first : function_call.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let called := NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first.

(** We need the row for the call that this account explains. No
    condition on the bindings of other callers enters the proof. *)
Lemma activate i p u j q D c how d child bound receive :
  (forall k, built (files k)) -> (forall k, view_laws files V k) ->
  forallb (fun k => DirectEntry.check V first k (program (files k))) (Ownership.enumerate count) = true ->
  PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first -> RemoteVariadic.stable V read i ->
  entry i D c how -> PointerBinding.valid c how ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
  (forall a s cfg F ys words,
    GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a s cfg F ->
    indirect_call_conv (call_function a) (site_result s) (site_args s) (call_arguments a) = Some (Converted ys words) ->
    child = BufferedOrigin.with_arguments a ys -> row i j (site_args s) (call_function a) = true) ->
  called j d child bound -> entry j d child bound.
Proof.
  intros Good Laws Check Runtime Stable Entry Binding Event Account On Rows.
  refine (PointerPacket.activate (extra:=extra) raw locate units relocate V providers start first Good Laws Check Runtime
    i p u j q D c how d child bound receive Entry
    (or_introl (PointerChild.sender_for raw locate units relocate V providers start first _ _ _ _ Binding Entry)) Event Account On _).
  intros a s cfg F ys words Ask Conv Fixed Eq. rewrite Eq.
  exact (destination _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stable Ask Conv Fixed (Rows _ _ _ _ _ _ Ask Conv Eq)).
Qed.
End Image.
