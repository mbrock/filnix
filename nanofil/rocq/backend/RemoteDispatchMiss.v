(** When a pointer misses the fast entry, the machine can enter a
    variadic adapter in another file. We check that adapter and its
    converted body, then start the cursor with the actual packet.
    Nested calls still owe a restart for each unsupported child row. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Semantics Steps ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended
  Amd64Compiled Amd64AuditCompiler SelectDriver SelectRouting SelectFamilies.
From Backend Require RemoteDispatch RemoteConsumer RemoteJoint RemoteRows RemoteCursor RemoteActual RemoteWide
  RemoteVariadic Joint JointItems JointCallProof JointFamilies JointInvariant JointReceipt LiveReturn
  BufferedChildDirect BufferedOrigin PointerRuntime DirectInventory DirectManifest DirectGrants NextChoice
  LibraryOffer LinkedIR SharedExit SendCut FixedActivation MissEntry PacketRoot Push GenericMiss Indirect BufferEntry.
Import ListNotations.

Section Image.
Context {extra : list Values.ptr} {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable root : id.
Variable first : function_call.
Variable arms : JointFamilies.tests count.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let ptr := JointFamilies.ptr arms.
Let shared := SharedExit.at_label (extra:=extra) raw V providers.
Let actual := RemoteActual.actual (extra:=extra) raw locate relocate V providers shared.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first.
Let inv := RemoteJoint.inv (extra:=extra) ptr raw locate units relocate V providers root first Linked Services shared.

(** Only fixed entries can start a nested local call. A file that
    already passed the joint check needs no second entry scan. *)
Lemma entries provide marks dyn j os : let md := program (files j) in
  all_in_family (Joint.selected_by raw units V providers locate relocate library provide marks dyn j os) md = true ->
  forallb RemoteWide.entry (items md) = true.
Proof.
  intros md Rows. apply forallb_forall. intros [k f pl rc act] X.
  pose proof (SelectDriver.checked _ _ _ Rows X) as Ok. unfold Joint.selected_by in Ok.
  apply andb_true_iff in Ok as [Ok _]. apply andb_true_iff in Ok as [Ok _].
  pose proof (checked_entry md true true k f pl rc act (JointItems.extend_family _ _ X Ok)) as Fixed.
  destruct act; cbn [RemoteWide.entry fam_entry action fn lowered context]; try reflexivity;
    destruct (variadic_func f) eqn:Var; try reflexivity; apply Fixed; auto.
Qed.

(** The adapter reads its private target before the converted body
    starts. The entry check and the body check use the same listing. *)
Definition body j os f := let md := program (files j) in
  RemoteRows.checked md f (fun x => match action x with
    | Entry => Joint.adapter_ok raw V providers j os x | _ => true end) &&
  RemoteRows.checked md f (RemoteDispatch.accepts raw locate units relocate V providers library j os).

(** The source names the result and arguments even if lowering fused
    the pointer check with the call. The provider supplies the name.
    The loader need not inspect a name defined in the sending file. *)
Definition header read i j f op := match op with
  | RawCall r (Tmp _) args => let n := fn_name f in let s := mkCallSite n r n args [] JRetVoid in
      negb (BufferEntry.check f s) || RemoteVariadic.check raw owner V locate read i j n f s
  | _ => true end.

Definition providers_at read i j os := forallb (fun it => match it with
  | IFunc f => match function_lower (at_file V i) (fn_name f), find_fn (env (files i)) (fn_name f) with
    | Some _, None => negb (variadic_func f) || (body j os f &&
        forallb (fun src => match src with
        | IFunc g => forallb (fun b => forallb (header read i j f) (b_insts b)) (fn_blocks g)
        | _ => true end) (program (files i)))
    | _,_ => true end
  | _ => true end) (program (files j)).

Lemma provider read i j os p u q D c how d child bound receive :
  built (files j) -> providers_at read i j os = true ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  PacketRoot.adapter child = true -> let f := call_function child in
  (exists s, RemoteVariadic.check raw owner V locate read i j (fn_name f) f s = true) /\ body j os f = true.
Proof.
  intros Good Rows (a & s & cfg & F & ys & words & fr & Ask & _ & Eq & _) Adapter.
  destruct Ask as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ &
    (g & b & tmp & Member & Block & Raw) & _ & Lower & _ & _ & _ & _ & _ & _ & Link & Found & Name & Packet & _ & _ & Call & _).
  unfold L,NextChoice.links in Link. destruct (find_fn (env (files i)) (site_name s)) eqn:Absent; [discriminate|].
  rewrite Eq,Call in Adapter |- *. cbn [BufferedOrigin.with_arguments call_function].
  pose proof (find_fn_in _ _ _ Found) as Target.
  rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 Good))))) in Target.
  pose proof (proj1 (forallb_forall _ _) Rows _ Target) as Row.
  change (function_lower (at_file V i) (site_name s) = Some (get_reg Amd64Word.S64 RSI u)) in Lower.
  assert (Var : variadic_func f = true) by exact (proj1 (proj1 (andb_true_iff _ _) Adapter)).
  cbn beta iota in Row. rewrite Name,Lower,Absent,Var in Row.
  apply andb_true_iff in Row as [Body Calls]. split; [|exact Body].
  pose proof (proj1 (forallb_forall _ _) Calls _ Member) as Blocks.
  pose proof (proj1 (forallb_forall _ _) Blocks _ Block) as Ops.
  pose proof (proj1 (forallb_forall _ _) Ops _ Raw) as Header.
  change (negb (BufferEntry.check f s) || RemoteVariadic.check raw owner V locate read i j (fn_name f) f
    (mkCallSite (fn_name f) (site_result s) (fn_name f) (site_args s) [] JRetVoid) = true) in Header.
  rewrite Packet in Header. eexists. exact Header.
Qed.

Definition nested j d child ys site os := let A := files j in
  let how := BufferedOrigin.packet ys (call_arguments child) in
  let route := SendCut.mode (extra:=extra) raw V providers ptr locate units relocate root first actual Linked Services j d how in
  forall (a : addresses (rt A) (output_lines os)) (m : routing a),
    A = File (program A) (output_lines os) (rt A) a (env A) (table A) -> policy_of m = policy_of route ->
    RemoteWide.remaining_with_stores (LinkedIR.E_link_roots extra L) (active_world V j d) (program A) os a m (env A) child ys site.

(** The loader supplies the adapter words. The miss supplies the
    actual function, arguments and continuation. We recover the entry
    item from the very plan and register context used by the packet. *)
Theorem missed provide marks read log rest i p u j q v D c how os :
  let md := program (files j) in
  SendCut.image_facts (extra:=extra) raw V providers locate units relocate root first ->
  PointerRuntime.reached (extra:=extra) raw locate units relocate V providers root first ->
  FixedActivation.admission (at_file V root) (files root) first ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks root first ->
  DirectInventory.check (at_file V j) md (call_machine first) = true ->
  BufferedChildDirect.targets raw V providers first j ->
  force_pieces (module_code_allocated md) = Some os -> forallb RemoteWide.entry (items md) = true ->
  RemoteVariadic.stable V read i -> providers_at read i j os = true ->
  Push.crossing files locate relocate root first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L root first log rest i i D c how -> entry i D c how ->
  RemoteConsumer.fixed_child (extra:=extra) raw locate units relocate V providers root first Linked Services arms rest i p u j q v D c how ->
  (forall d child bound receive site ys K ro words rc,
    RemoteActual.origin (extra:=extra) raw locate relocate V providers (Suspend i (S p) D c receive) how j d child bound site ->
    bound = BufferedOrigin.packet ys (call_arguments child) -> entry j d child bound ->
    MissEntry.entry (active_world V j d) md child K ro site ys words rc -> nested j d child ys site os) ->
  Push.missed (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how.
Proof.
  intros md Image Runtime Initial Grants Supply Inventory Targets Built Entries Stable Checked Cross Parent Entry Fixed Other.
  pose proof Image as (Good & _ & Envs & Local & Laws & _).
  assert (Pop : JointFamilies.Pop (extra:=extra) raw V providers).
  { intros k b a l s xs o t. exact (LiveReturn.pop (extra:=extra) raw V providers k b a l s xs o t Local). }
  pose proof (JointReceipt.direct (extra:=extra) raw locate units relocate V providers root first) as Return.
  refine (RemoteConsumer.missed_by (extra:=extra) raw locate units relocate V providers root first Linked Services arms
    log rest i p u j q v D c how Parent Fixed _).
  intros d child bound receive Event Account Adapter.
  destruct (provider read i j os p u q D c how d child bound receive (Good j) Checked Event Adapter) as [[s Row] Body].
  apply andb_true_iff in Body as [Public Private].
  destruct (RemoteVariadic.inspected raw owner V locate read i j _ _ s d Stable Row) as (Test & Plain & _ & Link & _).
  refine (proj1 (RemoteCursor.missed (extra:=extra) ptr raw locate units relocate V providers root first Linked Services shared
    log rest i p u j q v D c how d child bound receive Good Laws Inventory Runtime Initial Envs Cross Parent Entry Event Account Test Plain Link _)).
  intros site ys pl rc K ro words Here Eq Child At Var TestAdapter Ready Plan Ctx.
  specialize (Other d child bound receive site ys K ro words rc Here Eq Child Ready). rewrite Eq in Child.
  pose proof Child as (Called & _ & _ & _ & _ & _ & Frame & _).
  pose proof (proj1 Ready) as Source. pose proof (proj1 Source) as Member.
  pose proof (proj1 (proj2 (Supply j d child _ Called Frame Source))) as Loans.
  pose proof (JointCallProof.helpers raw locate relocate V providers first j d child Grants Frame Member Loans) as Help.
  apply In_nth_error in Member as [k Index].
  assert (X : In (Item k (call_function child) pl rc SelectDriver.Entry) (items md)).
  { apply item_origin. exists k,(call_function child),pl,rc. repeat split; try assumption. now left. }
  pose proof (RemoteRows.current _ _ _ _ Public X eq_refl) as Ok.
  exact (RemoteDispatch.rows (extra:=extra) raw locate units relocate V providers library root first arms Linked Services
    Image Pop Return Initial j Targets d child ys site Child os q _ K ro words rc Built At TestAdapter X eq_refl eq_refl
    eq_refl Ok Ready Help Entries Private Other).
Qed.
End Image.
