(** A strong definition in another object can replace the caller's weak
    [[thunk]]. The call then pushes the caller's own return address and
    enters the public implementation without running the getter. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage.
From Backend Require Abi Amd64AuditInterface Amd64AuditWorld SelectPacket SelectImportPacket
  ImageViews ImageRedirectCall ImageRedirectSetup ImageRoutes ImageBinding.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64AuditCompiler
  Amd64Compiled Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout
  SelectMoves SelectReturn SelectDriver SelectInv SelectWindows SelectRouting SelectInvoke SelectDirect
  SelectReservation SelectImportLane SelectFamilies SelectImportRun ImageLibrary.
From Backend Require SelectTyped SelectRuntime SelectScope SelectFileExit SelectCall SelectPollPath SelectLibrarySpan
  SelectImport SelectOutsideForm SelectStubGetter SelectMixedCaller SelectRoutes SelectSuspended SelectCrossEdge
  FunctionImage ImagePolicy ImageLibraryLines ImageSelection LinkedIR SelectRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
(** The numerical tag does not distinguish the two integer widths.
    The public entry receives the original packet without conversion,
    so we compare every parameter and the result as well. The stack
    bound is the one already required by the file's import table. *)
Definition target_ok dst g n sig r args :=
  term_eqb (fn_linkage g) (TAtom "export") && term_eqb (fn_name g) n &&
  negb (variadic_func g) &&
  SelectInvoke.same_classes (map fst (fn_params g)) (map SelectPacket.arg_class args) &&
  SelectInvoke.same_return (fn_ret g) (Abi.result_ret r) &&
  match Abi.public_object g, Amd64AuditInterface.function_interface (Abi.module_symbols dst) g with
  | Some (FastAndGeneric tag _ _ _), Some spec =>
    Z.eqb tag sig && String.eqb (Amd64AuditInterface.symbol spec) (impl_symbol sig (name_text n)) &&
    (2 * SelectImportPacket.import_pop args + SelectImportPacket.import_alloc args + 24 +
      Amd64AuditWorld.stack_depth (Amd64AuditInterface.bounds spec) <=? SelectRep.stack_slack)
  | _,_ => false end.

Definition request x := match SelectDriver.action x with
  | Instruction _ _ _ op => match SelectInvoke.decode_named (SelectFamilies.unmark op) with
    | Some (_,d,TEntry n (SigNumber sig),args) => Some (n,sig,binding_of (context x) d,args)
    | _ => None end
  | _ => None end.

Definition candidate src dst x := SelectFamilies.fam_outside src x &&
  match request x with
  | Some (n,sig,r,args) => match find_direct n dst with
    | Some (Semantics.Defined g) => target_ok dst g n sig r args
    | _ => false end
  | _ => false end.

Fixpoint all_ids (n : nat) : list (Fin.t n) :=
  match n with
  | O => nil
  | S k => Fin.F1 :: map Fin.FS (all_ids k)
  end.

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i j : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let A := files i.
Let B := files j.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Let effect := LinkedIR.E_link L.

(** The caller keeps its weak label. The linker chooses the strong
    definition for this site, and the import table names its file. *)
Definition resolution x := exists n sig r args g q dest,
  request x = Some (n,sig,r,args) /\
  overrides files units i (SelectOutsideForm.target n sig) j q /\
  SelectRuntime.fast_object w n = Some (sig,dest) /\
  table A n = Some (SelectImport.Binding (impl_symbol sig (name_text n)) g (env B)).

(** A single caller can reach several files. We test each file's
    selection against the signature of its own public entry. *)
Definition redirected (pick : id -> plan_item -> bool) x :=
  existsb (fun j => candidate (program A) (program (files j)) x && pick j x) (all_ids count).

(** Both strong targets receive the original packet. The caller restores
    the same frame regardless of which target answered the request. *)
Theorem straight_row : built A -> image_linked files locate units relocate ->
  links_at files locate units relocate V L i -> entry files locate relocate w i c ->
  SelectRuntime.ready w (program A) c ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated (program A)) = Some os ->
    A = File (program A) (output_lines os) (rt A) a (env A) (table A) ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    forall pick : plan_item -> bool,
      (forall x, In x (items (program A)) -> pick x = true -> exists n sig r args dest,
        request x = Some (n,sig,r,args) /\ SelectRuntime.fast_object w n = Some (sig,dest) /\
        ((exists j q, overrides files units i (SelectOutsideForm.target n sig) j q) \/
          bound_outside files locate units relocate i (SelectOutsideForm.target n sig) dest)) ->
      SelectFamilies.row (OutsideStep:=LinkedIR.E_link L) w (program A) os a (env A) false mode (fun d => d = c)
        (fun x => fam_outside (program A) x && pick x).
Proof.
  intros Good Linker Links Entry Fixed os a mode Built Listing Policy pick Resolve.
  fold md ge effect. fold md in Built,Resolve. intros x d l pc u -> _ Pass (X & Fn & List & Match) Cut Machine Inv.
  destruct Good as (Valid & [Ordinary ReadsOk] & _ & Environment).
  pose proof (proj1 Entry) as Honest.
  assert (Typed : forall d l, SelectRuntime.ready w md d -> reached md ge d l -> located_operands lo l).
  { intros d here Ok (fuel & init & first & Neg & Start & Reach). destruct Environment as [Env _].
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Ordinary ReadsOk (proj1 Env)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
      (SelectTyped.typed_call w md Valid ge d fuel init first Env Ok Neg Start) here Reach). }
  apply andb_true_iff in Pass as [Ok Chosen].
  destruct (Resolve x X Chosen) as (n & number & result & actuals & dst & Request & Object & Route).
  unfold request in Request. unfold fam_outside,thunk_family,thunk_for,thunk_with in Ok.
  destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|name tag]] args]|] eqn:Dec; try discriminate.
  destruct tag as [sig|r k]; [|discriminate].
  injection Request as <- <- <- <-.
  apply named_spec in Dec. destruct (unmark_spec op (context x) (eb_label eb)) as [Lines Count].
  rewrite Dec in Lines,Count.
  destruct (nth_error _ _) as [b|] eqn:Index; [|discriminate]. destruct (local_objects _) eqn:Objects; [|discriminate].
  apply andb_true_iff in Ok as [_ Ok]. rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[[[[Kind Linked] Depth] Dest] Input] Source] Room] Check].
  set (rc := context x) in *. set (res := binding_of rc d) in *.
  set (target := SelectOutsideForm.target name sig) in *.
  set (invoke := SelectCall.direct_lines rc false (Abi.fast_args args) target).
  assert (Code : emitted x = invoke ++ rfast_result rc Plan.Registers (channels_of d)).
  { unfold emitted. rewrite Act. unfold rc in Lines. rewrite Lines. unfold named_op.
    cbn [reinst_lines rpinst_lines flat_map raction_lines app]. now rewrite app_nil_r. }
  unfold matches in Match. rewrite Act in Match.
  pose proof Inv as [Ready Outside Origin Path Replay Back Phase Roots Program _ Bank].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Size & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { exact (finish_pending_by (OutsideStep:=effect) w md os a ge false mode c l pc u caller dest pop (SelectRuntime.linked_origins _ _ Honest) Inv Frame Size Window Pending). }
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom. specialize (Local Objects). subst locals.
  destruct pt as [|label [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]]; [|now elim (scalar_start os md x pc invoke d Built X Start Code)].
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite Index in Block. injection Block as <-.
  destruct (call_source _ _ _ _ _ _ _ _ Align Prefix Pick Count) as (lead & insn & trail & Src & Skip & Trail & Tail).
  destruct (source_spec _ _ _ _ Source) as (rest & Orig & Head). rewrite Orig in Tail. injection Tail as Step Rest.
  pose proof Head as Real. rewrite Rest in Head. apply no_prefix in Head; [subst trail|exact Trail]. cbn [app] in Rest. subst insn.
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. injection Point as -> -> ->.
  pose proof Program as (_ & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := Call res (Global name) args) in *.
  pose proof (local_locations ge lo [] (fn x) st [] cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Loc) as [AtCall _].
  set (atcall := mkLConfig (mkLFrame (fn x) st [] None (Exec (b_label b) (call::rest) (b_jump b))) cs m fuel).
  assert (State' : active_frame w md os a c s atcall u).
  { eapply keep_frame_local; [exact Ready|exact State|exact (here _ _ _ _ _ _ _ _ State)|reflexivity|reflexivity|reflexivity|intros p Away; reflexivity]. }
  destruct (packet_at_call w md os a ge false false Typed x c s st [] cs b [] call rest m fuel u args true X Ready State' AtCall Input (incl_refl _)
    (fun _ _ H => H))
    as (xs & zs & Given).
  assert (InBlock : In b (fn_blocks (fn x))) by now apply nth_error_In in Index.
  assert (SourceAt : b_insts b = (flat_map source pre ++ lead) ++ call::rest).
  { rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc. cbn [app]. now rewrite Rest. }
  assert (InCall : In call (b_insts b)) by (rewrite SourceAt; apply in_or_app; right; now left).
  unfold invoke in Code. clear invoke. rewrite SelectMixedCaller.invoke_lines,<- app_assoc in Code.
  set (invoke := SelectMixedCaller.invoke rc (Abi.fast_args args) target) in *.
  destruct (exit_link _ _ _ (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Linked) as (_ & q & Slot & _).
  pose proof (position_lines _ _ _ _ _ List _ _ _ Pos) as Placed.
  rewrite Rest in Real.
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) st [] None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead),call,rest. split; [exact InBlock|]. split; [exact SourceAt|now split]. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  pose proof (import_destination_spec _ _ Dest) as Home. rewrite <- Pm in Home.
  destruct (Abi.call_signature _ _) as [actual|] eqn:Sig; [|discriminate]. rewrite Built,!andb_true_iff,Z.eqb_eq in Check.
  destruct Check as [[[Safe Eq] Thunk] Generic]. subst actual.
  destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (Getter & entry & exit & Target & NoEntry & Out & Setup & Fast & End).
  destruct (SelectStubGetter.external_spec _ _ _ _ Getter) as (_ & NoGetter & Direct & Alias & Get & Data).
  destruct (scalar_resume os md x rc false target _ d q (Abi.fast_args args) _ (mixed_free rc (Abi.fast_args args) _) Slot Target Code) as [Len Returns].
  fold target in NoEntry. rewrite NoEntry in Returns. fold (SelectMixedCaller.invoke rc (Abi.fast_args args) target) invoke in Len.
  rewrite Code in Placed. destruct (SelectRoutes.placed_split _ _ _ _ Placed) as [Here Moves].
  pose proof (SelectFamilies.straight md os Built _ _ X Code Returns) as Quiet. rewrite length_app in Quiet.
  destruct (call_successor os md x ord eb b pre group post off op X List Act Index E Align Prefix Pick Real) as [Done Next].
  rewrite <- Rest in Next. unfold finish in Done,Next. rewrite Code,length_app,Nat.add_assoc in Done,Next.
  destruct (Links D c Entry) as ([Rows _] & _ & _ & _ & _ & Answer & _).
  fold (ImageViews.active_world V i D) in Rows.
  fold A in Rows. rewrite Listing in Rows.
  cbn [SelectCrossEdge.program SelectCrossEdge.rt SelectCrossEdge.addr SelectCrossEdge.env SelectCrossEdge.table] in Rows.
  destruct Rows as [Lookup Call]. apply negb_true_iff in Kind.
  assert (External : SelectRuntime.outside_name md name).
  { split; [exists (fn x),b,res,args; auto|]. auto 6. }
  destruct (Call name _ _ res args External Member InBlock InCall) as (binding & tag & Row & Signature & Ret & Dispatch).
  fold w in Dispatch. rewrite Object in Dispatch. destruct Dispatch as (_ & Params & _).
  destruct (Lookup name binding Row) as (_ & Find & Global & _ & NotFree & Named & _ & _ & FastEntry).
  fold w in FastEntry. rewrite Object in FastEntry. destruct FastEntry as (_ & _ & Impl & Address).
  refine (ImageRedirectSetup.setup w md os a ge c mode (SelectFileExit.local_result effect w ge)
    s u (start os x) (fn x) st (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs
    Inv State Skip Member Plan Ctx Linked Depth Room Given Len Here _ _ _).
  { intros; apply Quiet; lia. }
  { now rewrite Len. }
  intros p v Resume Range Space Packet Bound Line Open.
  refine (ImageRedirectCall.cross files locate units relocate i L w md os a ge (table A) c mode atcall
    (mkCallSite (b_label b) res name args rest (b_jump b)) binding xs zs s u (lowered x) rc d sig target p v _ _
    Listing Policy _ Honest Inv Bank AtCall
    (replay_local w md ge c _ _ [] Program Ready Replay Loc) _ Objects State' eq_refl Member Older Plan Ctx Linked Depth Home eq_refl
    _ Row External Named Ret Params Sig eq_refl Impl Given _ eq_refl Range (fun _ _ H => H) Space Packet Bound Line _ Open _ _ _).
  - intros F thread D' Ask. destruct Route as [(j' & point & Over)|ExternalTarget].
    + split.
      * unfold ImagePolicy.leaves. rewrite (ImageRoutes.redirect files locate units relocate i Linker (ins0 "call" [sym target]) v target j' point eq_refl Over). reflexivity.
      * eapply ImagePolicy.public_call; eassumption.
    + destruct (ImageBinding.reroutes _ _ _ _ _ _ _ ExternalTarget) as (key & OutCall & _).
      split.
      * unfold ImagePolicy.leaves. rewrite OutCall. now destruct (foreign _ _ _ _ _ _).
      * eapply ImagePolicy.outside_entry; [exact ExternalTarget|exact Ask| |].
        -- fold A. rewrite Listing. exact Address.
        -- exact (proj2 (proj2 (proj2 (Answer _ _ _ _ _ _ _ _ _ _ _ Ask ExternalTarget)))).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Neg|intros; discriminate].
  - repeat split; assumption.
  - intros K ro Active. exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active))).
  - unfold target; congruence.
  - rewrite <- Resume,Len. split; [exact Moves|]. intros k H. apply Quiet. cbn [site_args] in H.
    unfold SelectImportPacket.import_pop in H. unfold SelectCall.continuation in Len. lia.
  - rewrite <- Resume,Len; exact Done.
  - rewrite <- Resume,Len. intros; apply Next; reflexivity.
Qed.

Theorem fast_row : built A -> image_linked files locate units relocate ->
  links_at files locate units relocate V L i -> entry files locate relocate w i c ->
  SelectRuntime.ready w (program A) c ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated (program A)) = Some os ->
    A = File (program A) (output_lines os) (rt A) a (env A) (table A) ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    forall pick : plan_item -> bool,
      (forall x, In x (items (program A)) -> pick x = true -> resolution x) ->
      SelectFamilies.row (OutsideStep:=LinkedIR.E_link L) w (program A) os a (env A) false mode (fun d => d = c)
        (fun x => candidate (program A) (program B) x && pick x).
Proof.
  intros Good Linker Links Entry Ready os a mode Built Listing Policy pick Resolve x d l pc u Allowed Path Pass.
  apply andb_true_iff in Pass as [Test Chosen]. apply andb_true_iff in Test as [Ok _].
  refine (straight_row Good Linker Links Entry Ready os a mode Built Listing Policy pick _
    x d l pc u Allowed Path (proj2 (andb_true_iff _ _) (conj Ok Chosen))).
  intros y Y Pick. destruct (Resolve y Y Pick) as (n & sig & r & args & g & q & dest & Req & Over & Obj & _).
  exists n,sig,r,args,dest. split; [exact Req|]. split; [exact Obj|]. left. now exists j,q.
Qed.
End Image.

(** Each call needs only one destination. The witness from [redirected]
    chooses the file whose resolution justifies that call. *)
Theorem redirected_row {count} (files : Fin.t count -> file) locate units relocate V L i D c :
  let A := files i in let w := ImageViews.active_world V i D in
  built A -> image_linked files locate units relocate ->
  links_at files locate units relocate V L i -> entry files locate relocate w i c ->
  SelectRuntime.ready w (program A) c ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated (program A)) = Some os ->
    A = File (program A) (output_lines os) (rt A) a (env A) (table A) ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    forall pick : Fin.t count -> plan_item -> bool,
      (forall j x, In x (items (program A)) -> pick j x = true -> resolution files units V i j D x) ->
      SelectFamilies.row (OutsideStep:=LinkedIR.E_link L) w (program A) os a (env A) false mode (fun d => d = c)
        (fun x => fam_outside (program A) x && redirected files i pick x).
Proof.
  intros A w Good Linker Links Entry Ready os a mode Built Listing Policy pick Resolve x d l pc u Allowed Path Pass.
  apply andb_true_iff in Pass as [_ Chosen]. apply existsb_exists in Chosen as (j & _ & Test).
  exact (fast_row files locate units relocate V L i j D c Good Linker Links Entry Ready os a mode
    Built Listing Policy (pick j) (Resolve j) x d l pc u Allowed Path Test).
Qed.

From Backend Require SelectNine.
(** The same numerical tag describes both widths. Only the word
    argument matches the exported function's parameter. *)
Example integer_width :
  let g := SelectNine.Body.nine in
  let accepts k := target_ok [IFunc g] g (fn_name g) 135 (CResult (TAtom "r") W) [Arg k (Const 9)] in
  accepts W = true /\ accepts L = false.
Proof. vm_compute. now split. Qed.
