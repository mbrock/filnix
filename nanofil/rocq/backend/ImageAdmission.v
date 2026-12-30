(** When a function calls into another file, its return address must
    lead back to the caller. We check that address and the arguments
    whether the call goes straight to the function or through a thunk. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEntry SelectCrossEdge FunctionImage FileCuts ImageCore.
From Backend Require Import SelectCrossProtect SelectCrossRestore ImageViews.
From Backend Require LinkedIR LinkedExact LinkedRows SelectCrossMap ViewTransport.
Local Open Scope Z_scope.

(** Callers can supply permissions for every reachable helper or just
    the helpers that selection uses. Neither choice changes the argument
    packet or the return address that the callee receives. *)
Definition entry_with {count} (files : Fin.t count -> file)
    (sites : world -> Fin.t count -> function_call -> Prop) w i c := let A := files i in
  honest w (rt A) /\ (ready w (program A) c \/ PacketRoot.Generic.ready w (program A) c) /\
  returns_outside (addr A) c /\ sites w i c.

Section Calls.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable unit_of : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.

Lemma child (sites : world -> id -> function_call -> Prop) j p F thread D' inner :
  i <> j -> unique_line files locate i (S p) -> honest w (rt A) ->
  continuation F = address_of (addr A) (S p) -> wire F = args_of (call_function inner) ->
  valid_context w F inner -> entered F w inner -> SelectCrossMap.provenance w (program A) c F inner ->
  registered_at w thread inner F D' -> cross_file_entry (active_world V j D) (program (files j)) c inner ->
  honest (active_world V j D') (rt (files j)) -> sites (active_world V j D') j inner ->
  entry_with files sites (active_world V j D') j inner.
Proof.
  intros Ne [_ Apart] Honest Cont Wire Context Enter (Valid & Ready & Base & Loan & Less & Links & Rows & Mapped & Args)
    Reg Entry Runtime Sites. split; [exact Runtime|]. split.
  - left. refine (cross_ready_without_sites V D i j (program A) (program (files j)) c F inner thread D' (rt A)
      Valid Ready Honest Entry Base Loan Less Wire Enter Links Rows _ Args Reg).
    split; [exact Mapped|]. destruct Context as (_ & _ & _ & _ & Words). now rewrite Base in Words.
  - split; [|exact Sites]. change (line_at (addr (files j)) (SelectReturn.caller_pc (call_machine inner)) = None).
    rewrite (proj1 Enter), Cont. exact (Apart j Ne).
Qed.

Theorem direct : direct_admission files locate unit_of relocate V L i D c.
Proof.
  intros (_ & Links & Start) site b xs m p u F thread D' name j q inner Unique Ask Over.
  destruct (Links D c Start) as (_ & _ & _ & _ & Route & _).
  destruct (Route _ _ _ _ _ _ _ _ _ _ _ _ Ask Over) as ([Target _] & Entry & Runtime & Sites).
  destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & Zero & Cont & Wire & _ & Context & Enter & Source & Reg).
  split; [exact Target|]. split.
  - unfold inner, invoke. cbn [call_machine push_address]. unfold push_address.
    rewrite get_set_reg_other by discriminate. exact Zero.
  - exact (child (image_sites files locate relocate) j p F thread D' inner (proj1 Over) Unique (proj1 Start) Cont Wire Context Enter Source Reg Entry Runtime Sites).
Qed.

Theorem thunk : thunk_admission files locate unit_of relocate V L i D c.
Proof.
  intros (_ & Links & Start) site b xs m p u F thread D' j q inner Unique Ask Hit.
  destruct (Links D c Start) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Route).
  destruct (Route _ _ _ _ _ _ _ _ _ Ask) as [(k & r & Ne & Found & Label & _ & Target & Entry & Runtime & Sites & _)|(_ & Miss & _)];
    [|rewrite Hit in Miss; discriminate].
  rewrite Hit in Found. inversion Found; subst k r.
  destruct Ask as [(_ & _ & _ & Cont & _ & Wire & Context & Enter & Source) Reg].
  split; [exact Target|]. split; [exact Label|].
  exact (child (image_sites files locate relocate) j p F thread D' inner Ne Unique (proj1 Start) Cont Wire Context Enter Source Reg Entry Runtime Sites).
Qed.

(** The callee has already freed its locals. We restore the caller's
    view of the heap and use that same memory for the IR return. *)
Lemma accept j site b xs m p u F thread D' :
  let inner := invoke b xs m u (address_of (addr A) (S p)) in
  LinkedRows.environments L -> PacketRoot.stack_space w c ->
  variadic_func (callee b) = false ->
  L (env A) (site_name site) = Some (env (files j),callee b) ->
  fn_name (callee b) = site_name site -> find_fn (env (files j)) (site_name site) = Some (Semantics.Defined (callee b)) ->
  fn_ret (callee b) = Abi.result_ret (site_result site) ->
  map fst (fn_params (callee b)) = map SelectPacket.arg_class (site_args site) ->
  (exists tag, Abi.call_signature (site_result site) (site_args site) = Some tag) ->
  continuation F = address_of (addr A) (S p) ->
  valid_context w F inner -> entered F w inner -> SelectCrossMap.provenance w (program A) c F inner ->
  registered_at w thread inner F D' -> forall x v o before, (forall t, represents_memory w v t -> slots_at c v) ->
    PacketRoot.result (LinkedIR.E_link L) (active_world V j D') (env (files j)) inner (Returned x) v o before ->
    x = address_of (addr A) (S p) /\ exists t, delivered_open_with (LinkedIR.E_link L) F (rebind w D') (env (files j)) inner (address_of (addr A) (S p)) v o t /\
      LinkedIR.accepted (LinkedIR.E_link L) (env A) site xs m o t.
Proof.
  intros inner Envs Space Nonvar Link Name Found Sig Params [tag Code] Cont Context Enter (_ & Ready & Base & Loan & _ & Survive & _)
    Registered x v o before Overflow Result.
  unfold inner,PacketRoot.result,PacketRoot.adapter in Result. cbn [invoke call_function] in Result. rewrite Nonvar in Result.
  destruct (ViewTransport.returned V D' j i _ _ _ _ _ _ _ Result) as [_ Report].
  destruct (Report x eq_refl) as (t & Delivered & Fit & Typed).
  pose proof (initial_call _ _ _ Ready) as [[_ (spec & u0 & _ & _ & _ & _ & _ & Fixed)] _].
  unfold PacketRoot.stack_space,PacketRoot.stack_end,PacketRoot.adapter in Space. rewrite Fixed in Space.
  pose proof (restore (LinkedIR.E_link L) w (program A) c inner F thread D' (env (files j)) x v o t Ready Space (Overflow t)
    Base Loan Context Enter Survive Registered Delivered) as Whole.
  pose proof Whole as (fr & fuel & ir & K & ro & arr & Start & Neg & Steps & End & Final & _ & Clean & _ & Address & _).
  rewrite Cont in Address. subst x. split; [reflexivity|]. exists t. split; [exact Whole|].
  destruct (Typed (site_result site) Sig) as [ys Packet].
  assert (Effect : LinkedIR.E_link L (env A) site xs m o t).
  { refine (LinkedIR.compiled_return _ _ _ _ _ _ _ _ _ Link Name Found _).
    destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Args & _).
    apply (proj2 (LinkedExact.exact_abi _ _ _ site xs _ _ _ tag Sig Params Code Args)).
    exists fr,fuel,ir,o. split; [exact Start|]. split; [exact Neg|]. split; [exact Steps|].
    split; [exact End|]. split; [exact Final|]. split; [exact Clean|].
    destruct (site_result site),o; try contradiction; reflexivity. }
  split; [exact Effect|]. intros [_ Empty].
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canonical & _).
  exact (LinkedRows.E_link_boundary _ _ _ _ _ _ _ Envs Effect Canonical Empty Fit (ex_intro _ ys Packet)).
Qed.

(** The older image rules supply a mapping for every represented state.
    A fixed caller can specialize it to the state where its callee returns. *)
Lemma fixed_slots : ready w (program A) c -> PacketRoot.overflow_backed w c -> overflow_backed w c.
Proof.
  intro Ready. pose proof (initial_call _ _ _ Ready) as [[_ (spec & u0 & _ & _ & _ & _ & _ & Fixed)] _].
  unfold PacketRoot.overflow_backed,PacketRoot.stack_end,PacketRoot.adapter. rewrite Fixed. exact (fun H => H).
Qed.

Theorem direct_return : direct_acceptance files locate unit_of relocate V L i D c.
Proof.
  intros Envs (_ & Links & Start) site b xs m p u F thread D' name j q Ask Over.
  destruct (Links D c Start) as (_ & _ & Space & Overflow & Route & _).
  destruct (Route _ _ _ _ _ _ _ _ _ _ _ _ Ask Over) as ([[Link _] Found] & Entry & _).
  destruct Ask as (_ & _ & Name & Sig & Params & (tag & Code & _) & _ & _ & _ & Cont & _ & _ & Context & Enter & Source & Reg).
  destruct Entry as (_ & _ & _ & _ & _ & _ & _ & Nonvar & _).
  intros x v o before. exact (accept j site b xs m p u F thread D' Envs Space Nonvar Link Name Found Sig Params (ex_intro _ tag Code) Cont Context Enter Source Reg
    x v o before (fixed_slots (proj1 (proj2 Source)) Overflow v)).
Qed.

Theorem thunk_return : thunk_acceptance files locate unit_of relocate V L i D c.
Proof.
  intros Envs (_ & Links & Start) site b xs m p u F thread D' j q Ask Hit.
  destruct (Links D c Start) as (_ & _ & Space & Overflow & _ & _ & _ & _ & _ & Route).
  destruct (Route _ _ _ _ _ _ _ _ _ Ask) as [(k & r & _ & Found & _ & _ & [Link [Env _]] & Entry & _)|(_ & Miss & _)];
    [|rewrite Hit in Miss; discriminate].
  rewrite Hit in Found. inversion Found; subst k r.
  destruct Ask as [(Resolve & _ & _ & Cont & _ & _ & Context & Enter & Source) Reg].
  destruct Resolve as (_ & _ & _ & _ & Name & Target & _ & Sig & Params & (tag & Code & _) & _). rewrite Env in Target.
  destruct Entry as (_ & _ & _ & _ & _ & _ & _ & Nonvar & _).
  intros x v o before. exact (accept j site b xs m p u F thread D' Envs Space Nonvar Link Name Target Sig Params (ex_intro _ tag Code) Cont Context Enter Source Reg
    x v o before (fixed_slots (proj1 (proj2 Source)) Overflow v)).
Qed.
End Calls.
