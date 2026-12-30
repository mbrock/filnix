(** The machine compares the signature before choosing either entry.
    We check both paths without predicting which pointer will reach
    the call. The fast path puts words after the fourth on the stack. The other
    path reads the argument packet through the thread pointer. *)

From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics Steps Dominance.
From Backend Require Import Asm Text Plan Layout Regs Emit Fuse Amd64Word Amd64Machine Amd64AuditCompiler
  Amd64AllocatedHome Amd64StaticUsesLines Amd64Compiled Located Gimso SelectRep SelectDriver SelectLayout
  SelectInvoke SelectImportLane SelectPacket.
From Backend Require SelectImport SelectResult SelectMemoryALU SelectFastSource SelectFastWindow SelectFastForm
  SelectAuxSlot SelectFunctionGet SelectDirect SelectGenericSetup SelectAdapterCall SelectExternal SelectHomes SelectWire.
From Backend Require SelectIndirectSetup SelectReservation SelectNamedTarget SelectSnapshotLayout SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The caller can leave arguments on the stack. If the public entry
    loads them into registers, we check that the function body reads
    those registers when it starts at the private entry. *)
Definition private_inputs md g pl rc :=
  if (0 <? SelectHomes.stack_words g) && has_private_entry (Amd64Survives.entry_plan g pl) then
    match SelectWire.direct_image g pl rc with
    | Some im => SelectWire.direct_check md g pl rc im
    | None => false end
  else true.

(** The adapter reads full words from the thread buffer. A single
    would require another instruction to clear the high half. *)
Definition generic_inputs g :=
  forallb (fun p => match fst p with W | L | P | Double => true | _ => false end) (fn_params g).

(** If the caller supplies too few arguments, the adapter reports the
    error before it reserves any stack slots. The byte count must still
    fit the signed 32-bit immediate of the comparison. The signature
    does not bound the count because the compiler uses [never_signature]
    for every list longer than sixteen parameters. *)
Definition local_path md sig args result item := match item with
  | IFunc g => let n := fn_name g in let sy := Abi.module_symbols md in
    match Abi.public_object g,Abi.lower_function sy g with
    | Some (FastAndGeneric tag _ _ _),Some pl =>
      if tag =? sig then SelectFastForm.callee_by same_words md n sig args result &&
        (Nat.leb (List.length (Abi.fast_args args)) 4 ||
         match allocated_context sy g pl with
         | Some rc => (SelectReservation.reservation (Abi.fast_args args) + 16 + Z.max 0 (depth rc) <=? stack_slack) &&
           private_inputs md g pl rc
         | None => false end)
      else match allocated_context sy g pl with
      | Some rc => fixed_target g rc && SelectFunctionGet.function_ok md n &&
        generic_inputs g &&
        match fn_ret g with RVoid | RClass (W | L | P | Double) => true | _ => false end &&
        ((Nat.ltb (List.length args) (List.length (fn_params g)) &&
          (8 * Z.of_nat (List.length (fn_params g)) <? 2147483648)) ||
         (Nat.leb (List.length (fn_params g)) 32 &&
          (Layout.stack_bytes (SelectHomes.stack_words g) + 32 + Z.max 0 (depth rc) <=? stack_slack) &&
          private_inputs md g pl rc)) &&
        (32 + Z.max 0 (depth rc) <=? stack_slack)
      | None => false end
    | Some (GenericOnly need _ _),Some pl =>
      (0 <? sig) && negb (Abi.weak_defined sy n) && SelectFunctionGet.function_ok md n &&
      (let k := List.length (Abi.fast_params (fn_params g)) in
       if Nat.ltb (List.length args) (List.length (fn_params g)) then
         (need <? 2147483648) && (40 <=? stack_slack)
       else variadic_func g && Nat.leb (List.length args) 32 && SelectNamedTarget.separate g &&
         forallb (fun p => match fst p with W | L | P => true | _ => false end) (fn_params g) &&
         match fn_ret g with RVoid | RClass (W | L | P) => true | _ => false end &&
         match allocated_context sy g pl with
         | Some rc => SelectRuntime.local_target g rc && (SelectSnapshotLayout.pop k + 48 + Z.max 0 (depth rc) <=? stack_slack) &&
           match SelectHomes.body_image g pl rc with Some _ => true | None => false end
         | None => false end)
    | _,_ => false end
  | _ => true end.

(** A call that passes words on the stack resumes at the instruction
    that releases them, even when the caller copied a known function. *)
Definition dispatch idx d p sig args size cells need results :=
  EPlain idx (PAbi [AOrigin; AReserveResult Registers;
    ADispatch (Tmp p) sig Registers (Abi.fast_args args) (channels_of d) size cells need results;
    AReleaseResult Registers]).

Definition decode op := match op with
  | EPlain idx (PAbi [AOrigin; AReserveResult Registers;
      ADispatch (Tmp p) sig Registers ws ch size cells need results; AReleaseResult Registers]) =>
    if Z.eqb sig Abi.never_signature then None else
    let packet := fun d : output => option_map (fun args => (idx,d,p,sig,args,size,cells,need,results)) (unpack ws) in
    match ch with
    | ChSlots [] => packet (General (SelectResult.Plain None))
    | ChSlots [KTmp d] => packet (General (SelectResult.Plain (Some d)))
    | ChSlots [KTmp d;KLower (KTmp e)] => if name_eqb d e then packet (General (SelectResult.Pair d)) else None
    | ChFloat Double d => packet (Lane Amd64Xmm.DoubleLane d)
    | _ => None end
  | _ => None end.

Lemma decode_spec op idx d p sig args size cells need results : decode op = Some (idx,d,p,sig,args,size,cells,need,results) ->
  op = dispatch idx d p sig args size cells need results /\ Z.eqb sig Abi.never_signature = false /\
  match d with General _ | Lane Amd64Xmm.DoubleLane _ => True | _ => False end.
Proof.
  unfold decode. repeat match goal with
  | |- (if Z.eqb ?s Abi.never_signature then _ else _) = _ -> _ => destruct (Z.eqb s Abi.never_signature) eqn:Fast; [discriminate|]
  | |- (if name_eqb ?d ?e then _ else _) = _ -> _ => destruct (name_eqb d e) eqn:Eq; [apply name_eqb_true in Eq; subst e|discriminate]
  | |- option_map _ (unpack ?ws) = _ -> _ =>
      destruct (unpack ws) eqn:Same; [apply unpack_spec in Same; subst ws|discriminate]
  | |- match ?v with _ => _ end = _ -> _ => destruct v; cbn beta zeta; try discriminate end.
  all: injection 1; intros; subst; split; [reflexivity|now split].
Qed.

Definition return_lines rc b idx d :=
  let '(need,out) := Abi.generic_result (binding_of rc d) in
  let cx := rc_cx rc in
  [ins "test" "b" [imm 1;reg "al"]; ins0 "jnz" [sym (special_label cx "exc")]] ++
  rgeneric_results rc need out (local_label cx b (decimal idx) "retok") ++
  [label (local_label cx b (decimal idx) "done")].

Definition slow_lines rc b idx args d :=
  [ins0 "jmp" [sym (local_label (rc_cx rc) b (decimal idx) "done")];
   label (local_label (rc_cx rc) b (decimal idx) "generic")] ++
  SelectGenericSetup.setup rc args ++ SelectAdapterCall.generic_line :: return_lines rc b idx d.

Definition admits (borrowed : bool) (done_call : Syntax.block -> eblock -> nat -> bool)
    (destination_ok : plan_item -> output -> bool)
    (packet_ok : plan_item -> list arg -> bool) (pointer_source : plan_item -> value -> bool)
    (placement_of : plan_item -> placement) md x := match action x with
  | Instruction ord eb off op =>
    match decode op,nth_error (fn_blocks (fn x)) ord with
    | Some (idx,d,p,sig,args,size,cells,need,results),Some b =>
      (no_local_objects (fn x) || (borrowed && done_call b eb off)) &&
      let rc := context x in let r := binding_of rc d in
      match slot (rc_cx rc) KAux,Abi.call_signature r args with
      | Some aux,Some actual =>
        let ws := Abi.fast_args args in
        let fast := SelectFastWindow.prefix rc (eb_label eb) idx p sig ++ SelectIndirectSetup.fast_send rc ws in
        let result := SelectReservation.release (SelectReservation.reservation ws) ++
          rfast_result rc Plan.Registers (channels_of d) in
        let slow := slow_lines rc (eb_label eb) idx args d in
        rc_framed rc && (depth rc mod 16 =? 0) && destination_ok x d && packet_ok x args &&
        pointer_source x (Tmp p) && SelectAuxSlot.aux_slot rc (placement_of x) aux &&
        SelectFastForm.source_ok (SelectDirect.call_suffix b eb off) (placement_of x) r p args &&
        (sig =? actual) && (0 <=? sig) && (sig <? size_modulus S64) && has_dispatch (pl_blocks (lowered x)) &&
        (if SelectMemoryALU.same_lines (emitted x) (fast ++ result ++ slow) then true else false) &&
        forallb (uninterrupted SelectExternal.runtime_name) slow && SelectFastWindow.single_resume fast result &&
        match SelectFastSource.copied_function (fn x) p with
        | None => forallb (local_path md sig args (type_of rc d)) md
        | Some n => Nat.ltb (List.length SelectPacket.bank) (List.length ws) &&
          SelectFastForm.callee md n sig args (type_of rc d) &&
          match find_direct n md with
          | Some (Semantics.Defined g) => local_path md sig args (type_of rc d) (IFunc g)
          | _ => false end
        end
      | _,_ => false end
    | _,_ => false end
  | _ => false end.

Definition path_facts md sig args result n g :=
  (exists need ws res, Abi.public_object g = Some (GenericOnly need ws res) /\
    0 < sig /\ Abi.weak_defined (Abi.module_symbols md) n = false /\ SelectFunctionGet.function_ok md n = true /\
    (((List.length args < List.length (fn_params g))%nat /\ need < 2147483648 /\ 40 <= stack_slack) \/
     (exists pl rc im, Abi.lower_function (Abi.module_symbols md) g = Some pl /\
       allocated_context (Abi.module_symbols md) g pl = Some rc /\ SelectRuntime.local_target g rc = true /\
       variadic_func g = true /\ (List.length (fn_params g) <= List.length args <= 32)%nat /\
       SelectNamedTarget.separate g = true /\ Forall (fun p => In (fst p) [W;L;P]) (fn_params g) /\
       In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] /\
       SelectSnapshotLayout.pop (List.length (Abi.fast_params (fn_params g))) + 48 + Z.max 0 (depth rc) <= stack_slack /\
       SelectHomes.body_image g pl rc = Some im))) \/
  exists tag need ws res pl, Abi.public_object g = Some (FastAndGeneric tag need ws res) /\
    Abi.lower_function (Abi.module_symbols md) g = Some pl /\
    if tag =? sig then SelectFastForm.callee_by same_words md n sig args result = true /\
      ((List.length (Abi.fast_args args) <= 4)%nat \/ exists rc, allocated_context (Abi.module_symbols md) g pl = Some rc /\
        SelectReservation.reservation (Abi.fast_args args) + 16 + Z.max 0 (depth rc) <= stack_slack /\
        private_inputs md g pl rc = true)
    else exists rc, allocated_context (Abi.module_symbols md) g pl = Some rc /\ fixed_target g rc = true /\
      SelectFunctionGet.function_ok md n = true /\
      generic_inputs g = true /\
      (match fn_ret g with RVoid | RClass (W | L | P | Double) => true | _ => false end) = true /\
      (((List.length args < List.length (fn_params g))%nat /\ 8 * Z.of_nat (List.length (fn_params g)) < 2147483648) \/
       ((List.length (fn_params g) <= 32)%nat /\
        Layout.stack_bytes (SelectHomes.stack_words g) + 32 + Z.max 0 (depth rc) <= stack_slack /\
        private_inputs md g pl rc = true)) /\
      32 + Z.max 0 (depth rc) <= stack_slack.

Lemma path_spec md sig args result n g :
  local_path md sig args result (IFunc g) = true -> find_direct n md = Some (Semantics.Defined g) ->
  path_facts md sig args result n g.
Proof.
  intros All Find. unfold path_facts.
  assert (Name : fn_name g = n).
  { clear All. induction md as [|item md IH]; [discriminate|]. destruct item; cbn [find_direct] in Find;
      try (now apply IH); destruct (name_eqb _ _) eqn:E; try (now apply IH); try discriminate.
    injection Find as ->. now apply name_eqb_true. }
  unfold local_path in All. rewrite Name in All.
  destruct (Abi.public_object g) as [[tag need ws res|need ws res]|] eqn:Obj; try discriminate.
  2: { destruct (Abi.lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
       left. exists need,ws,res. split; [reflexivity|].
       rewrite !andb_true_iff,negb_true_iff,Z.ltb_lt in All. destruct All as [[[Pos Strong] Ok] Test].
       split; [exact Pos|]. split; [exact Strong|]. split; [exact Ok|].
       destruct (Nat.ltb _ _) eqn:Few.
       - left. apply Nat.ltb_lt in Few. rewrite andb_true_iff,Z.ltb_lt,Z.leb_le in Test. auto.
       - right. apply Nat.ltb_ge in Few. rewrite !andb_true_iff,Nat.leb_le in Test.
         destruct Test as [[[[[Var Len] Sep] Types] Ret] Body].
         destruct (allocated_context _ _ _) as [rc|] eqn:Ctx; [|discriminate].
         rewrite !andb_true_iff,Z.leb_le in Body. destruct Body as [[Target Room] Image].
         destruct (SelectHomes.body_image _ _ _) as [im|] eqn:I; [|discriminate].
         exists pl,rc,im. split; [reflexivity|]. split; [exact Ctx|]. split; [exact Target|]. split; [exact Var|].
         split; [now split|]. split; [exact Sep|]. split.
         + apply Forall_forall. intros p P. apply forallb_forall with (x:=p) in Types; [|exact P].
           destruct (fst p); discriminate || cbn; auto.
         + split; [|now split]. destruct (fn_ret g) as [k| |ks|]; try destruct k; try discriminate; cbn; auto. }
  right.
  destruct (Abi.lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
  exists tag,need,ws,res,pl. split; [reflexivity|]. split; [reflexivity|].
  destruct (tag =? sig).
  { rewrite andb_true_iff,orb_true_iff,Nat.leb_le in All. destruct All as [C [Few|More]]; [now auto|].
    destruct (allocated_context _ _ _) as [rc|] eqn:Ctx; [|discriminate]. rewrite andb_true_iff,Z.leb_le in More.
    split; [exact C|]. right. now exists rc. }
  destruct (allocated_context _ _ _) as [rc|] eqn:Ctx; [|discriminate].
  exists rc. split; [reflexivity|].
  rewrite !andb_true_iff,orb_true_iff,!andb_true_iff,Nat.ltb_lt,Z.ltb_lt,Nat.leb_le,!Z.leb_le in All. tauto.
Qed.

Lemma local_spec md sig args result n g :
  forallb (local_path md sig args result) md = true -> find_direct n md = Some (Semantics.Defined g) ->
  path_facts md sig args result n g.
Proof.
  intros All Find. apply path_spec; [|exact Find].
  now apply (proj1 (forallb_forall _ _) All _ (find_direct_in _ _ _ Find)).
Qed.
