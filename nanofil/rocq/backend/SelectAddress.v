(** Converting a pointer to a long copies the address and leaves its
    [[lower]] behind. When both values occupy the same register, the
    emitter omits the move. Here we prove the remaining cases, including
    the two moves through RAX when both values occupy spill slots. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64Compiled
  Amd64AuditCompiler Amd64Survives Located LocatedAllocation LocatedTyped LocatedNeed Gimso SelectRep
  SelectFile SelectFragment SelectMoves SelectDriver SelectRouting SelectLetRoute SelectInv SelectLet SelectCompare SelectALU SelectSpill
  SelectOffset SelectLoadForm SelectLoad SelectFlightInputs.
Import ListNotations.
Local Open Scope list_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition address_lines rc d arg := let dst := nm_find d (rc_reg rc) in
  rload_into rc arg false (target_full dst) (target_low dst).

Definition address_ok rc d k o args := match k,o,args with
  | L,Ptoi,[arg] => has_location rc d && match address_lines rc d arg with [] => false | _ => true end
  | _,_,_ => false end.

Definition fam_address x := let_family address_ok x && match action x with
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Let _ _ _ [arg])))) =>
      arg_ok x (FAddress arg) && match locate (context x) arg with Some _ => true | None => false end
  | _ => false end.

Lemma address_code rc b idx d arg :
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d L Ptoi [arg])))) =
  address_lines rc d arg ++ write_back rc d (nm_find d (rc_reg rc)).
Proof.
  unfold reinst_lines,rpinst_lines,rlet_lines,address_lines.
  destruct (nm_find d _) as [r|]; [rewrite app_nil_r|]; reflexivity.
Qed.

Lemma address_shape rc d k o args : address_ok rc d k o args = true ->
  exists arg, k = L /\ o = Ptoi /\ args = [arg] /\ has_location rc d = true /\ address_lines rc d arg <> [].
Proof.
  destruct k; try discriminate. destruct o; try discriminate. destruct args as [|arg [|y ys]]; try discriminate.
  cbn [address_ok]. rewrite andb_true_iff. intros [Home Lines]. exists arg. repeat split; try assumption.
  intro E. now rewrite E in Lines.
Qed.

Theorem run_address_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md os a ge allow_locals route (result:=result) fam_address.
Proof.
  intros V Plain Keep Built Typed.
  assert (Sites : let_sites_by (allow_locals:=allow_locals) w md os a ge route address_ok (fun _ _ _ _ _ => False)).
  { apply (home_sites_by _ _ _ _ _ route _ _ V Plain Keep Built Typed).
    intros x ord eb off idx d k o args Act Ok.
    destruct (address_shape _ _ _ _ _ Ok) as (arg & -> & -> & -> & _).
    split; [left; now right|]. split; [contradiction|]. apply no_resumes. unfold emitted.
    rewrite Act,address_code,Forall_app. split.
    - unfold address_lines,rload_into,load_const_reg,with_slot. destruct arg; repeat match goal with
      | |- context [if ?b then _ else _] => destruct b
      | |- context [match nm_find ?n ?m with _ => _ end] => destruct (nm_find n m)
      | |- context [match slot ?cx ?key with _ => _ end] => destruct (slot cx key)
      end; repeat constructor.
    - unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor. }
  intros Origins x c l pc u Ok Site Cut _ Inv. unfold fam_address,let_family in Ok. apply andb_true_iff in Ok as [Ok Src].
  destruct (action x) as [| |ord eb off ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  destruct (address_shape _ _ _ _ _ Ok) as (arg & -> & -> & -> & Dest & NE).
  apply andb_true_iff in Src as [Arg Loc]. destruct (locate _ _) as [src|] eqn:X; [|discriminate].
  destruct (Sites x c l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut Inv) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & State & Plan & Ctx & Member & Unique & Home & _ & Pos & Interior & Exit).
  unfold emitted in Pos,Interior,Exit. rewrite Act,address_code in Pos,Interior,Exit.
  refine (run_position_by w md os a ge allow_locals route x c entry _ pc u _ _ _ Origins Site Inv Pos _ State ltac:(discriminate) _ Interior Exit).
  - rewrite <- (address_code (context x) (eb_label eb) idx d arg). apply assignment_stays. reflexivity.
  - intro E. apply app_eq_nil in E. exact (NE (proj1 E)).
  - pose proof (bounds_at _ _ _ _ _ _ _ _ State) as Bounds.
    destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc & P0 & C0 & Body).
    change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P0. rewrite Plan in P0. injection P0 as <-.
    change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc) in C0. rewrite Ctx in C0. injection C0 as <-.
    set (pm := lo_place (layout_of md) (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    change (body pm (context x) entry st u) in Body. rewrite Pm in Body.
    assert (Free : frame_slots (allocated_placement (fn x) (lowered x) (context x)) (context x) entry u).
    { intros n k slot T H. exact (slots _ _ _ _ _ _ _ _ State _ _ n k slot Plan Ctx T H). }
    assert (Read : allowed (context x) c m u S64 src /\ exists cap,
      value_x ge (view pm st) P arg = Some (WPtr (mkPtr (read_input S64 src u) cap))).
    { destruct arg as [n|z|]; try discriminate.
      - cbn [arg_ok flight_arg_val] in Arg. apply andb_true_iff in Arg as [Kept Kind].
        destruct (flight_bits x c entry u st Bounds Body Free m n P src Kept Kind X) as [Access Bits].
        split; [exact Access|]. pose proof Inv as [Ready _ _ Path _ _ _].
        pose proof (Typed _ _ Ready Path) as Reads.
        change (operand_reads pm st (Let d L Ptoi [Tmp n])) in Reads.
        rewrite <- Pm in Bits. destruct (Reads n P (or_introl eq_refl) ltac:(rewrite Pm; exact (temp_member _ _ _ Kind))) as (v & Get & Val & _).
        unfold read_temp in Val. destruct (st (pm_home pm n)) as [[addr| |]| |]; try discriminate.
        destruct (st (pm_lower pm n)) as [| |cap]; try discriminate. injection Val as <-.
        change (read_input S64 src u = addr) in Bits. subst addr. exists cap. unfold value_x. now rewrite Get.
      - injection X as <-. split; [exact I|exists CNone; reflexivity]. }
    destruct Read as [Access [cap Value]].
    refine (finish_trace md c entry a ge _ _ _ st locals cs _ locs rest j m fuel d L Ptoi [arg] u
      (read_input S64 src u) _ Skip Plan Ctx (or_introl (or_intror eq_refl)) Member Unique (Home Dest) (input_range _ _ _) _ NE _).
    + cbn -[value_x view lo_place]. unfold pm in Value. now rewrite Value.
    + unfold address_lines. eapply move_address; [exact X|exact Access].
Qed.

Theorem run_address {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md os a ge allow_locals hs (result:=result) fam_address.
Proof. exact (run_address_by w md os a ge (FileRun a hs)). Qed.

Import IRNotation.

(** The function needs the pointer again after it copies the address,
    so the first copy cannot overwrite the pointer. The compiler also
    has to load a constant that does not fit in 32 bits. *)
Definition addresses_example := [IFunc ir_fn{ "export" "addresses"(P %"p") -> (RClass L) {
  @"start": %"x" : L = Ptoi %"p"; %"y" : L = Ptoi #4294967297;
            %"z" : L = Ptoi %"p"; %"a" : L = Add %"x", %"y";
            %"b" : L = Add %"a", %"z" => ret %"b"
} }].

Example selected_addresses : validated addresses_example /\
  match force_pieces (module_code_allocated addresses_example) with
  | Some _ => List.length (filter fam_address (items addresses_example)) = 2%nat
  | None => False end.
Proof. vm_compute. now split. Qed.
End CallerMode.
