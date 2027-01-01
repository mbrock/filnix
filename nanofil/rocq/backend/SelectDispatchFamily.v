(** A call through a pointer can use the short fast path when the
    caller copied a known function. Otherwise the selector checks
    the possible targets of the dynamic dispatch. Neither rule needs
    to know which provider will supply a function at link time. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Plan Fuse Abi Layout Emit Regs Amd64Word Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Compiled SelectDriver SelectFamilies SelectInvoke SelectImportLane
  SelectWindows SelectRep SelectDispatchResult.
From Backend Require SelectDispatchItems SelectDispatchOperands SelectDispatchLines SelectInvokeArguments
  SelectPointerStoreItems SelectAuxSlot SelectDirect SelectPacket SelectFastForm SelectFastSource
  SelectFastWindow SelectDynamicForm SelectMemoryALU SelectInvokeEntry SelectResult Amd64Frame.
Import ListNotations.
Local Open Scope Z_scope.

Definition targets md f p sig args ty := match SelectFastSource.copied_function f p with
  | None => forallb (SelectDynamicForm.local_path md sig args ty) md
  | Some n => Nat.ltb 4 (length (fast_args args)) && SelectFastForm.callee md n sig args ty &&
      match find_direct n md with
      | Some (Semantics.Defined g) => SelectDynamicForm.local_path md sig args ty (IFunc g)
      | _ => false end end.

Definition fast md f p sig d args := local_objects f = [] /\ accepted false d /\
  (length (fast_args args) <= 4)%nat /\ (forall a, In a args -> arg_class a <> Single /\ arg_class a <> Double) /\
  exists n, SelectFastSource.copied_function f p = Some n /\ SelectFastForm.callee md n sig args (result_ret d) = true.

Definition dynamic borrowed md f p sig d args := (local_objects f = [] \/ borrowed = true) /\ accepted true d /\
  (forall a, In a args -> arg_class a <> Single) /\
  targets md f p sig args (result_ret d) = true.

Definition residual borrowed md x j eb off ptr sig :=
  exists p b a d args rest, ptr = Tmp p /\ nth_error (fn_blocks (fn x)) j = Some b /\
    SelectDirect.call_suffix b eb off = Let a F CheckFunction [Tmp p] :: RawCall d (Tmp a) args :: rest /\
    real_head rest /\ call_signature d args = Some sig /\ sig <> never_signature /\
    (fast md (fn x) p sig d args \/ dynamic borrowed md (fn x) p sig d args).

Local Lemma alternatives borrowed enabled md x j eb off idx ptr sig q ws c size cells need results :
  action x = Instruction j eb off (EPlain idx (PAbi (SelectDispatchItems.actions ptr sig q ws c size cells need results))) ->
  family_with borrowed enabled md x = fam_fast md x || fam_dynamic_for borrowed md x.
Proof.
  destruct x as [i f pl rc a]. cbn [action]. intros ->. unfold family_with.
  destruct j,q; repeat rewrite orb_false_r; reflexivity.
Qed.

Local Lemma type rc out : type_of rc out = result_ret (binding_of rc out).
Proof. destruct out as [[[n|]|n]|l n|n m]; reflexivity. Qed.

Section Site.
Context (borrowed : bool) (md : Syntax.module) (x : plan_item) (j : nat) (eb : eblock) (off : nat) (idx : Z)
  (p : name) (sig : Z) (q : protocol) (c : channels) (size : Z) (cells : list cell) (need : Z) (results : list cell)
  (b : block) (d : call_result) (args : list arg) (rest : list inst) (aux : Z).
Let rc := context x.
Let op := EPlain idx (PAbi (SelectDispatchItems.actions (Tmp p) sig q (fast_args args) c size cells need results)).
Let suffix := SelectDirect.call_suffix b eb off.
Hypothesis Act : action x = Instruction j eb off op.
Hypothesis B : nth_error (fn_blocks (fn x)) j = Some b.
Hypothesis Frame : rc_framed rc = true.
Hypothesis Align : depth rc mod 16 = 0.
Hypothesis Has : has_dispatch (pl_blocks (lowered x)) = true.
Hypothesis Slot : slot (rc_cx rc) KAux = Some aux.
Hypothesis Aux : SelectAuxSlot.aux_slot rc (placement_of x) aux = true.
Hypothesis Ptr : pointer_source x (Tmp p) = true.
Hypothesis Mixed : forallb (mixed_argument x) args = true.
Hypothesis S : call_signature d args = Some sig.
Hypothesis R : Abi.fast_result d = Some (q,c).
Hypothesis U : SelectPacket.unpack (fast_args args) = Some args.
Hypothesis Size : size = 8 * Zlength args.
Hypothesis Cells : cells = generic_args args.
Hypothesis G : generic_result d = (need,results).
Hypothesis Source : forall r, SelectFastForm.source_ok suffix (placement_of x) r p args = true <->
  real_head rest /\ same_result d r = true.
Hypothesis Dst : match d with CTuple _ => True | _ =>
  binding_of rc (SelectInvokeEntry.channel d) = d /\ import_destination x (SelectInvokeEntry.channel d) = true end.

Let test := SelectDispatchResult.test x suffix op idx p sig args size cells need results.
Let channel : forall mode, test mode <-> sig <> never_signature /\ real_head rest /\ accepted mode d :=
  SelectDispatchResult.channel x suffix idx p sig q (fast_args args) c size cells need results
  d args rest R U Source Dst.

Local Lemma fields mode i out y s xs z cs w rs : decoded mode op i out y s xs z cs w rs ->
  (i,y,s,xs,z,cs,w,rs) = (idx,p,sig,args,size,cells,need,results).
Proof.
  destruct mode; cbn [decoded]; [intro Dec|intros (dst & -> & Dec)];
    unfold op,SelectDispatchItems.actions in Dec; destruct q,c; cbn [SelectDynamicForm.decode SelectFastForm.decode] in Dec;
    try discriminate; destruct (Z.eqb sig never_signature); try discriminate; rewrite U in Dec;
    repeat match type of Dec with
    | (match ?v with _ => _ end) = _ => destruct v; try discriminate
    | (if ?cond then _ else _) = _ => destruct cond; try discriminate
    end; injection Dec; intros; subst; reflexivity.
Qed.

Local Lemma fast_rule : fam_fast md x = true <-> sig <> never_signature /\ real_head rest /\ fast md (fn x) p sig d args.
Proof.
  unfold fam_fast,fast_at. rewrite Act,B. fold rc suffix. rewrite Slot. split.
  - destruct (SelectFastForm.decode op) as [[[[[[[[[i dst] y] s] xs] z] cs] w] rs]|] eqn:Dec; [|discriminate].
    pose proof (fields false i (General dst) y s xs z cs w rs (ex_intro _ dst (conj eq_refl Dec))) as E.
    injection E as -> -> -> -> -> -> -> ->. destruct (local_objects _) eqn:Local; [|discriminate].
    destruct (SelectFastSource.copied_function _ _) as [n|] eqn:Copy; [|discriminate].
    rewrite !andb_true_iff. intros ((((((((_ & _) & Dest) & Packet) & _) & _) & Ok) & Callee) & _).
    assert (T : test false) by (exists (General dst); split; [now exists dst|now split]).
    apply channel in T as (N & Head & Kind). apply SelectDispatchOperands.fast_packet in Packet as [Len Types]; [|exact Mixed].
    apply Source in Ok as [_ Eq]. apply same_result_eq in Eq.
    split; [exact N|]. split; [exact Head|]. unfold fast. rewrite Local.
    split; [reflexivity|]. split; [exact Kind|]. split; [exact Len|]. split; [exact Types|]. exists n. split; [exact Copy|].
    rewrite Eq. destruct dst as [[m|]|m]; exact Callee.
  - intros (N & Head & Local & Kind & Len & Types & n & Copy & Callee).
    destruct (proj2 (channel false) (conj N (conj Head Kind))) as (out & (dst & -> & Dec) & Dest & Ok).
    pose proof (proj2 (SelectDispatchOperands.fast_packet _ _ Mixed) (conj Len Types)) as Packet.
    pose proof (proj2 (proj1 (Source _) Ok)) as Eq. apply same_result_eq in Eq.
    rewrite Eq,<- type in Callee. cbn [type_of] in Callee. cbn [binding_of] in Ok. cbn [import_destination] in Dest.
    fold rc in Ok,Callee. rewrite Dec,Local,Copy,Frame,Align,Z.eqb_refl,Dest,Packet,Ptr,Aux,Ok,Callee,
      SelectDispatchLines.short_resume by exact Len. reflexivity.
Qed.

Local Lemma dynamic_rule : fam_dynamic_for borrowed md x = true <->
  sig <> never_signature /\ real_head rest /\ dynamic borrowed md (fn x) p sig d args.
Proof.
  unfold fam_dynamic_for,SelectDynamicForm.admits. rewrite Act,B. fold rc suffix. rewrite Slot.
  assert (Locals : (no_local_objects (fn x) || borrowed) = true <-> local_objects (fn x) = [] \/ borrowed = true).
  { unfold no_local_objects. destruct (local_objects _); simpl; intuition discriminate. }
  split.
  - destruct (SelectDynamicForm.decode op) as [[[[[[[[[i out] y] s] xs] z] cs] w] rs]|] eqn:Dec; [|discriminate].
    pose proof (fields true i out y s xs z cs w rs Dec) as E. injection E as -> -> -> -> -> -> -> ->.
    rewrite andb_true_iff,Locals. intros [Local Checks]. destruct (call_signature _ _) in Checks; [|discriminate].
    rewrite !andb_true_iff in Checks.
    destruct Checks as ((((((((((((((_ & _) & Dest) & Packet) & _) & _) & Ok) & _) & _) & _) & _) & _) & _) & _) & Route).
    assert (T : test true) by (exists out; now repeat split).
    apply channel in T as (N & Head & Kind).
    apply Source in Ok as [_ Eq]. apply same_result_eq in Eq.
    split; [exact N|]. split; [exact Head|]. split; [exact Local|]. split; [exact Kind|].
    split; [exact (proj1 (SelectDispatchOperands.packet _ _ _ _ S (proj2 (Z.eqb_neq _ _) N) Mixed) Packet)|].
    rewrite Eq,<- type. exact Route.
  - intros (N & Head & Local & Kind & Types & Route).
    destruct (proj2 (channel true) (conj N (conj Head Kind))) as (out & Dec & Dest & Ok).
    destruct (SelectDispatchItems.signature_range _ _ _ S) as [Positive Hi].
    pose proof (Z.lt_le_incl _ _ Positive) as Lo.
    fold rc in Ok. cbn [decoded] in Dec. apply Z.eqb_neq in N. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
    pose proof (proj2 (SelectDispatchOperands.packet _ _ _ _ S N Mixed) Types) as Packet.
    pose proof (proj2 (proj1 (Source _) Ok)) as Eq. apply same_result_eq in Eq.
    rewrite Eq,<- type in Route. rewrite Eq in G,S. apply Locals in Local.
    rewrite Dec,Local,S,Frame,Align,Z.eqb_refl,Dest,Packet,Ptr,Aux,Ok,Z.eqb_refl,Lo,Hi,Has,
      SelectDispatchLines.slow,SelectDispatchLines.resume.
    destruct (SelectMemoryALU.same_lines _ _) as [|Bad]; [exact Route|]. exfalso. apply Bad.
    destruct (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as [Shape _]. rewrite Shape in Act.
    apply (SelectDispatchLines.lines _ _ _ _ _ _ _ _ _ _ _ _ _ Act N); [|exact Size|exact Cells|exact G].
    unfold dynamic_packet in Packet. rewrite !andb_true_iff in Packet. now apply Nat.leb_le,Packet.
Qed.

Local Lemma routes : (fam_fast md x || fam_dynamic_for borrowed md x) = true <->
  sig <> never_signature /\ real_head rest /\ (fast md (fn x) p sig d args \/ dynamic borrowed md (fn x) p sig d args).
Proof. rewrite orb_true_iff,fast_rule,dynamic_rule. tauto. Qed.
End Site.

(** Both routes require a temporary. The instruction that follows
    the raw call must be a real instruction or the end of the block.
    The frame bound gives the caller a separate scratch slot. *)
Theorem reduction borrowed enabled md x j eb off idx acts ptr sig q ws c size cells need results :
  valid md = Some true -> In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (ADispatch ptr sig q ws c size cells need results) acts -> Amd64Frame.frame_encodable (rc_cx (context x)) ->
  (family_with borrowed enabled md x = true <-> residual borrowed md x j eb off ptr sig).
Proof.
  intros V M Act Inv Fits.
  destruct (SelectDispatchItems.source_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V M Act Inv)
    as (F & C & Frame & Align & Has & b & a & d & args & rest & B & Src & Check & Raw & _ & _ & S & R & W & U & Size & Cells & G & Acts & Plan).
  destruct (SelectDispatchOperands.operands _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V M Act Inv) as [Ptr [xs [X Mixed]]].
  rewrite U in X. injection X as <-. subst acts ws.
  rewrite (alternatives borrowed enabled md _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act).
  destruct ptr as [p| |].
  2,3: split; [unfold fam_fast,fast_at,fam_dynamic_for,SelectDynamicForm.admits; rewrite Act; destruct q,c; discriminate
    |intros (? & ? & ? & ? & ? & ? & Bad & _); discriminate].
  pose proof (nth_error_In _ _ B) as Block.
  pose proof (proj1 (SelectInvokeArguments.site _ _ _ _ _ _ M Act)) as Low.
  destruct (SelectPointerStoreItems.scratch _ _ V F Low C Fits) as (aux & Slot & Aux).
  pose proof (destination _ _ _ _ _ _ _ _ _ _ _ _ _ _ V F M Act C Block Raw (Plan [] nm_empty) R) as Dest.
  pose proof (fun r => SelectDispatchOperands.source md x b a p d args rest r V F Block Check) as Source.
  rewrite <- Src in Source.
  rewrite (routes borrowed md x j eb off idx p sig q c size cells need results b d args rest aux
    Act B Frame Align Has Slot Aux Ptr Mixed S R U Size Cells G Source Dest).
  split.
  - intros (N & Head & Policy). exists p,b,a,d,args,rest. repeat (split; [assumption || reflexivity|]). exact Policy.
  - intros (y & block & token & r & ys & tail & Eq & At & Here & Head & _ & N & Policy).
    injection Eq as <-. rewrite B in At. injection At as <-. rewrite Src in Here.
    inversion Here; subst. auto.
Qed.
