(** A named call can enter the implementation in this file or a
    [[thunk]]. We recover the original call in either case and keep
    all three ways the selector can accept a thunk. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Compiled Amd64AuditCompiler SelectDriver SelectFamilies SelectInvoke.
From Backend Require MarkCall SelectDirectPlan SelectDirect SelectInvokeItems SelectInvokeSource
  SelectInvokeImplementation SelectInvokeEntry SelectLocalPrefix Encode.
Import ListNotations.

Fixpoint find (acts : list Plan.action) := match acts with
  | [] => None
  | AInvoke t q ws :: _ => Some (t,q,ws)
  | _ :: tail => find tail end.

Lemma found acts t q ws : find acts = Some (t,q,ws) -> In (AInvoke t q ws) acts.
Proof.
  induction acts as [|a tail IH]; [discriminate|]. destruct a; cbn [find]; try (intro E; right; now apply IH).
  injection 1 as -> -> ->. now left.
Qed.

Local Definition calls borrowed enabled md x := fam_call_for borrowed md x ||
  thunk_with borrowed enabled false false md x || fam_free md x || thunk_with borrowed false false true md x.

(** The compiler emits exactly one invocation in either form. The
    scan therefore finds the same target even after a copy filter. *)
Lemma selected md os x j eb off idx acts t q ws :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (AInvoke t q ws) acts -> find acts = Some (t,q,ws).
Proof.
  intros V Built M A Inv.
  destruct (SelectDirectPlan.source _ _ _ _ _ _ _ _ _ _ _ V Built M A Inv)
    as (_ & _ & b & d & args & sig & c & _ & _ & _ & _ & _ & _ & _ & Shape).
  inversion Shape; subst; cbn [MarkCall.invokes app In find] in Inv |- *; intuition congruence.
Qed.

(** Neither a copy filter nor a result buffer turns an invocation
    into a pointer dispatch. All the other instruction families
    reject both shapes of the call. *)
Local Lemma alternatives borrowed enabled md os x j eb off idx acts t q ws :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (AInvoke t q ws) acts -> family_with borrowed enabled md x = calls borrowed enabled md x.
Proof.
  intros V Built M A Inv.
  destruct (SelectDirectPlan.source _ _ _ _ _ _ _ _ _ _ _ V Built M A Inv)
    as (_ & _ & b & d & args & sig & c & _ & _ & _ & _ & _ & _ & _ & Shape).
  destruct x as [i f pl rc a]. cbn [action] in A. subst a. unfold family_with.
  inversion Shape; subst; destruct j,r; repeat rewrite orb_false_r; reflexivity.
Qed.

Local Lemma fixed borrowed enabled md x j eb off idx acts n tag q ws :
  valid md = Some true -> In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (AInvoke (TImplementation n tag) q ws) acts -> calls borrowed enabled md x = fam_call_for borrowed md x.
Proof.
  intros V M A Inv. destruct (SelectInvokeItems.source_at _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (_ & _ & _ & _ & b & d & args & sig & c & rest & _ & _ & _ & _ & _ & _ & _ & _ & _ & U & _).
  assert (No : forall p e f v, thunk_with p e f v md x = false).
  { intros p e f v. unfold thunk_with. rewrite A.
    destruct (decode_named _) as [[[[i out] [|name ref]] xs]|] eqn:Dec; try reflexivity.
    apply named_spec in Dec. rewrite U in Dec. discriminate. }
  unfold calls,fam_free,thunk_family,thunk_for. now rewrite !No,!orb_false_r.
Qed.

Local Lemma imported borrowed md x j eb off idx acts n tag q ws :
  action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (AInvoke (TEntry n tag) q ws) acts -> fam_call_for borrowed md x = false.
Proof.
  intros A Inv. unfold fam_call_for. rewrite A.
  destruct (decode_scalar _) as [[[[[i out] name] s] xs]|] eqn:Dec; [|reflexivity].
  apply decode_spec in Dec. injection Dec as _ Acts. subst acts. cbn [In] in Inv. intuition discriminate.
Qed.

Definition path borrowed enabled builtin variadic os md x n tag d args rest :=
  SelectInvokeEntry.caller borrowed builtin variadic md (fn x) rest /\
  SelectInvokeEntry.symbol builtin n d args = true /\
  SelectInvokeEntry.route enabled builtin variadic os md (context x) n tag d args = true.

(** The source position determines the operands even when another
    call in the same block names the same function. For an import
    the three rules differ in how they lend locals and use the thunk. *)
Definition residual borrowed enabled md x j eb off t :=
  exists b d args rest,
    nth_error (fn_blocks (fn x)) j = Some b /\
    SelectDirect.call_suffix b eb off = Call d (Global (MarkCall.symbol t)) args :: rest /\
    SelectInvokeSource.accepts t rest d /\
    match t with
    | TImplementation n _ =>
        (local_objects (fn x) = [] \/ borrowed = true /\ SelectLocalPrefix.declarations rest = []) /\
        exists g pl rc, find_direct n md = Some (Semantics.Defined g) /\
          lower_function (module_symbols md) g = Some pl /\ allocated_context (module_symbols md) g pl = Some rc /\
          SelectInvokeImplementation.policy md g pl rc d (fast_args args)
    | TEntry n tag => exists os, force_pieces (module_code_allocated md) = Some os /\
        (path borrowed enabled false false os md x n tag d args rest \/
         path false false true false os md x n tag d args rest \/
         path borrowed false false true os md x n tag d args rest)
    end.

Theorem reduction borrowed enabled md os x j eb off idx acts t q ws {pad obj} :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj ->
  In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (AInvoke t q ws) acts ->
  (family_with borrowed enabled md x = true <-> residual borrowed enabled md x j eb off t).
Proof.
  intros V Built Enc M A Inv. rewrite (alternatives _ _ _ _ _ _ _ _ _ _ _ _ _ V Built M A Inv).
  destruct t as [n tag|n tag].
  - rewrite (fixed _ _ _ _ _ _ _ _ _ _ _ _ _ V M A Inv).
    destruct (SelectInvokeImplementation.implementation _ _ _ _ _ _ _ _ _ _ _ _ V Built Enc M A Inv)
      as (b & d & args & rest & g & pl & rc & B & S & W & _ & D & L & C & Rule).
    rewrite Rule. subst ws. split.
    + intros (Local & Acc & Policy). exists b,d,args,rest. split; [exact B|]. split; [exact S|].
      split; [exact Acc|]. split; [exact Local|]. exists g,pl,rc. exact (conj D (conj L (conj C Policy))).
    + intros (b' & d' & args' & rest' & B' & S' & Acc & Local & h & p & r & D' & L' & C' & Policy).
      rewrite B in B'. injection B' as <-. rewrite S in S'. injection S' as <- <- <-.
      rewrite D in D'. injection D' as <-. rewrite L in L'. injection L' as <-. rewrite C in C'. injection C' as <-.
      exact (conj Local (conj Acc Policy)).
  - destruct (SelectInvokeEntry.entry _ _ _ _ _ _ _ _ _ _ _ _ V Built M A Inv)
      as (b & d & args & rest & B & S & _ & _ & Rule).
    unfold calls,fam_free,thunk_family,thunk_for.
    rewrite (imported _ _ _ _ _ _ _ _ _ _ _ _ A Inv),orb_false_l,!orb_true_iff,!Rule.
    split.
    + intro H. exists b,d,args,rest. split; [exact B|]. split; [exact S|]. split; [tauto|].
      exists os. split; [exact Built|]. unfold path. tauto.
    + intros (b' & d' & args' & rest' & B' & S' & Acc & os' & Built' & Paths).
      rewrite B in B'. injection B' as <-. rewrite S in S'. injection S' as <- <- <-.
      rewrite Built in Built'. injection Built' as <-. unfold path in Paths. tauto.
Qed.
