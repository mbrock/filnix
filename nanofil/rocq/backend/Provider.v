(** A generic [[thunk]] sends all the arguments to the provider.
    Its declaration describes only the fixed prefix. A provider that
    reads a mode argument needs the third cell as well. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalCalls ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64File
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectGenericSend SelectIndirectLink
  SelectImport SelectLibrary LibraryMixed LibraryGeneric OpenIR.
From Backend Require BufferedOrigin LinkedIR SelectFile SelectPacket EchoScalar ColdProduce.
Import ListNotations.
Local Open Scope Z_scope.

Lemma mode_cell F w c path flags mode :
  entered_generic F w c (buffer_args [Arg P path; Arg W flags; Arg W mode]) ->
  let s := call_machine c in
  get_reg S64 RDX s = 24 /\ exists p f z, call_arguments c = [WPtr p; WInt f; WInt z] /\
    cell_at s s 1 f 0 /\ cell_at s s 2 z 0 /\ wrap S32 f = f /\ wrap S32 z = z.
Proof.
  intros Enter s. unfold entered_generic in Enter. cbn zeta in Enter.
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Size & Packet).
  split; [exact Size|]. destruct (call_arguments c) as [|x [|y [|z [|a more]]]]; try contradiction.
  all: cbn [buffer_args map packet_at] in Packet.
  all: try tauto.
  destruct Packet as ((d & aux & Cell & A) & (f & lo & Flags & B) & (v & hi & Mode & C) & _).
  destruct x,y,z; cbn [describes] in A,B,C; try contradiction.
  destruct B as (-> & -> & B). destruct C as (-> & -> & C).
  do 3 eexists. split; [reflexivity|]. exact (conj Flags (conj Mode (conj B C))).
Qed.

(** The library explains a refusal at the entry that received the
    packet. The machine reports only that the library aborted. *)
Inductive refusal := ArgumentBytes (actual required : Z) | CapabilityCheck.
Definition stopped (abort : string -> machine -> refusal -> Prop) key u need why :=
  match why with
  | LibraryAbort =>
      let have := get_reg S64 RDX u in
      if have <? need then abort key u (ArgumentBytes have need)
      else abort key u CapabilityCheck
  | _ => SelectFile.runtime_exception (RuntimeStop key why) u
  end.

Lemma excused abort key u need why : stopped abort key u need why ->
  SelectFile.runtime_exception (RuntimeStop key why) u.
Proof. destruct why; simpl; auto. Qed.

Section Service.
Context (w : world) (md : Syntax.module) {rt code} (a : addresses rt code) (ge : genv).
Variable n : name.
Variable r : spec.
Variable key : string.
Let table := only ge n r key.
Variable allowed : list arg -> Prop.
Definition sites := forall f block d args, In (IFunc f) md -> In block (fn_blocks f) ->
  In (Call d (Global n) args) (b_insts block) -> Abi.result_ret d = RClass W /\ allowed args.

(** Whoever supplies the library contract chooses [abort]. The decoder
    documents the provider's refusals without restricting which calls
    the provider may refuse. *)
Variable abort : string -> machine -> refusal -> Prop.

(** A successful call must deliver the same word and memory to the
    machine and to the IR. A provider that writes to a visible errno
    cell must also preserve the atomic status of words in globals it
    cannot write. *)
Definition service := forall c how site b xs m p u F thread D,
  BufferedOrigin.generic_ask w md a table c how site b xs m p u F thread D ->
  site_name site = n -> b = binding_for ge n r key -> allowed (site_args site) ->
  let k := address_of a (S p) in let child := invoke b xs m u k in
  match call_helper rt key u with
  | Some v => exists z t, 0 <= z < 2^32 /\ library_delivery F (rebind w D) child k v site (Ret (WInt z)) t /\
      (t = m \/ ColdProduce.leaf [] ge site xs m (Ret (WInt z)) t)
  | None => exists why, helper_stop rt key u = Some why /\
      stopped abort key u (8 * Z.of_nat (List.length (params r))) why
  end.

Lemma answer : sites -> service -> forall c how site b xs m p u F thread D,
  BufferedOrigin.generic_ask w md a table c how site b xs m p u F thread D ->
  library_answer w a ge (ColdProduce.leaf []) site b xs m p u F D.
Proof.
  intros Sites Serve c how site b xs m p u F thread D Ask.
  pose proof Ask as (Row & _ & (f & block & Fn & Block & Call) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter & _).
  unfold table,only in Row. destruct (term_eqb (site_name site) n) eqn:Name; [|discriminate].
  apply term_eqb_eq in Name. rewrite Name in Call. injection Row as Row.
  destruct (Sites _ _ _ _ Fn Block Call) as [Result Allowed].
  specialize (Serve _ _ _ _ _ _ _ _ _ _ _ Ask Name (eq_sym Row) Allowed).
  unfold library_answer. cbn zeta in Serve |- *. rewrite <- Row. cbn [binding_for symbol_name].
  destruct (call_helper rt key u).
  2: { destruct Serve as (why & Stop & Cause). exists why. split; [exact Stop|].
       exact (excused _ _ _ _ _ Cause). }
  destruct Serve as (z & t & Range & Deliver & Effect). exists (Ret (WInt z)),t.
  split; [now rewrite <- Row in Deliver|]. destruct Effect as [->|E].
  2: { exact (conj E (LinkedIR.E_safe_boundary _ _ _ _ _ _ (proj1 E))). }
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canon & _).
  apply EchoScalar.unchanged. exact (EchoScalar.scalar_effect ge site xs m z Canon Result Range).
Qed.
End Service.
