(** A variadic adapter calls a private body while the IR sees only the
    public call. The machine must preserve both return addresses across
    every [[frame]] that the body pushes. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow
  Amd64File Amd64AuditCompiler Amd64ProcedureLoop Located Gimso SelectTerms SelectRep
  SelectRuntime SelectContext SelectDriver SelectRouting ImageOrigin.
From Backend Require SelectRetained SelectInv SelectStack SelectHomes
  SelectVariadicStep PacketRoot PacketBodyCut SelectSnapshotLines.
Import ListNotations.
Local Open Scope Z_scope.

(** The public label decides whether the body returns directly or through
    an adapter. A nested call cannot change the choice for its caller. *)
Inductive kind (o : function_call) :=
  | Fixed : PacketRoot.adapter o = false -> kind o
  | Adapter : function_call -> PacketRoot.adapter o = true -> kind o.
Arguments Fixed {o} _.
Arguments Adapter {o} _ _.

(** The machine builds the bottom frame from this call. The IR always
    starts at the public call, even when the machine uses a private one. *)
Definition machine_root {o} (z : kind o) := match z with
  | Fixed _ => o
  | Adapter inner _ => inner end.

(** A private body cannot use the fixed constructor, even if the two
    calls happen to name the same function. *)
Lemma adapter_only o (z : kind o) : PacketRoot.adapter o = true ->
  exists inner test, z = Adapter inner test.
Proof. destruct z; [congruence|intros; eauto]. Qed.

Section Body.
Context (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a).

(** The public call determines which helper sites the machine reaches.
    [ImageOrigin.lender] gives [borrows] the physical call for an adapter
    because the argument buffer supplies no incoming stack slots. For a
    fixed entry the public call itself supplies those slots. The lemma
    [ImageOrigin.lender_loan] identifies the loan in both cases. *)
Definition support o := SelectRuntime.sites_for_by (service_prefix mode w o)
  (match mode with FileRun _ _ => fun x => line_at a x = None
   | ImageRun _ _ away _ _ _ => away end) w md (ImageOrigin.lender o) a.

(** The public call determines the private arguments and the adapter's
    return sequence. A fixed function makes no second call. *)
Definition anchor o inner v := if PacketRoot.adapter o then
  let s := call_machine o in let f := call_function o in let u := call_machine inner in
  let xs := call_arguments o in let m := call_memory o in
  (** The public function's plan selects the private symbol. *)
  exists pl b pc, Abi.lower_function (Abi.module_symbols md) f = Some pl /\
    (** An empty public packet needs no allocation. *)
    (xs = [] -> b = 0) /\
    (** A nonempty packet needs a fresh, addressable copy in the public entry memory. *)
    (xs <> [] -> fresh m (SelectVariadicStep.packet_request xs) b /\
      b + req_extent (SelectVariadicStep.packet_request xs) <= 2^48) /\
    (** The private call takes the public prefix and a hidden pointer into the promoted memory. *)
    inner = mkFunctionCall (impl_symbol (pl_sig pl) (name_text (fn_name f))) (SelectHomes.private_body f)
      (firstn (List.length (fn_params f)) xs ++ [SelectVariadicStep.hidden m xs b])
      (SelectVariadicStep.promoted m xs b) u /\
    (** The private return word points to the public adapter's restore sequence. *)
    PacketBodyCut.resume_at a o u pc /\
    (** The machine must decode that word as the same resume instruction. *)
    line_at a (address_of a pc) = Some pc /\
    (** The adapter must finish restoring the public caller without stopping at another body cut. *)
    (forall res, Abi.adapter_return (fn_ret f) = Some res -> forall j,
      (pc <= j < pc + List.length (SelectSnapshotLines.finish (call_label o) res (PacketRoot.drop f)))%nat ->
      cuts os md j = false) /\
    (** The private stack arguments fit below the public stack pointer. *)
    SelectStack.borrowed o inner /\
    (** The private entry preserves the mapping of the public loan. *)
    ImageOrigin.backed o u /\
    (** The collector can still follow the public links at private entry. *)
    SelectRetained.surviving s u /\
    (** The private entry preserves the public runtime metadata. *)
    metadata_kept w s u /\
    (** The private entry connects the caller chain to the public machine for later pops. *)
    SelectInv.callers_linked w s u u /\
    (** The current machine preserves the private return word, saved registers and public return word. *)
    (forall x, stack u <= x < stack s+8 -> bytes v x = bytes u x)
  else inner = o.

End Body.
Print Assumptions adapter_only.
