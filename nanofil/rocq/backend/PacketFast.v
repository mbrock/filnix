(** The packet sender can call a named function, fetch its address,
    or call the generic entry in the function object. None of these
    instructions calls the fast entry through a pointer. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Gimso SelectRuntime SelectCrossEdge SelectImport FunctionImage FileCuts ImageViews.
From Backend Require NextChoice DirectManifest PacketDriver PacketManifest BufferedOrigin FastEvent.
From Backend Require Push.
Import ListNotations.
Section Packet.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (Term.name * id).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable i : id.
Variable D : footprint.
Hypothesis Linked : image_linked files locate units relocate.
Variable services : services_at files locate V i.
Variable origin : function_call.
Variable invariant : list (@suspended count * BufferedOrigin.binding) -> id -> id -> footprint -> function_call -> BufferedOrigin.binding -> nat -> machine -> Prop.
(** We rule out the fast call by its opcode. If the packet cursor ever
    admits that instruction, it will need a proof that the callee can
    start with the converted arguments. This lemma supplies no such proof. *)
Lemma no_fast start first log p u j q v rest how :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  PacketDriver.cursor (extra:=nil) raw locate units relocate V providers i D Linked services origin p u ->
  Push.fast (extra:=nil) files locate relocate V L first invariant i p u j q v rest D origin how.
Proof.
  intros (_ & _ & _ & op & suf & args & h & At & Step) Cursor d c receive Fast Facts.
  destruct (PacketDriver.choose raw locate units relocate V providers i D Linked services origin
    p u op suf args h j q v Cursor At Step) as (accept & Request & _).
  assert (NotFast : Ins op suf args <> fast_line).
  { intro Eq. rewrite Eq in Request.
    destruct Request as [Direct|[(dst & pc & n & m & b & Form & _)|[Form _]]];
      [inversion Direct|discriminate|discriminate]. }
  assert (Line : nth_error (code (files i)) p = Some fast_line).
  { clear - Fast. destruct Fast as [src old o prev pc t dst r site b xs ys m F thread child A B w k z Route Ask].
    destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Here & _) & _).
    exact Here. }
  rewrite At in Line. exfalso. apply NotFast. congruence.
Qed.
End Packet.
