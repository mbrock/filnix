(** A fixed caller and an adapter can send the same argument packet.
    Each leaves a suspended frame that records which results it can
    accept when the child returns. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin DirectManifest NextChoice Push.
From Backend Require JointInvariant.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {pointer : JointInvariant.test count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let inv := JointInvariant.inv (extra:=extra) pointer raw locate units relocate V providers start first Linked Services.
Definition Child := forall i D c how log p u j q v rest,
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest i i D c how -> inv rest i i D c how p u ->
  forall site b xs m F thread d r,
  let A := files i in let B := files j in let w := active_world V i D in
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  BufferedOrigin.generic_ask w (program A) (addr A) (table A) c how site b xs m p u F thread d ->
  getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
  child_account files V L first extra j child BufferedOrigin.ordinary ->
  inv ((Suspend i (S p) D c (generic_receives_roots L extra A B w d F child k site xs m),how)::rest)
    j j d child BufferedOrigin.ordinary q v.
End Image.
End PrivateRoots.
