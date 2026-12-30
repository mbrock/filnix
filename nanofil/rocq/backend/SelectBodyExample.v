(** A pointer needs two registers. What happens if the named arguments
    leave only one register free, or none? These examples check that
    the function can read the rest of the pointer from the stack. *)

From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics Ops IRNotation.
From Nanofil Require Runtime Run.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Compiled Amd64AuditCompiler Gimso SelectRep SelectDriver SelectHomes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition three := ir_fn{ "local" "three"(L %"x", L %"y", L %"z") -> (RClass P) {
  @"entry": %"cursor" : P = VaArgs #24 => ret %"cursor"
} }.
Definition four := ir_fn{ "local" "four"(L %"x", L %"y", L %"z", L %"t") -> (RClass P) {
  @"entry": %"cursor" : P = VaArgs #32 => ret %"cursor"
} }.

From Backend Require SelectBodyEntry SelectFamilies.
Definition installed f := match items [IFunc f] with
  | x :: _ => match final_image f (lowered x) (context x), body_image f (lowered x) (context x) with
    | None, Some _ => SelectBodyEntry.body_ok f (lowered x) (context x) | _,_ => false end
  | _ => false end.

Example split_pair : inputs (private_body three) =
    [LocReg "d"; LocReg "c"; LocReg "r8"; LocReg "r9"; LocStack 0] /\ installed three = true.
Proof. vm_compute. now split. Qed.
Example stack_pair : inputs (private_body four) =
    [LocReg "d"; LocReg "c"; LocReg "r8"; LocReg "r9"; LocStack 0; LocStack 1] /\ installed four = true.
Proof. vm_compute. now split. Qed.

(** Neither function makes a call. Both can return the cursor without
    linking a frame to the collector's list. *)
Example unframed_snapshots : forallb (fun f =>
  forallb (fun x => negb (rc_framed (context x))) (items [IFunc f]) &&
  all_in_family SelectFamilies.family [IFunc f]) [three;four] = true.
Proof. vm_compute. reflexivity. Qed.

(** The callee narrows the address to seven. The original pointer in
    the [[snapshot]] keeps its high bits and its capability. The next
    parameter receives an integer as a pointer and cannot read it. *)
Module Swapped.
Import IRNotation.
Definition receiver := ir_fn{ "local" "receive"(W %"x", P %"p") -> (RClass L) {
  @"start": %"cursor" : P = VaArgs #16; %"a" : A = (Check 0 8 Read 1) %"p";
    %"z" : L = (RawLoad LdL 0) %"a" => ret %"z"
} }.
Definition original := [WPtr (mkPtr 4294967303 (Fn (fn_name receiver))); WInt 128].
Definition old := mkMem (fun _ => 0) [mkRegion (Oid 512 O) 512 Heap Freed]
  (fun p => if p =? 520 then Fn (fn_name receiver) else CNone) (fun _ => None).
Definition copied := snapshot_values original 512 (allocated old (heap_req 16 16) 512).
End Swapped.
Import Swapped.
Example swapped_arguments : validated [IFunc receiver] /\
  aux_at old 520 = Fn (fn_name receiver) /\ aux_at copied 520 = CNone /\
  read_at S64 (m_bytes copied) 512 = 4294967303 /\ aux_at copied 512 = Fn (fn_name receiver) /\
  match indirect_call_conv receiver (CResult (TAtom "r") P)
    [Arg P (Tmp (TAtom "p")); Arg L (Const 128)] original with
  | Some (Converted [WInt x; WPtr p] conversion) =>
      x = 7 /\ ptr_addr p = 128 /\ conversion = Some ([P],[L]) /\
      access_res copied (ptr_addr p) (ptr_cap p) 8 Read 1 = Some (RTrap NullCapability)
  | _ => False end.
Proof. vm_compute. now repeat split. Qed.

(** The first argument loses its high bits when the adapter converts
    it to a 32-bit integer. The second argument has no parameter of
    its own. The callee reads it from the [[snapshot]] after a poll. *)
Module ExtraPointer.
Import IRNotation.
Module Execute := Run.Driver Runtime.InterpRuntime.
Definition send := ir_fn{ "export" "send"(P %"f", P %"p") -> (RClass P) {
  @"start": %"q" : F = CheckFunction %"f";
    rawcall %"r" : P = %"q"(L #4294967303, P %"p") => ret %"r"
} }.
Definition read_extra := ir_fn{ "local" "extra"(W %"x") -> (RClass L) {
  @"start": %"cursor" : P = VaArgs #8 => goto poll "read";
  @"read": %"cell" : A = (Check 0 8 Read 8) %"cursor";
    %"p" : P = (RawLoadPointer 0 load_effects) %"cell";
    %"a" : A = (Check 0 8 Read 8) %"p"; %"z" : L = (RawLoad LdL 0) %"a" => ret %"z"
} }.
Definition program := [IFunc send; IFunc read_extra].
Definition output := Eval vm_compute in match force_pieces (module_code_allocated program) with
  | Some os => os | None => [] end.
Definition address := mkPtr 128 (Fn (fn_name read_extra)).
Definition environment := mkGenv program [(fn_name read_extra,address)] Runtime.InterpRuntime.free.
Definition run (state : life) next :=
  let id := Oid 256 O in
  let limit := match state with Live => 264 | Freed => 256 end in
  let heap := mkMem (fun _ => 0) [mkRegion id limit Heap state] (fun _ => CNone) (fun _ => None) in
  match call_frame send [WPtr address; WPtr (mkPtr 256 (Obj id))] with
  | Some fr => match Execute.run_steps environment 32%positive (mkConfig fr [] (store_bytes heap 256 8 93) (-1),next) with
    | inr (Run.Finished result) => Some result | _ => None end
  | _ => None end.
End ExtraPointer.

Example extra_after_poll : validated ExtraPointer.program /\
  compiles_to_amd64 ExtraPointer.program (output_lines ExtraPointer.output) /\
  ExtraPointer.run Live 512 = Some (Ret (WPtr (mkPtr 93 CNone))) /\
  ExtraPointer.run Freed 512 = Some (Trap OutOfBounds) /\
  ExtraPointer.run Live (2^64) = Some (Trap OutOfMemory).
Proof.
  split; [vm_compute; reflexivity|]. split; [exists ExtraPointer.output|]; vm_compute; now repeat split.
Qed.

(** An empty call never asks the allocator for space. The callee
    receives a null cursor even when no address remains available. *)
Module EmptyPacket.
Import IRNotation.
Definition send := ir_fn{ "export" "send"(P %"f") -> (RClass P) {
  @"start": %"q" : F = CheckFunction %"f"; rawcall %"r" : P = %"q"() => ret %"r"
} }.
Definition cursor := ir_fn{ "local" "cursor"() -> (RClass P) {
  @"start": %"cursor" : P = VaArgs #0 => ret %"cursor"
} }.
Definition program := [IFunc send; IFunc cursor].
Definition address := mkPtr 128 (Fn (fn_name cursor)).
Definition environment := mkGenv program [(fn_name cursor,address)] Runtime.InterpRuntime.free.
End EmptyPacket.

Example no_allocation : validated EmptyPacket.program /\
  match call_frame EmptyPacket.send [WPtr EmptyPacket.address] with
  | Some fr => let heap := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None) in
      ExtraPointer.Execute.run_steps EmptyPacket.environment 32%positive (mkConfig fr [] heap (-1),2^64) =
        inr (Run.Finished (Ret (WPtr (mkPtr 0 CNone))))
  | _ => False end.
Proof. vm_compute. now repeat split. Qed.

(** Can the caller still read its pointer after the callee polls the
    collector? The callee reads 93 through the [[snapshot]]. The caller
    reloads the pointer from its local and adds its address, 256.

    The caller cannot pass the address of the local itself. The
    validator requires a load or store right after the address check. *)
Module LocalPacket.
Import IRNotation.
Definition send := ir_fn{ "export" "send"(P %"p") -> (RClass L) {
  @"start": alloca "cell" 8;
    %"w" : A = (CheckLocal (TAtom "cell") 0 8 Write 8);
    (RawStorePointer 0 (Tmp (TAtom "p")) (Tmp (TAtom "w")) Validate.local_store_effects);
    %"r" : A = (CheckLocal (TAtom "cell") 0 8 Read 8);
    %"q" : P = (RawLoadPointer 0 local_load_effects) %"r";
    call %"x" : L = $"extra"(W #7, P %"q");
    %"again" : A = (CheckLocal (TAtom "cell") 0 8 Read 8);
    %"saved" : P = (RawLoadPointer 0 local_load_effects) %"again";
    %"addr" : L = Ptoi %"saved";
    %"sum" : L = Add %"x", %"addr" => ret %"sum"
} }.
Definition program := [IFunc send; IFunc ExtraPointer.read_extra].
Definition literal := ir_fn{ "export" "literal"() -> (RClass L) {
  @"start": alloca "cell" 8;
    %"r" : A = (CheckLocal (TAtom "cell") 0 8 Read 8);
    call %"x" : L = $"extra"(W #7, P %"r") => ret %"x"
} }.
Definition late := ir_fn{ "export" "late"(P %"p") -> (RClass L) {
  @"start": call %"x" : L = $"extra"(W #7, P %"p"); alloca "cell" 8 => ret %"x"
} }.
End LocalPacket.

Import SelectFamilies LocalPacket.
Example accepted : validated program /\ all_in_family plain_caller_family program = true /\
  all_in_family family program = false.
Proof. vm_compute. easy. Qed.
Example rejected : ~ validated [IFunc literal; IFunc ExtraPointer.read_extra] /\
  validated [IFunc late; IFunc ExtraPointer.read_extra] /\
  all_in_family plain_caller_family [IFunc late; IFunc ExtraPointer.read_extra] = false.
Proof. vm_compute. easy. Qed.
Example saved_pointer :
  let id := Oid 256 O in
  let heap := mkMem (fun _ => 0) [mkRegion id 264 Heap Live] (fun _ => CNone) (fun _ => None) in
  let ge := mkGenv program [] Runtime.InterpRuntime.free in
  match call_frame send [WPtr (mkPtr 256 (Obj id))] with
  | Some fr => ExtraPointer.Execute.run_steps ge 64%positive (mkConfig fr [] (store_bytes heap 256 8 93) (-1),512) =
      inr (Run.Finished (Ret (WInt 349)))
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
