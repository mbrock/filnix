(** A caller passes a wide integer, a cursor slot and a second wide
    integer. The fixed parameter takes only the low half of the first
    integer. The next va_arg must return all bits of the second. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Run ExternalMachine IRNotation.
From Backend Require Import Regs Amd64Compiled BufferedOrigin.
From Backend Require BufferEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition read_tail := ir_fn{ "export" "read_tail"(W %"x", P %"list") -> (RClass L) {
  @"entry": %"cursor" : P = VaArgs #16;
    %"q" : A = (Check 0 8 Write 8) %"list";
    (RawStorePointer 0 (Tmp (TAtom "cursor")) (Tmp (TAtom "q")) Validate.store_effects);
    %"a" : L = VaArg %"list" => ret %"a"
} }.
Definition site := mkCallSite (TAtom "entry") (CResult (TAtom "r") L) (fn_name read_tail)
  [Arg L (Const 4294967303);Arg P (Tmp (TAtom "slot"));Arg L (Const 8589934631)] [] JRetVoid.
Definition slot := WPtr (mkPtr 4096 (Obj (new_id empty_mem 4096))).
Definition sent := [WInt 4294967303;slot;WInt 8589934631].
Definition converted := [WInt 7;slot].
Definition ge := mkGenv [IFunc read_tail] [] (fun _ _ => None).
Fixpoint drive (n : nat) cfg := match n with
  | O => None
  | S k => match Semantics.step ge cfg with
    | Next t => drive k t
    | Fresh _ resume => drive k (resume 8192)
    | Done o => Some o
    | Stuck _ => None end end.
Example converting : Validate.valid [IFunc read_tail] = Some true /\
  (exists os, force_pieces (module_code_allocated [IFunc read_tail]) = Some os) /\
  BufferEntry.check read_tail site = true /\
  indirect_call_conv read_tail (site_result site) (site_args site) sent = Some (Converted converted None) /\
  exists fr, entry_frame (packet converted sent) read_tail sent = Some fr /\
    fr_env fr = [(TAtom "list",slot);(TAtom "x",WInt 7)] /\
    entry_frame ordinary read_tail sent <> Some fr /\
    drive 16 (mkConfig fr [] (allocated empty_mem (heap_req 16 8) 4096) 10) = Some (Ret (WInt 8589934631)).
Proof. split; [vm_compute;reflexivity|]. split; [vm_compute;eexists;reflexivity|].
  do 2 (split; [vm_compute;reflexivity|]). eexists. split; [reflexivity|]. vm_compute. repeat split; discriminate. Qed.
