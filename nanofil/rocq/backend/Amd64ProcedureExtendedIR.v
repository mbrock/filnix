(** We run the final IR for both kinds of long double copy.
    The IR and AMD64 agree on the return value or failed check
    and on every byte in the two object windows. The windows
    include a marker just past each ten-byte transfer. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics Run Runtime.
From Nanofil Require Transport Validate.
From Backend Require Import Asm Layout Emit Checks Amd64Word Amd64Memory
  Amd64Machine Amd64Flow Amd64Compiled Amd64Procedure Amd64ProcedureExtended.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The compiler's checks

    The copy checks a read and a write. The function that first
    stores a constant needs only write checks. Both writes use
    the same descriptor when they report a failure. *)

Definition extended_name (reuse : bool) :=
  if reuse then "reuse_extended" else "copy_extended".

Definition extended_kinds (reuse : bool) :=
  if reuse then [mkKind 10 true 8] else [mkKind 10 false 8; mkKind 10 true 8].

Lemma extended_descriptions reuse :
  exists prefix, extended_code reuse =
    prefix ++ flat_map (check_origin (extended_name reuse)) (extended_kinds reuse).
Proof.
  set (suffix := flat_map (check_origin (extended_name reuse)) (extended_kinds reuse)).
  exists (firstn (List.length (extended_code reuse) - List.length suffix) (extended_code reuse)).
  destruct reuse; vm_compute; reflexivity.
Qed.

Definition extended_cap (ro : bool) base :=
  if ro && (base =? 8192) then Ro (global_id base) else Obj (global_id base).

Definition extended_denial reuse ro m t why :=
  let address := get_reg S64 RDI t in
  let lower := get_reg S64 RSI t in
  let matches := fun k =>
    match symbol_address extended_linkage (check_origin_label (extended_name reuse) k) with
    | Some a => a =? get_reg S64 RDX t
    | None => false
    end in
  match find matches (extended_kinds reuse) with
  | Some k =>
      access_res m address (extended_cap ro lower) (ck_size k)
        (if ck_write k then Write else Read) (ck_align k) = Some (RTrap why)
  | None => False
  end.

(** ## The two heaps

    The IR uses a read-only [[capability]] where the machine
    sets the read-only flag in the header. Each argument
    addresses the second word of its own object. *)

Definition extended_memory src_end dst_end :=
  mkMem (extended_data extended_source)
    [mkRegion (global_id 8192) src_end Heap Live; mkRegion (global_id 12288) dst_end Heap Live] (fun _ => CNone).

Definition extended_start ge reuse ro m :=
  let args := [WPtr (mkPtr 8200 (extended_cap ro 8192)); WPtr (mkPtr 12296 (Obj (global_id 12288)))] in
  match find_fn ge (TAtom (extended_name reuse)) with
  | Some (Semantics.Defined f) =>
      option_map (fun fr => (mkConfig fr [] m 1,32768)) (call_frame f args)
  | _ => None
  end.

Definition extended_window a := map (fun i => a + Z.of_nat i) (seq 0 19).

Definition extended_heaps t m :=
  let positions := extended_window 8192 ++ extended_window 12288 in
  map (bytes t) positions = map (m_bytes m) positions /\
  read_bytes 10 (bytes t) 8200 = load_bytes m 8200 10 /\
  read_bytes 10 (bytes t) 12296 = load_bytes m 12296 10.

Definition extended_outcome reuse ro m result t exit :=
  match result, exit with
  | Ret (WInt n), Returned address => extended_return address t n
  | Trap why, AccessFailure => extended_denial reuse ro m t why
  | _, _ => False
  end.

(** We stop once just before the return or the failing check
    to inspect the heap. Running through that last step must
    give the stated outcome. *)
Definition extended_agrees hs reuse ro src_end dst_end prefix result first second :=
  let s := extended_machine extended_source ro src_end dst_end in
  let m := extended_memory src_end dst_end in
  match final_module CMCombined unchecked_extended, run_extended hs reuse s with
  | Some md, Some (exit,t,_) =>
      let ge := mkGenv md [] InterpRuntime.free in
      match extended_start ge reuse ro m with
      | Some start =>
          match Transport.Model.run_steps ge prefix start with
          | inl (last,_) =>
              Validate.valid md = Some true /\ final ge last result /\
              Transport.Model.run_steps ge 7%positive start = inr (Finished result) /\
              extended_heaps s m /\ extended_heaps t (c_mem last) /\
              m_regions (c_mem last) = m_regions m /\
              load_bytes (c_mem last) 8200 10 = first /\
              load_bytes (c_mem last) 12296 10 = second /\
              x87 t = [] /\ extended_outcome reuse ro (c_mem last) result t exit
          | _ => False
          end
      | None => False
      end
  | _, _ => False
  end.

Theorem reused_extended_agrees hs :
  extended_agrees hs true false 8210 12306 6%positive (Ret (WInt 71))
    extended_literal extended_literal.
Proof. vm_compute. repeat split. Qed.

Example reused_extended_readonly_agrees hs :
  extended_agrees hs true true 8210 12306 1%positive (Trap Readonly)
    extended_source extended_target.
Proof. vm_compute. repeat split. Qed.

Example reused_extended_short_agrees hs :
  extended_agrees hs true false 8210 12305 4%positive (Trap OutOfBounds)
    extended_literal extended_target.
Proof. vm_compute. repeat split. Qed.

Example copied_extended_agrees hs :
  extended_agrees hs false false 8210 12306 5%positive (Ret (WInt 37))
    extended_source extended_source.
Proof. vm_compute. repeat split. Qed.

Example copied_extended_short_agrees hs :
  extended_agrees hs false false 8209 12306 1%positive (Trap OutOfBounds)
    extended_source extended_target.
Proof. vm_compute. repeat split. Qed.
