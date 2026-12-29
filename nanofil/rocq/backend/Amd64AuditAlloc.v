(** The allocation checker follows one successful heap
    allocation on each path through a procedure. The helper
    can add mappings for new memory. Every mapping that the
    caller already had must remain available, including
    those for the old [[object]] headers.

    The helper returns the address of the header. The
    compiler adds sixteen to get the start of the payload.
    We give this new [[capability]] its own logical register
    and discard aliases of the old register value. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64Flow Amd64Procedure Amd64NativeHeap Amd64Poll Amd64AuditWorld
  Amd64AuditTransfer Amd64AuditRegisters Amd64AuditCheck Amd64AuditABI.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The caller's view of an expanding heap

    An allocation can make previously unmapped bytes
    accessible. The allocator and every subsequent
    instruction must preserve the return address and
    the caller's protected objects. *)

Definition maps_grow (v t : machine) :=
  forall x, mapped v x = true -> mapped t x = true.

Record extends_intact a w t : Prop := {
  old_mappings : maps_grow (initial w) t;
  old_headers : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    forall x, addr b - 16 <= x < addr b -> bytes t x = bytes (initial w) x;
  old_return : forall x, sp w <= x < sp w + 8 -> bytes t x = bytes (initial w) x;
  old_unwritable : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    write_protected a w b ->
    forall x, addr b <= x < r_end obj -> bytes t x = bytes (initial w) x
}.

Record extends_restored a w target t : Prop := {
  extended_memory : extends_intact a w t;
  extended_target : target = read_at S64 (bytes (initial w)) (sp w);
  extended_stack : get_reg S64 RSP t = wrap S64 (sp w + 8);
  extended_registers : kept_regs (initial w) t (RSP :: caller_saved)
}.

Lemma intact_extends a w t : intact a w t -> extends_intact a w t.
Proof.
  intros [[Map Headers] Return Protected]. constructor; try assumption.
  intros x. now rewrite Map.
Qed.

Lemma fixed_mapping_intact a w t :
  extends_intact a w t -> mapped t = mapped (initial w) -> intact a w t.
Proof.
  intros [_ Headers Return Protected] Map. constructor; [now split|assumption|assumption].
Qed.

Lemma fixed_mapping_restored a w target t :
  extends_restored a w target t -> mapped t = mapped (initial w) -> restored a w target t.
Proof.
  intros [Safe Target Stack Regs] Map. constructor; try assumption.
  now apply fixed_mapping_intact.
Qed.

(** ## The arguments and result of the helper

    Both calls take the thread in [%rdi] and the size in
    [%rsi]. The aligned variant also takes an alignment in
    [%rdx]. The runtime rounds the extent up to a multiple
    of sixteen. A larger alignment can require an extra
    prefix before the two header words. *)

Definition alloc_plain := "filc_allocate".
Definition alloc_aligned := "filc_allocate_with_alignment".
Definition allocation_helpers := [poll_helper;alloc_plain;alloc_aligned].

Definition allocation_arguments a w name v :=
  get_reg S64 RDI v = thread w /\
  sp w - stack_depth a <= get_reg S64 RSP v <= sp w - 8 /\
  get_reg S64 RSP v mod 16 = 0 /\
  (name = alloc_plain \/ (name = alloc_aligned /\
    16 <= get_reg S64 RDX v /\ Validate.alloc_align (get_reg S64 RDX v) = true)).

Record allocation := Allocation {
  allocator : string;
  before_alloc : machine;
  after_alloc : machine
}.

Definition allocation_request e :=
  let v := before_alloc e in
  heap_req (if String.eqb (allocator e) alloc_plain then 8 else get_reg S64 RDX v)
           (get_reg S64 RSI v).
Definition allocation_base e := get_reg S64 RAX (after_alloc e) + 16.
Definition allocation_limit e := allocation_base e + req_extent (allocation_request e).
Definition allocation_start e := allocation_base e - req_align (allocation_request e).
Definition allocation_id w e := new_id (objects w) (allocation_base e).
Definition allocation_region w e := mkRegion (allocation_id w e) (allocation_limit e) Heap Live.

(** The IR allocation primitive expects the unused bytes
    to have already been cleared. Its memory has a total
    byte map even at unallocated addresses. We prepare
    only the new interval and retain all other entries. *)

Definition fresh_byte e x := (allocation_base e <=? x) && (x <? allocation_limit e).
Definition cleared_heap w e :=
  let m := objects w in
  mkMem (fun x => if fresh_byte e x then 0 else m_bytes m x)
    (m_regions m) (fun x => if fresh_byte e x then CNone else m_aux m x) (atomic_address m).
Definition enlarged_heap w e :=
  allocated (cleared_heap w e) (allocation_request e) (allocation_base e).

(** The old register inputs still name the same machine
    words. We use the input index [%rax] for the allocation,
    carrying the new base in a logical copy of the input.
    Only the allocator's result supplies that new word. *)

Definition enlarged_bounds a := CallBounds (stack_depth a) (RAX :: root_registers a).
Definition enlarged_initial w e :=
  let t := after_alloc e in
  mkMachineState
    (fun r => if gpr_eqb r RAX then allocation_base e else regs (initial w) r)
    (flags t) (bytes t) (mapped t) (x87 t) (xmm_bits t).
Definition enlarged_world w e :=
  World (enlarged_initial w e) (enlarged_heap w e)
    (fun b => if oid_eqb b (allocation_id w e) then false else read_only w b)
    (fun r => if gpr_eqb r RAX then Obj (allocation_id w e) else authority w r).

(** ## What the runtime must supply

    A returning allocator must leave the caller's stack
    and all old objects alone. The new region, including
    its prefix, must be disjoint from those objects, the
    stack and the thread record. The result must have a
    readable live header and a mapped, zeroed payload.
    We place no requirements on a call that does not return. *)

Record allocation_result a w e : Prop := {
  alloc_size : get_reg S64 RSI (before_alloc e) <= max_allocation_size;
  alloc_aligned_base : allocation_base e mod req_align (allocation_request e) = 0;
  alloc_address : 0 <= allocation_start e /\ allocation_limit e <= 2 ^ 48;
  alloc_stack : allocation_limit e <= sp w - stack_depth a \/ sp w + 8 <= allocation_start e;
  alloc_thread : allocation_limit e <= thread w \/ thread w + 24 <= allocation_start e;
  alloc_separate : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    allocation_limit e <= addr b - 16 \/ Z.max (addr b) (r_end obj) <= allocation_start e;
  alloc_header : header_at (set_reg S64 RCX (allocation_base e) (after_alloc e))
    (allocation_base e) (allocation_region w e) false;
  alloc_zero : forall x, allocation_base e <= x < allocation_limit e ->
    mapped (after_alloc e) x = true /\ bytes (after_alloc e) x = 0;
  alloc_registers : kept_regs (before_alloc e) (after_alloc e) caller_saved;
  alloc_mapping : maps_grow (before_alloc e) (after_alloc e);
  alloc_keep_stack : forall x, sp w - stack_depth a <= x < sp w + 8 ->
    bytes (after_alloc e) x = bytes (before_alloc e) x;
  alloc_keep_objects : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    forall x, addr b - 16 <= x < Z.max (addr b) (r_end obj) ->
      bytes (after_alloc e) x = bytes (before_alloc e) x
}.

Definition allocation_event a w rt e :=
  intact a w (before_alloc e) /\
  allocation_arguments a w (allocator e) (before_alloc e) /\
  call_helper rt (allocator e) (before_alloc e) = Some (after_alloc e).

Definition allocation_contract a w rt :=
  sp w mod 16 = 8 /\
  forall e, allocation_event a w rt e ->
    allocation_result a w e /\
    poll_contract (enlarged_bounds a) (enlarged_world w e) rt.

(** ## The additional permission

    A new header is readable only. Every payload access
    still needs a successful [[access]] check with the
    requested direction and alignment in the enlarged heap. *)

Definition allocated_access w e p n need alignment :=
  allocation_base e <= p /\ p + n <= allocation_limit e /\
  access_res (enlarged_heap w e) p (Obj (allocation_id w e)) n need alignment = Some ok.

Definition allocated_grant a w p n need alignment :=
  exists e, allocation_result a w e /\ allocated_access w e p n need alignment.

Definition extended_allowed a w p n need :=
  allowed a w p n need \/
  exists e, allocation_result a w e /\
    ((need = Read /\ allocation_base e - 16 <= p /\ p + n <= allocation_base e) \/
     exists al, allocated_access w e p n need al).
