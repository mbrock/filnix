(** The processor and the IR describe the same call in different ways.
    Selection relates their arguments, memory accesses and outcomes. *)

From Stdlib Require Import List String ZArith.
From Backend Require Import Asm Layout Amd64Machine Amd64Procedure.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Located LocatedAllocation.

(** ## What an access needs

    The IR performs a [[raw-access|raw access]] through a pointer or
    a [[proof]] that the instruction names as an operand. A machine
    operand in an object's payload is justified when one of those
    operands carries a capability that permits the bytes. *)

(** A data getter reads two words that the file reserves in its BSS.
    The symbol prefix alone proves nothing. The assembly must reserve
    the pair, and the linker must resolve the word that the getter reads. *)
Definition getter_read (rt : Amd64Flow.linkage) (code : list line) (p n : Z) (need : rights) :=
  need = Read /\ n = 8%Z /\ exists (name : string) (d : Z) before after,
    let gp := (".LpizlonatedGP_" ++ name)%string in
    (d = 0%Z \/ d = 8%Z) /\ linked_word rt gp d = Some p /\
    code = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
      Label (LSym gp) :: Dir (DZero (LInt 16)) :: after)%list.

(** Even at a linked cache word, the getter has no permission to write. *)
Example cache_write_denied rt code p : ~ getter_read rt code p 8 Write.
Proof. intros [Bad _]. discriminate. Qed.

Definition access_through (e : env) (m : mem) (uses : list name)
    (p n : Z) (need : rights) : Prop :=
  exists q a c, In q uses /\ lookup q e = Some (WPtr (mkPtr a c)) /\
    access_res m p c n need 1 = Some (RVal tt).

(** Allocation preserves the pointer that justified the access because
    the next instruction reads it. The proof needs no agreement about
    temporaries that the instruction ignores. *)
Lemma access_matches lo c l p n need : matches lo c l ->
  access_through (view (lo_place lo (lf_fn (lc_frame l))) (lf_store (lc_frame l)))
    (lc_mem l) (next_uses (lf_at (lc_frame l))) p n need ->
  access_through (fr_env (c_frame c)) (c_mem c) (next_uses (fr_at (c_frame c))) p n need.
Proof.
  intros ((_ & _ & _ & Point) & _ & Mem & _ & Reads) (q & a & cap & Used & Value & Allowed).
  exists q, a, cap. rewrite Mem, Point.
  split; [exact Used|]. split; [|exact Allowed].
  rewrite <- (Reads _ q (loses_same _ _) Used). exact Value.
Qed.

(** A return must match an IR return. A failed [[check]] must match a trap. *)
Definition same_exit (why : procedure_exit) (o : outcome) : Prop :=
  match why, o with
  | Returned _, (Ret _ | Rets _ | RetVoid | RetData _) => True
  | AccessFailure, Trap _ => True
  | _, _ => False
  end.

(** A call has two descriptions of one moment. The IR sees a function,
    its arguments and the memory. The processor sees the label it
    jumps to and the contents of its registers and memory. *)
Record function_call : Type := mkFunctionCall {
  call_label : string;
  call_function : func;
  call_arguments : list word;
  call_memory : mem;
  call_machine : machine
}.

(** A memory access is a range of bytes and what the instruction does
    to them. *)
Record memory_access : Type := mkMemoryAccess {
  access_address : Z;
  access_size : Z;
  access_rights : rights
}.

(** How can the processor check a pointer after the collector has
    reclaimed its object? The collector can redirect the pointer to
    [filc_free_singleton]. The guard may read the upper bound and flags
    in that header, but it may never write either field. *)
Definition singleton_read (rt : Amd64Flow.linkage) (access : memory_access) :=
  access_rights access = Read /\ (0 < access_size access)%Z /\ exists base,
    Amd64Flow.symbol_address rt "filc_free_singleton"%string = Some base /\
    (base <= access_address access /\ access_address access + access_size access <= base + 16)%Z.

(** Before the processor stores a pointer, it may check whether the
    collector is marking. The comparison reads exactly four bytes at
    the address that the linker gives the flag. *)
Definition marking_read (rt : Amd64Flow.linkage) (access : memory_access) :=
  access_rights access = Read /\ access_size access = 4%Z /\
  Amd64Flow.symbol_address rt "filc_current_marking_state"%string = Some (access_address access).

(** A data access checks the upper bound. A call reads the flags and
    signature to choose between the fast and generic entry addresses. *)
Definition function_object_read (rt : Amd64Flow.linkage) (access : memory_access) :=
  access_rights access = Read /\ access_size access = 8%Z /\ exists n h,
    Amd64Flow.symbol_address rt (function_object_symbol (name_text n)) = Some h /\
    (access_address access = h \/ access_address access = (h+8)%Z \/
     access_address access = (h+16)%Z \/ access_address access = (h+32)%Z \/ access_address access = (h+24)%Z).

Local Definition one_function := Amd64Flow.mkLinkage
  (fun s => if String.eqb s "pizlonatedFO_f" then Some 4080%Z else None)
  (fun _ _ => None) Amd64Flow.no_stops.

Example bound_read_allowed : function_object_read one_function (mkMemoryAccess 4080 8 Read).
Proof. split; [reflexivity|]. split; [reflexivity|]. exists (TAtom "f"%string),4080%Z. split; [reflexivity|now left]. Qed.

Example function_write_denied rt p z : ~ function_object_read rt (mkMemoryAccess p z Write).
Proof. intros [Bad _]. discriminate. Qed.

Example fast_entry_allowed : function_object_read one_function (mkMemoryAccess 4096 8 Read).
Proof. split; [reflexivity|]. split; [reflexivity|]. exists (TAtom "f"%string),4080%Z. split; [reflexivity|right; right; now left]. Qed.

Example generic_entry_allowed : function_object_read one_function (mkMemoryAccess 4104 8 Read).
Proof. split; [reflexivity|]. split; [reflexivity|]. exists (TAtom "f"%string),4080%Z. split; [reflexivity|now do 4 right]. Qed.

Example unaligned_entry_denied : ~ function_object_read one_function (mkMemoryAccess 4105 8 Read).
Proof.
  intros (_ & _ & n & h & Link & Off). unfold one_function in Link. cbn [Amd64Flow.symbol_address] in Link.
  destruct (String.eqb (function_object_symbol (name_text n)) "pizlonatedFO_f") in Link; [|discriminate].
  injection Link as <-. destruct Off as [Bad|[Bad|[Bad|[Bad|Bad]]]]; discriminate.
Qed.

Example marking_write_denied rt p : ~ marking_read rt (mkMemoryAccess p 4 Write).
Proof. intros [Bad _]. discriminate. Qed.

Example marking_word_denied rt p : ~ marking_read rt (mkMemoryAccess p 8 Read).
Proof. intros [_ [Bad _]]. discriminate. Qed.
