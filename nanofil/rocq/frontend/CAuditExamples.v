(** We start with the characters a C programmer can
    write in a file. The function reads two adjacent
    words. Nanofil checks both bounds on the first load
    and only the lower bound on the second.

    The proof follows the tokens through the optimizer.
    The second example puts a pointer on the caller's
    stack. The basic contract cannot justify that load. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Amd64StaticUsesReport
  Amd64AuditCompiler Amd64AuditContracts Amd64AuditContractReport
  Amd64AuditContractSafety Amd64AuditWriteContract.
From Opt Require Import Opt.
From Frontend Require Import CLowerState CAudit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition optimize_c attrs := Some (OptO1Full (InlWide attrs) SimpFull).

Definition audit_text allow text :=
  audit_chars default_lower_opts optimize_c 8 CMCombined allow false
    "sample.c" (list_ascii_of_string text).

Definition adjacent :=
  "long read_back(const long *p) { (void)p[1]; return p[0]; }".

Definition checked_sites result :=
  match result with
  | Audited md _ cs =>
      Some (cs,map (fun '(_,_,_,kind,pc,_) => (kind,pc)) (proof_map md))
  | _ => None
  end.

Example adjacent_bounds :
  checked_sites (audit_text false adjacent) =
    Some ([Some RegisterInputs],[("check",14);("lower",26)]).
Proof. vm_compute. reflexivity. Qed.

Lemma checked_source_safe allow text contracts rows :
  checked_sites (audit_text allow text) = Some (contracts,rows) ->
  exists md outputs, audit_text allow text = Audited md outputs contracts /\
    contract_guarantee md outputs contracts.
Proof.
  intro Sites.
  destruct (audit_text allow text) as [| | | |md outputs cs] eqn:Compiled;
    try discriminate Sites.
  cbn [checked_sites] in Sites.
  injection Sites as Choice _. subst cs. exists md,outputs.
  split; [reflexivity|]. unfold audit_text in Compiled.
  exact (proj2 (proj2 (proj2 (audited_source _ _ _ _ _ _ _ _ _ _ _ Compiled)))).
Qed.

Theorem adjacent_safe :
  exists md outputs,
    audit_text false adjacent = Audited md outputs [Some RegisterInputs] /\
    contract_guarantee md outputs [Some RegisterInputs].
Proof. exact (checked_source_safe _ _ _ _ adjacent_bounds). Qed.

Definition stack_word :=
  "long stack_word(long a,long b,long c,long d,long *p) { *p = 305419896; return *p; }".

Example fifth_argument :
  audit_text false stack_word = NeedsContract 0 StackInputs /\
  checked_sites (audit_text true stack_word) =
    Some ([Some StackInputs],[("check",19);("reused",33)]).
Proof. vm_compute. now split. Qed.

(** The first load reads the pointer at p. The
    second load needs the capability that the first
    one obtained from shadow memory. The ordinary
    contract does not grant that second access. *)
Definition follow :=
  "long follow(long **p) { return **p; }".

Example two_objects :
  audit_text false follow = NeedsContract 0 FollowInputs /\
  checked_sites (audit_text true follow) =
    Some ([Some FollowInputs],[("check",14);("check",46)]).
Proof. vm_compute. now split. Qed.

(** A pointer assignment loads its array from the
    header. The store contract supplies that array
    and the collector's marking flag. Without this
    contract the compiler withholds the assembly. *)
Definition store_text (clear : bool) :=
  if clear then "void clear(long **p) { *p = 0; }"
  else "void put(long **p, long *q) { *p = q; }".

Example pointer_store_contract clear :
  audit_text false (store_text clear) = NeedsContract 0 StoreInputs /\
  checked_sites (audit_text true (store_text clear)) =
    Some ([Some StoreInputs],[("check",if clear then 21 else 24)]).
Proof. destruct clear; vm_compute; now split. Qed.

Theorem pointer_store_safe clear :
  exists md outputs,
    audit_text true (store_text clear) = Audited md outputs [Some StoreInputs] /\
    contract_guarantee md outputs [Some StoreInputs].
Proof. exact (checked_source_safe _ _ _ _ (proj2 (pointer_store_contract clear))). Qed.

(** For either source file we recover both destinations
    of each indexed store and the pointer arguments that
    supplied its capability words. *)
Theorem pointer_store_pairs clear :
  exists md outputs,
    audit_text true (store_text clear) = Audited md outputs [Some StoreInputs] /\
    indexed_write_contracts md outputs [Some StoreInputs].
Proof.
  destruct (pointer_store_safe clear) as (md & outputs & Accepted & _).
  exists md,outputs. split; [exact Accepted|].
  exact (audited_indexed_writes _ _ _ _ _ _ _ _ _ _ _ Accepted).
Qed.

(** Taking the address of an array element for the overflow
    builtin leaves a real local store and load after optimization.
    The local contract also covers the failure calls. *)
Definition local_text :=
  "int local(int x) { int r[2]; int n = 0; __builtin_add_overflow(x, 3, &r[n++]); return r[n-1]; }".

Example checked_local :
  audit_text false local_text = NeedsContract 0 LocalInputs /\
  checked_sites (audit_text true local_text) =
    Some ([Some LocalInputs],[("local",30);("local",50)]).
Proof. vm_compute. now split. Qed.

Theorem local_array_safe :
  exists md outputs,
    audit_text true local_text = Audited md outputs [Some LocalInputs] /\
    contract_guarantee md outputs [Some LocalInputs].
Proof. exact (checked_source_safe _ _ _ _ (proj2 checked_local)). Qed.

(** The assembler would see a symbol version directive
    after the last function. The audited compiler refuses
    that extra text even when the function passes. *)

Definition versioned :=
  "long identity(long x) { return x; } __asm__("".symver identity, old_identity@VERS_1"");".

Example no_extra_lines : audit_text true versioned = FileAssembly.
Proof. vm_compute. reflexivity. Qed.
