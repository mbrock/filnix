(** A direct call saves the address of the next instruction on the
    machine stack. When the callee returns, we read that word back
    from memory. A separate stack of trusted return targets would hide
    a compiler bug that overwrote a return address.

    This model follows direct calls to fast entries. Indirect calls
    need a checked read of the target and a way to resolve its address.
    Generic entries also need the argument buffer convention. Global
    getters need a contract for the linked data they read. *)

From Stdlib Require Import List String ZArith Bool.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64Asm Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect Amd64AuditDecodeProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The linker supplies distinct word addresses for the lines in this
    file. We use the same convention as [label_pc]: a symbol names the
    line after its label. The inverse also rules out spurious reentry
    on a return to the external caller. *)
Record addresses (rt : linkage) (code : list line) := {
  address_of : nat -> Z;
  line_at : Z -> option nat;
  address_word : forall pc, (pc < List.length code)%nat ->
    0 <= address_of pc < size_modulus S64;
  resolve : forall a pc, line_at a = Some pc <->
    (pc < List.length code)%nat /\ address_of pc = a;
  linked : forall name pc, label_pc code name = Some pc ->
    symbol_address rt name = Some (address_of pc)
}.
Arguments address_of {_ _} _ _.
Arguments line_at {_ _} _ _.

Inductive file_exit := Procedure (why : procedure_exit) | InvalidOpcode | DivisionFault.
Inductive action := Go (pc : nat) | Halt (why : file_exit).

(** Only calls through the procedure linkage table have helper rules
    in [procedure_step]. An unresolved plain symbol uses those rules too. *)
Definition helper_form l :=
  match l with
  | Ins "call" None [OSym (ELit (LSym name))] => ins0 "call" [plt name]
  | _ => l
  end.

Definition local_call code l :=
  match helper_form l with
  | Ins "call" None [OPlt (LSym name)] => label_pc code name
  | _ => None
  end.

Definition is_ret l := match l with Ins "ret" None [] => true | _ => false end.

Definition advance_file code pc (r : option (procedure_action * machine)) :=
  match r with
  | Some (Continue dst,v) => option_map (fun next => (Go next,v)) (next_pc code pc dst)
  | Some (Stop why,v) => Some (Halt (Procedure why),v)
  | None => None
  end.

(** The procedure runner reports no successor for both a processor
    exception and an unsupported instruction. Only an explicit trap or
    a divide error in the arithmetic model justifies a processor halt. *)
Definition processor_fault h l s : option (action * machine) :=
  match audit_decode l with
  | Some Trap => Some (Halt InvalidOpcode,s)
  | Some (Ordinary i) =>
      match step h i s with
      | Fault DivideError => Some (Halt DivisionFault,s)
      | _ => None
      end
  | _ => None
  end.

(** The procedure audit recognizes only the frame layouts it checks.
    The file runner must also follow the registers that the allocator
    saves across calls. We decode their widths before execution. *)
Inductive extra_opcode := PopReg (dst : gpr) | PushReg (src : gpr).

Definition extra_decode l :=
  match l with
  | Ins "pop" (Some "q") [OReg dst] => option_map PopReg (sized_register S64 (OReg dst))
  | Ins "push" (Some "q") [OReg src] =>
      if String.eqb src "rbp" then None else option_map PushReg (sized_register S64 (OReg src))
  | _ => None
  end.

Section File.
Context {rt : linkage} {code : list line} (addrs : addresses rt code).

(** The inverse makes the return address unambiguous. *)
Lemma address_injective i j : (i < List.length code)%nat -> (j < List.length code)%nat ->
  address_of addrs i = address_of addrs j -> i = j.
Proof.
  intros I J E.
  assert (A : line_at addrs (address_of addrs j) = Some i) by (apply resolve; now split).
  assert (B : line_at addrs (address_of addrs j) = Some j) by (apply resolve; now split).
  congruence.
Qed.

(** A pop increments the stack pointer before assigning the destination.
    When the destination is the stack pointer itself, the saved word wins. *)
Definition extra_step pc op s : option (action * machine) :=
  match op with
  | PopReg dst =>
      let sp := get_reg S64 RSP s in
      if accessible S64 sp s then
        let saved := read_at S64 (bytes s) sp in
        Some (Go (S pc), set_reg S64 dst saved (set_reg S64 RSP (sp + 8) s))
      else None
  | PushReg src =>
      let sp := wrap S64 (get_reg S64 RSP s - 8) in
      if accessible S64 sp s then
        let saved := write_at S64 (bytes s) sp (get_reg S64 src s) in
        Some (Go (S pc), set_reg S64 RSP sp (set_bytes saved s))
      else None
  end.

Definition file_step (h : havoc) pc l s : option (action * machine) :=
  match local_call code l with
  | Some dst =>
      let sp := wrap S64 (get_reg S64 RSP s - 8) in
      if Nat.ltb (S pc) (List.length code) && accessible S64 sp s then
        let saved := write_at S64 (bytes s) sp (address_of addrs (S pc)) in
        Some (Go dst, set_reg S64 RSP sp (set_bytes saved s))
      else None
  | None => match extra_decode l with
    | Some op => extra_step pc op s
    | None =>
      let r := procedure_step rt h (helper_form l) s in
      if is_ret l then
        match r with
        | Some (Stop (Returned a),v) =>
            match line_at addrs a with
            | Some next => Some (Go next,v)
            | None => Some (Halt (Procedure (Returned a)),v)
            end
        | _ => None
        end
      else match r with
           | Some _ => advance_file code pc r
           | None => processor_fault h l s
           end
    end
  end.

(** For every line already handled by the procedure model, except
    local calls and returns, we can reuse its instruction proof. *)
Lemma ordinary_step h pc l s : local_call code l = None -> is_ret l = false ->
  extra_decode l = None ->
  (procedure_step rt h (helper_form l) s = None -> processor_fault h l s = None) ->
  file_step h pc l s = advance_file code pc (procedure_step rt h (helper_form l) s).
Proof.
  intros Call Ret Extra NoFault. unfold file_step. rewrite Call, Extra, Ret.
  destruct (procedure_step rt h (helper_form l) s); [reflexivity|now apply NoFault].
Qed.

Example invalid_opcode h pc s : file_step h pc (ins0 "ud2" []) s = Some (Halt InvalidOpcode,s).
Proof. reflexivity. Qed.

Example divide_zero h pc s : get_reg S64 RCX s = 0 ->
  file_step h pc (ins "div" "q" [reg "rcx"]) s = Some (Halt DivisionFault,s).
Proof.
  intro Zero. unfold file_step, ins. cbn [local_call helper_form is_ret extra_decode].
  rewrite (audit_decode_sound rt h (Ins "div" (Some "q") [reg "rcx"])
    (Ordinary (IDivide false S64 RCX)) s eq_refl).
  unfold processor_fault.
  change (audit_decode (Ins "div" (Some "q") [reg "rcx"])) with (Some (Ordinary (IDivide false S64 RCX))).
  cbn [audit_step step]. rewrite Zero. reflexivity.
Qed.

(** Labels take no time. A transfer between functions spends exactly
    one tick, just as a branch within a function does. *)
Inductive arrives (hs : nat -> nat -> havoc) entry s : nat -> nat -> machine -> Prop :=
| at_entry pc : label_pc code entry = Some pc -> arrives hs entry s O pc s
| at_label n pc u name : arrives hs entry s n pc u ->
    nth_error code pc = Some (Label (LSym name)) -> arrives hs entry s n (S pc) u
| at_next n pc u op suffix args v next : arrives hs entry s n pc u ->
    nth_error code pc = Some (Ins op suffix args) ->
    file_step (hs n pc) pc (Ins op suffix args) u = Some (Go next,v) ->
    arrives hs entry s (S n) next v.
End File.

(** We keep the procedure decoder for ordinary lines. A direct call
    has its own opcode because it pushes a return address rather than
    the frame pointer. We audit that push even on an unmapped stack. *)
Inductive file_opcode := Basic (o : opcode) | Direct (dst : nat) | Extra (op : extra_opcode).

Definition file_decode code l :=
  match local_call code l with
  | Some dst => Some (Direct dst)
  | None => match extra_decode l with
            | Some op => Some (Extra op)
            | None => option_map Basic (audit_decode (helper_form l))
            end
  end.

Lemma extra_decoded {rt code} (addrs : addresses rt code) h pc l op s :
  file_decode code l = Some (Extra op) -> file_step addrs h pc l s = extra_step pc op s.
Proof.
  unfold file_decode, file_step. destruct (local_call code l); [discriminate|].
  destruct (extra_decode l).
  - intro E. injection E as E. now subst.
  - destruct (audit_decode (helper_form l)); discriminate.
Qed.

(** The two indexed moves transfer a full word. In particular, an
    access to the [[aux]] array needs permission for all eight bytes
    at the indexed address, even if the base alone is in bounds. *)
Definition attempted o u :=
  match o with
  | Extra (PopReg _) => Some (get_reg S64 RSP u, 8, Syntax.Read)
  | Direct _ | Extra (PushReg _) => Some (wrap S64 (get_reg S64 RSP u - 8), 8, Syntax.Write)
  | Basic op =>
      match touches op with
      | Operand addr n need => Some (effective_address addr u, n, need)
      | IndexedRead addr index => Some (indexed_target addr index u, 8, Syntax.Read)
      | IndexedWrite addr index => Some (indexed_target addr index u, 8, Syntax.Write)
      | Registers | Helper _ => None
      end
  end.

(** An instruction can read a call target and then write a return
    address. The caller must justify each range separately, using the
    same linker that supplies the addresses for execution. *)
Definition file_attempted {rt code} (addrs : addresses rt code) o u p n need : Prop :=
  attempted o u = Some (p,n,need).

Lemma file_attempted_basic {rt code} (addrs : addresses rt code) op u p n need :
  file_attempted addrs (Basic op) u p n need <-> attempted (Basic op) u = Some (p,n,need).
Proof. reflexivity. Qed.

Lemma file_attempted_direct {rt code} (addrs : addresses rt code) dst u p n need :
  file_attempted addrs (Direct dst) u p n need <-> attempted (Direct dst) u = Some (p,n,need).
Proof. reflexivity. Qed.

Lemma call_access code l dst u : local_call code l = Some dst ->
  option_map (fun o => attempted o u) (file_decode code l) =
    Some (Some (wrap S64 (get_reg S64 RSP u - 8), 8, Syntax.Write)).
Proof. intro E. unfold file_decode. now rewrite E. Qed.

Lemma return_access code u : option_map (fun o => attempted o u) (file_decode code (ins0 "ret" [])) =
  Some (Some (get_reg S64 RSP u, 8, Syntax.Read)).
Proof.
  change (Some (Some (wrap S64 (get_reg S64 RSP u + 0), 8, Syntax.Read)) =
    Some (Some (get_reg S64 RSP u, 8, Syntax.Read))).
  rewrite Z.add_0_r, wrap_small by apply get_reg_range. reflexivity.
Qed.

Lemma pop_progress {rt code} (addrs : addresses rt code) h pc l dst s :
  file_decode code l = Some (Extra (PopReg dst)) ->
  accessible S64 (get_reg S64 RSP s) s = true ->
  exists v, file_step addrs h pc l s = Some (Go (S pc),v) /\ bytes v = bytes s.
Proof.
  intros D M. rewrite (extra_decoded addrs h pc l _ s D). cbn [extra_step].
  rewrite M. eexists. split; reflexivity.
Qed.

Lemma push_progress {rt code} (addrs : addresses rt code) h pc l src s :
  file_decode code l = Some (Extra (PushReg src)) ->
  let sp := wrap S64 (get_reg S64 RSP s - 8) in
  accessible S64 sp s = true ->
  exists v, file_step addrs h pc l s = Some (Go (S pc),v) /\
    forall q, q < sp \/ sp + 8 <= q -> bytes v q = bytes s q.
Proof.
  intros D sp M. rewrite (extra_decoded addrs h pc l _ s D). cbn [extra_step].
  fold sp. rewrite M. eexists. split; [reflexivity|].
  intros q Outside. apply write_bytes_outside. exact Outside.
Qed.
