(** A direct call saves the address of the next instruction on the
    machine stack. When the callee returns, we read that word back
    from memory. A separate stack of trusted return targets would hide
    a compiler bug that overwrote a return address.

    An indirect call reads its target before it pushes the return
    address. If the target lies outside the file, the linker must
    identify a runtime helper whose contract covers the call. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Backend Require Amd64AuditEffectProof.
From Nanofil Require Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64Asm Amd64Xmm Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect Amd64AuditDecodeProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The assembler can give several labels the same address. A jump by
    name still finds its own label, but an indirect call has only a word.
    We collect the names that the listing exports or uses as addresses. *)
Fixpoint expr_names (e : expr) : list string :=
  match e with
  | ELit (LSym s) => [s]
  | ELit (LInt _) => []
  | EAdd a b => expr_names a ++ expr_names b
  end.

Definition lit_names (a : lit) : list string :=
  match a with LSym s => [s] | LInt _ => [] end.

Definition taken (l : line) : list string :=
  match l with
  | Dir (DGlobl a) => lit_names a
  | Dir (DType a (LSym "function")) => lit_names a
  | Dir (DQuad e) => expr_names e
  | Dir (DLong a) | Dir (DInt a) | Dir (DShort a) => lit_names a
  | Dir (DByte a rest) => flat_map lit_names (a :: rest)
  | Ins "lea" _ args => flat_map (fun o => match o with ORip e => expr_names e | _ => [] end) args
  | _ => []
  end.

Definition entry_label (code : list line) (name : string) : bool :=
  existsb (String.eqb name) (flat_map taken code).

Lemma entry_in code name l : In l code -> In name (taken l) -> entry_label code name = true.
Proof.
  intros Line Name. apply existsb_exists. exists name. split; [|apply String.eqb_refl].
  apply in_flat_map. now exists l.
Qed.

(** The machine can start at any label immediately before the instruction.
    It skips only symbolic labels, just as [arrives] does. *)
Definition skips (code : list line) (q pc : nat) := (q <= pc)%nat /\
  forall k, (q <= k < pc)%nat -> exists n, nth_error code k = Some (Label (LSym n)).

Definition executes (code : list line) pc :=
  exists op suf args, nth_error code pc = Some (Ins op suf args).

(** A layout assigns machine addresses to lines and chooses where the
    processor resumes when it reads an address. Several labels may share
    the address of one instruction.

    If a call immediately precedes an entry label with no bytes between
    them, the return must land on the label and the entry must land after
    it. No assembled layout can choose both lines for the same word, so
    the safety theorem says nothing about that binary. An example with
    distinct line addresses does not establish that a real layout exists.
    A witness for the binary must also prove [assembled].

    The record does not say that the addresses are the assembler's.
    A claim about a binary needs a layout that satisfies [assembled],
    gives each instruction line its address in the binary, and gives
    the line after each call the address that the call pushes. *)
Record addresses (rt : linkage) (code : list line) := {
  address_of : nat -> Z;
  line_at : Z -> option nat;
  address_word : forall pc, (pc < List.length code)%nat ->
    0 <= address_of pc < size_modulus S64;
  (** Every successful lookup names a line in this file at the requested address. *)
  located : forall a pc, line_at a = Some pc ->
    (pc < List.length code)%nat /\ address_of pc = a;
  (** Every line has a destination, and only labels can separate it from the instruction it names. *)
  covers : forall pc, (pc < List.length code)%nat ->
    exists q, line_at (address_of pc) = Some q /\ (executes code pc -> skips code q pc);
  (** A return resumes at the line immediately after the call. *)
  returns_to : forall pc suf args, nth_error code pc = Some (Ins "call" suf args) ->
    (S pc < List.length code)%nat -> line_at (address_of (S pc)) = Some (S pc);
  (** An indirect call to an entry resumes on the line after its label. *)
  enters_at : forall name pc, label_pc code name = Some pc -> (pc < List.length code)%nat ->
    entry_label code name = true -> line_at (address_of pc) = Some pc;
  (** The machine selects one helper at each outside address. Two
      imports can share it if both promise the same returns and stops. *)
  external_at : Z -> option string;
  (** The key names the entry in the model's link map. A library may
      call the entry for memset by its private name __GI_memset. *)
  external_linked : forall a name, external_at a = Some name ->
    symbol_address rt name = Some a /\ label_pc code name = None;
  (** We assume that every label of this file is the definition that the
      static linker and the loader chose for its name. This matters for
      the getters and entries that the file marks global or weak, and
      for its hidden weak call thunks. Two ordinary links break the
      assumption, and the theorems say nothing about them. Another
      object can replace a weak getter with a strong definition or an
      earlier weak one. A function defined in the same static link with
      the call's signature exports its entry under the thunk's name, so
      the linker binds this file's direct call to that entry and never
      runs this file's thunk. A name defined with `.set` has no label,
      so this field says nothing about it. *)
  linked : forall name pc, label_pc code name = Some pc ->
    symbol_address rt name = Some (address_of pc)
}.
Arguments address_of {_ _} _ _.
Arguments line_at {_ _} _ _.
Arguments external_at {_ _} _ _.

(** The assembler gives each label the address of the next line. *)
Definition assembled {rt code} (a : addresses rt code) :=
  forall k n, nth_error code k = Some (Label n) -> address_of a k = address_of a (S k).

(** Looking up the address of any line in an exact layout returns that same line. *)
Definition exact {rt code} (a : addresses rt code) :=
  forall pc, (pc < List.length code)%nat -> line_at a (address_of a pc) = Some pc.

Lemma resolve {rt code} (a : addresses rt code) : exact a -> forall x pc,
  line_at a x = Some pc <-> (pc < List.length code)%nat /\ address_of a pc = x.
Proof. intros Inv x pc. split; [apply located|intros [Bound <-]; now apply Inv]. Qed.

(** The examples build a layout from a full inverse, so every line has
    an address of its own. No assembled file with a label before its
    last line has such a layout ([exact_not_assembled]). These examples
    show that the premises of a theorem can hold together. They do not
    show that the theorem applies to a binary. *)
Definition exact_addresses rt code address_of line_at
    (Word : forall pc, (pc < List.length code)%nat -> 0 <= address_of pc < size_modulus S64)
    (Resolve : forall a pc, line_at a = Some pc <-> (pc < List.length code)%nat /\ address_of pc = a)
    (external_at : Z -> option string)
    (External : forall a name, external_at a = Some name ->
      symbol_address rt name = Some a /\ label_pc code name = None)
    (Linked : forall name pc, label_pc code name = Some pc ->
      symbol_address rt name = Some (address_of pc)) : addresses rt code.
Proof.
  refine (Build_addresses rt code address_of line_at Word _ _ _ _ external_at External Linked).
  - intros. now apply Resolve.
  - intros pc Bound. exists pc. split; [apply Resolve; now split|unfold skips; intros; split; lia].
  - intros. apply Resolve. now split.
  - intros. apply Resolve. now split.
Defined.

(** The constructor for the examples builds an exact layout. *)
Lemma built_exact rt code address line Word Resolve ext External Linked :
  exact (exact_addresses rt code address line Word Resolve ext External Linked).
Proof. intros pc Bound. cbn. apply Resolve. now split. Qed.

(** An exact layout gives a label and its successor different addresses.
    The assembler gives them the same address. *)
Lemma exact_not_assembled {rt code} (a : addresses rt code) k n :
  exact a -> assembled a -> nth_error code k = Some (Label n) ->
  (S k < List.length code)%nat -> False.
Proof.
  intros Exact Real Here Next.
  pose proof (Exact k ltac:(lia)) as Own. rewrite (Real k n Here), (Exact (S k) Next) in Own.
  injection Own. lia.
Qed.

Lemma anchored_unique {rt code} (a : addresses rt code) i j :
  line_at a (address_of a i) = Some i -> line_at a (address_of a j) = Some j ->
  address_of a i = address_of a j -> i = j.
Proof. intros I J Eq. rewrite Eq,J in I. now injection I. Qed.

Inductive file_exit := Procedure (why : procedure_exit) | InvalidOpcode | DivisionFault
| Reporter (o : Semantics.outcome) | RuntimeStop (name : string) (why : stop_reason)
| Escaped (address : Z).
Inductive action := Go (pc : nat) | Halt (why : file_exit).

(** A reporter never returns. Its exit must match the IR outcome it
    reports. A failed check reports a trap, while [filc_error] reports
    that execution reached an unreachable jump. *)
Definition reporter_reason name :=
  if String.eqb name "filc_cc_args_check_failure" then Some (Semantics.Trap Memory.ArgumentSize)
  else if String.eqb name "filc_cc_rets_check_failure" then Some (Semantics.Trap Memory.ReturnSize)
  else if String.eqb name "filc_check_function_call_fail" then Some (Semantics.Trap Memory.NotAFunction)
  else if String.eqb name "filc_error" then Some Semantics.Unreachable
  else None.

(** Only calls through the procedure linkage table have helper rules
    in [procedure_step]. An unresolved plain symbol uses those rules too. *)
Definition helper_form l :=
  match l with
  | Ins "call" None [OSym (ELit (LSym name))] => ins0 "call" [plt name]
  | _ => l
  end.

(** A direct call or a call through the procedure linkage table to a
    name that this file labels always enters this file's line. The
    step never consults the link map. The field [linked] keeps the
    map consistent with this choice. *)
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

(** A missing return can mean that the helper stopped the program or
    that the linkage has no rule for this call. Only the former gives
    the machine a terminal step. *)
Definition runtime_stop rt name s :=
  option_map (fun why => (Halt (RuntimeStop name why),s)) (helper_stop rt name s).

(** The runtime carries out [longjmp] by loading a saved stack pointer and
    jumping to a saved address. Its caller never sees a return. The model
    allows this only when the helper has neither a return nor a stop. The
    step itself only reports the address. Whether this call goes on from
    there depends on the stack pointer it started with, which [arrives]
    knows and a single step does not. *)
Definition without_return rt name s :=
  match runtime_stop rt name s with
  | Some stop => Some stop
  | None => option_map (fun out => (Halt (Escaped (fst out)),snd out)) (helper_resume rt name s)
  end.

Definition helper_result rt pc name s :=
  match call_helper rt name s with
  | Some v => Some (Go (S pc),v)
  | None => without_return rt name s
  end.

(** The procedure runner reports no successor for both a processor
    exception and an unsupported instruction. We recognize a runtime
    stop only at a call for which the procedure found no return. *)
Definition procedure_failure rt h l s : option (action * machine) :=
  match audit_decode l with
  | Some (Invoke name) => without_return rt name s
  | Some Trap => Some (Halt InvalidOpcode,s)
  | Some (Ordinary i) =>
      match step h i s with
      | Fault DivideError => Some (Halt DivisionFault,s)
      | _ => None
      end
  | _ => None
  end.

(** Both emitters put variable counts in the low byte of RCX. The
    immediate instruction already masks that byte to five or six bits
    and decides which flags to preserve or leave undefined. *)
Inductive shift_kind := ShiftLeft | ShiftRight | ShiftSigned.

Definition counted_shift kind (half : bool) dst s :=
  let z := if half then S32 else S64 in
  let count := get_reg S8 RCX s in
  match kind with
  | ShiftLeft => IShift true z count dst
  | ShiftRight => IShift false z count dst
  | ShiftSigned => ISar z count dst
  end.

(** The procedure audit recognizes only the frame layouts it checks.
    The file runner must also follow the registers that the allocator
    saves across calls. We decode their widths before execution. *)
Inductive extra_opcode :=
| PopReg (dst : gpr)
| PushReg (src : gpr)
| LoadLinked (name : string) (offset : Z) (dst : gpr)
| Payload (name : string) (dst : gpr)
| Indirect (a : address)
| Report (o : Semantics.outcome)
| Capture
| ShiftCL (kind : shift_kind) (half : bool) (dst : gpr)
| Scalar (op : xmm_op)
| Btc (index : Z) (dst : gpr)
| Mfence.

Definition decode_cl kind suffix src dst :=
  match src, suffix_size suffix with
  | OReg "cl", Some S32 => option_map (ShiftCL kind true) (sized_register S32 dst)
  | OReg "cl", Some S64 => option_map (ShiftCL kind false) (sized_register S64 dst)
  | _, _ => None
  end.

(** In this sequential model, fences and PAUSE advance the program
    counter without touching memory, registers or flags. *)
Definition extra_decode l :=
  match l with
  | Ins ("mfence" | "lfence" | "sfence" | "pause") None [] => Some Mfence
  | Ins "btc" (Some "q") [OImm (ELit (LInt n)); dst] =>
      if (0 <=? n) && (n <? 256) then option_map (Btc (n mod 64)) (sized_register S64 dst) else None
  | Ins "shl" (Some z) [src; dst] => decode_cl ShiftLeft z src dst
  | Ins "shr" (Some z) [src; dst] => decode_cl ShiftRight z src dst
  | Ins "sar" (Some z) [src; dst] => decode_cl ShiftSigned z src dst
  | Ins "pop" (Some "q") [OReg dst] => option_map PopReg (sized_register S64 (OReg dst))
  | Ins "push" (Some "q") [OReg src] =>
      if String.eqb src "rbp" then None else option_map PushReg (sized_register S64 (OReg src))
  | Ins "mov" (Some z) [ORip e; OReg dst] =>
      if String.eqb z "q" then
        match e with
        | ELit (LSym name) => option_map (LoadLinked name 0) (sized_register S64 (OReg dst))
        | EAdd (ELit (LSym name)) (ELit (LInt 8)) =>
            option_map (LoadLinked name 8) (sized_register S64 (OReg dst))
        | _ => None
        end
      else None
  | Ins "lea" (Some "q") [ORip (EAdd (ELit (LSym name)) (ELit (LInt 16))); OReg dst] =>
      option_map (Payload name) (sized_register S64 (OReg dst))
  | Ins "call" (Some "q") [OInd (OMem d b)] => option_map Indirect (memory_operand (OMem d b))
  | Ins "call" None [OSym (ELit (LSym name))] | Ins "call" None [OPlt (LSym name)] =>
      match reporter_reason name with
      | Some why => Some (Report why)
      | None => if String.eqb name "_setjmp" then Some Capture else None
      end
  | Ins "mov" _ _ | Ins "movabs" _ _ | Ins "lea" _ _ => None
  | Ins op suffix [OReg src; OReg dst] => option_map Scalar (xmm_decode op suffix src dst)
  | _ => None
  end.

(** The procedure decoder never accepts a RIP-relative word load as
    an ordinary move. Selection can therefore reuse its move proofs. *)
Lemma ordinary_move_excludes_extra op suf args i :
  (op = "mov" \/ op = "movabs") -> audit_decode (ins op suf args) = Some (Ordinary i) ->
  extra_decode (Ins op (Some suf) args) = None.
Proof.
  intros Form Decode. destruct Form as [->| ->]; [|reflexivity].
  destruct args as [|src tail]; [reflexivity|]. destruct src; try reflexivity.
  destruct tail as [|dst rest]; [reflexivity|]. destruct dst; try reflexivity.
  destruct rest; [|reflexivity]. destruct e as [[|]|]; discriminate Decode.
Qed.

(** The procedure decoder accepts a bare symbol but never a symbol
    plus the payload offset. Its address computations keep their steps. *)
Lemma audited_lea_excludes_extra args i :
  audit_decode (ins "lea" "q" args) = Some i -> extra_decode (ins "lea" "q" args) = None.
Proof.
  intro Decode. destruct args as [|src tail]; [reflexivity|]. destruct src; try reflexivity.
  destruct e; [reflexivity|]. destruct tail as [|dst [|a [|b rest]]]; try discriminate Decode.
  destruct dst; try discriminate Decode.
  cbn [ins audit_decode] in Decode. unfold audit_to_memory in Decode.
  destruct (memory_operand (OMem d b)); discriminate Decode.
Qed.

Section File.
Context {rt : linkage} {code : list line} (addrs : addresses rt code).

(** A local call needs a line to return to and room for its address.
    Both direct and indirect calls save the same word. *)
Definition enter_local pc dst s :=
  let sp := wrap S64 (get_reg S64 RSP s - 8) in
  if Nat.ltb (S pc) (List.length code) && accessible S64 sp s then
    let saved := write_at S64 (bytes s) sp (address_of addrs (S pc)) in
    Some (Go dst, set_reg S64 RSP sp (set_bytes saved s))
  else None.

(** The native [_setjmp] copies its own return address into the buffer, so
    the model must show it the word that the call pushes. Other helpers
    never look at that word. The stack pointer keeps the value that it has
    after the return. Only a direct call gets the word. The compiler never
    calls [_setjmp] through a pointer, because the C frontend refuses to
    take its address.

    The contract for ordinary helpers in [SelectRuntime.honest] does not
    cover this call, and no function that the safety theorem admits makes
    it. A theorem about captures must describe the state built here. *)
Definition capture_input pc s :=
  let sp := wrap S64 (get_reg S64 RSP s - 8) in
  if Nat.ltb (S pc) (List.length code) && accessible S64 sp s
  then Some (set_bytes (write_at S64 (bytes s) sp (address_of addrs (S pc))) s)
  else None.

(** A conversion to an unsigned long flips bit 63 after converting the
    low part. BTC copies the old bit to carry and preserves the zero
    flag. The processor leaves the other arithmetic flags undefined. *)
Definition btc_step h index dst s :=
  let v := get_reg S64 dst s in
  set_flags h (fun f => match f with
    | CF => Defined (Z.testbit v index) | ZF => Keep | _ => Undefined end)
    (set_reg S64 dst (Z.lxor v (Z.shiftl 1 index)) s).

(** A pop increments the stack pointer before assigning the destination.
    When the destination is the stack pointer itself, the saved word wins. *)
Definition extra_step h pc op s : option (action * machine) :=
  match op with
  | Mfence => Some (Go (S pc), s)
  | Btc index dst => Some (Go (S pc), btc_step h index dst s)
  | Scalar i => Some (Go (S pc), xmm_step i s)
  | ShiftCL kind half dst =>
      match step h (counted_shift kind half dst s) s with
      | Next v => Some (Go (S pc),v)
      | Fault _ => None
      end
  | Report why => Some (Halt (Reporter why),s)
  | Capture => match capture_input pc s with Some u => helper_result rt pc "_setjmp" u | None => None end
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
  | LoadLinked name d dst =>
      match linked_word rt name d with
      | Some p =>
          if accessible S64 p s then
            Some (Go (S pc), set_reg S64 dst (read_at S64 (bytes s) p) s)
          else None
      | None => None
      end
  | Payload name dst =>
      option_map (fun header => (Go (S pc), set_reg S64 dst (header + 16) s)) (symbol_address rt name)
  | Indirect a =>
      let p := effective_address a s in
      if accessible S64 p s then
        let target := read_at S64 (bytes s) p in
        match line_at addrs target with
        | Some dst => enter_local pc dst s
        | None =>
            match external_at addrs target with
            | Some name =>
                match reporter_reason name with
                | Some why => Some (Halt (Reporter why),s)
                | None => if String.eqb name "filc_optimized_access_check_fail"
                          then Some (Halt (Procedure AccessFailure),s)
                          else helper_result rt pc name s
                end
            | None => None
            end
        end
      else None
  end.

(** A direct call checks the stack before it saves the return address.
    We expand [enter_local] here so the proof sees that check in [file_step]. *)
Definition file_step (h : havoc) (pc : nat) (l : line) (s : machine) : option (action * machine) :=
  Eval cbv beta delta [enter_local] in
  match local_call code l with
  | Some dst => enter_local pc dst s
  | None => match extra_decode l with
    | Some op => extra_step h pc op s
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
           | None => procedure_failure rt h (helper_form l) s
           end
    end
  end.

(** For every line already handled by the procedure model, except
    local calls and returns, we can reuse its instruction proof. *)
Lemma ordinary_step h pc l s : local_call code l = None -> is_ret l = false ->
  extra_decode l = None ->
  (procedure_step rt h (helper_form l) s = None -> procedure_failure rt h (helper_form l) s = None) ->
  file_step h pc l s = advance_file code pc (procedure_step rt h (helper_form l) s).
Proof.
  intros Call Ret Extra NoFault. unfold file_step. rewrite Call, Extra, Ret.
  destruct (procedure_step rt h (helper_form l) s); [reflexivity|now apply NoFault].
Qed.

Example invalid_opcode h pc s : file_step h pc (ins0 "ud2" []) s = Some (Halt InvalidOpcode,s).
Proof. reflexivity. Qed.

(** The sequential machine already performs memory accesses in program order. *)
Example mfence_step h pc s : file_step h pc (ins0 "mfence" []) s = Some (Go (S pc),s).
Proof. reflexivity. Qed.

Example divide_zero h pc s : get_reg S64 RCX s = 0 ->
  file_step h pc (ins "div" "q" [reg "rcx"]) s = Some (Halt DivisionFault,s).
Proof.
  intro Zero. unfold file_step, ins. cbn [local_call helper_form is_ret extra_decode].
  rewrite (audit_decode_sound rt h (Ins "div" (Some "q") [reg "rcx"])
    (Ordinary (IDivide false S64 RCX)) s eq_refl).
  unfold procedure_failure.
  change (audit_decode (Ins "div" (Some "q") [reg "rcx"])) with (Some (Ordinary (IDivide false S64 RCX))).
  cbn [audit_step step]. rewrite Zero. reflexivity.
Qed.

(** A function can be running twice. If the inner run jumps to a buffer
    of the outer one, the saved address names a line of this file even
    though the inner call is over. The address cannot tell the two apart,
    but the stack pointer can. The stack grows down, so every frame made
    since the entry saved a stack pointer below the entry's.

    For a frame that is older than the entry we rely on its caller. When
    that frame made the buffer, its stack pointer must not have been below
    the one it had at the call that led here. Compiled functions satisfy
    this, but a second stack could break it. A jump to such a frame would
    then count as one that goes on, and more states would need a proof. *)
Definition resumes_at entry why t := match why with
  | Escaped a => if get_reg S64 RSP t <? get_reg S64 RSP entry then line_at addrs a else None
  | _ => None end.

(** Labels take no time. A transfer between functions spends exactly
    one tick, just as a branch within a function does. A jump back into
    a frame of this call spends one tick too. *)
Inductive arrives (hs : nat -> nat -> havoc) entry s : nat -> nat -> machine -> Prop :=
| at_entry pc : label_pc code entry = Some pc -> arrives hs entry s O pc s
| at_label n pc u name : arrives hs entry s n pc u ->
    nth_error code pc = Some (Label (LSym name)) -> arrives hs entry s n (S pc) u
| at_next n pc u op suffix args v next : arrives hs entry s n pc u ->
    nth_error code pc = Some (Ins op suffix args) ->
    file_step (hs n pc) pc (Ins op suffix args) u = Some (Go next,v) ->
    arrives hs entry s (S n) next v
| at_resume n pc u op suffix args why v next : arrives hs entry s n pc u ->
    nth_error code pc = Some (Ins op suffix args) ->
    file_step (hs n pc) pc (Ins op suffix args) u = Some (Halt why,v) ->
    resumes_at s why v = Some next -> arrives hs entry s (S n) next v.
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
  file_decode code l = Some (Extra op) -> file_step addrs h pc l s = extra_step addrs h pc op s.
Proof.
  unfold file_decode, file_step. destruct (local_call code l); [discriminate|].
  destruct (extra_decode l).
  - intro E. injection E as E. now subst.
  - destruct (audit_decode (helper_form l)); discriminate.
Qed.

(** Every call writes a return address, even when the runtime handles
    the call in one step or the callee never returns. *)
Definition push_access u := Some (wrap S64 (get_reg S64 RSP u - 8), 8, Syntax.Write).

(** The two indexed moves transfer a full word. In particular, an
    access to the [[aux]] array needs permission for all eight bytes
    at the indexed address, even if the base alone is in bounds. *)
Definition attempted o u :=
  match o with
  | Extra (Indirect a) => Some (effective_address a u, 8, Syntax.Read)
  | Extra (Scalar _) | Extra (Btc _ _) | Extra Mfence => None
  | Extra (LoadLinked _ _ _) | Extra (Payload _ _) | Extra (ShiftCL _ _ _) => None
  | Extra (PopReg _) => Some (get_reg S64 RSP u, 8, Syntax.Read)
  | Direct _ | Extra (PushReg _) | Extra (Report _) | Extra Capture => push_access u
  | Basic op =>
      match touches op with
      | Operand addr n need => Some (effective_address addr u, n, need)
      | IndexedRead addr index => Some (indexed_target addr index u, 8, Syntax.Read)
      | IndexedWrite addr index => Some (indexed_target addr index u, 8, Syntax.Write)
      | Helper _ => push_access u
      | Registers => match op with Fail => push_access u | _ => None end
      end
  end.

(** An instruction can read a call target and then write a return
    address. The caller must justify each range separately, using the
    same linker that supplies the addresses for execution. *)
Definition file_attempted {rt code} (addrs : addresses rt code) o u p n need : Prop :=
  match o with
  | Extra (LoadLinked name d _) => linked_word rt name d = Some p /\ n = 8 /\ need = Syntax.Read
  | Extra (Indirect a) =>
      let q := effective_address a u in
      attempted o u = Some (p,n,need) \/
      (accessible S64 q u = true /\ push_access u = Some (p,n,need))
  | _ => attempted o u = Some (p,n,need)
  end.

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

(** A getter reads the two halves of a global pointer separately.
    The linker identifies each word even when its page is unmapped. *)
Lemma linked_load_progress {rt code} (addrs : addresses rt code) h pc l name d dst s p :
  file_decode code l = Some (Extra (LoadLinked name d dst)) ->
  linked_word rt name d = Some p ->
  file_attempted addrs (Extra (LoadLinked name d dst)) s p 8 Syntax.Read /\
  (accessible S64 p s = true ->
   exists v, file_step addrs h pc l s = Some (Go (S pc),v) /\ bytes v = bytes s).
Proof.
  intros D Link. split; [exact (conj Link (conj eq_refl eq_refl))|].
  intro M. rewrite (extra_decoded addrs h pc l _ s D). cbn [extra_step].
  rewrite Link, M. eexists. split; reflexivity.
Qed.

(** Computing the payload address skips the header without reading it. *)
Lemma payload_progress {rt code} (addrs : addresses rt code) h pc l name dst s header :
  file_decode code l = Some (Extra (Payload name dst)) -> symbol_address rt name = Some header ->
  (forall p n need, ~ file_attempted addrs (Extra (Payload name dst)) s p n need) /\
  exists v, file_step addrs h pc l s = Some (Go (S pc),v) /\ bytes v = bytes s.
Proof.
  intros D Link. split; [intros p n need E; discriminate|].
  rewrite (extra_decoded addrs h pc l _ s D). cbn [extra_step].
  rewrite Link. eexists. split; reflexivity.
Qed.

(** The target read needs permission even if the read fails. The stack
    write needs its own permission once the target resolves locally. *)
Lemma indirect_read {rt code} (addrs : addresses rt code) a s :
  file_attempted addrs (Extra (Indirect a)) s (effective_address a s) 8 Syntax.Read.
Proof. left. reflexivity. Qed.

Lemma indirect_local {rt code} (addrs : addresses rt code) h pc l a s dst :
  file_decode code l = Some (Extra (Indirect a)) ->
  let p := effective_address a s in
  let sp := wrap S64 (get_reg S64 RSP s - 8) in
  accessible S64 p s = true -> line_at addrs (read_at S64 (bytes s) p) = Some dst ->
  file_attempted addrs (Extra (Indirect a)) s sp 8 Syntax.Write /\
  ((S pc < List.length code)%nat -> accessible S64 sp s = true ->
   exists v, file_step addrs h pc l s = Some (Go dst,v) /\
     forall q, q < sp \/ sp + 8 <= q -> bytes v q = bytes s q).
Proof.
  intros D p sp Read Target. split.
  - right. split; [exact Read|reflexivity].
  - intros Next Write. rewrite (extra_decoded addrs h pc l _ s D). cbn [extra_step].
    fold p. rewrite Read, Target. unfold enter_local. fold sp.
    rewrite (proj2 (Nat.ltb_lt _ _) Next), Write. eexists. split; [reflexivity|].
    intros q Outside. apply write_bytes_outside. exact Outside.
Qed.

(** A helper can change memory under its own contract. An external
    indirect call has exactly the same effect as a call by name, so
    the proof must use that contract for any bytes it needs to keep. *)
Lemma indirect_external {rt code} (addrs : addresses rt code) h pc l a s name :
  file_decode code l = Some (Extra (Indirect a)) ->
  let p := effective_address a s in
  let target := read_at S64 (bytes s) p in
  accessible S64 p s = true -> line_at addrs target = None -> external_at addrs target = Some name ->
  file_step addrs h pc l s =
    match reporter_reason name with
    | Some why => Some (Halt (Reporter why),s)
    | None => if String.eqb name "filc_optimized_access_check_fail" then Some (Halt (Procedure AccessFailure),s)
              else helper_result rt pc name s
    end.
Proof.
  intros D p target Read Outside Link. rewrite (extra_decoded addrs h pc l _ s D).
  cbn [extra_step]. fold p target. now rewrite Read, Outside, Link.
Qed.

Lemma external_plt {rt code} (addrs : addresses rt code) h pc name s :
  label_pc code name = None -> name <> "filc_optimized_access_check_fail" -> name <> "_setjmp" ->
  file_step addrs h pc (ins0 "call" [plt name]) s =
    match reporter_reason name with
    | Some why => Some (Halt (Reporter why),s)
    | None => helper_result rt pc name s
    end.
Proof.
  intros Outside Other Native. unfold file_step. cbn [ins0 local_call helper_form plt extra_decode is_ret].
  apply String.eqb_neq in Native. rewrite Native.
  destruct (reporter_reason name); [now rewrite Outside|].
  rewrite Outside, (procedure_helper rt h name s Other).
  unfold helper_result. destruct (call_helper rt name s); [reflexivity|].
  apply String.eqb_neq in Other.
  change (procedure_failure rt h (ins0 "call" [plt name]) s = without_return rt name s).
  unfold procedure_failure.
  change (audit_decode (ins0 "call" [plt name])) with
    (Some (if String.eqb name "filc_optimized_access_check_fail" then Fail else Invoke name)).
  now rewrite Other.
Qed.

Lemma external_symbol {rt code} (addrs : addresses rt code) h pc name s :
  label_pc code name = None -> name <> "filc_optimized_access_check_fail" -> name <> "_setjmp" ->
  file_step addrs h pc (ins0 "call" [sym name]) s =
    match reporter_reason name with
    | Some why => Some (Halt (Reporter why),s)
    | None => helper_result rt pc name s
    end.
Proof. apply (external_plt addrs h pc name s). Qed.

Lemma reporter_stop {rt code} (addrs : addresses rt code) h pc l why s :
  file_decode code l = Some (Extra (Report why)) ->
  file_step addrs h pc l s = Some (Halt (Reporter why),s).
Proof. intro D. now rewrite (extra_decoded addrs h pc l _ s D). Qed.

(** The shift consumes both registers before writing the result, even
    when the destination itself is RCX. It needs no memory permission. *)
Lemma shift_progress {rt code} (addrs : addresses rt code) h pc l kind half dst s :
  file_decode code l = Some (Extra (ShiftCL kind half dst)) ->
  exists v, step h (counted_shift kind half dst s) s = Next v /\
    file_step addrs h pc l s = Some (Go (S pc),v) /\ bytes v = bytes s.
Proof.
  intro D. rewrite (extra_decoded addrs h pc l _ s D).
  destruct kind, half; eexists; repeat split; reflexivity.
Qed.

(** These register forms always advance one line without attempting a
    memory access, including when a conversion produces an indefinite value. *)
Lemma scalar_progress {rt code} (addrs : addresses rt code) h pc l i s :
  file_decode code l = Some (Extra (Scalar i)) ->
  file_step addrs h pc l s = Some (Go (S pc), xmm_step i s) /\
  attempted (Extra (Scalar i)) s = None /\ bytes (xmm_step i s) = bytes s.
Proof.
  intro D. rewrite (extra_decoded addrs h pc l _ s D).
  split; [reflexivity|]. split; [reflexivity|]. exact (proj1 (xmm_frame i s)).
Qed.

Lemma btc_progress {rt code} (addrs : addresses rt code) h pc l index dst s :
  file_decode code l = Some (Extra (Btc index dst)) ->
  file_step addrs h pc l s = Some (Go (S pc), btc_step h index dst s) /\
  attempted (Extra (Btc index dst)) s = None /\ bytes (btc_step h index dst s) = bytes s.
Proof. intro D. rewrite (extra_decoded addrs h pc l _ s D). repeat split. Qed.

Local Lemma changed_word b p x q :
  write_at S64 b p x q <> b q -> p <= q < p + 8.
Proof.
  unfold write_at, write_bytes. destruct (_ && _) eqn:Inside; [|now intros H].
  intros _. apply andb_true_iff in Inside. destruct Inside as [Lo Hi].
  split; [now apply Z.leb_le|now apply Z.ltb_lt].
Qed.

(** If a byte changes, the caller can point either to the exact write
    that covered it or to a helper that returned or resumed elsewhere.
    The helper's contract determines which bytes it may change. *)
Definition helper_reply rt name s v :=
  call_helper rt name s = Some v \/ exists a, helper_resume rt name s = Some (a,v).
Lemma without_return_reply rt name s act v :
  without_return rt name s = Some (act,v) -> v = s \/ helper_reply rt name s v.
Proof.
  unfold without_return, runtime_stop, helper_reply. destruct (helper_stop _ _ _).
  - intro E. injection E as _ <-. now left.
  - destruct (helper_resume _ _ _) as [[a t]|]; [|discriminate].
    intro E. injection E as _ <-. right. right. now exists a.
Qed.
Lemma helper_result_reply rt pc name s act v :
  helper_result rt pc name s = Some (act,v) -> v = s \/ helper_reply rt name s v.
Proof.
  unfold helper_result. destruct (call_helper rt name s) eqn:Call; [|apply without_return_reply].
  intro E. injection E as _ <-. right. now left.
Qed.

Lemma extra_frame {rt code} (addrs : addresses rt code) h pc l op s act v q :
  file_decode code l = Some (Extra op) -> file_step addrs h pc l s = Some (act,v) ->
  bytes v q <> bytes s q ->
  (exists p, file_attempted addrs (Extra op) s p 8 Syntax.Write /\ p <= q < p + 8) \/
  (exists a name, op = Indirect a /\
    external_at addrs (read_at S64 (bytes s) (effective_address a s)) = Some name /\
    helper_reply rt name s v) \/
  (exists u, op = Capture /\ capture_input addrs pc s = Some u /\ helper_reply rt "_setjmp" u v).
Proof.
  intro D. rewrite (extra_decoded addrs h pc l _ s D).
  destruct op; cbn [extra_step].
  - destruct (accessible _ _ _); [|discriminate]. intros E. inversion E. subst. now intros H.
  - destruct (accessible _ _ _); [|discriminate]. intros E. inversion E. subst. intro Changed.
    left. exists (wrap S64 (get_reg S64 RSP s - 8)). split; [reflexivity|].
    eapply changed_word. exact Changed.
  - destruct (linked_word _ _ _); [|discriminate]. destruct (accessible _ _ _); [|discriminate].
    intros E. inversion E. subst. now intros H.
  - destruct (symbol_address _ _); [|discriminate]. intros E. inversion E. subst. now intros H.
  - destruct (accessible _ _ _) eqn:Read; [|discriminate].
    destruct (line_at _ _) as [dst|] eqn:Target.
    + unfold enter_local. destruct (_ && _); [|discriminate]. intros E. inversion E. subst. intro Changed.
      left. exists (wrap S64 (get_reg S64 RSP s - 8)). split.
      * right. split; [exact Read|reflexivity].
      * eapply changed_word. exact Changed.
    + destruct (external_at _ _) as [name|] eqn:Link; [|discriminate].
      destruct (reporter_reason name); [intros E; inversion E; subst; now intros H|].
      destruct (String.eqb _ _).
      * intros E. inversion E. subst. now intros H.
      * intros E Changed. destruct (helper_result_reply _ _ _ _ _ _ E) as [->|Reply]; [now contradiction Changed|].
        right. left. now exists a, name.
  - intros E. inversion E. subst. now intros H.
  - destruct (capture_input _ _ _) as [u|] eqn:Input; [|discriminate]. intros E Changed.
    destruct (helper_result_reply _ _ _ _ _ _ E) as [->|Reply]; [|right; right; now exists u].
    left. unfold capture_input in Input. destruct (_ && _); [|discriminate]. injection Input as <-.
    exists (wrap S64 (get_reg S64 RSP s - 8)). split; [reflexivity|]. eapply changed_word. exact Changed.
  - destruct (shift_progress addrs h pc l _ _ _ s D) as [out [NextShift [_ Same]]].
    rewrite NextShift. intros E. inversion E. subst. rewrite Same. now intros H.
  - intros E. inversion E. subst. rewrite (proj1 (xmm_frame _ _)). now intros H.
  - intros E. inversion E. subst. now intros H.
  - intros E. inversion E. subst. now intros H.
Qed.

(** A runtime helper can change the caller's mappings and bytes under
    its own contract. An indirect call stays in the file exactly when
    the loaded address names a line in it. *)
Definition internal_step {rt code} (addrs : addresses rt code) op u : Prop :=
  match op with
  | Basic (Invoke _) | Extra Capture => False
  | Extra (Indirect a) => line_at addrs (read_at S64 (bytes u) (effective_address a u)) <> None
  | _ => True
  end.

Local Lemma basic_writes {rt code} (addrs : addresses rt code) op u v :
  internal_step addrs (Basic op) u -> instruction_effect u v op ->
  mapped v = mapped u /\ (forall q, bytes v q <> bytes u q ->
    exists p n, file_attempted addrs (Basic op) u p n Syntax.Write /\ p <= q < p + n).
Proof.
  intro Internal. unfold instruction_effect, file_attempted, attempted.
  destruct (touches op) as [|a n need|name|a i|a i] eqn:T.
  - intros [M B]. rewrite B. split; [exact M|congruence].
  - unfold operand_effect. intros [_ [M B]]. split; [exact M|]. intros q Changed.
    destruct need; [congruence|]. exists (effective_address a u), n. split; [reflexivity|].
    pose proof (fun H => Changed (B q H)) as Outside. lia.
  - apply helper_touch in T. subst. contradiction.
  - intros [_ [M B]]. rewrite B. split; [exact M|congruence].
  - intros [_ [M B]]. split; [exact M|]. intros q Changed.
    exists (indexed_target a i u), 8. split; [reflexivity|].
    pose proof (fun H => Changed (B q H)) as Outside. lia.
Qed.

(** While a caller waits for a return, the callee can change a saved
    byte only by attempting a write that covers it. No instruction
    changes the accessibility map unless it calls the runtime. *)
Theorem file_step_writes {rt code} (addrs : addresses rt code) h pc l op u act v :
  file_decode code l = Some op -> file_step addrs h pc l u = Some (act,v) ->
  internal_step addrs op u ->
  mapped v = mapped u /\ (forall q, bytes v q <> bytes u q ->
    exists p n, file_attempted addrs op u p n Syntax.Write /\ p <= q < p + n).
Proof.
  unfold file_decode, file_step. destruct (local_call code l) as [dst|].
  - intro D. injection D as D. subst op. destruct (_ && _); [|discriminate].
    intro E. inversion E. subst. intros _. split; [reflexivity|]. intros q Changed.
    exists (wrap S64 (get_reg S64 RSP u - 8)), 8. split; [reflexivity|].
    eapply changed_word. exact Changed.
  - destruct (extra_decode l) as [x|].
    + intro D. injection D as D. subst op. destruct x; cbn [extra_step internal_step].
      * destruct (accessible _ _ _); [|discriminate]. intro E. inversion E. subst.
        intros _. split; [reflexivity|now intros q H].
      * destruct (accessible _ _ _); [|discriminate]. intro E. inversion E. subst. intros _.
        split; [reflexivity|]. intros q Changed. exists (wrap S64 (get_reg S64 RSP u - 8)), 8.
        split; [reflexivity|]. eapply changed_word. exact Changed.
      * destruct (linked_word _ _ _); [|discriminate]. destruct (accessible _ _ _); [|discriminate].
        intro E. inversion E. subst. intros _. split; [reflexivity|now intros q H].
      * destruct (symbol_address _ _); [|discriminate]. intro E. inversion E. subst.
        intros _. split; [reflexivity|now intros q H].
      * destruct (accessible _ _ _) eqn:Read; [|discriminate].
        destruct (line_at _ _) as [dst|] eqn:Target; [|congruence].
        unfold enter_local. destruct (_ && _); [|discriminate]. intro E. inversion E. subst.
        intros _. split; [reflexivity|]. intros q Changed.
        exists (wrap S64 (get_reg S64 RSP u - 8)), 8. split.
        -- right. split; [exact Read|reflexivity].
        -- eapply changed_word. exact Changed.
      * intro E. inversion E. subst. intros _. split; [reflexivity|now intros q H].
      * intros _ [].
      * destruct kind, half; intro E; inversion E; subst; intros _; split; try reflexivity; now intros q H.
      * intro E. inversion E. subst. intros _. destruct (xmm_frame op u) as [B M].
        split; [exact M|]. rewrite B. congruence.
      * intro E. inversion E. subst. intros _. split; [reflexivity|now intros q H].
      * intro E. inversion E. subst. intros _. split; [reflexivity|now intros q H].
    + destruct (audit_decode (helper_form l)) as [i|] eqn:Decode; [|discriminate].
      intro D. injection D as D. subst op. rewrite (audit_decode_sound rt h _ _ u Decode).
      destruct (audit_step rt h i u) as [[a t]|] eqn:Run.
      * intros E Internal. assert (Same : v = t).
        { destruct (is_ret l), a as [target|[addr| |]]; try discriminate;
            cbn [advance_file] in E; try destruct (line_at addrs addr); try destruct (next_pc code pc target);
            inversion E; reflexivity. }
        subst v.
        apply basic_writes; [exact Internal|]. exact (Amd64AuditEffectProof.audit_effect _ _ _ _ _ _ Run).
      * destruct (is_ret l); [discriminate|]. unfold procedure_failure. rewrite Decode.
        destruct i; try discriminate; try solve [intros _ Internal; contradiction].
        -- destruct (step _ _ _) as [t|[]]; try discriminate. intro E. inversion E. subst.
           intros _. split; [reflexivity|now intros q H].
        -- intro E. inversion E. subst. intros _. split; [reflexivity|now intros q H].
Qed.

(** A fragment can carry the accessibility of each caller byte across
    a step without inspecting the instruction's write range. *)
Corollary file_step_mapped {rt code} (addrs : addresses rt code) h pc l op u next v x :
  file_decode code l = Some op -> file_step addrs h pc l u = Some (Go next,v) ->
  internal_step addrs op u -> mapped v x = mapped u x.
Proof.
  intros Decode Run Internal.
  now rewrite (proj1 (file_step_writes addrs h pc l op u _ v Decode Run Internal)).
Qed.
