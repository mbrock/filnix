(** The long double example writes a constant through a pointer,
    reads it back and copies it through another pointer. The compiler
    lets the read reuse the first write's [[check]]. We follow each
    transfer through the x87 stack from the exported entry to the
    caller or the access reporter. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Checks Compile PizlonateEvidenceProof
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Flow
  Amd64Compiled Amd64Procedure.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The unchecked module

    The three functions come from [tests/x87.ir]. The constant's
    high two bytes are 0xc123, and all eight low bytes differ. This
    makes a copy of only the low word easy to distinguish. *)

Definition extended_literal := 912079796962771052435336.
Definition extended_source := 302205663615207921502773.
Definition extended_target := 782246118574171818927525.

Definition unchecked_extended :=
  let src := TAtom "src" in
  let dst := TAtom "dst" in
  let x := TAtom "x" in
  let fn name params ops n := UIFunc (mkUFunc (TAtom name) (TAtom "export")
    (RClass L) params [mkUBlock (TAtom "entry") [] ops (JRet (Const n))]) in
  let copy := [ULoad x Extended LdX (Tmp src); UStore Wx (Tmp x) (Tmp dst)] in
  PizlonateProof.enc_umodule [
    fn "copy_extended" [(P,src);(P,dst)] copy 37;
    fn "set_extended" [(P,dst)] [UStore Wx (Const extended_literal) (Tmp dst)] 59;
    fn "reuse_extended" [(P,src);(P,dst)]
      (UStore Wx (Const extended_literal) (Tmp src) :: copy) 71].

Definition extended_code (reuse : bool) :=
  match compile_allocated_checks CMCombined unchecked_extended with
  | Pieces ps =>
      match force_pieces ps with
      | Some ([copy] :: [_] :: [both] :: _) => if reuse then both else copy
      | _ => []
      end
  | _ => []
  end.

Definition extended_entry (reuse : bool) :=
  if reuse then "pizlonatedFIP12770_reuse_extended" else "pizlonatedFIP12770_copy_extended".

Definition extended_linkage :=
  mkLinkage (fun name =>
    match name with
    | ".Lreuse_extended..origin_c" => Some 49152
    | ".Lreuse_extended..chk.10.1.8" => Some 49216
    | ".Lcopy_extended..origin_c" => Some 49344
    | ".Lcopy_extended..chk.10.0.8" => Some 49408
    | ".Lcopy_extended..chk.10.1.8" => Some 49440
    | _ => None
    end) (fun _ _ => None) no_stops.

(** ## The two objects

    Both arguments point eight bytes into their objects. Each
    transfer needs ten bytes and eight-byte alignment. We map
    the byte after each transfer too and put a marker there.
    The mapping stays the same when we shorten either object. *)

Definition extended_data word :=
  let b := write_at S64 zero_bytes 8192 37 in
  let b := write_bytes 10 b 8200 word in
  let b := write_at S8 b 8210 171 in
  let b := write_at S64 b 12288 59 in
  let b := write_bytes 10 b 12296 extended_target in
  write_at S8 b 12306 205.

Definition extended_bytes word (ro : bool) src_end dst_end :=
  let b := write_at S64 (extended_data word) 8176 src_end in
  let b := write_at S8 b 8190 (if ro then 2 else 0) in
  let b := write_at S64 b 12272 dst_end in
  let b := write_at S64 b 4104 16384 in
  let b := write_at S64 b 6144 2048 in
  write_at S64 b 6160 4624.

Definition extended_machine word ro src_end dst_end :=
  mkMachine (fun r =>
    match r with
    | RSP => 4104 | RBP => 4608 | RDI => 6144
    | RDX => 8200 | RCX => 8192 | R8 => 12296 | R9 => 12288
    | RBX => 17 | R12 => 18 | R13 => 19 | R14 => 20 | R15 => 21
    | _ => 0
    end) (fun _ => false) (extended_bytes word ro src_end dst_end)
    (fun a => ((4016 <=? a) && (a <? 4112)) || ((6144 <=? a) && (a <? 6168)) ||
              ((8176 <=? a) && (a <? 8211)) || ((12272 <=? a) && (a <? 12307))).

Definition run_extended hs reuse s :=
  run_procedure extended_linkage hs (extended_entry reuse) (extended_code reuse) s.

(** ## Every transfer on the path

    Each event records the effective address and all ten
    memory bytes, together with the x87 stack before and after
    the instruction. A load reads the old memory. A store
    supplies its result from the new memory. *)

Definition extended_event := (string * Z * Z * list Z * list Z)%type.

Fixpoint extended_events (code : list line) s (trace : procedure_trace) : list extended_event :=
  match trace with
  | [] => []
  | (i,t) :: rest =>
      let more := extended_events code t rest in
      match nth_error code (Z.to_nat i) with
      | Some (Ins op (Some "t") [o]) =>
          match memory_operand o with
          | Some addr =>
              let a := effective_address addr s in
              let b := if String.eqb op "fld" then bytes s else bytes t in
              (op,a,read_bytes 10 b a,x87 s,x87 t) :: more
          | None => more
          end
      | _ => more
      end
  end.

Definition extended_pair a b v : list extended_event :=
  [("fld",a,v,[],[v]); ("fstp",b,v,[v],[])].

(** The constant starts sixteen bytes below the stack pointer.
    The spill sits sixteen bytes below the frame pointer. *)
Definition extended_first :=
  extended_pair 4016 8200 extended_literal ++ extended_pair 8200 4080 extended_literal.

Definition extended_last v := extended_pair 4080 12296 v.

Definition extended_contents (b : byte_map) src dst :=
  read_at S64 b 8192 = 37 /\ read_bytes 10 b 8200 = src /\ read_at S8 b 8210 = 171 /\
  read_at S64 b 12288 = 59 /\ read_bytes 10 b 12296 = dst /\ read_at S8 b 12306 = 205.

Definition extended_caller (n : Z) := (16384,4112,4608,n,0,[17;18;19;20;21],4624).

Definition extended_return address t n :=
  (address,get_reg S64 RSP t,get_reg S64 RBP t,get_reg S64 RDX t,get_reg S64 RAX t,
   map (fun g => get_reg S64 g t) [RBX;R12;R13;R14;R15],read_at S64 (bytes t) 6160) =
  extended_caller n.

Definition extended_returns hs reuse s events value n :=
  match run_extended hs reuse s with
  | Some (Returned address,t,trace) =>
      extended_events (extended_code reuse) s trace = events /\
      x87 t = [] /\ extended_contents (bytes t) value value /\ extended_return address t n
  | _ => False
  end.

Theorem reused_extended_returns hs :
  extended_returns hs true (extended_machine extended_source false 8210 12306)
    (extended_first ++ extended_last extended_literal) extended_literal 71.
Proof. vm_compute. repeat split. Qed.

(** ## Failures on either side of the reload

    A read-only source stops the run before the first transfer.
    A short destination leaves the first store visible. Even in
    that case the temporary has left the x87 stack by the time
    the reporter sees the arguments. *)

Definition extended_report t bad lower descriptor origin :=
  get_reg S64 RDI t = bad /\ get_reg S64 RSI t = lower /\ get_reg S64 RDX t = descriptor /\
  get_reg S64 RBP t = 4096 /\ get_reg S64 RSP t = 4032 /\
  read_at S64 (bytes t) 6160 = 4032 /\ read_at S64 (bytes t) 4032 = 4624 /\
  read_at S64 (bytes t) 4040 = origin /\ read_at S64 (bytes t) 4048 = 8192 /\
  read_at S64 (bytes t) 4056 = 12288.

Definition extended_denied hs reuse s events src bad lower descriptor origin :=
  match run_extended hs reuse s with
  | Some (AccessFailure,t,trace) =>
      extended_events (extended_code reuse) s trace = events /\
      x87 t = [] /\ extended_contents (bytes t) src extended_target /\
      extended_report t bad lower descriptor origin
  | _ => False
  end.

Example reused_extended_readonly hs :
  extended_denied hs true (extended_machine extended_source true 8210 12306)
    [] extended_source 8200 8192 49216 49152.
Proof. vm_compute. repeat split. Qed.

Example reused_extended_short hs :
  extended_denied hs true (extended_machine extended_source false 8210 12305)
    extended_first extended_literal 12296 12288 49216 49152.
Proof. vm_compute. repeat split. Qed.

Example copied_extended_short hs :
  extended_denied hs false (extended_machine extended_source false 8209 12306)
    [] extended_source 8200 8192 49408 49344.
Proof. vm_compute. repeat split. Qed.

(** ## Copying every eighty-bit word

    Now the caller chooses the value. We keep it symbolic through
    the prologue, spill and reload. The result covers all bit
    patterns in the transfer model, which does not interpret
    floating-point exceptions. *)

Local Definition copy_frame word :=
  let b := write_at S64 (extended_bytes word false 8210 12306) 4096 4608 in
  let b := write_at S64 b 4072 6144 in
  let b := write_at S64 b 4048 8192 in
  write_at S64 b 4056 12288.

Local Definition copy_spill word :=
  let b := copy_frame word in write_bytes 10 b 4080 (read_bytes 10 b 8200).

Local Definition copy_effect word :=
  let b := copy_spill word in write_bytes 10 b 12296 (read_bytes 10 b 4080).

(** Each read observes the bytes at its own point in the run.
    In particular, the second load uses the spill slot. *)
Local Definition copy_events word : list extended_event :=
  let a := read_bytes 10 (copy_frame word) 8200 in
  let b := read_bytes 10 (copy_spill word) 4080 in
  let c := read_bytes 10 (copy_effect word) 12296 in
  [("fld",8200,a,[],[a]); ("fstp",4080,b,[a],[]);
   ("fld",4080,b,[],[b]); ("fstp",12296,c,[b],[])].

Local Lemma same_ten b a n :
  0 <= n < 2 ^ 80 -> read_bytes 10 (write_bytes 10 b a n) a = n.
Proof.
  intro Range. transitivity (n mod 2 ^ 80).
  - exact (read_write_bytes_same 10 b a n).
  - now apply Z.mod_small.
Qed.

Local Lemma copy_source_word n :
  0 <= n < 2 ^ 80 -> read_bytes 10 (copy_frame n) 8200 = n.
Proof.
  intro Range.
  transitivity (read_bytes 10 (write_bytes 10 (write_at S64 zero_bytes 8192 37) 8200 n) 8200).
  - apply read_bytes_agree. intros i Hi. change (0 <= i < 10) in Hi.
    unfold copy_frame, extended_bytes, extended_data, write_at.
    repeat rewrite write_bytes_outside by (cbn [size_bytes]; lia). reflexivity.
  - now apply same_ten.
Qed.

Local Lemma copy_interpret n :
  0 <= n < 2 ^ 80 ->
  copy_events n = extended_pair 8200 4080 n ++ extended_last n /\
  extended_contents (copy_effect n) n n.
Proof.
  intro Range. pose proof (copy_source_word n Range) as Source.
  unfold copy_events, extended_contents, copy_effect, copy_spill.
  rewrite Source, !same_ten by exact Range.
  split; [reflexivity|]. split; [reflexivity|]. split; [|repeat split].
  transitivity (read_bytes 10 (copy_frame n) 8200); [|exact Source].
  apply read_bytes_agree. intros i Hi. change (0 <= i < 10) in Hi.
  repeat rewrite write_bytes_outside by lia. reflexivity.
Qed.

(** We compute the instruction list once. Conversion checks
    that the actual execution produces the byte maps and stack
    transitions above, leaving the arithmetic on the word to
    the preceding lemmas. *)
Theorem copied_extended_returns hs n :
  0 <= n < 2 ^ 80 ->
  extended_returns hs false (extended_machine n false 8210 12306)
    (extended_pair 8200 4080 n ++ extended_last n) n 37.
Proof.
  intro Range. destruct (copy_interpret n Range) as [Transfers Payload].
  unfold extended_returns, run_extended.
  let code := eval vm_compute in (extended_code false) in
  assert (Code : extended_code false = code) by (vm_compute; reflexivity); rewrite Code.
  exact (conj Transfers (conj (eq_refl (@nil Z)) (conj Payload (eq_refl (extended_caller 37))))).
Qed.
