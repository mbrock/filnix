(** This control runs a variadic caller that spills a double into the
    slot that held its first argument. Both bit patterns exceed 32 bits,
    so a truncated store would give the wrong result. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics IRNotation.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled
  Regs Amd64AuditCompiler SelectDriver Amd64Xmm SelectImportLane SelectMoves.
From Backend Require PacketRoot SelectPromotion SharedLayout ImageLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition take := ir_fn{ "export" "take"(L %"x") -> (RClass L) {
  @"entry": %"cursor" : P = VaArgs #8; call %"answer" : Double = $"wide"();
    %"out" : L = Cast %"answer" => ret %"out"
} }.
Definition wide := ir_fn{ "local" "wide"() -> (RClass Double) { @"start": => ret #4294967313 } }.
Definition md := [IFunc take; IFunc wide].
Definition parts := Eval vm_compute in match force_pieces (module_code_allocated md) with Some os => os | _ => [] end.
Definition ls := Eval vm_compute in output_lines parts.
Definition entry_name := impl_symbol 0 "take".
(** The promotion service copies the two incoming words to the heap.
    The caller keeps this [[snapshot]] live across the nested call. *)
Definition copy_packet name u := if String.eqb name SelectPromotion.helper && (get_reg S64 RSI u =? 16) then
  let data := write_at S64 (write_at S64 (bytes u) 4096 (word_at u 256)) 4104 (word_at u 264) in
  Some (set_reg S64 RAX 4096 (set_reg S64 RDX 4096 (set_bytes data u))) else None.
Definition initial := mkMachine (fun r => match r with RSP => 132424 | RDI => 128 | RDX => 16
  | RBX => 31 | R12 => 32 | R13 => 33 | _ => 0 end) (fun _ => false) (fun _ => 0) (fun _ => true).
Definition rows := Eval vm_compute in SharedLayout.sample_rows (fun i => 8192 + 64 * Z.of_nat i) ls O None.
Definition loc n := option_map (ImageLines.offset rows) (label_pc ls n).
Definition service name v := match copy_packet name v with
  | Some u => Some (set_bytes (write_at S64 (write_at S64 (bytes u) 4080 4112) 4088 (2 * 2^48)) u)
  | None => None end.
Definition link := mkLinkage loc service (fun _ _ => None).
Definition place : addresses link ls.
Proof.
  refine (ImageLines.build ls rows ltac:(vm_compute;reflexivity) 0 _ link (fun _ => None) _ _).
  - lia.
  - discriminate.
  - intros name pc H. cbn [link symbol_address]. unfold loc. now rewrite H.
Defined.
Definition image x := match x with
  | 15552 => 64 | 15553 => 33
  | 130 => 2 | 132424 => 99 | 256 => 7 | 260 => 1 | 264 => 39 | 268 => 2
  | 16016 | 16976 => 2 | 16704 => 128 | 16705 => 62 | 17664 => 64 | 17665 => 66
  | 15104 | 15112 => 16 | 15105 | 15113 => 59
  | 15118 => 131 | 15120 => 64 | 15121 => 48 | _ => 0 end.
Definition s := set_reg S64 RSI 15120 (set_bytes image initial).
Definition origins := [(Some ("take","c"),16704,16000);(Some ("take","n"),17664,16960)].
Definition Wd := World (fun _ _ => True) (fun _ _ _ => True) (fun _ _ => True)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) origins 2064 (fun _ => Some 15120)
  (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (16,32).
Definition xs := [WInt 4294967303;WInt 8589934631].
Definition c := mkFunctionCall entry_name take xs ArenaEntry.m s.
Fixpoint replay_to (fuel:nat) pc v := match fuel with
 | O => Some (pc,v)
 | S k => match nth_error ls pc with
    | Some (Label (LSym _)) => replay_to k (S pc) v
    | Some (Ins _ _ _ as l) => match file_step place (fun _ => false) pc l v with
      | Some (Go j,t) => replay_to k j t | _ => None end
    | _ => None end end.
Definition at_step k := match label_pc ls entry_name with Some pc => replay_to k pc s | _ => None end.
Definition mach k := match at_step k with Some (_,t) => t | _ => s end.
Lemma arrived k pc : option_map fst (at_step k) = Some pc -> at_step k = Some (pc,mach k).
Proof. unfold mach. destruct (at_step k) as [[i t]|]; [intros [= <-];reflexivity|discriminate]. Qed.
Definition first : plan_item.
Proof. let z := eval vm_compute in (items md) in lazymatch z with ?x :: _ => exact x end. Defined.
Definition callitem := nth 2 (items md) first.
Definition result := Lane DoubleLane (TAtom "answer").
(** The callee returns to line 31 with the result in XMM0. The four
    instructions before the next cut replace the old argument. *)
Example actual : PacketRoot.adapter c = true /\ at_step 49 = Some (30%nat,mach 49) /\
  at_step 50 = Some (156%nat,mach 50) /\ at_step 61 = Some (167%nat,mach 61) /\
  at_step 62 = Some (31%nat,mach 62) /\ at_step 66 = Some (35%nat,mach 66) /\
  get_reg S64 RAX (mach 62) = 0 /\ xmm_bits (mach 62) XMM0 = 4294967313 /\
  word_at (mach 62) (get_reg S64 RBP (mach 62)-8) = 4294967303 /\
  word_at (mach 66) (get_reg S64 RBP (mach 66)-8) = 4294967313 /\
  resumes parts md callitem = [31%nat] /\ cuts parts md 31 = true /\
  firstn 4 (skipn 31 ls) = rfast_result (context callitem) Plan.Registers (channels_of result).
Proof.
  split; [vm_compute;reflexivity|]. do 5 (split; [apply arrived;vm_compute;reflexivity|]).
  repeat split;vm_compute;reflexivity.
Qed.
