(** A variadic function adds three to its named argument after taking the
    address of the remaining arguments. We check both words in the
    [[snapshot]] and the caller's return address. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics IRNotation.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled.
From Backend Require Regs Amd64AuditCompiler SelectPromotion.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition take := ir_fn{ "export" "take"(L %"x") -> (RClass L) {
  @"entry": %"cursor" : P = VaArgs #8; %"out" : L = Add %"x", #3 => ret %"out"
} }.
Definition md := [IFunc take].
Definition ls := Eval vm_compute in match force_pieces (Regs.module_code_allocated md) with
  | Some os => Amd64AuditCompiler.output_lines os | _ => [] end.
Definition entry_name := impl_symbol 0 "take".
Definition copy_packet name u := if String.eqb name SelectPromotion.helper && (get_reg S64 RSI u =? 16) then
  let data := write_at S64 (write_at S64 (bytes u) 4096 (word_at u 256)) 4104 (word_at u 264) in
  Some (set_reg S64 RAX 4096 (set_reg S64 RDX 4096 (set_bytes data u))) else None.
Definition initial := mkMachine (fun r => match r with RSP => 132424 | RDI => 128 | RDX => 16
  | RBX => 31 | R12 => 32 | R13 => 33 | _ => 0 end) (fun _ => false) (fun _ => 0) (fun _ => true).
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Plan Regs Amd64Word Amd64Memory Amd64Machine Amd64File SelectRuntime SelectTerms SelectRep SelectDriver Amd64Compiled Amd64AuditCompiler.
From Backend Require Import Amd64ProcedureLoop Amd64Flow.
From Backend Require SelectNamedTarget SelectFunctionGet PacketRoot.
Import ListNotations.
Local Open Scope Z_scope.
Definition parts := Eval vm_compute in match force_pieces (module_code_allocated md) with Some os => os | _ => [] end.
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled Amd64AuditCompiler.
From Backend Require PacketRoot SelectPromotion SharedLayout ImageLines SelectHomes SelectVariadicStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition rows := Eval vm_compute in SharedLayout.sample_rows (fun i => 8192 + 64 * Z.of_nat i) ls O None.
Definition loc n := option_map (ImageLines.offset rows) (label_pc ls n).
Definition pos n := match loc n with Some x => x | _ => 0 end.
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
  | 130 => 2 | 132424 => 99 | 256 => 7 | 260 => 1 | 264 => 39 | 268 => 2
  | 14672 | 15632 => 2 | 15360 => 64 | 15361 => 57 | 16321 => 61
  | 14208 => 64 | 14209 => 33 | 13760 | 13768 => 208 | 13761 | 13769 => 53
  | 13774 => 131 | 13776 => 192 | 13777 => 42 | _ => 0 end.
Definition s := set_reg S64 RSI 13776 (set_bytes image initial).
Definition origins := [(Some ("take","c"),15360,14656);(Some ("take","n"),16320,15616)].
Definition Wd := World (fun _ _ => True) (fun _ _ _ => True) (fun _ _ => True)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) origins 2064 (fun _ => Some 13776)
  (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (16,32).
Definition xs := [WInt 4294967303;WInt 8589934631].
Definition c := mkFunctionCall entry_name take xs ArenaEntry.m s.
Definition args := [Arg L (Tmp (TAtom "x"));Arg L (Tmp (TAtom "tail"))].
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
Example replayed : at_step 24 = Some (5%nat,mach 24) /\ at_step 41 = Some (22%nat,mach 41) /\
  word_at (mach 24) 4096 = 4294967303 /\ word_at (mach 24) 4104 = 8589934631 /\ origin_links Wd link.
Proof.
  do 2 (split; [apply arrived;vm_compute;reflexivity|]).
  do 2 (split; [vm_compute;reflexivity|]).
  intros n which o info [E|[E|[]]]; injection E as <- <- <- <-; split; vm_compute; reflexivity.
Qed.
Lemma space x : metadata Wd x -> 768 <= x < 98304.
Proof.
  intros [Free|[(o & info & (key & [E|[E|[]]]) & Range)|[(n & b & Row & Span)|(? & BadOpaque & _)]]]; try contradiction.
  - change (2048 <= x < 2064) in Free. lia.
  - injection E as _ <- <-. lia.
  - injection E as _ <- <-. lia.
  - injection Row as <-. unfold function_bytes in Span. lia.
Qed.
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Maps Evidence Single.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled Amd64AuditCompiler
  Located LocatedAllocation SelectDriver SelectStack SelectReturn SelectInv SelectLiveness PacketBodyCut.
From Backend Require PacketRoot SelectGenericSend SelectHomes SelectVariadicStep SelectInstall SelectRetained OpenLocated.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition ge := mkGenv md [] free_res.
Definition m := ArenaEntry.m.
Definition t := SelectVariadicStep.promoted m xs 4096.
Definition ys := [WInt 4294967303; SelectVariadicStep.hidden m xs 4096].
Definition b := mach 24.
Definition inner := mkFunctionCall (impl_symbol 135 "take") (SelectHomes.private_body take) ys t b.
Definition pm := lo_place (layout_of md) take.
Definition first : plan_item.
Proof. let z := eval vm_compute in (items md) in lazymatch z with ?x :: _ => exact x end. Defined.
Definition rc := context first.
Definition im := match SelectHomes.body_image take (lowered first) rc with Some z => z | None => SelectInstall.start_image (fun _ => SelectInstall.Zero) end.
Definition st := SelectHomes.seed link inner im pm (SelectRetained.body_sources take) (bindings (call_function inner) ys).
Definition entered := mkLConfig (mkLFrame take st [] None (Enter (TAtom "entry") None)) [] t (-1).
Definition fr : Semantics.frame.
Proof. let z := eval vm_compute in (call_frame take xs) in lazymatch z with Some ?x => exact x end. Defined.
Definition begin := mkConfig fr [] m (-1).
Definition pre := mkLConfig (Located.placed fr st) [] m (-1).
Definition step_cfg l := match Semantics.step ge (config_of (layout_of md) l) with Next z => z | _ => begin end.
Definition cut := mkLConfig (Located.placed (c_frame (step_cfg entered)) st) [] t (c_fuel (step_cfg entered)).
From Backend Require Import Amd64AllocatedHome.
Definition v := mach 41.
Definition after_va h := match h with HReg HR11 => CWord (WInt 4104) | HSlot 32 => CCap (Ro (new_id m 4096)) | _ => st h end.
Definition final_st h := match h with HReg HR10 => CWord (WInt 4294967306) | _ => after_va h end.
Definition advance l homes := mkLConfig (Located.placed (c_frame (step_cfg l)) homes) [] t (c_fuel (step_cfg l)).
Definition mid := advance cut after_va.
Definition fuel := Eval vm_compute in (c_fuel (step_cfg mid)).
Definition last := mkLConfig (mkLFrame take final_st [] None (Exec (TAtom "entry") [] (JRet (Tmp (TAtom "out"))))) [] t fuel.
