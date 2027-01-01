(** A long call passes arguments in registers and on the stack.
    The thunk copies them into the thread's two arrays. We check
    both arrays before the library returns a pointer. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64Compiled Gimso SelectRuntime
  SelectRep SelectTerms SelectImport SelectIndirectLink SelectLibrary.
From Backend Require SelectCrossRun.
From Backend Require Import SelectDriver SelectInvoke SelectFamilies.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition caller := ir_fn{ "export" "wide"(P %"p") -> (RClass P) {
  @"entry": call %"total" : L = $"c_big"(L #1,L #2,L #3,L #4,L #5,L #6,L #7,L #8,L #9,
      L #10,L #11,L #12,L #13,L #14,L #15,L #16,L #17,L #18);
    call %"answer" : P = $"pick"(L %"total",W #2,L #3,L #4,L #5,L #6,L #7,L #8,L #9,
      L #10,L #11,L #12,L #13,L #14,L #15,L #16,P %"p") => ret %"answer"
} }.
Definition big := ir_fn{ "export" "c_big"(L %"x") -> (RClass L) {
  @"entry": %"cursor" : P = VaArgs #8 => ret %"x"
} }.
Definition pick := ir_fn{ "export" "pick"(L %"x",W %"y") -> (RClass P) {
  @"entry": %"cursor" : P = VaArgs #16 => ret %"cursor"
} }.
Definition md := [IFunc caller].
Definition ge := mkGenv md [] (fun _ _ => None).
Definition row g := Binding (impl_symbol 0 (name_text (fn_name g))) g ge.
Definition table n := if name_eqb n (fn_name big) then Some (row big) else
  if name_eqb n (fn_name pick) then Some (row pick) else None.
Definition code := Eval vm_compute in match force_pieces (Regs.module_code_allocated md) with
  | Some os => output_lines os | None => [] end.
(** The auxiliary array starts with nonzero bytes. A thunk that
    forgets to clear an integer's slot will leave them there. *)
Definition image x := if (512 <=? x) && (x <? 656) then 255 else match x with
  | 4081 | 4089 => 16 | 4094 => 131 | 4104 => 231 | 4105 => 3
  | 130 => 2 | 131400 => 17 | _ => 0 end.
Definition input := mkMachine (fun r => match r with
  | RSP => 131400 | RDI => 128 | RDX => 8008 | RCX => 8000 | _ => 0 end)
  (fun _ => false) image (fun _ => true).
Definition world_for fast := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  (fun v _ => accessible S64 4112 v = true /\ word_at v 4112 = 0 /\
    accessible S64 4104 v = true /\ word_at v 4104 = 999)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) [] 1024
  (fun _ => Some 4096) (fun _ => False) (fun _ _ => False) fast (fun _ => true) [] empty_frame (0,0).
Definition w := world_for (fun _ => None).
Definition cells v (n : nat) := forallb (fun i => let j := Z.of_nat i in
  (word_at v (256 + 8*j) =? if Nat.eqb n 18 then j+1 else match j with 0 => 171 | 16 => 8008 | _ => j+1 end) &&
  (word_at v (512 + 8*j) =? if Nat.eqb n 17 && (j =? 16) then 8000 else 0)) (seq 0 n).
Definition reply v x lw := Some (set_reg S64 RAX 0 (set_reg S64 RDX 8
  (set_bytes (write_at S64 (write_at S64 (bytes v) 256 x) 512 lw) v))).
Definition helper n v := if String.eqb n "pizlonated_c_big" || String.eqb n "pizlonated_pick"
  then Some (set_reg S64 RAX 4096 (set_reg S64 RDX 4096 v))
  else match get_reg S64 RDX v with
    | 144 => if cells v 18 then reply v 171 0 else None
    | 136 => if cells v 17 then reply v 8024 8000 else None
    | _ => None end.
Definition rt := mkLinkage (fun n => match label_pc code n with
  | Some pc => Some (sample_address pc) | None => Some 999 end) helper no_stops.
Definition index_of x := Z.to_nat ((x-4096)/256).
Definition link : addresses rt code.
Proof.
  refine (exact_addresses rt code sample_address (fun x =>
    if Nat.ltb (index_of x) (List.length code) && (sample_address (index_of x) =? x) then Some (index_of x) else None)
    _ _ (fun x => if x =? 999 then Some "shared" else None) _ _).
  - intros pc Bound. vm_compute in Bound. change (0 <= 4096 + 256 * Z.of_nat pc < 18446744073709551616). lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold index_of. rewrite sample_inverse, Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - intros x n. destruct (Z.eqb_spec x 999); [|discriminate]. intros E. injection E as <-. subst x. vm_compute. easy.
  - intros n pc At. cbn [rt symbol_address]. now rewrite At.
Defined.

Example c_big_linked : linked_imports_for true w md link ge table /\ long_generic w.
Proof.
  split; [|intros n sig dest; discriminate]. split.
  - intros n b. unfold table. destruct (name_eqb n (fn_name big)) eqn:B;
      [|destruct (name_eqb n (fn_name pick)) eqn:P; [|discriminate]].
    all: match goal with H : name_eqb ?x _ = true |- _ => apply term_eqb_eq in H; subst x end.
    all: intros [= <-]; split.
    1,3: split; [exists caller; eexists; eexists; eexists; split; [now left|]; split; [left; reflexivity|];
      first [left; reflexivity|right; left; reflexivity]|repeat split; intros lk align items [Bad|[]]; discriminate].
    all: repeat split; try discriminate.
    all: try solve [intros (f & block & d & [E|[]] & Block & I); injection E as <-; destruct Block as [<-|[]];
      destruct I as [Bad|[Bad|[]]]; discriminate].
    all: exists 4096,999; split; [reflexivity|]; split; [split; [vm_compute; easy|intros v m H; exact H]|].
    all: split; [reflexivity|]; exists "shared"; repeat split; discriminate.
  - intros n f block d args _ [E|[]] B I. injection E as <-. destruct B as [<-|[]].
    destruct I as [Eq|[Eq|[]]]; injection Eq as <- <- <-.
    1: exists (row big).
    2: exists (row pick).
    all: eexists; split; [reflexivity|]; split; [vm_compute; reflexivity|]; split; [reflexivity|].
    all: split; [split; [vm_compute; lia|reflexivity]|right; vm_compute; reflexivity].
Qed.

Definition at_library pc v n := nth_error code pc = Some (ins "call" "q" [ind (mem 8 "rsi")]) /\
  get_reg S64 RSI v = 4096 /\ get_reg S64 RDX v = 8 * Z.of_nat n /\ cells v n = true.

Example transfer : label_pc code (impl_symbol 1073 "wide") = Some 5%nat /\
  match SelectCrossRun.execute link 169 5 input with
  | Some (Go i,u) => at_library i u 18 /\ match SelectCrossRun.execute link 166 i u with
    | Some (Go j,t) => at_library j t 17 /\ match SelectCrossRun.execute link 165 j t with
      | Some (Halt (Procedure (Returned 17)),v) =>
        get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = 8024 /\ get_reg S64 RCX v = 8000
      | _ => False end
    | _ => False end
  | _ => False end.
Proof. vm_compute. easy. Qed.

(** The two thunks share a signature word. If we change just the
    argument code, the checker must refuse the call. *)
Definition inspect x := match action x with
  | Instruction ord eb off op => match decode_named (unmark op) with
    | Some (i,d,TEntry n (SigNever r k),args) =>
      let changed := named_op i d (TEntry n (SigNever r (k+1))) args in
      let bad := Item (index x) (fn x) (lowered x) (context x) (Instruction ord eb off changed) in
      [(fam_long md x,fam_outside md x,fam_long md bad)]
    | _ => [] end
  | _ => [] end.
Example both_calls : flat_map inspect (items md) = repeat (true,false,false) 2.
Proof. vm_compute. reflexivity. Qed.

Example long_safe : memory_safe OpenIR.E_safe (honest w) (from_entry (ready w) caller)
    FileCall.owned (links_for true OpenIR.E_safe w table) (sites w) md code.
Proof.
  apply safe_long_entry; [intro Needed; discriminate|exact (proj2 c_big_linked)|vm_compute; reflexivity|now left| |].
  - exists (fun _ => true). split; [reflexivity|]. split.
    + intros f [E|[]]. injection E as <-. reflexivity.
    + split; [|vm_compute; easy]. intros f p r bs b i [E|[]]. injection E as <-.
      intros _ _ _ [<-|[]] [<-|[<-|[]]]; exact I.
  - exists (match force_pieces (module_code_allocated md) with Some os => os | None => [] end).
    vm_compute. easy.
Qed.

Example oversized : long_capable CVoid (repeat (Arg L (Const 1)) 33) = false.
Proof. vm_compute. reflexivity. Qed.
Example floating : long_capable CVoid (Arg Double (Const 0) :: repeat (Arg L (Const 1)) 16) = false.
Proof. vm_compute. reflexivity. Qed.
Example local_frame : let program := [IFunc ir_fn{ "export" "local"() -> (RClass L) {
  @"entry": alloca "cell" 8;
    call %"total" : L = $"c_big"(L #1,L #2,L #3,L #4,L #5,L #6,L #7,L #8,L #9,
      L #10,L #11,L #12,L #13,L #14,L #15,L #16,L #17,L #18) => ret %"total"
} }] in existsb (fun x => match action x with
  | Instruction _ _ _ op => match decode_named (unmark op) with
    | Some (_,_,TEntry _ (SigNever _ _),_) => true | _ => false end
  | _ => false end) (items program) = true /\ existsb (fam_long program) (items program) = false.
Proof. vm_compute. easy. Qed.
Example fast_binding : forall sig, ~ linked_imports_for true (world_for (fun _ => Some (sig,999))) md link ge table.
Proof.
  intros sig [Rows _]. destruct (Rows (fn_name big) (row big) eq_refl)
    as (_ & _ & _ & _ & _ & _ & _ & _ & Bad & _). discriminate.
Qed.
Example printf_numeric : let args := [Arg P (Const 0); Arg W (Const 17)] in
  generic_capable (CResult (TAtom "count") W) args = true /\ long_capable (CResult (TAtom "count") W) args = false.
Proof. split; [reflexivity|apply capable_apart; reflexivity]. Qed.
