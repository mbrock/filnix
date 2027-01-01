(** The caller passes two pointers and two extra arguments to fprintf.
    It passes the integer result to a second function and returns the
    pointer from a third. The three names share one library address. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64Compiled Gimso SelectRuntime
  SelectRep SelectTerms SelectImport SelectIndirectLink.
From Backend Require SelectFamilies SelectDriver SelectStubGetter SelectInline.
From Backend Require Import SelectLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition caller := ir_fn{ "export" "print"(P %"file", P %"fmt") -> (RClass P) {
  @"entry": call %"count" : W = $"fprintf"(P %"file", P %"fmt", W #17, L #83);
    call void $"log"(P %"file", P %"fmt", W %"count");
    call %"answer" : P = $"choose"(P %"fmt", P %"file") => ret %"answer"
} }.
Definition print_fn := ir_fn{ "export" "fprintf"(P %"file", P %"fmt") -> (RClass W) {
  @"entry": %"cursor" : P = VaArgs #16 => ret #0
} }.
Definition log_fn := ir_fn{ "export" "log"(P %"file", P %"fmt") -> RVoid {
  @"entry": %"cursor" : P = VaArgs #16 => ret void
} }.
Definition choose_fn := ir_fn{ "export" "choose"(P %"a", P %"b") -> (RClass P) {
  @"entry": %"cursor" : P = VaArgs #16 => ret %"a"
} }.
Definition md := [IFunc caller].
Definition ge := mkGenv md [] (fun _ _ => None).
Definition row g := Binding (impl_symbol 0 (name_text (fn_name g))) g ge.
Definition table n := if name_eqb n (fn_name print_fn) then Some (row print_fn) else
  if name_eqb n (fn_name log_fn) then Some (row log_fn) else
  if name_eqb n (fn_name choose_fn) then Some (row choose_fn) else None.
Definition code := Eval vm_compute in match force_pieces (Regs.module_code_allocated md) with
  | Some os => output_lines os | None => [] end.
Definition image x := match x with
  | 4081 | 4089 => 16 | 4094 => 131 | 4104 => 231 | 4105 => 3
  | 130 => 2 | 131400 => 17 | _ => 0 end.
Definition input := mkMachine (fun r => match r with
  | RSP => 131400 | RDI => 128 | RDX => 67 | R8 => 91 | _ => 0 end)
  (fun _ => false) image (fun _ => true).
Definition w := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  (fun v _ => accessible S64 4112 v = true /\ word_at v 4112 = 0 /\
    accessible S64 4104 v = true /\ word_at v 4104 = 999)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) [] 1024
  (fun _ => Some 4096) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => true) [] empty_frame (0,0).
(** The library clears only the exception bit. It leaves high bits
    in both RAX and the cell that holds the 32-bit count. *)
Definition reply v x lw := Some (set_reg S64 RAX 258 (set_reg S64 RDX 8
  (set_bytes (write_at S64 (write_at S64 (bytes v) 256 x) 512 lw) v))).
Definition helper n v := if String.eqb n "pizlonated_fprintf" || String.eqb n "pizlonated_log" || String.eqb n "pizlonated_choose"
  then Some (set_reg S64 RAX 4096 (set_reg S64 RDX 4096 v))
  else match get_reg S64 RDX v with
    | 32 => if (word_at v 256 =? 67) && (word_at v 264 =? 91) && (word_at v 272 =? 17) && (word_at v 280 =? 83)
      then reply v (2^32 + 45) 0 else None
    | 24 => if word_at v 272 =? 45 then reply v 0 0 else None
    | 16 => if (word_at v 256 =? 91) && (word_at v 264 =? 67) then reply v 73 4096 else None
    | _ => None end.
Definition runtime code helper := mkLinkage (fun n => match label_pc code n with
  | Some pc => Some (sample_address pc) | None => Some 999 end) helper no_stops.
Definition index_of x := Z.to_nat ((x-4096)/256).
Definition link_for code helper (small : Z.of_nat (List.length code) < 2^48) (outside : label_pc code "shared" = None) :
    addresses (runtime code helper) code.
Proof.
  refine (exact_addresses (runtime code helper) code sample_address (fun x =>
    if Nat.ltb (index_of x) (List.length code) && (sample_address (index_of x) =? x) then Some (index_of x) else None)
    _ _ (fun x => if x =? 999 then Some "shared" else None) _ _).
  - intros pc Bound. change (0 <= 4096 + 256 * Z.of_nat pc < 18446744073709551616). lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold index_of. rewrite sample_inverse, Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - intros x n. destruct (Z.eqb_spec x 999); [|discriminate]. intros E. injection E as <-. subst x.
    cbn [runtime symbol_address]. now rewrite outside.
  - intros n pc At. cbn [runtime symbol_address]. now rewrite At.
Defined.
Definition link := link_for code helper ltac:(reflexivity) eq_refl.

Lemma header : generic_header w 4096 999.
Proof. split; [vm_compute; easy|intros v m H; exact H]. Qed.
Example populated : represents_memory w input (mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None)).
Proof. vm_compute. easy. Qed.
Example linked : SelectLibrary.linked_imports w md link ge table.
Proof.
  split.
  - intros n b. unfold table. destruct (name_eqb n (fn_name print_fn)) eqn:P1;
      [|destruct (name_eqb n (fn_name log_fn)) eqn:P2;
        [|destruct (name_eqb n (fn_name choose_fn)) eqn:P3; [|discriminate]]].
    all: match goal with H : name_eqb ?x _ = true |- _ => apply term_eqb_eq in H; subst x end.
    all: intros [= <-]; split.
    1,3,5: split; [exists caller; eexists; eexists; eexists; split; [now left|]; split; [left; reflexivity|];
      first [left; reflexivity|right; left; reflexivity|right; right; left; reflexivity]|
      repeat split; intros lk align items [Bad|[]]; discriminate].
    all: repeat split; try discriminate.
    all: try solve [intros (f & block & d & [E|[]] & B & I); injection E as <-; destruct B as [<-|[]];
      destruct I as [Bad|[Bad|[Bad|[]]]]; discriminate].
    all: exists 4096,999; split; [reflexivity|]; split; [exact header|].
    all: split; [reflexivity|]; exists "shared"; repeat split; discriminate.
  - intros n f block d args _ [E|[]] B I. injection E as <-. destruct B as [<-|[]].
    destruct I as [Eq|[Eq|[Eq|[]]]]; injection Eq as <- <- <-.
    1: exists (row print_fn).
    2: exists (row log_fn).
    3: exists (row choose_fn).
    all: eexists; split; [reflexivity|]; split; [vm_compute; reflexivity|]; split; [reflexivity|].
    all: split; [split; [vm_compute; lia|reflexivity]|vm_compute; reflexivity].
Qed.
Example rejected_before : ~ SelectImport.linked_imports w md link ge table.
Proof.
  intros [Rows _]. destruct (Rows _ (row print_fn) (eq_refl : table (fn_name print_fn) = _))
    as (_ & _ & _ & _ & _ & _ & _ & Bad & _). discriminate.
Qed.
Example too_short : ~ prefix_ok print_fn [Arg P (Const 0)].
Proof. intros [Bad _]. vm_compute in Bad. lia. Qed.

Section Execution.
Context {rt code} (link : addresses rt code).
Fixpoint run (fuel pc : nat) (v : machine) := match fuel with
  | O => (pc,v)
  | S left' => match nth_error code pc with
    | Some (Label (LSym _)) => run left' (S pc) v
    | Some (Ins op suf operands) => match file_step link (fun _ => false) pc (Ins op suf operands) v with
      | Some (Go j,t) => run left' j t | _ => (pc,v) end
    | _ => (pc,v) end
  end.
Definition finish input := let trace := run 480 5 input in match nth_error code (fst trace) with
  | Some l => file_step link (fun _ => false) (fst trace) l (snd trace)
  | None => None end.
End Execution.
Example through_three_thunks : label_pc code (impl_symbol 12777 "print") = Some 5%nat /\
  match finish link input with Some (Halt (Procedure (Returned 17)),v) =>
    get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = 73 /\ get_reg S64 RCX v = 4096
  | _ => False end.
Proof. vm_compute. easy. Qed.

(** The first double travels in an XMM register and the ninth travels
    on the stack. The library checks the bits of negative zero and a
    NaN with a payload before it overwrites the first result cell. *)
Definition doubles := ir_fn{ "export" "numbers"(P %"fmt") -> (RClass W) {
  @"entry": call %"count" : W = $"printf"(P %"fmt", Double #9223372036854775808,
    Double #1, Double #2, Double #3, Double #4, Double #5, Double #6, Double #7,
    Double #9221120237041090626) => ret %"count"
} }.
Definition double_caller := [IFunc doubles].
Definition double_code := Eval vm_compute in match force_pieces (Regs.module_code_allocated double_caller) with
  | Some os => output_lines os | None => [] end.
Definition printf_fn := ir_fn{ "export" "printf"(P %"fmt") -> (RClass W) {
  @"entry": %"cursor" : P = VaArgs #8 => ret #0
} }.
Definition double_ge := mkGenv double_caller [] (fun _ _ => None).
Definition printf_row := Binding (impl_symbol 0 "printf") printf_fn double_ge.
Definition double_table n := if name_eqb n (fn_name printf_fn) then Some printf_row else None.
Definition double_input := set_bytes (write_at S64 (write_at S64 image 520 23) 584 47) input.
Definition double_helper n v := if String.eqb n "pizlonated_printf"
  then Some (set_reg S64 RAX 4096 (set_reg S64 RDX 4096 v))
  else if (get_reg S64 RDX v =? 8 * 10) && (word_at v 256 =? 67) &&
    (word_at v 264 =? 2^63) && (word_at v 328 =? 2^63 - 2^51 + 66) &&
    (word_at v 520 =? 0) && (word_at v 584 =? 0)
  then reply v 42 0 else None.
Definition double_link := link_for double_code double_helper ltac:(reflexivity) eq_refl.
Example double_linked : SelectLibrary.linked_imports w double_caller double_link double_ge double_table.
Proof.
  split.
  - intros n b. unfold double_table. destruct (name_eqb n (fn_name printf_fn)) eqn:E; [|discriminate].
    apply term_eqb_eq in E. subst n. intros [= <-]. split.
    + split; [exists doubles; eexists; eexists; eexists; split; [now left|]; split; [left; reflexivity|left; reflexivity]|
        repeat split; intros lk align items [Bad|[]]; discriminate].
    + repeat split; try discriminate.
      { intros (f & block & d & [E|[]] & B & I). injection E as <-. destruct B as [<-|[]].
        destruct I as [Bad|[]]. discriminate. }
      exists 4096,999; split; [reflexivity|]; split; [exact header|].
      split; [reflexivity|]; exists "shared"; repeat split; discriminate.
  - intros n f block d args _ [E|[]] B I. injection E as <-. destruct B as [<-|[]].
    destruct I as [Eq|[]]. injection Eq as <- <- <-.
    exists printf_row. eexists; split; [reflexivity|]; split; [vm_compute; reflexivity|]; split; [reflexivity|].
    split; [split; [vm_compute; lia|reflexivity]|vm_compute; reflexivity].
Qed.
Example through_double_thunk : word_at double_input 520 = 23 /\ word_at double_input 584 = 47 /\
  match finish double_link double_input with Some (Halt (Procedure (Returned 17)),v) =>
    get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = 42
  | _ => False end.
Proof. vm_compute. easy. Qed.
