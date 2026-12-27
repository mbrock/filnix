(** The three procedures that move long doubles each need
    one free x87 slot. We prove that bound on their emitted
    instructions for every caller. We also exercise the
    boundary by running a copy with seven words on entry
    and then with all eight slots occupied. *)

From Stdlib Require Import List String Bool ZArith.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Poll Amd64Procedure Amd64ProcedureLoop Amd64ProcedureLoopCount
  Amd64ProcedureLoopPoll Amd64ProcedureExtended Amd64AuditDecode
  Amd64AuditExamples Amd64AuditX87.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Emitted procedures

    The copy spills the source value to a temporary and
    reloads it before the destination store. The procedure
    that reuses a check also writes a constant to the
    source object before it starts the copy. *)

Example set_depth : procedure_x87 1 [] set_code set_entry.
Proof. apply (audit_x87_sound 2). vm_compute. reflexivity. Qed.

Example copy_depth : procedure_x87 1 [] (extended_code false) (extended_entry false).
Proof. apply (audit_x87_sound 2). vm_compute. reflexivity. Qed.

Example reuse_depth : procedure_x87 1 [] (extended_code true) (extended_entry true).
Proof. apply (audit_x87_sound 2). vm_compute. reflexivity. Qed.

(** The counting loop never needs a slot. Its slow poll
    changes a header byte and can overwrite the volatile
    registers. It preserves the x87 stack. *)

Example count_depth : procedure_x87 0 [poll_helper] repeat_code repeat_entry.
Proof. apply (audit_x87_sound 2). vm_compute. reflexivity. Qed.

Example poll_depth volatile flags :
  x87_contract [poll_helper] (poll_linkage volatile flags).
Proof.
  intros name v t _ Step. cbn [call_helper poll_linkage] in Step.
  destruct (_ && _); [|discriminate]. now injection Step as <-.
Qed.

(** ## A single free slot

    We leave seven arbitrary words on the caller's stack.
    The copy returns the expected value in memory and leaves
    all seven words in order. With one more word, the load
    has no space and the runner stops. *)

Local Definition with_stack words :=
  set_x87 words (extended_machine extended_source false 8210 12306).

Example seven_occupied hs a b c d e f g :
  let words := [a;b;c;d;e;f;g] in
  match run_extended hs false (with_stack words) with
  | Some (Returned address,t,_) =>
      x87 t = words /\ extended_contents (bytes t) extended_source extended_source /\
      extended_return address t 37
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

Example eight_occupied hs a b c d e f g h :
  run_extended hs false (with_stack [a;b;c;d;e;f;g;h]) = None.
Proof. vm_compute. reflexivity. Qed.

(** ## Rejected procedures

    Each replacement below still decodes. We make the first
    transfer consume a caller word, push a second temporary
    instead of spilling the first, or omit the pop before
    the return. *)

Definition bad_depth pc original replacement :=
  let code := extended_code false in
  nth_error code pc = Some original /\ audit_decode replacement <> None /\
  audit_x87 2 1 [] (at_line code pc replacement) (extended_entry false) = false.

Example cannot_pop_caller :
  bad_depth 29 (ins "fld" "t" [mem 0 "rax"]) (ins "fstp" "t" [mem 0 "rax"]).
Proof. vm_compute. repeat split; discriminate. Qed.

Example cannot_push_twice :
  bad_depth 30 (ins "fstp" "t" [mem (-16) "rbp"]) (ins "fld" "t" [mem (-16) "rbp"]).
Proof. vm_compute. repeat split; discriminate. Qed.

Example cannot_return_with_temporary :
  bad_depth 47 (ins "fstp" "t" [mem 0 "rax"]) (ins "mov" "q" [reg "rax";reg "rax"]).
Proof. vm_compute. repeat split; discriminate. Qed.

(** A back edge must agree with the loop entry. A slow
    poll can run after a matching pair of transfers, but
    it must never see a live temporary. *)

Example balanced_back_edge :
  let load := ins "fld" "t" [mem 0 "rax"] in
  let store := ins "fstp" "t" [mem 0 "rbx"] in
  let back := ins0 "jmp" [sym "loop"] in
  audit_x87 2 1 [] [label "loop";load;store;back] "loop" = true /\
  audit_x87 2 1 [] [label "loop";load;back] "loop" = false.
Proof. vm_compute. split; reflexivity. Qed.

Example empty_at_poll :
  let load := ins "fld" "t" [mem 0 "rax"] in
  let store := ins "fstp" "t" [mem 0 "rbx"] in
  let poll := ins0 "call" [plt poll_helper] in
  let check := fun lines => audit_x87 2 1 [poll_helper]
    (label "start" :: lines ++ [ins0 "ret" []]) "start" in
  check [load;store;poll] = true /\ check [load;poll;store] = false.
Proof. vm_compute. split; reflexivity. Qed.
