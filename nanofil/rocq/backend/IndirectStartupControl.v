(** A loader can write a valid code address into the wrong slot. We
    keep the program and its selected calls fixed while changing one
    word in the initial machine. *)
From Stdlib Require Import List ZArith.
From Backend Require IndirectStartup FastObject WordImage VarImage Joint.
Import ListNotations.
Local Open Scope Z_scope.

Section Fast.
Import FastObject.
Let view := V register entry 135.
Let test := IndirectStartup.check raw view providers T (arm view).
Example swapped : test (input entry 135) = true /\ test (input dst 135) = false /\
  test (input entry 0) = false /\ IndirectStartup.slots raw view providers T Joint.disabled = [].
Proof. vm_compute. repeat split. Qed.

(** Losing the fast label does not change the signature to zero. *)
Example missing : IndirectStartup.header base dst 135 None = Some [(base+16,135);(base+8,dst)].
Proof. vm_compute. reflexivity. Qed.

(** Removing the fast registration leaves the header intact. Requesting
    that call must fail even though the guarded rule selects nothing. *)
Let absent := V (fun _ => None) entry 135.
Example bad_request :
  IndirectStartup.valid raw view providers loc (fun _ => false) T IndirectStartup.calls = true /\
  IndirectStartup.check raw absent providers T IndirectStartup.calls (input entry 135) = true /\
  IndirectStartup.selected raw absent providers
    (IndirectStartup.guarded raw absent providers loc (fun _ => false) T IndirectStartup.calls) = [] /\
  IndirectStartup.valid raw absent providers loc (fun _ => false) T IndirectStartup.calls = false /\
  IndirectStartup.valid raw view providers loc (fun _ => false) T (fun _ _ _ => true) = false.
Proof. vm_compute. repeat split. Qed.
End Fast.

Section Generic.
Import WordImage.
Let test := IndirectStartup.check raw (V 0 dst) providers T (arm 0 dst).
Example adapter : test (input 0 dst) = true /\ test (input 0 0) = false /\
  IndirectStartup.slots raw (V 0 dst) providers T (arm 0 dst) = [base+16;base+8].
Proof. vm_compute. repeat split. Qed.
End Generic.

Section Variadic.
Import VarImage.
Let test := IndirectStartup.check raw (V target) providers T (arm target).
Example private_entry : test (input target) = true /\ test (input dst) = false /\
  IndirectStartup.slots raw (V target) providers T (arm target) = [base+16;base+8;cell].
Proof. vm_compute. repeat split. Qed.
End Variadic.
