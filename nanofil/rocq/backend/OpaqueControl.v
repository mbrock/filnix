(** Only the two words below the function are mapped. The test leaves
    its entry points and signature unreadable. *)
From Stdlib Require Import List ZArith.
From Backend Require Import Amd64Machine Frozen EntryOpaque.
Import ListNotations.
Local Open Scope Z_scope.

Definition header := words 4080 [4096;4096+131*2^48] (M.empty Z).
Definition bare := machine_of header.
Definition none := memory [] [] header.

Example header_only : check [4096] ([],[]) none bare = true /\ mapped bare 4096 = false.
Proof. split; reflexivity. Qed.

Example unreferenced : check [4096] ([],[]) none (machine_of (words 4088 [0] header)) = false /\
  check [4096] ([],[]) none (machine_of (words 4080 [4096] (M.empty Z))) = false.
Proof. split; reflexivity. Qed.

(** Moving a payload or its shadow by one word makes the last eight
    bytes overlap the first header word. The header itself stays intact. *)
Definition payload p := bounds ([id p],[]) (memory [(p,p+8,0,[],[])] [] header) bare 4096.
Definition shadow q := bounds ([id 1024],[]) (memory [(1024,1032,q,[],[])] [] header)
  (machine_of (words 1016 [q] header)) 4096.

Example overlap : payload 4072 = true /\ payload 4080 = false /\
  shadow 4072 = true /\ shadow 4080 = false.
Proof. repeat split; reflexivity. Qed.

(** Two retained slots refer to one function. Dropping the registration
    must fail even though both shadow entries still name the same header. *)
Definition slots := [(1024,1040,2048,repeat 0 16,[4096;4096])].
Definition image := install (hd (0,0,0,[],[]) slots) header.
Definition test rows := check rows ([id 1024],[]) (memory slots [] image) (machine_of image).
Example membership : test [4096] = true /\ test [8192] = false /\ test [] = false /\
  check [] ([],[]) none bare = true.
Proof. repeat split; reflexivity. Qed.

(** A second valid header does not authorize a different lower in the
    second physical slot. The loader must match the frozen shadow. *)
Definition two := words 8176 [8192;8192+131*2^48] image.
Definition physical s := HeapCheck.heap_ok ([id 1024],[]) (memory slots [] image) (machine_of s).
Example exact_lower : check [8192] ([id 1024],[]) (memory slots [] image) (machine_of two) = false /\
  physical two = true /\ physical (words 2056 [8192] two) = false.
Proof. repeat split; reflexivity. Qed.
