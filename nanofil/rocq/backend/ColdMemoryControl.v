(** One provider exports two tables. The first points to two different
    leaves and the second points back to the first leaf. Both tables
    must hold their pointers in the IR while the machine still holds
    zeros in every slot. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Frozen ColdMemory.
From Backend Require FrozenCold.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition data : list object :=
  [(4096,4112,19*2^48+12288,repeat 0 16,[0;0]);
   (16384,16392,19*2^48+20480,repeat 0 8,[0]);
   (8192,8200,3*2^48,repeat 0 8,[]);
   (32768,32776,3*2^48,repeat 0 8,[])].
Definition store0 := words 128 [0;0;512;8;0;768] (words 256 [0;0;512] (storage data [] [])).
Definition pair := [Sym (TAtom "a") 0;Sym (TAtom "b") 0].
Definition single := [Sym (TAtom "a") 0].
Definition provider :=
  [IData (TAtom "left") (LRo (TAtom "export")) 8 pair;
   IData (TAtom "right") (LRo (TAtom "export")) 8 single;
   IData (TAtom "a") (LRo (TAtom "local")) 1 [Zero 8];
   IData (TAtom "b") (LRo (TAtom "local")) 1 [Zero 8]].
Definition resolve n := if name_eqb n (TAtom "a") then Some (512,8192) else
  if name_eqb n (TAtom "b") then Some (768,32768) else None.
Definition first := (4096,map (FrozenCold.target resolve) pair).
Definition second := (16384,map (FrozenCold.target resolve) single).

Example accepted :
  FrozenCold.start data [] store0 [] [] provider resolve 128 (TAtom "left") pair 4096 = true /\
  FrozenCold.start data [] store0 [] [] provider resolve 256 (TAtom "right") single 16384 = true /\
  check data [] store0 [first;second] = true.
Proof. vm_compute. repeat split. Qed.

Example simultaneous : let t := logical data [] store0 [first;second] in
  let slots := [4096;4104;16384] in
  map (read_at S64 (byte_at store0)) slots = [0;0;0] /\
  map (read_at S64 (m_bytes t)) slots = [8192;32768;8192] /\
  map (m_aux t) slots = [Ro (global_id 8192);Ro (global_id 32768);Ro (global_id 8192)].
Proof. vm_compute. repeat split. Qed.

(** The last request repeats the first after a different table intervenes.
    Changing just the second pointer makes the requests incompatible. *)
Example duplicate :
  check data [] store0 [first;second;first] = true /\
  check data [] store0 [first;second;(4096,[8192;8192])] = false.
Proof. vm_compute. split; reflexivity. Qed.
