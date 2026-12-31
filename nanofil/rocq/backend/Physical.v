(** The debugger records the mapped suffix of the stack. We leave the
    backing of the missing prefix to the caller and check all other
    addresses independently of that choice. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine.
From Backend Require Import SelectFootprint.
From Backend Require Import HeapCheck Frozen.
Import ListNotations.
Open Scope Z_scope.

Definition mapping := (Z * Z * string * Z * string * Z * string)%type.
Definition stack_map (maps : list mapping) sp :=
  match find (fun '(a,b,_,_,_,_,_) => (a <=? sp) && (sp <? b)) maps with
  | Some (a,b,_,_,_,_,_) => (a,b) | None => (0,0) end.
Definition tls_words (xs : list Z) := match xs with
  | [a;d;p;b] => [(a,d mod 2^64);(p,b)] | _ => [] end.
Definition overlay s (fs : list frame) (gs : list global) origins roots errno singleton hdr sp stack :=
  fold_right (fun '(p,prev,o,_,_,vs) => words p (prev::o::vs))
  (fold_right (fun '(_,_,g,_,ws) => words g ws)
  (fold_right (fun '(p,w) => words p [w]) (words sp stack (words (singleton-16) hdr s))
  (origins ++ roots ++ tls_words errno)) gs) fs.
Definition regfile (xs : list Z) r := nth (Z.to_nat (gpr_index r)) xs 0.
Definition status bits f := Z.testbit bits (match f with
  | CF => 0 | PF => 2 | AF => 4 | ZF => 6 | SF => 7 | OF => 11 end).
Definition physical s regs flags window maps (grow : Z -> bool) :=
  let '(lo,hi) := stack_map maps (regfile regs RSP) in
  mkMachine (regfile regs) (status flags) (byte_at s)
    (fun x => if (lo <=? x) && (x <? hi) then true else
      if (hd 0 window <=? x) && (x <? lo) then grow x else mapped (machine_of s) x).

Lemma stack_backed s regs flags window maps grow :
  let '(lo,hi) := stack_map maps (regfile regs RSP) in
  (forall x, hd 0 window <= x < lo -> grow x = true) ->
  forall x, hd 0 window <= x < hi -> mapped (physical s regs flags window maps grow) x = true.
Proof.
  unfold physical. destruct (stack_map _ _) as [lo hi]. intros Pages x [L H].
  cbn [mapped mkMachine mkMachineX87]. rewrite (proj2 (Z.ltb_lt _ _) H).
  destruct (lo <=? x) eqn:E; [reflexivity|]. apply Z.leb_gt in E.
  rewrite (proj2 (Z.leb_le _ _) L),(proj2 (Z.ltb_lt _ _) E). now apply Pages.
Qed.
Definition low v := read v (get_reg S64 RDI v) - 32768.
Definition backed v := forall x, low v <= x < get_reg S64 RSP v + 8 -> mapped v x = true.
