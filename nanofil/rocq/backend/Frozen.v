(** The recorded words provide the machine bytes and the IR shadow map.
    We start with the ordinary caller slots and warm global pairs and
    follow the captured shadows. A missing edge fails the heap check. *)
From Stdlib Require Import String List ZArith Bool FMapPositive.
From Nanofil Require Import Term Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks.
From Backend Require Import SelectFootprint.
From Backend Require Import HeapCheck.
Import ListNotations.
Open Scope Z_scope.

Definition object := (Z * Z * Z * list Z * list Z)%type.
Definition handle := (Z * Z * Z * list Z)%type.
Definition fn := (Z * Z * Z * Z * Z * Z)%type.
Definition frame := (Z * Z * Z * Z * list Z * list Z)%type.
Definition global := (Z * string * Z * Z * list Z)%type.
Definition base (x : object) := let '(b,_,_,_,_) := x in b.
Definition id b := Oid b O.
Definition region_of (x : object) := let '(b,u,t,_,_) := x in
  mkRegion (id b) u (if Z.testbit t 48 then GlobalData else Heap) Live.
Definition roots (fs : list frame) (gs : list global) :=
  flat_map (fun '(_,_,_,_,ns,vs) => match ns with
    | [n;j;k] => firstn (Z.to_nat (n-j-k)) vs | _ => [] end) fs ++
  flat_map (fun '(_,_,_,b,ws) => match ws with
    | [p;q] => if (p =? b) && (q =? b) then [b] else [] | _ => [] end) gs.
Definition distinct xs := nodup Z.eq_dec (filter (fun x => negb (x =? 0)) xs).
Fixpoint visit (fuel : nat) (data : list object) seen :=
  let rows := filter (fun x => existsb (Z.eqb (base x)) seen) data in
  match fuel with O => rows | S n =>
    let more := distinct (flat_map (fun '(_,_,_,_,ws) => ws) rows ++ seen) in
    if Nat.eqb (length more) (length seen) then rows else visit n data more end.
Definition kind_of t := if Z.testbit t 55 then JumpBuffer else ThreadObject.
Definition retained data fs gs hs :=
  (map (fun x => id (base x)) (visit (List.length data) data (distinct (roots fs gs))),
   map (fun '(b,_,t,_) => (kind_of t,id b)) (hs : list handle)).

Module M := PositiveMap.
Definition store := M.t Z.
Definition index (x : Z) := Z.to_pos (x / 8).
Fixpoint words (p : Z) (ws : list Z) (s : store) := match ws with
  | [] => s | w :: tl => words (p+8) tl (M.add (index p) w s) end.
Fixpoint pack (bs : list Z) := match bs with
  | a::b::c::d::e::f::g::h::tl =>
    fold_right (fun x y => x + 256*y) 0 [a;b;c;d;e;f;g;h] :: pack tl
  | _ => [] end.
Definition install (x : object) s := let '(b,u,t,bs,ws) := x in
  words (t mod 2^48) ws (words (b-16) (u::t::pack bs) s).
Definition storage (data : list object) (hs : list handle) (fs : list fn) :=
  fold_right install
    (fold_right (fun '(b,u,t,ws) => words (b-16) (u::t::ws))
      (fold_right (fun '(b,u,t,f,g,r) => words (b-16) [u;t;f;g;r]) (M.empty Z) fs) hs) data.
Definition byte_at (s : store) x := match M.find (index x) s with
  | None => 0 | Some z => Z.land (Z.shiftr z (8*(x mod 8))) 255 end.
Definition machine_of (s : store) := mkMachine (fun _ => 0) (fun _ => false) (byte_at s)
  (fun x => (8 <=? x) && M.mem (index x) s).
Definition classify (data : list object) (hs : list handle) b :=
  if b =? 0 then CNone else match find (fun x => base x =? b) data with
  | Some (_,_,t,_,_) => object_cap (id b) (Z.testbit t 49)
  | None => match find (fun '(p,_,_,_) => p =? b) hs with
    | Some (_,_,t,_) => Special (kind_of t) (id b)
    | None => External (Term.TInt b) end end.
Definition memory data hs s :=
  let shadow := fold_right (fun '((b,_,_,_,ws) : object) => words b ws) (M.empty Z) data in
  mkMem (byte_at s) (map region_of data) (fun p => if p mod 8 =? 0 then
    match M.find (index p) shadow with Some b => classify data hs b | None => CNone end
    else CNone) (fun _ => None).
Definition check data hs fs frames gs := let s := storage data hs fs in
  heap_ok (retained data frames gs hs) (memory data hs s) (machine_of s).
