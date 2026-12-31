(** GNU Hello and bzip2 enter main with a thread and a jump buffer
    reachable from ordinary slot 3. The addresses come from one native
    run of each program, and no theorem depends on them.
    We reconstruct the headers and
    nonzero shadow words from each native heap walk. The walks did
    not record the scalar bytes or the raw addresses in the data. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Values.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  SelectFootprint HandleHeader.
Import ListNotations.
Local Open Scope Z_scope.

(** The two heaps share most offsets. The jump buffer, the object that
    points to it and that object's shadow array occupy different offsets. *)
Record capture := Capture { origin : Z; main : Z; holder : Z; shadow : Z; jump : Z }.
Definition hello := Capture 137095096041472 101046404261920 137095097237776 137095097254144 137095097270544.
Definition bzip2 := Capture 125330685689856 103672994715664 125330686968080 125330686902784 125330686984464.

Definition thread c := origin c + 532544.
Definition root c := origin c + 1577488.

(** Each row gives the lower, upper, auxiliary address and flag bits.
    The function and both handles have empty bounds. *)
Definition nodes c := let p := origin c in
  [(main c,main c,main c,131); (thread c,thread c,thread c,12544);
   (jump c,jump c,jump c,896);
   (p+1065200,p+1065216,p+1097952,0); (p+1081616,p+1081696,0,0);
   (p+1114384,p+1114432,p+1130736,0); (p+1065232,p+1065248,0,0);
   (p+1130800,p+1130832,0,0); (p+1147120,p+1147184,0,0);
   (p+1065264,p+1065280,0,0); (root c,p+1579984,p+1580032,0);
   (holder c,holder c+112,shadow c,0); (p+1068720,p+1068736,0,0);
   (p+1068592,p+1068608,0,0); (p+1068624,p+1068640,0,0);
   (p+1065488,p+1065504,0,0); (p+1065424,p+1065440,0,0);
   (p+1065456,p+1065472,0,0)].

Definition edges c := let p := origin c in let a := p+1580032 in
  [(p+1097952,p+1081616); (p+1130736,p+1065232); (p+1130744,p+1130800);
   (p+1130752,p+1147120); (p+1130760,p+1065264);
   (a,root c); (a+16,root c); (a+728,thread c); (a+744,root c); (a+752,root c);
   (a+784,holder c); (a+1312,root c); (shadow c,jump c)].

Definition snapshot c :=
  let words := flat_map (fun row => let '(b,e,a,f) := row in
    [(b-16,e);(b-8,a+f*2^48)]) (nodes c) ++ edges c in
  mkMachine (fun _ => 0) (fun _ => false)
    (fold_right (fun pair mem => write_at S64 mem (fst pair) (snd pair)) (fun _ => 0) words)
    (fun _ => true).

(** We follow the shadow words in the machine. The thread passes the
    first byte test, whereas the jump buffer fails it immediately. *)
Definition observed c := let v := snapshot c in let word := read_at S64 (bytes v) in
  let a := word (root c-8) in let t := word (a+728) in
  let j := word (word (word (a+784)-8)) in
  t = thread c /\ j = jump c /\ function_header v (main c) /\
  accepts v ThreadObject t t /\ accepts v JumpBuffer j j /\
  Z.land (read_at S8 (bytes v) (t-2)) 132 = 0 /\
  Z.land (read_at S8 (bytes v) (t-1)) 7 <> 0 /\
  Z.land (read_at S8 (bytes v) (j-2)) 132 <> 0.

Example hello_headers : observed hello.
Proof. vm_compute. repeat split; easy. Qed.

Example bzip2_headers : observed bzip2.
Proof. vm_compute. repeat split; easy. Qed.

Example wrong_kind : ~ header (snapshot hello) JumpBuffer (thread hello).
Proof. intros (_ & _ & _ & Tag). vm_compute in Tag. discriminate. Qed.

Example shifted_address : ~ accepts (snapshot bzip2) JumpBuffer (jump bzip2) (jump bzip2+1).
Proof. intros [_ Eq]. vm_compute in Eq. discriminate. Qed.
