(** A function can return to an address outside the linked image while a
    local object still occupies its stack frame. We run the public adapter
    through the final return and save the machine state for comparison with the IR. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics Runtime ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage MachineReplay LMachine LIR BLive.
From Backend Require BTied Ledger History LockHelpers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition text := Eval vm_compute in listing BLive.md.
Definition file0 := File BLive.md text _ (layout text 500000 ltac:(vm_compute; easy) eq_refl) BLive.ge (fun _ => None).
Definition fs (_:Fin.t 1) := file0.
Definition z : Fin.t 1 := Fin.F1.
Definition loc x := option_map (fun n => (z,n)) (line_at (addr file0) x).
Definition rel (_:Fin.t 1) (_:string) : option Z := None.
Definition label n := match label_pc text n with Some p => p | _ => 0%nat end.
Definition entry := Eval vm_compute in label ".Lowner..generic".
Definition fast := Eval vm_compute in label "pizlonatedFIP1_owner".
Definition object := Eval vm_compute in pc 500000 (label "pizlonatedFO_owner") + 16.
Definition data := fold_left row [(object-16,object);(object-8,object+131*2^48);(object,pc 500000 fast);
  (object+8,pc 500000 entry);(object+16,1)] initial_bytes.
Definition start := set_reg S64 RDX 0 (set_reg S64 RSI object (set_bytes data input)).
Definition call := mkFunctionCall ".Lowner..generic" f [] m0 start.
Definition trace n := replay fs loc rel n [] z entry start.
Definition state n := match trace n with Some (_,_,_,s) => s | _ => start end.
Definition before := state 29.
Definition last_step := FunctionImage.step fs loc rel z 50 (fun _ => false) (ins0 "ret" []) before.
Definition after := match last_step with Some (_,s) => s | _ => start end.
Lemma replayed n : option_map (fun '(l,i,p,_) => (l,i,p)) (trace n) = Some ([],z,50%nat) ->
  reaches fs loc rel z call [] z 50 (state n).
Proof.
  unfold state. destruct (trace n) as [[[[l i] p] v]|] eqn:E; [|discriminate]. intros [= -> -> ->].
  unfold trace in E. refine (MachineReplay.sound fs loc rel z call n [] z entry start _ [] z 50 v E). apply begin_at. vm_compute. reflexivity.
Qed.
Lemma terminal (a:option (@FunctionImage.action 1 * machine)) : option_map fst a = Some (done (Procedure (Returned 42))) ->
  a = Some (done (Procedure (Returned 42)),match a with Some (_,v) => v | _ => start end).
Proof. destruct a as [[why v]|]; [intros [= ->];reflexivity|discriminate]. Qed.
Lemma machine_return : reaches fs loc rel z call [] z 50 before /\ nth_error text 50 = Some (ins0 "ret" []) /\
  FunctionImage.step fs loc rel z 50 (fun _ => false) (ins0 "ret" []) before = Some (done (Procedure (Returned 42)),after).
Proof.
  split; [apply (replayed 29); vm_compute; reflexivity|]. split; [reflexivity|].
  apply (terminal last_step). vm_compute. reflexivity.
Qed.
Definition world0 := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  (fun v _ => accessible S32 32 v = true) (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) [] 2064
  (fun n => if name_eqb n (fn_name f) then Some object else None)
  (fun _ => False) (fun _ _ => False)
  (fun n => if name_eqb n (fn_name f) then Some (1,pc 500000 fast) else None)
  (fun _ => false) [] empty_frame (lo,hi).
Lemma meta : metadata_kept world0 start after.
Proof.
  set (xs := List.app (map (fun i => 2048+Z.of_nat i) (seq 0 16)) (map (fun i => 508064+Z.of_nat i) (seq 0 40))).
  assert (Check : forallb (fun n => bytes after n =? bytes start n) xs = true) by (vm_compute;reflexivity).
  intros x X. split; [|vm_compute;reflexivity].
  assert (R : 2048 <= x < 2064 \/ 508064 <= x < 508104).
  { destruct X as [S|[(o & info & (key & []) & _)|[(n & b & Found & Range)|(b & Bad & _)]]]; [now left| |contradiction].
    change ((if name_eqb n (fn_name f) then Some 508080 else None) = Some b) in Found.
    destruct (name_eqb _ _); [injection Found as <-|discriminate]. unfold function_bytes in Range. lia. }
  apply forallb_forall with (x:=x) in Check; [now apply Z.eqb_eq|].
  unfold xs. rewrite in_app_iff. destruct R; [left;apply in_map_iff; exists (Z.to_nat (x-2048))|right;apply in_map_iff;exists (Z.to_nat (x-508064))];rewrite in_seq;lia.
Qed.
