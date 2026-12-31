(** Three files share two data objects. We place the emitted listings
    at distinct addresses and install a helper that writes through
    the second pointer. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Ops Semantics Validate ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEdge FunctionImage LData.
From Backend Require MachineReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
(** The getter supplies the function object, and the helper checks the prior write. *)
Definition dye := "pizlonatedFIP1065_dye".
(** The helper inspects its input before writing the final value. *)
Definition helper n v := if String.eqb n "pizlonated_dye" then
  Some (set_reg S64 RAX 12288 (set_reg S64 RDX 12288 v)) else
  if String.eqb n dye && (get_reg S64 RDX v =? 8192) && (get_reg S64 RCX v =? 8192) && (word_at v 8192 =? 29)
  then Some (set_reg S64 RAX 0 (set_bytes (write_at S64 (bytes v) (get_reg S64 RDX v) 73) v)) else None.
(** A fixed stride lets each file recover a line number from its address. *)
Definition pc off p := off + 128*Z.of_nat p.
(** Local labels take precedence over the two library symbols. *)
Definition symbols ls off n := match label_pc ls n with
  | Some p => Some (pc off p) | None => if String.eqb n dye then Some 16384 else
    if String.eqb n "pizlonated_dye" then Some 16400 else None end.
(** The runtime has no other external calls to resolve. *)
Definition runtime ls off := mkLinkage (symbols ls off) helper (fun _ _ => None).
(** The reverse lookup rejects addresses between lines and outside this file. *)
Definition layout (ls : list line) off (ok : 0 <= off /\ pc off (List.length ls) < size_modulus S64)
    (absent : label_pc ls dye = None) : addresses (runtime ls off) ls.
Proof.
  refine (exact_addresses _ ls (pc off)
    (fun x => if (off <=? x) && (x <? pc off (List.length ls)) && ((x-off) mod 128 =? 0)
      then Some (Z.to_nat ((x-off)/128)) else None) _ _
    (fun x => if x =? 16384 then Some dye else None) _ _).
  - unfold pc in *. intros. lia.
  - unfold pc. intros x k. pose proof (Z.div_mod (x-off) 128 ltac:(lia)) as DM.
    pose proof (Z.mod_pos_bound (x-off) 128 ltac:(lia)) as MB. destruct (_ && _) eqn:E.
    + rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt,Z.eqb_eq in E. split; [intros [= <-]; lia|intros [I J]; f_equal; lia].
    + rewrite !andb_false_iff,Z.leb_gt,Z.ltb_ge,Z.eqb_neq in E. split; [discriminate|lia].
  - intros x n. destruct (x =? 16384) eqn:E; [|discriminate]. intros [= <-]. apply Z.eqb_eq in E. subst x.
    split; [cbn [runtime symbol_address]; unfold symbols; rewrite absent; reflexivity|assumption].
  - intros n p H. cbn [runtime symbol_address]. unfold symbols. now rewrite H.
Defined.
(** The saved pointer and the write destination refer to distinct globals. *)
Definition p := mkPtr 4096 (Obj (global_id 4096)).
(** Both writes target the second address. *)
Definition q := mkPtr 8192 (Obj (global_id 8192)).
(** The loader assigns a distinct name to each pointer. *)
Definition globals := [(TAtom "first_data",p);(TAtom "second_data",q)].
(** All three environments publish the same two names. *)
Definition ga := mkGenv ma globals free_res.
(** The worker sees the same objects as the root. *)
Definition gb := mkGenv mb globals free_res.
(** The override also uses the shared table when it calls the helper. *)
Definition gc := mkGenv mc globals free_res.
(** The first address range holds the root's instructions. *)
Definition A := File ma a _ (layout a 200000 ltac:(vm_compute; easy) eq_refl) ga (fun _ => None).
(** The wrapper and worker occupy the next range together. *)
Definition B := File mb b _ (layout b 300000 ltac:(vm_compute; easy) eq_refl) gb (fun _ => None).
(** The last range holds the override's instructions. *)
Definition C := File mc c _ (layout c 400000 ltac:(vm_compute; easy) eq_refl) gc (fun _ => None).
(** The replay starts in the first file. *)
Definition i : Fin.t 3 := Fin.F1.
(** The first crossing enters the wrapper's file. *)
Definition j : Fin.t 3 := Fin.FS Fin.F1.
(** The second crossing enters the override's file. *)
Definition k : Fin.t 3 := Fin.FS (Fin.FS Fin.F1).
(** The image resolves each index in the call history to its compiled file. *)
Definition files (t:Fin.t 3) := if Fin.eq_dec t i then A else if Fin.eq_dec t j then B else C.
(** Every file can therefore use the same proof of global registration. *)
Lemma shared ix : ge_globals (SelectCrossEdge.env (files ix)) = globals.
Proof. unfold files. repeat destruct (Fin.eq_dec _ _); reflexivity. Qed.
(** The image looks up program counters in file order. *)
Definition locate x := match line_at (addr A) x with Some p => Some (i,p) | None =>
  match line_at (addr B) x with Some p => Some (j,p) | None => option_map (fun q => (k,q)) (line_at (addr C) x) end end.
(** The two compiled calls jump directly to the provider's entry label. *)
Definition reloc t n := if Fin.eq_dec t i then
  if String.eqb n "pizlonatedFI12770_wrap" then Some (pc 300000 5) else None
  else if Fin.eq_dec t j then if String.eqb n "pizlonatedFI1065_paint" then Some (pc 400000 5) else None
  else symbol_address (rt C) n.
(** Each pair initializes one machine word at the given address. *)
Definition row (m:byte_map) (p:Z*Z) := write_at S64 m (fst p) (snd p).
(** Each origin records the root count and the number of local objects. *)
Definition origin ls off name roots locals :=
  let sym suffix := match symbols ls off (".L" ++ name ++ suffix)%string with Some v => v | _ => 0 end in
  let info := sym "..forigin_c" in [(sym "..origin_c",info);(info+16,roots);(info+40,locals)].
(** The root publishes both of its emitted origin records. *)
Definition root_origins := Eval vm_compute in map (fun which =>
  let sym prefix := match symbols a 200000 (".Lroot.." ++ prefix ++ which)%string with Some v => v | _ => 0 end in
  (Some ("root",which),sym "origin_",sym "forigin_")) ["c";"n"].
(** The initial bytes include the caches, object headers and return address. *)
Definition initial_bytes := fold_left row ([(16,4096);(24,4096);(48,8192);(56,8192);(2048,2064);(2056,7*2^48);
    (128,65536);(131400,42);(4080,4104);(4096,61);(8176,8200);(8192,17);
    (12280,36028797018963968+12288);(12288,16384);(12304,1065)] ++
    flat_map (fun '(key,o,info) => [(o,info);(info+16,2)]) root_origins ++ origin b 300000 "wrap" 2 0 ++ origin b 300000 "worker" 3 1 ++
    origin c 400000 "paint" 1 0) (fun _ => 0).
(** Each argument starts with matching address and lower registers. *)
Definition input := mkMachine (fun r => match r with RSP => 131400 | RDI => 128 | RDX | RCX => 4096 | R8 | R9 => 8192 | _ => 0 end)
  (fun _ => false) initial_bytes (fun _ => true).
(** The replay begins at the root's entry with an empty call history. *)
Definition run n := MachineReplay.replay files locate reloc n [] i 5 input.
