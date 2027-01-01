(** The theorems of ResultArea.v would say nothing if no compiled code ran
    through them. Here we compile two functions. The first calls the second,
    which calls [setjmp] and returns two pointers. We run the lines of the
    compiled file from the caller's reservation to the callee's frame and find
    the same address on both sides.

    The run stops before the callee calls [setjmp]. The world of
    SetjmpExitLoop.v runs the exits of this callee from a machine that we
    write down by hand. We have not joined the two runs. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout EmitInst Regs Amd64ProcedureLoop Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64StaticUsesLines.
From Backend Require Amd64Compiled.
From Backend Require Import Amd64SetjmpRestore SetjmpExitLoop SetjmpExit SetjmpResult ResultRow ResultArea ResultExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two functions

    The caller passes on its two pointers and reads both results. We keep the
    assembly of the whole file, as the compiler writes it. *)
Definition both := CTuple [(TAtom "x",P);(TAtom "y",P)].
Definition handed := [Arg P (Tmp (TAtom "a"));Arg P (Tmp (TAtom "p"))].
Definition reader := mkFunc (TAtom "reads") (TAtom "export") RVoid [(P,TAtom "a");(P,TAtom "p")]
  [mkBlock (TAtom "start") [] [Call both (Global (TAtom "both_held")) handed] JRetVoid].
Definition pair := [IFunc reader;IFunc both_held].
Definition pair_code := Eval vm_compute in match Amd64Compiled.force_pieces (module_code_allocated pair) with Some os => output_lines os | None => [] end.
Definition context f := match lower_function (module_symbols pair) f with Some p => allocated_context (module_symbols pair) f p | None => None end.

(** ## The machine

    The file starts at address 1048576, with one address for each line. The
    caller's frame is at 60064, and the thread is at 8192 with a stack limit
    of 40000. *)
Definition start_at := 1048576.
Definition pair_runtime := mkLinkage (fun n => match label_pc pair_code n with Some k => Some (start_at + Z.of_nat k) | None => Some 4096 end) (fun _ _ => None) no_stops.
Definition pair_layout : addresses pair_runtime pair_code.
Proof.
  refine (exact_addresses _ pair_code (fun k => start_at + Z.of_nat k)
    (fun x => if (start_at <=? x) && (x <? start_at + Z.of_nat (List.length pair_code)) then Some (Z.to_nat (x-start_at)) else None) _ _ (fun _ => None) _ _).
  - intros k K. change (List.length pair_code) with 388%nat in K. unfold start_at. change (size_modulus S64) with 18446744073709551616. lia.
  - intros x k. destruct (_ && _)%bool eqn:E.
    + rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E. split; [intros [= <-]; lia|intros [I J]; f_equal; lia].
    + rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in E. split; [discriminate|lia].
  - discriminate.
  - intros n k H. cbn [pair_runtime symbol_address]. now rewrite H.
Defined.
(** This function runs a list of lines and gives the last machine. *)
Fixpoint along ls pc s := match ls with
  | [] => Some s
  | l::ls => match file_decode pair_code l, file_step pair_layout (no_havoc O) pc l s with
      | Some _, Some (Go q,t) => if Nat.eqb q (S pc) then along ls (S pc) t else None
      | _,_ => None end
  end.
Lemma along_passes ls pc s t : along ls pc s = Some t -> passes pair_layout ls s t.
Proof.
  revert pc s. induction ls as [|l ls IH]; intros pc s R; cbn [along] in R; [injection R as <-; constructor|].
  destruct (file_decode pair_code l) eqn:D; [|discriminate]. destruct (file_step _ _ _ _ _) as [[[q|] v]|] eqn:S; try discriminate.
  destruct (Nat.eqb_spec q (Datatypes.S pc)) as [->|]; [|discriminate]. econstructor; eauto.
Qed.
Definition ready_regs r := match r with RSP => 60000 | RBP => 60064 | R10 => 7000 | R11 => 7100 | _ => 0 end.
Definition ready_bytes := fold_left (fun m (cell : Z * Z) => write_at S64 m (fst cell) (snd cell)) [(8192,40000);(60056,8192);(60024,7200);(60016,7000)] (fun _ => 0).
Definition before := mkMachine ready_regs (fun _ => false) ready_bytes (fun _ => true).
Definition sends rc := ins "sub" "q" [imm (buffer_bytes 4); reg "rsp"] :: area_setup rc 4 (fast_args handed).
Definition called := area_call (TAtom "both_held") 12865.
Definition journey o1 o2 := match o1, o2 with
  | Some rc1, Some rc2 =>
      match along (sends rc1) 25 before with
      | Some v => match file_step pair_layout (no_havoc O) 35 called v with
          | Some (Go q,e) => match along (entry_start rc2 4) q e with Some u => Some (rc1,rc2,v,q,e,u) | None => None end
          | _ => None end
      | None => None end
  | _,_ => None end.
Lemma pair_valid : Validate.valid pair = Some true.
Proof. vm_compute. reflexivity. Qed.
Lemma called_decodes : file_decode pair_code called = Some (Direct 148%nat).
Proof. vm_compute. reflexivity. Qed.
Lemma room_before : buffer_bytes 4 + packet 4 (fast_args handed) <= get_reg S64 RSP before.
Proof. vm_compute. discriminate. Qed.
Lemma received p rc e u : lower_function (module_symbols pair) both_held = Some p -> allocated_context (module_symbols pair) both_held p = Some rc -> Rep.depth rc + 8 <= Rep.stack e ->
  passes pair_layout (entry_start rc 4) e u -> area_kept rc e u.
Proof. intros Low Chosen. exact (area_received pair_layout rc _ 4 e u (context_frame pair _ both_held p rc pair_valid (or_intror (or_introl eq_refl)) Low Chosen)). Qed.
(** ## The run

    We run the caller's ten lines, the call and the callee's nine lines. We
    compute the facts once and then read them off. *)
Definition facts o1 o2 := match journey o1 o2 with
  | Some (rc1,rc2,v,q,e,u) => firstn 10 (skipn 25 pair_code) = sends rc1 /\ nth_error pair_code 35 = Some called /\ firstn 9 (skipn 148 pair_code) = entry_start rc2 4 /\
      q = 148%nat /\ get_reg S64 RDI e = 59952 /\ 8 <= Rep.stack v /\ Rep.depth rc2 + 8 <= Rep.stack e
  | None => False end.
Lemma travelled o1 o2 : facts o1 o2 -> exists rc1 rc2 v e u, o1 = Some rc1 /\ o2 = Some rc2 /\
  (firstn 10 (skipn 25 pair_code) = sends rc1 /\ nth_error pair_code 35 = Some called /\ firstn 9 (skipn 148 pair_code) = entry_start rc2 4) /\
  passes pair_layout (sends rc1) before v /\ file_step pair_layout (no_havoc O) 35 called v = Some (Go 148%nat,e) /\ passes pair_layout (entry_start rc2 4) e u /\
  get_reg S64 RDI e = 59952 /\ 8 <= Rep.stack v /\ Rep.depth rc2 + 8 <= Rep.stack e.
Proof.
  unfold facts,journey. destruct o1 as [rc1|]; [|contradiction]. destruct o2 as [rc2|]; [|contradiction].
  destruct (along (sends rc1) 25 before) as [v|] eqn:R1; [|contradiction]. destruct (file_step _ _ _ called v) as [[[q|] e]|] eqn:St; try contradiction.
  destruct (along (entry_start rc2 4) q e) as [u|] eqn:R2; [|contradiction]. intros (F1 & F2 & F3 & -> & Area & Lo & Room).
  apply along_passes in R1, R2. exists rc1,rc2,v,e,u. auto 12.
Qed.
Lemma facts_hold : facts (context reader) (context both_held).
Proof. vm_compute. repeat split; discriminate. Qed.
Lemma context_parts f rc : context f = Some rc -> exists p, lower_function (module_symbols pair) f = Some p /\ allocated_context (module_symbols pair) f p = Some rc.
Proof. unfold context. destruct (lower_function _ _) as [p|]; [now exists p|discriminate]. Qed.
(** The area is at 59952. The callee's slot holds that address after its entry.
    The lines that we run are the lines of the file. *)
Theorem area_runs : Validate.valid pair = Some true /\ exists rc1 rc2 v e u, context reader = Some rc1 /\ context both_held = Some rc2 /\
  (firstn 10 (skipn 25 pair_code) = sends rc1 /\ nth_error pair_code 35 = Some called /\ firstn 9 (skipn 148 pair_code) = entry_start rc2 4) /\
  passes pair_layout (sends rc1) before v /\ file_step pair_layout (no_havoc O) 35 called v = Some (Go 148%nat,e) /\ passes pair_layout (entry_start rc2 4) e u /\
  area_passed rc1 4 (fast_args handed) before v /\ enters v e /\ returns_at rc2 (taken e) u 59952.
Proof.
  split; [exact pair_valid|].
  destruct (travelled _ _ facts_hold) as (rc1 & rc2 & v & e & u & C1 & C2 & F & R1 & St & R2 & Area & Lo & Room).
  exists rc1,rc2,v,e,u. split; [exact C1|]. split; [exact C2|]. split; [exact F|]. split; [exact R1|]. split; [exact St|]. split; [exact R2|].
  pose proof (direct_entry pair_layout (no_havoc O) 35 _ _ 148%nat v _ e Lo called_decodes St) as En.
  split; [apply (area_sent pair_layout); [lia|exact room_before|exact R1]|]. split; [exact En|].
  rewrite <- Area. apply area_kept_returns.
  destruct (context_parts _ _ C2) as (p & Low & Al).
  exact (received p rc2 e u Low Al Room R2).
Qed.
