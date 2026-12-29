(** We compile four pairs of functions from unchecked IR.
    Each caller passes a pointer to another function in the
    same file. One callee reads a word. Another changes the
    word that its caller then reads. The last one returns
    a pointer with an adjusted address. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs IrText Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64Compiled Amd64AuditWorld Amd64AuditInterface Amd64FipStack Amd64FipCheck
  Amd64FipModel Amd64FipRun Amd64FipProfiles Amd64FipPositions Amd64FipChecked
  Amd64CursorExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The inputs

    Each snippet starts without [[check]] instructions.
    The backend supplies them before allocating the
    registers. We check the resulting assembly file. *)

Definition relay_ir :=
  "func(peek, export, l, [param(p, tmp(v0))], [
    block(start, [], [
        let(tmp(v3), l, load(l), [tmp(v0)])
    ], ret(tmp(v3)))
]).
func(relay, export, l, [param(p, tmp(v0))], [
    block(start, [], [
        call(result(tmp(v3), l), global(peek), [arg(p, tmp(v0))])
    ], ret(tmp(v3)))
]).
".

Definition offset_ir :=
  "func(peek, export, l, [param(p, tmp(v0))], [
    block(start, [], [
        let(tmp(v3), l, load(l), [tmp(v0)])
    ], ret(tmp(v3)))
]).
func(offset, export, l, [param(p, tmp(v0))], [
    block(start, [], [
        let(tmp(v3), p, add, [tmp(v0), const(8)]),
        call(result(tmp(v4), l), global(peek), [arg(p, tmp(v3))])
    ], ret(tmp(v4)))
]).
".

Definition read_after_ir :=
  "func(set_value, export, void, [param(p, tmp(v0))], [
    block(start, [], [
        store(l, const(1234), tmp(v0))
    ], ret)
]).
func(read_after, export, l, [param(p, tmp(v0))], [
    block(start, [], [
        call(void, global(set_value), [arg(p, tmp(v0))]),
        let(tmp(v4), l, load(l), [tmp(v0)])
    ], ret(tmp(v4)))
]).
".

Definition follow_ir :=
  "func(shift, export, p, [param(p, tmp(v0))], [
    block(start, [], [
        let(tmp(v3), p, add, [tmp(v0), const(8)])
    ], ret(tmp(v3)))
]).
func(follow, export, l, [param(p, tmp(v0))], [
    block(start, [], [
        call(result(tmp(v3), p), global(shift), [arg(p, tmp(v0))]),
        let(tmp(v4), l, load(l), [tmp(v3)])
    ], ret(tmp(v4)))
]).
".

Definition pair_area := StackArea 3800 4112 72.
Definition pair_rt := mkLinkage (fun label => Some 12288) (fun _ _ => None) no_stops.
Definition pair_link pc := 24576 + Z.of_nat pc.
Definition pair_flags : havoc := fun _ => false.

Definition compile_pair text :=
  match read_module (list_ascii_of_string text) with
  | Some source => rooted_compile false 4 (stride pair_area) CMCombined source
  | None => None
  end.

Definition relay_name := "pizlonatedFIP1066_relay".
Definition offset_name := "pizlonatedFIP1066_offset".
Definition read_after_name := "pizlonatedFIP1066_read_after".
Definition follow_name := "pizlonatedFIP1066_follow".

(** ## The machine at entry

    The caller supplies one pointer to an object at 8192.
    Its first word holds 37 and its second word holds 95.
    The return address lies at 4104. Both activations fit
    below this word and the thread record starts at 6144. *)

Lemma pair_layout : rooted_stack pair_area (CallBounds 72 [RCX]) 2 cursor_world.
Proof.
  pose proof (cursor_layout 72 ltac:(lia)) as Layout. split; [|exact Layout].
  change (reserved pair_area 72 2 cursor_world). constructor.
  - destruct Layout. constructor; try assumption. intros r [].
  - split; vm_compute; discriminate.
  - change (24 <= 72 <= 72). lia.
  - reflexivity.
  - reflexivity.
  - change (3800 + 2 * 72 <= 4104 - 72). lia.
  - change (4104 + 8 <= 4112). lia.
  - right. change (4112 <= 6144). lia.
  - intros base obj Found. right.
    change (object_region base [mkRegion (global_id 8192) 8208 Heap Live] = Some obj) in Found.
    cbn [object_region r_id] in Found. destruct (Values.oid_eqb (Values.global_id 8192) base) eqn:Here; [|discriminate].
    apply Values.oid_eqb_eq in Here as <-. change (4112 <= 8192 - 16). lia.
Qed.

Lemma pair_poll : stack_poll pair_area cursor_world pair_rt.
Proof. intros v t _ Done. discriminate. Qed.

(** ## Observing a return

    We record the result and the restored stack pointer.
    The linked continuation remains in the scratch word
    that the direct call used. It differs from the outer
    return address and varies with the call site. *)

Definition pair_test text name :=
  match compile_pair text with
  | Some (_,_,file) =>
      match select_profile file name with
      | Some p =>
          option_map (fun pair =>
            let t := snd pair in
            (profile_bounds p,fst pair,get_reg S64 RDX t,get_reg S64 RSP t,
             read_at S64 (bytes t) 4040,read_at S64 (bytes t) 4104,read_at S64 (bytes t) 6160))
            (run_file 80 (image file) pair_rt pair_link pair_flags 2 name cursor_machine)
      | None => None
      end
  | None => None
  end.

Definition pair_observation (value address : Z) :=
  Some (CallBounds 72 [RCX],16384,value,4112,address,16384,4624).

Example pair_results :
  pair_test relay_ir relay_name = pair_observation 37 24735 /\
  pair_test offset_ir offset_name = pair_observation 95 24738 /\
  pair_test read_after_ir read_after_name = pair_observation 1234 24737 /\
  pair_test follow_ir follow_name = pair_observation 95 24706.
Proof. vm_compute. repeat split. Qed.

(** We connect the observations to the call relation.
    Each example satisfies the same entry assumptions as
    the general theorem and actually returns to the caller. *)

Lemma compile_pair_sound text md outputs file :
  compile_pair text = Some (md,outputs,file) ->
  rooted_program (stride pair_area) md outputs file.
Proof.
  unfold compile_pair. destruct (read_module _) as [source|]; [|discriminate].
  intro Success. exact (proj2 (proj2 (proj2 (rooted_compile_sound _ _ _ _ _ _ _ _ Success)))).
Qed.

Lemma pair_guarantee md outputs file name p :
  rooted_program (stride pair_area) md outputs file ->
  select_profile file name = Some p ->
  profile_guarantee (stride pair_area) file p.
Proof.
  intros Program Selected.
  destruct (profile_callee _ _ _ _ Program _ _ Selected) as (f & Here & Spec & _ & _ & Symbol).
  destruct (profile_function _ _ _ _ Program _ Here) as (q & Same & _ & _ & Found & Valid).
  assert (Name : profile_name q = name).
  { unfold profile_name in *. congruence. }
  rewrite Name, Selected in Found. now injection Found as ->.
Qed.

Definition pair_return text name value address :=
  exists md outputs file p t,
    compile_pair text = Some (md,outputs,file) /\
    rooted_program (stride pair_area) md outputs file /\
    select_profile file name = Some p /\
    rooted_stack pair_area (profile_bounds p) 2 cursor_world /\
    stack_poll pair_area cursor_world pair_rt /\
    execution (image file) pair_rt pair_link 2 name cursor_machine 16384 t /\
    profile_result pair_area p cursor_world 16384 t /\
    get_reg S64 RDX t = value /\ get_reg S64 RSP t = 4112 /\
    read_at S64 (bytes t) 4040 = address /\ read_at S64 (bytes t) 4104 = 16384 /\
    read_at S64 (bytes t) 6160 = 4624.

Lemma pair_witness text name value address :
  pair_test text name = pair_observation value address ->
  pair_return text name value address.
Proof.
  unfold pair_test, pair_observation.
  destruct (compile_pair text) as [[[md outputs] file]|] eqn:Build; [|discriminate].
  destruct (select_profile file name) as [p|] eqn:Choice; [|discriminate].
  destruct (run_file _ _ _ _ _ _ _ _) as [[target t]|] eqn:Run; [|discriminate].
  intro Result. injection Result as Frame -> Value SP Push Caller Thread.
  pose proof (compile_pair_sound _ _ _ _ Build) as Program.
  pose proof (run_file_sound _ _ _ _ _ _ _ _ _ _ Run) as Done.
  assert (Space : rooted_stack pair_area (profile_bounds p) 2 cursor_world).
  { rewrite Frame. exact pair_layout. }
  exists md,outputs,file,p,t. split; [exact Build|]. split; [exact Program|].
  split; [exact Choice|]. split; [exact Space|]. split; [exact pair_poll|].
  split; [exact Done|]. split; [|auto].
  destruct (pair_guarantee _ _ _ _ _ Program Choice pair_area 2%nat pair_rt pair_link cursor_world
    eq_refl Space pair_poll) as [Finish _].
  rewrite (proj2 (profile_found _ _ _ Choice)) in Done. exact (Finish _ _ Done).
Qed.

Theorem four_pairs_return :
  pair_return relay_ir relay_name 37 24735 /\
  pair_return offset_ir offset_name 95 24738 /\
  pair_return read_after_ir read_after_name 1234 24737 /\
  pair_return follow_ir follow_name 95 24706.
Proof.
  destruct pair_results as (Relay & Offset & ReadAfter & Follow).
  repeat split; now apply pair_witness.
Qed.
