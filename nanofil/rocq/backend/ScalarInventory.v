(** The lowering plan names the one call in a scalar invocation. The
    linker still has to check the label in the actual file. It can do
    that once without inspecting the moves around the call. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Regs EmitInst Emit SelectDriver SelectFamilies
  SelectInvoke SelectImportLane SelectPacket SelectOutgoing SelectReservation SelectTransmit
  SelectDirectSend ImageLibraryLines SelectCall SelectResult.
From Backend Require ImageLocalBindings SelectMixedCaller SelectDirectPacket.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition target x := match action x with
  | Instruction _ _ _ op => match decode_scalar op with
    | Some (_,_,name,sig,_) => Some (if private_callee (context x) name
        then private_label (name_text name) else impl_symbol sig (name_text name))
    | None => None end
  | _ => None end.

Definition binding listing x := match target x with
  | Some name => ImageLocalBindings.local_line listing (ins0 "call" [sym name])
  | None => false end.

(** The private entry can take two more arguments in registers. Neither
    convention makes a call while it fills the argument slots. *)
Lemma arguments rc private ws : ordinary (direct_setup rc private ws) = true.
Proof.
  unfold direct_setup. destruct (SelectDirectPacket.extra_moves private ws).
  - assert (Regs : forall words rs, ordinary (loads rc words rs) = true).
    { induction words as [|[k src] words IH]; intros [|r rs]; try reflexivity.
      cbn [loads]. apply append. split; [apply load_word|apply IH]. }
    unfold setup_lines. rewrite !append. split; [unfold reserve; destruct (_ >? _); reflexivity|].
    split; [|auto]. generalize (Z.of_nat (holes private)).
    induction (skipn (holes private) (skipn 4 ws)) as [|[k src] words IH]; intro i; [reflexivity|].
    cbn [stack_lines]. apply append. split; [apply load_word|apply IH].
  - unfold SelectMixedCaller.setup. rewrite !append.
    split; [unfold reserve; destruct (_ >? _); reflexivity|apply moves].
Qed.

Lemma results rc d pop : ordinary (release pop ++ rfast_result rc Registers (channels_of d)) = true.
Proof.
  apply append. split; [unfold release; destruct (pop >? 0); reflexivity|].
  destruct d as [[[d|]|d]|[] d|x y]; unfold rfast_result;
    cbn [channels_of result_slots channel pointer_channel rreg_slot_stores_acc rstore_key];
    unfold slot_store,with_slot; repeat match goal with
    | |- context [nm_find ?n ?m] => destruct (nm_find n m)
    | |- context [slot ?c ?k] => destruct (slot c k)
    end; reflexivity.
Qed.

Theorem site locals md x : fam_call_for locals md x = true ->
  exists name pre post, target x = Some name /\
    emitted x = pre ++ ins0 "call" [sym name] :: post /\
    ordinary pre = true /\ ordinary post = true.
Proof.
  unfold fam_call_for,target. destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_scalar op) as [[[[[idx d] name] sig] args]|] eqn:Dec; [|discriminate].
  apply decode_spec in Dec. subst op. destruct (nth_error _ _) as [b|]; [|discriminate].
  rewrite !andb_true_iff. intros [[[_ Support] _] _]. apply SelectDirectPacket.supports_ok in Support.
  set (rc := context x) in *. set (private := private_callee rc name) in *.
  set (label := if private then private_label (name_text name) else impl_symbol sig (name_text name)).
  assert (Code : emitted x = SelectCall.direct_lines rc private (Abi.fast_args args) label ++
    rfast_result rc Plan.Registers (channels_of d)).
  { unfold emitted. rewrite Act. unfold label,private,SelectCall.direct_lines,scalar_op,named_op.
    cbn [reinst_lines rpinst_lines flat_map raction_lines app]. fold rc.
    destruct (private_callee rc name); now rewrite ?app_nil_r. }
  rewrite Code,send_lines by exact Support. unfold direct_send. rewrite <- !app_assoc.
  exists label, (direct_setup rc private (Abi.fast_args args) ++ slot_load (rc_cx rc) KThread "rdi" ++
    if private then [] else [ins "xor" "l" [reg "esi"; reg "esi"]]),
    (release (reservation (Abi.fast_args args)) ++ rfast_result rc Registers (channels_of d)).
  split; [reflexivity|]. split.
  - rewrite <- !app_assoc. destruct private; unfold direct_lines,rprivate_call,rfast_call,entry_call;
      cbn [typed_locations]; unfold slot_load,with_slot; destruct (slot _ _); reflexivity.
  - split; [|apply results]. rewrite !append. split; [apply arguments|].
    split; [unfold slot_load,with_slot; destruct (slot _ _)|destruct private]; reflexivity.
Qed.

Lemma skip_moves listing ls : ordinary ls = true ->
  forallb (ImageLocalBindings.local_line listing) ls = true.
Proof.
  unfold ordinary. rewrite !forallb_forall. intros All l L. specialize (All l L).
  destruct l as [| |op suf args|]; try discriminate. apply negb_true_iff in All.
  unfold ImageLocalBindings.local_line. now rewrite All.
Qed.

Theorem scan locals md x listing : fam_call_for locals md x = true ->
  forallb (ImageLocalBindings.local_line listing) (emitted x) = binding listing x.
Proof.
  intro Pass. destruct (site _ _ _ Pass) as (name & pre & post & Pick & Code & Before & After).
  unfold binding. rewrite Pick,Code,forallb_app,skip_moves by assumption.
  cbn [forallb andb]. now rewrite skip_moves, andb_true_r by assumption.
Qed.

(** The two checks agree even when the family rejects the plan or the
    file fails to supply a strong definition. *)
Theorem checked locals md x listing :
  fam_call_for locals md x && binding listing x =
  fam_call_for locals md x && forallb (ImageLocalBindings.local_line listing) (emitted x).
Proof. destruct (fam_call_for locals md x) eqn:Pass; [now rewrite (scan _ _ _ listing Pass)|reflexivity]. Qed.

(** The file check also visits calls in functions that have no local
    objects. It keeps the separate test for a local variadic adapter. *)
Definition checked_by (local : plan_item -> bool) md listing (s : func -> bool) :=
  forallb (fun x => negb (s (fn x)) ||
    ((local x || negb (fam_variadic md x)) && (negb (fam_call md x) || binding listing x)))
    (items md).

Theorem file_check local md listing s :
  checked_by local md listing s = ImageLocalBindings.checked_by local md listing s.
Proof.
  unfold checked_by,ImageLocalBindings.checked_by.
  induction (items md) as [|x xs IH]; [reflexivity|]. cbn [forallb]. rewrite IH.
  rewrite <- fam_call_false. destruct (fam_call_for false md x) eqn:Pass;
    [now rewrite (scan _ _ _ listing Pass)|reflexivity].
Qed.
