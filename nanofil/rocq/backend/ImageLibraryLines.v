(** A call to a library enters a local [[thunk]] and asks a [[getter]]
    for the function object. The instructions that move arguments
    around those two calls cannot transfer control to another file. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Regs EmitInst EmitObject EmitThunk SelectRouting
  SelectMixedSend SelectReservation SelectStubPrefix SelectStubReload SelectStubRun.
From Backend Require SelectCall SelectMixedCaller SelectOutsideForm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition ordinary lines := forallb (fun x => match x with
  | Ins op _ _ => negb (String.eqb op "call") | _ => false end) lines.

Lemma append xs ys : ordinary (xs ++ ys) = true <-> ordinary xs = true /\ ordinary ys = true.
Proof. unfold ordinary. now rewrite forallb_app,andb_true_iff. Qed.

Lemma load_value rc v k r : ordinary (rload rc v k r) = true.
Proof.
  destruct v as [n|n|n]; unfold rload; [| |reflexivity]; destruct (class_half k) as [half|]; try reflexivity.
  - destruct (nm_find n (rc_reg rc)); [reflexivity|]. unfold with_slot. destruct (slot _ _); reflexivity.
  - unfold load_const_reg. destruct half; [reflexivity|]. cbn zeta.
    repeat first [reflexivity | match goal with |- context [if ?b then _ else _] => destruct b end].
Qed.

Lemma load_word rc src r : ordinary (rword_reg_load rc src r) = true.
Proof.
  destruct src as [| |[n|n|n]| | | |]; try reflexivity; try apply load_value.
  unfold rword_reg_load,rlower_load,lower_load,slot_load,with_slot. destruct (slot _ _); reflexivity.
Qed.

Lemma moves rc ws ls j : ordinary (emit_args stack_lines (Caller rc) j ws ls) = true /\
  ordinary (emit_args register_lines (Caller rc) j ws ls) = true.
Proof.
  revert ls j. induction ws as [|[k src] ws IH]; intros [|loc ls] j; try (split; reflexivity).
  destruct (IH ls (j+1)) as [Stack Reg]. cbn [emit_args]. rewrite !append.
  destruct loc; cbn [stack_lines register_lines SelectMixedSend.load]; rewrite ?append;
    repeat split; try assumption; try apply load_word; destruct k; reflexivity.
Qed.

Lemma saved ws ls j g : ordinary (save_mixed_words ws ls (saved_words ws j)) = true /\
  ordinary (adapter_stack (saved_words ws j) ls g) = true /\
  ordinary (adapter_registers (saved_words ws j) ls g) = true.
Proof.
  revert ls j. induction ws as [|[k src] ws IH]; intros [|loc ls] j; try (repeat split; reflexivity).
  destruct (IH ls (j+1)) as (Save & Stack & Reg).
  cbn [save_mixed_words saved_words adapter_stack adapter_registers]. rewrite !append.
  destruct loc,k; repeat split; assumption.
Qed.

Section Local.
Context {rt code} {a : Amd64File.addresses rt code} (mode : routing a).

Lemma plain lines : ordinary lines = true -> stays_on mode lines.
Proof.
  unfold ordinary. rewrite forallb_forall. intros All x X u. specialize (All x X).
  destruct x; try discriminate. apply ordinary_here. now rewrite negb_true_iff,String.eqb_neq in All.
Qed.

Lemma caller rc ws target : (forall u, stays mode (ins0 "call" [sym target]) u) ->
  stays_on mode (SelectMixedCaller.invoke rc ws target).
Proof.
  intros Call x X u. unfold SelectMixedCaller.invoke in X. apply in_app_iff in X as [Setup|End].
  - refine (plain _ _ x Setup u). unfold SelectMixedCaller.setup. rewrite !append.
    split; [unfold reserve; destruct (_ >? _); reflexivity|apply moves].
  - cbn [SelectCall.direct_lines rfast_call typed_locations bank_locations map entry_call rtyped_stack_args_acc rtyped_register_args_acc rev app] in End.
    rewrite ?app_nil_r in End.
    change (In x (slot_load (rc_cx rc) KThread "rdi" ++
      [ins "xor" "l" [reg "esi";reg "esi"];ins0 "call" [sym target]])) in End.
    apply in_app_iff in End as [Load|[<-|[<-|[]]]]; [|apply ordinary_here; discriminate|apply Call].
    refine (plain _ _ x Load u). unfold slot_load,with_slot. destruct (slot _ _); reflexivity.
Qed.

Lemma setup_here n sig args : (forall u, stays mode (ins0 "call" [plt (getter_symbol (name_text n))]) u) ->
  stays_on mode (SelectOutsideForm.setup n sig args).
Proof.
  intros Getter x X u. unfold SelectOutsideForm.setup,SelectStubRun.setup,prefix in X. cbn zeta in X.
  apply in_app_iff in X as [Pre|Reload].
  - apply in_app_iff in Pre as [Init|Call].
    + refine (plain _ _ x Init u). unfold prepare. rewrite !append.
      repeat split. exact (proj1 (saved _ _ _ "")).
    + apply in_app_iff in Call as [[<-|[]]|Check]; [apply Getter|refine (plain _ _ x Check u); reflexivity].
  - refine (plain _ _ x Reload u). unfold reload_lines. cbn zeta. rewrite !append.
    split; [unfold reserve_stack; destruct (_ >? _); reflexivity|].
    split; [exact (proj1 (proj2 (saved _ _ _ _)))|]. split; [exact (proj2 (proj2 (saved _ _ _ _)))|reflexivity].
Qed.
End Local.
