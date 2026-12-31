(** Before sending arguments to another file, the caller asks a [[getter]]
    for the function address. The getter computes the address, copies it
    to the second result register and reads only its return address. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditRegisters Amd64AuditTransfer Gimso SelectTerms
  SelectRep SelectRuntime SelectStack SelectReturn SelectCrossEdge SelectFunctionGet FunctionImage FileCuts.
From Backend Require Import Amd64GetterLayout Amd64GetterCache.
From Backend Require SelectCall SelectGetter SelectRetained Amd64GetterLeaf ColdVisit ImageCold.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Getter.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.

From Backend Require ImageGetter DirectProvider BufferEntry.
Definition pair u b v := mapped v = mapped u /\
  (forall x, ~ (limit u - stack_slack <= x < stack u) -> bytes v x = bytes u x) /\
  kept_regs u v caller_saved /\ reg64_at v RAX = b /\ reg64_at v RDX = b.
Definition visit p line u accept := exists j q n m b,
  line = ins0 "call" [plt (DirectProvider.sym_of n)] /\
  foreign files locate relocate i line u = Some (j,q) /\ pushable files i p u /\
  getter_route files locate i j q n /\ getter_return_pc files locate i p j /\
  function_binding files w i j n b /\
  represents_memory w u m /\ limit u = limit (call_machine c) /\
  limit u - stack_slack <= stack u - 8 /\ stack u <= stack (call_machine c) /\ accept = pair u b.

(** The caller's import and the provider's function object justify the
    same pair of result registers that the image history records. *)
Lemma request j q p u line accept : foreign files locate relocate i line u = Some (j,q) ->
  visit p line u accept -> exists n, getter_route files locate i j q n /\
    helper_form line = ins0 "call" [plt (getter_symbol (name_text n))] /\
    getter_request files w c i j n line u accept.
Proof.
  intros Away (dst & pc & n & m & b & Form & Hit & _ & Route & _ & Binding & _ & _ & _ & _ & ->).
  rewrite Away in Hit. injection Hit as <- <-. exists n. split; [exact Route|].
  split; [now rewrite Form|]. apply getter_pair_request. now left.
Qed.

(** The getter executes in the provider's file, but the caller still
    owns the stack slot that holds the return address. The final step
    must return to the instruction just after the call. *)
Lemma run j q p u line accept : let B := files j in built B -> honest w (rt A) ->
  foreign files locate relocate i line u = Some (j,q) -> visit p line u accept ->
  exists state : nat -> machine -> Prop, state q (push_address u (address_of (addr A) (S p))) /\
    forall r t, state r t -> recognised (code B) r /\ progress files locate relocate j r t /\
      (forall ir access, amd64_attempts (addr B) r t access -> owns BufferEntry.owned (rt B) (code B) c ir t access) /\
      (exists op suf args, nth_error (code B) r = Some (Ins op suf args)) /\
      forall l h action v, nth_error (code B) r = Some l -> step files locate relocate j r h l t = Some (action,v) ->
        (exists k, action = next j k None /\ state k v) \/
        (action = next i (S p) (Some (back j i (S p) v)) /\ accept v).
Proof.
  intros B (_ & _ & (os & Built & Code & Unique) & _) Honest Away
    (dst & pc & n & m & b & _ & Route & (Bound & Room & Map) & (Ne & Label & _) & [Hit Apart] &
     (_ & Test & _ & Row & Symbol) & History & Limit & Low & High & ->).
  rewrite Away in Route. injection Route as <- <-.
  destruct (linked_functions _ _ Honest _ _ Row) as [_ Header].
  pose proof (Header u m History) as (Range & _).
  assert (Small : wrap S64 b = b) by (apply wrap_small; cbn; lia).
  fold B in Label,Test,Symbol. rewrite Code in Label,Unique.
  destruct (function_position _ _ _ Built Unique (local_definition _ _ Test)) as (dst & At & Lines & _).
  rewrite Label in At. inversion At; subst dst. rewrite <- Code in Lines.
  pose proof (Lines 0%nat _ eq_refl) as LeaAt. pose proof (Lines 1%nat _ eq_refl) as MovAt.
  pose proof (Lines 2%nat _ eq_refl) as RetAt. rewrite Nat.add_0_r in LeaAt.
  rewrite Nat.add_1_r in MovAt. replace (q+2)%nat with (S (S q)) in RetAt by lia.
  set (k := address_of (addr A) (S p)). set (v := push_address u k).
  set (x := set_reg S64 RAX b v). set (y := set_reg S64 RDX b x). set (t := set_reg S64 RSP (stack u) y).
  assert (SP : stack y = stack u - 8).
  { unfold y,x,stack. rewrite !get_set_reg_other by discriminate. now apply pushed_stack. }
  assert (PC : caller_pc y = k).
  { unfold caller_pc,y,x,stack. rewrite !get_set_reg_other by discriminate. exact (SelectCall.saved_address (addr A) u (S p) Bound). }
  assert (Read : accessible S64 (stack y) y = true) by (rewrite SP; exact Map).
  assert (Lea : forall h, step files locate relocate j q h
    (ins "lea" "q" [ORip (EmitObject.payload_of (function_object_symbol (name_text n)));reg "rax"]) v =
    Some (next j (S q) None,x)).
  { intro h. unfold step. change (foreign _ _ _ _ _ _) with (@None (id * nat)).
    match goal with |- context [file_step ?a ?h ?p ?l ?s] =>
      assert (Run : file_step a h p l s = Some (Go (S q),x)) end.
    { change (option_map (fun header => (Go (S q),set_reg S64 RAX (header+16) v))
        (symbol_address (rt B) (function_object_symbol (name_text n))) = Some (Go (S q),x)).
      rewrite Symbol. cbn [option_map]. now rewrite Z.sub_add. }
    now rewrite Run. }
  assert (Mov : forall h, step files locate relocate j (S q) h (ins "mov" "q" [reg "rax";reg "rdx"]) x =
    Some (next j (S (S q)) None,y)).
  { intro h. change (Some (next j (S (S q)) None,set_reg S64 RDX (get_reg S64 RAX x) x) = Some (next j (S (S q)) None,y)).
    unfold x. rewrite get_set_reg_same by reflexivity. now rewrite Small. }
  assert (Ret : forall h, step files locate relocate j (S (S q)) h (ins0 "ret" []) y =
    Some (next i (S p) (Some (back j i (S p) t)),t)).
  { intro h. unfold step. rewrite pop_address by exact Read. rewrite PC,SP,Z.sub_add.
    unfold k,A. rewrite Apart,Hit. reflexivity. }
  exists (fun r s => (r = q /\ s = v) \/ (r = S q /\ s = x) \/ (r = S (S q) /\ s = y)).
  split; [left; now split|]. intros r s [[-> ->]|[[-> ->]|[-> ->]]].
  all: lazymatch goal with H : nth_error _ ?pc = Some _ |- recognised _ ?pc /\ _ =>
    split; [intros op suf args Eq; rewrite H in Eq; inversion Eq; subst; eexists; reflexivity|];
    split; [intros op suf args Eq h; fold B in Eq; rewrite H in Eq; inversion Eq; subst; eexists; eexists; first [apply Lea|apply Mov|apply Ret]|];
    split; [intros ir access (op & suf & args & effect & Eq & Decode & Touch); rewrite H in Eq; inversion Eq; subst;
      injection Decode as <-; try discriminate|split; [do 3 eexists; exact H|intros l h action z Eq Run; rewrite H in Eq; inversion Eq; subst l]] end.
  - rewrite Lea in Run. inversion Run; subst. left. exists (S q). split; [reflexivity|right; left; now split].
  - rewrite Mov in Run. inversion Run; subst. left. exists (S (S q)). split; [reflexivity|right; right; now split].
  - change (Some (effective_address (mkAddress RSP 0) y,8,Syntax.Read) = Some (access_address access,access_size access,access_rights access)) in Touch.
    injection Touch as Address Size Rights. left. left. rewrite <- Address, <- Size, <- Rights.
    change (limit (call_machine c) - stack_slack <= wrap S64 (stack y + 0) /\
      wrap S64 (stack y + 0) + 8 <= stack (call_machine c) + 8 /\
      (Syntax.Read = Write -> wrap S64 (stack y + 0) + 8 <= stack (call_machine c))).
    rewrite Z.add_0_r,wrap_small by apply get_reg_range. lia.
  - rewrite Ret in Run. inversion Run; subst. right. split; [reflexivity|exact (ImageGetter.popped u k b Room Small Low)].
Qed.
End Getter.
