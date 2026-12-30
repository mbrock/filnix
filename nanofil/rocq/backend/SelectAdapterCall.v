(** The signature mismatch sends the caller to the second address in
    the function object. We connect that address to a label in the
    same file before the processor pushes the return address. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Located
  Gimso SelectTerms SelectRep SelectFile SelectFragment SelectReturn SelectRuntime SelectImport.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition generic_line := SelectIndirectLink.generic_line.

Lemma enter_generic w {rt code} (a : addresses rt code) c ge lo (result : FileCall.exit_contract)
  (post : option target -> lconfig -> machine -> Prop) pc n name b dst u l :
  let s := call_machine c in
  honest w rt -> function_lower w n = Some b -> b+24 <= size_modulus S64 ->
  accessible S64 (b+8) u = true -> line_at a (word_at u (b+8)) = Some dst -> get_reg S64 RSI u = b ->
  label_pc code name = Some dst -> (S pc < List.length code)%nat ->
  8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 ->
  accessible S64 (stack u - 8) u = true ->
  post (Some (Named name)) l (push_address u (address_of a (S pc))) ->
  fragment result a c ge lo post [generic_line] pc l u.
Proof.
  intros s Honest Pin Top Map Target Base Label Next Range Low Push Done.
  pose proof (proj1 (linked_functions _ _ Honest _ _ Pin)) as Link.
  assert (D : file_decode code generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
  assert (Addr : effective_address (mkAddress RSI 8) u = b+8).
  { change (wrap S64 (get_reg S64 RSI u + 8) = b+8). pose proof (get_reg_range S64 RSI u).
    rewrite Base,wrap_small; [reflexivity|lia]. }
  assert (SP : wrap S64 (stack u - 8) = stack u - 8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  split.
  - eexists. split; [exact D|]. intros p z r [Load|[_ Write]].
    + injection Load as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists n,(b-16). split; [exact Link|]. do 4 right. cbn [access_address]. lia.
    + change (Some (wrap S64 (stack u - 8),8,Syntax.Write) = Some (p,z,r)) in Write.
      rewrite SP in Write. injection Write as <- <- <-. left. left. fold s. intuition lia.
  - intro h. rewrite (extra_decoded a h pc _ _ u D). cbn [extra_step]. unfold word_at in Target.
    rewrite Addr,Map,Target. unfold enter_local. fold (stack u). apply Nat.ltb_lt in Next. rewrite Next,SP,Push.
    exists l. split; [apply rt_refl|]. right. exists (Named name). split; [exact Label|].
    unfold push_address in Done. now rewrite SP in Done.
Qed.

Lemma enter_adapter w md {rt code} (a : addresses rt code) c ge lo (result : FileCall.exit_contract)
  (post : option target -> lconfig -> machine -> Prop) pc n g sig need ws res b dst u l :
  let s := call_machine c in let name := (".L" ++ name_text n ++ "..generic")%string in
  honest w rt -> dynamic_links w md a ge -> needs_dynamic md = true ->
  find_direct n md = Some (Semantics.Defined g) -> function_lower w n = Some b ->
  Abi.public_object g = Some (FastAndGeneric sig need ws res) ->
  represents_memory w u (lc_mem l) -> get_reg S64 RSI u = b ->
  label_pc code name = Some dst -> entry_label code name = true ->
  (dst < List.length code)%nat -> (S pc < List.length code)%nat ->
  8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 ->
  accessible S64 (stack u - 8) u = true ->
  post (Some (Named name)) l (push_address u (address_of a (S pc))) ->
  fragment result a c ge lo post [generic_line] pc l u.
Proof.
  intros s name Honest Links Dynamic Find Pin Object Hist Base Label Used Bound.
  destruct (Links Dynamic) as (_ & Rows & Generic & _).
  destruct (Rows _ _ _ _ _ _ _ Find Pin Object) as (entry & Row).
  destruct (linked_fast _ _ Honest _ _ _ Row) as (base & adapter & Lower & _ & Top & Read).
  rewrite Pin in Lower. injection Lower as <-. destruct (Read _ _ Hist) as (_ & _ & _ & _ & Map & _).
  refine (enter_generic w a c ge lo result post pc n name b dst u l Honest Pin Top Map _ Base Label).
  replace (word_at u (b+8)) with (address_of a dst).
  - exact (enters_at _ _ _ _ _ Label Bound Used).
  - symmetry. eapply Generic; try eassumption. now exists need,ws,res.
Qed.
