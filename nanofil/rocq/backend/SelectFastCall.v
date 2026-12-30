(** The fast indirect call reads one word from the function object
    and writes one word below the caller's frame. The linker supplies
    the first address, and the caller lends the second. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditDecodeProof Amd64AllocatedHome Amd64StaticUsesLines Amd64EmitStack Amd64File
  Located Gimso SelectTerms SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectPacket SelectCall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition indirect_line := ins "call" "q" [ind (Layout.mem function_object_fast_entry "rsi")].
Definition prepare_fast thread base u := set_reg S64 RSI base (set_reg S64 RDI thread u).

Section Transfer.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout)
  (post : option target -> lconfig -> machine -> Prop) {result : FileCall.exit_contract}.
Let s := call_machine c.

Lemma indirect pc name n base dst u l next :
  label_pc code name = Some dst -> symbol_address rt (function_object_symbol (name_text n)) = Some (base-16) ->
  get_reg S64 RSI u = base -> accessible S64 base u = true ->
  line_at a (read_at S64 (bytes u) base) = Some dst ->
  (S pc < List.length code)%nat -> 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 ->
  accessible S64 (stack u - 8) u = true -> lreachable ge lo l next ->
  post (Some (Named name)) next (push_address u (address_of a (S pc))) ->
  fragment result a c ge lo post [indirect_line] pc l u.
Proof.
  intros Label Link Base Map Target Next Range Low Push Reach Done.
  assert (D : file_decode code indirect_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
  assert (Addr : effective_address (mkAddress RSI 0) u = base).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range. assumption. }
  assert (SP : wrap S64 (stack u - 8) = stack u - 8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  split.
  - eexists. split; [exact D|]. intros p z r [Read|[_ Write]].
    + injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists n,(base-16). split; [exact Link|]. right. right. left. cbn [access_address]. lia.
    + change (Some (wrap S64 (stack u - 8),8,Syntax.Write) = Some (p,z,r)) in Write.
      rewrite SP in Write. injection Write as <- <- <-. left. left. fold s. intuition lia.
  - intro h. rewrite (extra_decoded a h pc _ _ u D). cbn [extra_step]. rewrite Addr,Map,Target.
    unfold enter_local. fold (stack u). apply Nat.ltb_lt in Next. rewrite Next,SP,Push.
    exists next. split; [exact Reach|]. right. exists (Named name). split; [exact Label|]. unfold push_address in Done. now rewrite SP in Done.
Qed.
End Transfer.

Lemma fast_lines rc s u e R args xs zs d off : packed rc s u e R args xs zs ->
  (List.length zs <= List.length bank)%nat -> slot (rc_cx rc) KThread = Some d -> slot (rc_cx rc) KAux = Some off ->
  rfast_call rc Plan.Registers (Abi.fast_args args) None = loads rc (Abi.fast_args args) bank ++
    [ins "mov" "q" [Layout.mem (-d) "rbp";reg "rdi"];ins "mov" "q" [Layout.mem (-off) "rbp";reg "rsi"];indirect_line].
Proof.
  intros Given Fits Thread Aux. pose proof (proj2 (packed_size _ _ _ _ _ _ _ _ Given)) as Len.
  assert (Loc : typed_locations (Abi.fast_args args) Plan.Registers =
    (map loc (firstn (List.length (Abi.fast_args args)) bank),0,0)).
  { unfold typed_locations. change (form_short_regs Plan.Registers) with (map fst bank).
    rewrite Len. now apply (packed_bank _ _ _ _ _ _ _ _ _ Given). }
  destruct (register_lines rc (Abi.fast_args args) bank ltac:(lia)) as (A & _ & _ & D).
  unfold rfast_call. rewrite Loc,A,D. unfold entry_call,slot_load,with_slot. now rewrite Thread,Aux.
Qed.

(** The packet uses four argument registers. The remaining two
    registers carry the thread pointer and the saved function object. *)
Lemma fast_setup {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo
    (post : option target -> lconfig -> machine -> Prop) pc l rc u e R args xs zs
    d off base tail :
  let s := call_machine c in let v := place bank zs u in let t := prepare_fast (tls s) base v in
  exit_area rc s u -> frame rc s u -> packed rc s u e R args xs zs -> (List.length zs <= List.length bank)%nat ->
  slot (rc_cx rc) KThread = Some d -> 8 <= d <= depth rc -> slot (rc_cx rc) KAux = Some off ->
  8 <= off <= depth rc -> contents s u off = base ->
  fragment result a c ge lo post tail (S (S (pc + List.length zs))) l t ->
  fragment result a c ge lo post (loads rc (Abi.fast_args args) bank ++
    ins "mov" "q" [Layout.mem (-d) "rbp";reg "rdi"] :: ins "mov" "q" [Layout.mem (-off) "rbp";reg "rsi"] :: tail) pc l u.
Proof.
  intros s v t Area Frame Given Fits Thread Range Aux Other Word Done.
  eapply run_packet; [exact Area|exact (proj1 Frame)|exact Given|apply incl_refl|repeat split; auto|exact Fits|].
  fold v. destruct (placed u bank zs (incl_refl _)) as (Bytes & Mapped & G).
  fold v in Bytes,Mapped,G.
  assert (SP : stack v = stack u) by (apply G; cbn; intuition discriminate).
  assert (BP : get_reg S64 RBP v = stack s - 8) by (rewrite G; [exact (proj1 Frame)|cbn; intuition discriminate]).
  assert (ThreadWord : contents s v d = tls s).
  { unfold contents. rewrite Bytes. destruct Frame as (_ & _ & _ & _ & Read). apply Read. right. right. left. now exists d. }
  destruct (read_saved a c lo l rc u Area v d "rdi" RDI _ Range eq_refl BP Mapped ThreadWord)
    as (op & suf & args' & Eq & Safe & Step). injection Eq as <- <- <-.
  split; [exact Safe|]. intro h. rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  destruct (read_saved a c lo l rc u Area (set_reg S64 RDI (tls s) v) off "rsi" RSI base Other eq_refl BP Mapped
    ltac:(change (contents s v off = base); unfold contents; rewrite Bytes; exact Word))
    as (op & suf & args' & Eq & Safe' & Step'). injection Eq as <- <- <-.
  split; [exact Safe'|]. intro h'. rewrite Step'. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  exact Done.
Qed.

(** The router reads the function object after the last argument move.
    We stop the first fragment there so the second one can use the
    address that the processor actually reads. *)
Definition fast_moves rc args d off := loads rc (Abi.fast_args args) bank ++
  [ins "mov" "q" [Layout.mem (-d) "rbp";reg "rdi"];ins "mov" "q" [Layout.mem (-off) "rbp";reg "rsi"]].

Lemma fast_packet {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo
    (post : option target -> lconfig -> machine -> Prop) pc l rc u e R args xs zs
    d off base name n dst next :
  let s := call_machine c in let v := place bank zs u in let t := prepare_fast (tls s) base v in
  let resume := (pc + List.length zs + 3)%nat in
  exit_area rc s u -> frame rc s u -> packed rc s u e R args xs zs -> (List.length zs <= List.length bank)%nat ->
  slot (rc_cx rc) KThread = Some d -> 8 <= d <= depth rc -> slot (rc_cx rc) KAux = Some off ->
  8 <= off <= depth rc -> contents s u off = base -> wrap S64 base = base ->
  label_pc code name = Some dst -> symbol_address rt (function_object_symbol (name_text n)) = Some (base-16) ->
  accessible S64 base u = true -> line_at a (read_at S64 (bytes u) base) = Some dst ->
  (resume < List.length code)%nat -> 8 <= stack u <= stack s -> limit s - 16 <= stack u - 8 ->
  accessible S64 (stack u - 8) u = true -> lreachable ge lo l next ->
  post (Some (Named name)) next (push_address t (address_of a resume)) ->
  fragment result a c ge lo (fun dest m z => dest = None /\ m = l /\ z = t) (fast_moves rc args d off) pc l u /\
  fragment result a c ge lo post [indirect_line] (S (S (pc + List.length zs))) l t.
Proof.
  intros s v t resume Area Frame Given Fits Thread Range Aux Other Word Small Label Link Map Addr Bound Stack Low Push Reach Done.
  split.
  { unfold fast_moves. eapply fast_setup; [exact Area|exact Frame|exact Given|exact Fits|exact Thread|exact Range|exact Aux|exact Other|exact Word|].
    repeat split. }
  destruct (placed u bank zs (incl_refl _)) as (Bytes & Mapped & G). fold v in Bytes,Mapped,G.
  assert (SP : stack v = stack u) by (apply G; cbn; intuition discriminate).
  replace resume with (S (S (S (pc + List.length zs)))) in Bound,Done by (unfold resume; lia).
  eapply indirect; [exact Label|exact Link| | | |exact Bound| | | |exact Reach|exact Done].
  - unfold t,prepare_fast. rewrite get_set_reg_same by reflexivity. exact Small.
  - change (accessible S64 base v = true). unfold accessible. now rewrite Mapped.
  - change (line_at a (read_at S64 (bytes v) base) = Some dst). now rewrite Bytes.
  - now rewrite <- SP in Stack.
  - change (limit s - stack_slack <= stack v - 8). unfold stack_slack. lia.
  - change (accessible S64 (stack v - 8) v = true). unfold accessible. now rewrite SP,Mapped.
Qed.
