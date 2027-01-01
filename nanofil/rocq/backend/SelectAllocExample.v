(** This function stores a word in a new heap object and reads it
    back after a [[poll]]. The collector must keep the object's
    header even though the pointer never leaves the function. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import SelectFootprint Asm Layout Regs Amd64Word Amd64Machine Amd64Checks Amd64NativeHeap
  Amd64Compiled Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation LocatedLive LocatedNeed
  Gimso SelectRep SelectDriver SelectRuntime SelectRuntimePoll SelectRetained SelectFamilies.
From Backend Require SelectAllocForm SelectPollStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Sample.
Import IRNotation.
Definition roundtrip := ir_fn{ "export" "roundtrip"() -> (RClass L) {
  @"entry": %"p" : P = (Alloc 8) #16;
    %"w" : A = (Check 0 8 Write 8) %"p";
    store Wl [%"w" + 0] <- #37 => goto poll "read";
  @"read": %"r" : A = (Check 0 8 Read 8) %"p";
    %"x" : L = (RawLoad LdL 0) %"r" => ret %"x"
} }.

(** Five arguments compete with the new pointer for the five registers
    that survive a [[poll]]. The compiler spills the pointer, then copies
    it into a register once the arithmetic frees one. *)
Definition pressure al := ir_fn{ "export" "pressure"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"size") -> (RClass L) {
  @"entry": %"p" : P = (Alloc al) %"size" => goto poll "use";
  @"use": %"aa" : L = Mul %"a", %"a"; %"u" : L = Sub %"aa", %"a";
    %"bb" : L = Mul %"b", %"b"; %"v" : L = Sub %"bb", %"b";
    %"cc" : L = Mul %"c", %"c"; %"s" : L = Sub %"cc", %"c";
    %"dd" : L = Mul %"d", %"d"; %"t" : L = Sub %"dd", %"d";
    %"ee" : L = Mul %"e", %"e"; %"z" : L = Sub %"ee", %"e";
    %"ab" : L = Add %"u", %"v"; %"cd" : L = Add %"s", %"t";
    %"sum" : L = Add %"ab", %"cd"; %"value" : L = Add %"sum", %"z";
    (Flight (TAtom "q") Copy [FAddress (Tmp (TAtom "p"))] (LowerOf (Tmp (TAtom "p"))));
    %"w" : A = (Check 0 8 Write 8) %"q";
    store Wl [%"w" + 0] <- %"value" => goto poll "read";
  @"read": %"r" : A = (Check 0 8 Read 8) %"q";
    %"x" : L = (RawLoad LdL 0) %"r" => ret %"x"
} }.
End Sample.
Import Sample.
(** The compiler switches helpers at sixteen bytes. The largest valid
    alignment must also reach the helper without losing any bits. *)
Example pressure_covered : forall al, In al [8;16;4096] ->
  let f := pressure al in let md := [IFunc f] in let pm := lo_place (layout_of md) f in
  validated md /\ covered family md /\ pm_home pm (TAtom "p") = HSlot 8 /\
  exists code, compiles_to_amd64 md code.
Proof.
  intros al [<-|[<-|[<-|[]]]] f md pm.
  all: split; [vm_compute; reflexivity|]; split.
  all: try solve [split; [intros g [E|[]]; injection E as <-; reflexivity|]; split; [|vm_compute; reflexivity];
    intros g pl rc bs b i [E|[]]; injection E as <-; intros _ _ _ [<-|[<-|[<-|[]]]];
      intro Member; repeat (destruct Member as [<-|Member]; [exact I|]); contradiction].
  all: split; [vm_compute; reflexivity|];
    let os := eval vm_compute in (match force_pieces (module_code_allocated md) with Some xs => xs | None => [] end) in
    exists (output_lines os),os; vm_compute; now repeat split.
Qed.

(** The next power of two exceeds the validator's limit. The selector
    also refuses the allocation even when it sees the unchecked plan. *)
Example pressure_refused : let md := [IFunc (pressure 8192)] in
  ~ validated md /\ items md <> [] /\ existsb SelectAllocForm.fam_alloc (items md) = false.
Proof. vm_compute. split; [discriminate|split; [discriminate|reflexivity]]. Qed.

Definition program := [IFunc roundtrip].
Definition output := Eval vm_compute in
  match force_pieces (module_code_allocated program) with Some os => os | None => [] end.

Example roundtrip_covered : validated program /\ covered family program /\
  existsb SelectAllocForm.fam_alloc (items program) = true /\ existsb SelectPollStep.accepts (items program) = true.
Proof.
  split; [vm_compute; reflexivity|]. split; [|vm_compute; now split]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[<-|[]]];
      [intros [<-|[<-|[<-|[]]]]|intros [<-|[<-|[]]]]; exact I.
Qed.

Example roundtrip_correct w :
  closed_safe w program (output_lines output) /\ closed_outcomes w program (output_lines output).
Proof.
  destruct roundtrip_covered as (Valid & Covered & _).
  assert (Built : compiles_to_amd64 program (output_lines output)) by (exists output; vm_compute; now repeat split).
  split; [apply safe_all|apply outcomes_all]; try assumption; closed_calls.
Qed.

Definition p := TAtom "p".
Definition read_block := Eval vm_compute in nth 1 (fn_blocks roundtrip) (mkBlock (TAtom "") [] [] JRetVoid).
Definition reload := Exec (b_label read_block) (b_insts read_block) (b_jump read_block).
Definition edge := Enter (TAtom "read") (Some (TAtom "entry")).

(** The check in the second block reads the pointer before anything
    can overwrite it. No phi on the incoming edge defines it. *)
Example across_poll : needed roundtrip edge p /\ needed roundtrip reload p.
Proof.
  assert (Use : needed roundtrip reload p) by (apply LocatedNeed.operand; now left).
  split; [|exact Use]. eapply LocatedNeed.carry with (D:=fun _ => True).
  - apply enter_ready; [reflexivity|split; intros; exact I|intros; unfold LocatedLive.incoming; intros; exact I].
  - exact (LocatedLive.header roundtrip (TAtom "read") (Some (TAtom "entry")) read_block eq_refl).
  - exact Use.
  - intros [].
Qed.

(** Where can the collector find the object if the helper overwrites
    both scratch registers? The compiler keeps the pointer in RBX
    and saves its lower bound thirty-two bytes below RBP. *)
Example retained_after_poll w K' m ro v st st' locals base obj :
  let pm := lo_place (layout_of program) roundtrip in
  object_region base (m_regions m) = Some obj -> r_life obj = Live ->
  read_temp pm st p P = Some (WPtr (mkPtr (addr base) (Obj base))) ->
  (st' = st \/ st' = after_poll st v) ->
  demands w program K' m ro v (mkLFrame roundtrip st' locals None reload) (get_reg S64 RBP v) [] ->
  K' base /\ pm_lower pm p = HSlot 32 /\ word_at v (get_reg S64 RBP v - 32) = addr base.
Proof.
  intros pm Found Life Read Change After.
  assert (Slot : pm_lower pm p = HSlot 32) by (vm_compute; reflexivity).
  assert (Reg : pm_home pm p = HReg HRbx) by (vm_compute; reflexivity).
  assert (Still : read_temp pm st' p P = Some (WPtr (mkPtr (addr base) (Obj base)))).
  { unfold read_temp in Read |- *. rewrite Reg,Slot in Read |- *. destruct Change as [->| ->]; exact Read. }
  pose proof (After p _ (or_introl eq_refl) (proj2 across_poll) ltac:(auto) Still 32 Slot) as Root.
  change (home_lower w K' m ro v (word_at v (get_reg S64 RBP v - 32)) (Obj base)) in Root.
  clear -Root Found Life Slot. remember (word_at v (get_reg S64 RBP v - 32)) as lw in Root.
  destruct Root as [[[Root Keep]|(x & other & Lookup & Dead & _ & Cap & _)]|[(fn & Bad & _)|[(d & Bad & _)|(k & i & Bad & _)]]]; [| |discriminate Bad|discriminate Bad|discriminate Bad].
  - destruct Keep as [Bad|(i & Eq & Kept)]; [discriminate|]. unfold object_cap in Eq. destruct (ro i); [discriminate|]. injection Eq as <-.
    inversion Root as [|key reg F]. unfold object_cap in *. destruct (ro key); intuition congruence.
  - unfold object_cap in Cap. destruct (ro x); [discriminate Cap|]. injection Cap as <-. congruence.
Qed.
