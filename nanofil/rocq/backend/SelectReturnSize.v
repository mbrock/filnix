(** An indirect caller can ask for more words than a function returns.
    The [[fast-generic-convention|generic entry]] must run the function
    first. The caller checks the size only on a normal return. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition caller := ir_fn{ "export" "caller"(P %"p") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"r" : W = %"q" () => ret %"r"
} }.
Definition callee := ir_fn{ "export" "callee"() -> RVoid {
  @"entry": => unreachable
} }.
Definition target := mkPtr 4096 (Fn (TAtom "callee")).
Definition ge f g := mkGenv [IFunc f; IFunc g] [(TAtom "callee",target)] free_res.

(** We count successful steps before the final observation. A size
    check that fires at entry instead of return fails these examples
    even when both checks would report the same error. *)
Fixpoint after (n : nat) env c :=
  match n with
  | O => Some (step env c)
  | S k => match step env c with Next d => after k env d | _ => None end
  end.

Definition observes f g m n o := valid [IFunc f; IFunc g] = Some true /\ exists fr,
  call_frame f [WPtr target] = Some fr /\ after n (ge f g) (mkConfig fr [] m (-1)) = Some (Done o).

Example callee_stops_first m : observes caller callee m 4 Unreachable.
Proof. split; [vm_compute; reflexivity|]. eexists. split; reflexivity. Qed.

Definition pair := ir_fn{ "export" "caller"(P %"p") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"p";
    (RawCall (CTuple [(TAtom "r",W);(TAtom "s",W)]) (Tmp (TAtom "q")) []) => ret %"r"
} }.
Definition one := ir_fn{ "export" "callee"() -> (RClass W) { @"entry": => ret #7 } }.
Definition bad := ir_fn{ "export" "callee"() -> (RClass W) {
  @"entry": %"q" : F = CheckFunction #0; rawcall void %"q" () => ret #7
} }.
Definition needs_arg := ir_fn{ "export" "callee"(W %"x") -> (RClass W) { @"entry": => ret %"x" } }.

Example short_normal m : observes pair one m 4 (Trap ReturnSize).
Proof. split; [vm_compute; reflexivity|]. eexists. split; reflexivity. Qed.
Example callee_traps_first m : observes pair bad m 4 (Trap NotAFunction).
Proof. split; [vm_compute; reflexivity|]. eexists. split; reflexivity. Qed.
Example short_arguments m : observes pair needs_arg m 2 (Trap ArgumentSize).
Proof. split; [vm_compute; reflexivity|]. eexists. split; reflexivity. Qed.

(** The loop reaches its own entry again with the caller still waiting.
    Each trip takes two steps and leaves the fuel negative. *)
Definition spins := ir_fn{ "export" "callee"() -> (RClass W) {
  @"entry": => goto poll "loop"; @"loop": => goto poll "loop"
} }.
Example no_return m : valid [IFunc pair; IFunc spins] = Some true /\ exists fr loop stack,
  call_frame pair [WPtr target] = Some fr /\
  after 6 (ge pair spins) (mkConfig fr [] m (-1)) = Some (Next (mkConfig loop stack m (-4))) /\
  forall fuel, fuel < 0 -> after 1 (ge pair spins) (mkConfig loop stack m fuel) =
    Some (Next (mkConfig loop stack m (fuel - 1))).
Proof.
  split; [vm_compute; reflexivity|]. do 3 eexists. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  intros [|p|p] Neg; [easy|discriminate|reflexivity].
Qed.

(** The adapter supplies one zero word when a void function returns.
    The caller may discard it, read it as an integer or read it as a
    pointer without a [[capability]]. A second word is still missing. *)
Definition nothing := ir_fn{ "export" "callee"() -> RVoid { @"entry": => ret void } }.
Definition pointer := ir_fn{ "export" "caller"(P %"p") -> (RClass P) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"r" : P = %"q" () => ret %"r"
} }.
Example void_integer m : observes caller nothing m 5 (Ret (WInt 0)).
Proof. split; [vm_compute; reflexivity|]. eexists. split; reflexivity. Qed.
Example void_pointer m : observes pointer nothing m 5 (Ret (WPtr (mkPtr 0 CNone))).
Proof. split; [vm_compute; reflexivity|]. eexists. split; reflexivity. Qed.
Example void_short m : observes pair nothing m 4 (Trap ReturnSize).
Proof. split; [vm_compute; reflexivity|]. eexists. split; reflexivity. Qed.
Example void_discard : short_fixed (mkPending CVoid (Some ([],[]))) RetVoid = false /\
  converted_outcome [] [] RetVoid = Some RetVoid.
Proof. split; reflexivity. Qed.
