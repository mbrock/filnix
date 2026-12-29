(** The compiler drops a limit whose result nobody uses. The allocator
    then gives the pointer's register to the constant 42. The located
    program still reads the pointer at the limit, where the IR sees
    address 17. This example shows why the allocation theorem has to
    exclude dropped reads even when every name has one definition. *)

From Stdlib Require Import String List Bool ZArith Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Abi Regs Amd64StaticUsesLines Located LocatedAllocation.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Import IRNotation.
Definition dropped :=
  ir_fn{ "export" "dropped"(P %"p") -> (RClass L) {
    @"entry": %"x" : L = Ptoi %"p";
      %"b" : L = Copy #42;
      %"u" : L = (Limit 8) %"p" => ret %"b"
  } }.
Example included : fully_materialized [IFunc dropped].
Proof.
  intros f pl rc [E|[]] L C. injection E as <-.
  vm_compute in L. injection L as <-. vm_compute.
  intros n [<-|[<-|[<-|[]]]]; reflexivity.
Qed.
Definition program := [IFunc dropped].
Definition chosen := allocated_layout (module_symbols program).
Definition block0 := hd (mkBlock (TAtom "") [] [] (JRet (Const 0))) (fn_blocks dropped).

Example excluded : ~ no_dropped_reads program.
Proof.
  intro H.
  assert (Plan : exists pl, lower_function (module_symbols program) dropped = Some pl /\
    exists rc, allocated_context (module_symbols program) dropped pl = Some rc).
  { assert (Ok : match lower_function (module_symbols program) dropped with
      | Some pl => match allocated_context (module_symbols program) dropped pl with
                   | Some _ => true | _ => false end
      | None => false end = true) by (vm_compute; reflexivity).
    destruct (lower_function _ _) as [pl|]; [|discriminate].
    exists pl. split; [reflexivity|]. destruct (allocated_context _ _ _); [eauto|discriminate]. }
  destruct Plan as (pl & L & rc & C).
  specialize (H dropped pl rc _ block0 (hd Fence (skipn 2 (b_insts block0)))
    (or_introl eq_refl) L C eq_refl (or_introl eq_refl)
    (or_intror (or_intror (or_introl eq_refl)))). vm_compute in H. specialize (H eq_refl). discriminate H.
Qed.

(** The list includes every IR state, so the simulation cannot choose
    a different visit to the limit to match the located state. *)
Definition ge := mkGenv program [] (fun _ _ => None).
Definition ptr0 := WPtr (mkPtr 17 CNone).
Definition start := mkFrame dropped [(TAtom "p",ptr0)] [] None (Enter (TAtom "entry") None).
Definition init := mkConfig start [] (mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None)) 1.
Definition advance1 c := match step ge c with Next d => d | _ => c end.
Definition post := advance1 (advance1 (advance1 init)).
Definition states := [init; advance1 init; advance1 (advance1 init); post; advance1 post].
Lemma all_states c d : reachable ge c d -> In c states -> In d states.
Proof.
  intro H. induction H as [c d S| |]; auto.
  destruct S as [c d S|c q k a S Fresh]; intros [<-|[<-|[<-|[<-|[<-|[]]]]]];
    vm_compute in S; try discriminate; injection S as <-; vm_compute; tauto.
Qed.
(** Register R10 holds the address, then its integer conversion, then
    the constant. The capability slot never changes. *)
Definition regs a : Located.store := fun h => match h with
  | HReg HR10 => CWord (WInt a) | _ => CCap CNone end.
Definition lc c a := mkLConfig (placed (c_frame c) (regs a)) [] (c_mem c) (c_fuel c).
Definition aux c a := advance1 (mkConfig (mkFrame dropped
  [(TAtom "p",WPtr (mkPtr a CNone));(TAtom "x",WInt a);(TAtom "b",WInt a)] [] None (fr_at (c_frame c))) [] (c_mem c) (c_fuel c)).
Lemma go : lreachable ge chosen (lc init 17) (lc post 42).
Proof.
  eapply rt_trans with (y:=lc (advance1 init) 17); [apply rt_step|].
  - eapply lstep_local with (s0:=regs 17) (s1:=regs 17) (s2:=regs 17) (c':=aux init 17);
      [apply loses_same|apply step_next; vm_compute; reflexivity|reflexivity|apply loses_same| |apply loses_same].
    split; [|reflexivity]. intros n k I W. vm_compute in I. destruct I as [I|[I|[I|[I|[]]]]]; injection I as <- <-; vm_compute in *; intuition congruence.
  - eapply rt_trans with (y:=lc (advance1 (advance1 init)) 17); apply rt_step.
    + eapply lstep_local with (s0:=regs 17) (s1:=regs 17) (s2:=regs 17) (c':=aux (advance1 init) 17);
        [apply loses_same|apply step_next; vm_compute; reflexivity|reflexivity|apply loses_same| |apply loses_same].
      split; [|reflexivity]. intros n k I W. vm_compute in I. destruct I as [I|[I|[I|[I|[]]]]]; injection I as <- <-; vm_compute in *; intuition congruence.
    + eapply lstep_local with (s0:=regs 17) (s1:=regs 17) (s2:=regs 42) (c':=aux (advance1 (advance1 init)) 17);
        [apply loses_same|apply step_next; vm_compute; reflexivity|reflexivity|apply loses_same| |apply loses_same].
      split.
      * intros n k I W. vm_compute in I. destruct I as [I|[I|[I|[I|[]]]]]; injection I as <- <-; vm_compute in *; intuition congruence.
      * intros [r| |] Keep; try reflexivity. destruct r; try reflexivity. exfalso.
        apply (Keep (TAtom "b") L); vm_compute; intuition congruence.
Qed.
Example unsound : ~ allocation_sound program chosen.
Proof.
  intro H. assert (Start : starts chosen dropped [ptr0] (c_mem init) 1 init (lc init 17)).
  { exists start, (regs 17). split; [reflexivity|]. split; [|auto].
    clear H. intros n k x I Eq. vm_compute in I. destruct I as [I|[I|[I|[I|[]]]]]; injection I as <- <-; vm_compute in *; congruence. }
  destruct (H ge dropped _ _ _ _ _ eq_refl (or_introl eq_refl) Start _ go) as (c & Reach & Match & _).
  destruct Match as [[_ [_ [_ At]]] [_ [_ [_ Use]]]].
  specialize (Use _ (TAtom "p") (loses_same _ _) (or_introl eq_refl)).
  destruct (all_states _ _ Reach (or_introl eq_refl)) as [<-|[<-|[<-|[<-|[<-|[]]]]]]; vm_compute in At,Use; congruence.
Qed.

Theorem dropped_limit_refutes_unguarded :
  ~ (forall md, Validate.valid md = Some true -> plain_module md -> fully_materialized md ->
       (forall f, In (IFunc f) md -> NoDup (map fst (function_temps f))) ->
       allocation_sound md (allocated_layout (module_symbols md))).
Proof.
  intro Alloc. apply unsound. apply Alloc.
  - vm_compute. reflexivity.
  - intros f [H|[]]. injection H as <-. reflexivity.
  - exact included.
  - intros f [H|[]]. injection H as <-. vm_compute.
    repeat (apply NoDup_cons; [simpl; intuition congruence|]). apply NoDup_nil.
Qed.
