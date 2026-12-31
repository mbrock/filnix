(** A pointer call can enter an ordinary function without using a named
    call. The old rules cannot explain this callee at any entry, even
    if we let them choose another execution log. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Backend Require Import Asm Layout Amd64ProcedureLoop Amd64File SelectTerms SelectImport SelectCrossEdge
  FunctionImage FastPair FastEntry FastFrame FastReplay.
From Backend Require BufferedOrigin ImageEnter.
From Backend Require NativeEntry.
Import ListNotations.
Local Open Scope string_scope.
Definition allowed pc := match nth_error a pc with
  | Some (Ins "call" None [OSym _]) => false
  | Some (Ins "call" (Some "q") _) => match nth_error a (S pc) with
    | Some (Ins "jmp" None _) => false | _ => true end
  | _ => true end.
Lemma all_lines pc l : nth_error a pc = Some l -> allowed pc = true.
Proof.
  intro Line. assert (Ok : forallb allowed (seq 0 (List.length a)) = true) by (vm_compute; reflexivity).
  apply (proj1 (forallb_forall _ _) Ok). apply in_seq. split; [lia|].
  apply nth_error_Some. congruence.
Qed.
Lemma only log rest z who d c : explains files locate units0 V link i first log rest z who d c ->
  who = i /\ Forall (fun frame => owner frame = i) rest.
Proof.
  intro Why. induction Why as [|log rest src d o pc t dst q s b xs m F th e name A B w k c Parent IH Over Ask Route|
    log rest src d o pc t dst q s b xs m F th e A B w k c r Parent IH Ask Route Label|
    log rest src d o pc t dst q s b xs m F th e r A B w k c Parent IH Ask Route Packet Target|
    log rest src d o pc t dst q n receive line Parent IH Route Here Form Req|
    log rest frame dst caller d c v Parent IH Accept].
  - split; [reflexivity|constructor].
  - destruct IH as [-> _]. destruct Ask as (_ & _ & _ & _ & _ & _ & Line & _).
    change (nth_error a pc = Some (ins0 "call" [sym name])) in Line.
    pose proof (all_lines _ _ Line) as Ok. unfold allowed in Ok. rewrite Line in Ok. discriminate.
  - destruct IH as [-> _]. destruct Ask as [[_ [Line [[out Jump] _]]] _].
    change (nth_error a pc = Some fast_line) in Line.
    change (nth_error a (S pc) = Some (ins0 "jmp" [sym out])) in Jump.
    pose proof (all_lines _ _ Line) as Ok. unfold allowed in Ok. rewrite Line in Ok. cbn [fast_line ins] in Ok. rewrite Jump in Ok. discriminate.
  - destruct IH as [-> _]. destruct Packet as (g & Member & _ & Var & _).
    unfold B,files in Member. destruct (Fin.eq_dec dst i); destruct Member as [Eq|[]]; injection Eq as <-; discriminate.
  - destruct IH as [-> Tail]. split; [reflexivity|now constructor].
  - destruct IH as [_ Tail]. now apply Forall_cons_iff in Tail.
Qed.
Theorem separate : NativeEntry.called_at files locate units0 no_reloc V link i first j saved_bytes child BufferedOrigin.ordinary /\
  ~ ImageEnter.called files locate units0 no_reloc V link i first j saved_bytes child.
Proof.
  split.
  - destruct FastReplay.actual as (Run & _ & Why & _). exists arrive,stack0,5%nat. split; [exact Run|]. split; [reflexivity|exact Why].
  - intros (log & rest & pc & _ & _ & Why). pose proof (proj1 (only _ _ _ _ _ _ Why)). discriminate.
Qed.
