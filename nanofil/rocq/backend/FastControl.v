(** The loader and the runtime agree on both entries for a function
    with a fast path. The checker rejects a missing registration, but
    the loader must rule out a corrupt entry or signature in memory. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Flow Amd64File
  Amd64ProcedureLoop SelectTerms SelectRuntime SelectCrossEdge FunctionImage SelectDriver
  ImageViews Amd64Compiled Regs FastObject.
From Backend Require SelectFreeLink ImageWords ObjectWords.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition loaded a t := ImageWords.targets raw loc (V register a t) providers (fun _ => false) T (arm (V register a t)).
Lemma good : loaded entry 135.
Proof.
  split; [|intros j os x Check A ord eb off op idx out ptr sig args size cells need results name b g Act Dec Low Own Find Var;
    destruct (pin _ _ Low) as [-> ->]; injection Own as <-;
    change (Some (Semantics.Defined f) = Some (Semantics.Defined g)) in Find; injection Find as <-; discriminate].
  intros j os x Check b fast generic tag (k & name & g & l & pc & Low & Own & Find & Lab & Pc & -> & Row).
  destruct (pin _ _ Low) as [-> ->]. injection Own as <-.
  change (Some (Semantics.Defined f) = Some (Semantics.Defined g)) in Find. injection Find as <-.
  change (Some ".Lnarrow..generic" = Some l) in Lab. injection Lab as <-.
  destruct checks as (_ & _ & Label & Addr & _).
  change (label_pc ls ".Lnarrow..generic" = Some pc) in Pc. rewrite Label in Pc. injection Pc as <-.
  change (fast = Some entry /\ tag = 135) in Row. destruct Row as [-> ->].
  change (ObjectWords.header (W register entry 135) base (Some entry) (address_of (addr (raw i)) q) 135).
  rewrite Addr. split; [vm_compute; discriminate|]. intros v m (_ & _ & A & B & C & D & E & F). now repeat split.
Qed.
Lemma memory : represents_memory (W register entry 135) (input entry 135) SelectFreeLink.empty /\
  represents_memory (W register 0 135) (input 0 135) SelectFreeLink.empty /\
  represents_memory (W register entry 0) (input entry 0) SelectFreeLink.empty.
Proof. vm_compute. repeat split; discriminate. Qed.
Lemma necessary a t : accepts (V register a t) = true -> loaded a t ->
  represents_memory (W register a t) (input a t) SelectFreeLink.empty -> a = entry /\ t = 135.
Proof.
  unfold accepts. destruct (force_pieces _) as [os|] eqn:Build; [|discriminate].
  intros Hit [Load _] Rep. apply existsb_exists in Hit as (x & InX & On).
  assert (Demand : ImageWords.needs raw (V register a t) providers T i x base (Some entry) dst 135).
  { exists i,n,f,".Lnarrow..generic",q. destruct checks as (_ & _ & Label & Addr & _).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Label|]. split; [exact (eq_sym Addr)|].
    change (Some entry = Some entry /\ 135 = 135). split; reflexivity. }
  destruct (Load i os x (conj Build (conj InX (conj On On))) _ _ _ _ Demand) as [_ Read].
  destruct (Read _ _ Rep) as (_ & Tag & _ & _ & _ & Fast).
  destruct Rep as (_ & _ & _ & A & _ & _ & _ & H). exact (conj (eq_trans (eq_sym A) Fast) (eq_trans (eq_sym H) Tag)).
Qed.
Example refused : ~ loaded 0 135 /\ ~ loaded entry 0.
Proof.
  assert (Accepted : accepts (V register 0 135) = true /\ accepts (V register entry 0) = true)
    by (vm_compute; split; reflexivity).
  destruct memory as (_ & M & N). split; intro Load.
  - destruct (necessary _ _ (proj1 Accepted) Load M) as [Bad _]. discriminate.
  - destruct (necessary _ _ (proj2 Accepted) Load N) as [_ Bad]. discriminate.
Qed.
