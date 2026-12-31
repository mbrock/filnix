(** With a zero tag, the machine enters the adapter in its own file.
    A matching tag takes the fast branch. A bad adapter address leaves
    the generic branch without a destination. The static check cannot
    tell the three memories apart. The published theorems leave this
    pointer rule disabled. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64ProcedureLoop Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage SelectIndirectLink
  SelectDriver SelectRep ImageViews Amd64Compiled Regs SelectFootprint Amd64Step WordImage.
From Backend Require FastPair MachineReplay SelectImport SelectFreeLink ImageWords ObjectWords BufferEntry Indirect.
From Backend Require SelectDynamicForm.
Import ListNotations.
Local Open Scope Z_scope.
Example fixed_boundary :
  SelectDynamicForm.local_path md 135 (repeat (Arg L (Const 1)) 16) (RClass L) (IFunc f) = true /\
  SelectDynamicForm.local_path md 135 (repeat (Arg L (Const 1)) 17) (RClass L) (IFunc f) = false.
Proof. vm_compute. split; reflexivity. Qed.
Definition loaded t a := ImageWords.targets raw loc (V t a) providers (fun _ => false) T (arm t a).
Lemma selected t a : accepts t a = true -> exists os x,
  ImageWords.checked raw loc (V t a) providers (fun _ => false) T (arm t a) i os x.
Proof.
  unfold accepts. destruct (force_pieces _) as [os|] eqn:Build; [|discriminate].
  intro H. apply existsb_exists in H as (x & InX & On).
  exists os,x. exact (conj Build (conj InX (conj On On))).
Qed.
Lemma memory : represents_memory (W 0 dst) (input 0 dst) SelectFreeLink.empty /\
  represents_memory (W 135 dst) (input 135 dst) SelectFreeLink.empty /\
  represents_memory (W 0 0) (input 0 0) SelectFreeLink.empty.
Proof. vm_compute. repeat split; discriminate. Qed.
Lemma old_words t : Indirect.words raw (V t dst) providers T.
Proof.
  intros j k name b g l p Low Own Find Lab Pc v m (_ & _ & A & B & _).
  destruct (pin _ _ Low) as [-> ->]. injection Own as <-.
  change (Some (Semantics.Defined f) = Some (Semantics.Defined g)) in Find. injection Find as <-.
  change (Some (impl_symbol 0 (name_text n)) = Some l) in Lab. injection Lab as <-.
  destruct checks as (_ & _ & _ & Label & Addr & _).
  change (label_pc ls (impl_symbol 0 (name_text n)) = Some p) in Pc. rewrite Label in Pc. injection Pc as <-.
  split; [exact A|]. exact (eq_trans B (eq_sym Addr)).
Qed.
Lemma good : loaded 0 dst.
Proof.
  split; [|intros j os x Check A ord eb off op idx out p sig args size cells need results name b g Act Dec Low Own Find Var;
    destruct (pin _ _ Low) as [-> ->]; injection Own as <-;
    change (Some (Semantics.Defined f) = Some (Semantics.Defined g)) in Find; injection Find as <-; discriminate].
  intros j os x Check b fast generic tag (k & name & g & l & p & Low & Own & Find & Lab & Pc & -> & Row).
  destruct (pin _ _ Low) as [-> ->]. injection Own as <-.
  change (Some (Semantics.Defined f) = Some (Semantics.Defined g)) in Find. injection Find as <-.
  change (Some (impl_symbol 0 (name_text n)) = Some l) in Lab. injection Lab as <-.
  destruct checks as (_ & _ & _ & Label & Addr & _).
  change (label_pc ls (impl_symbol 0 (name_text n)) = Some p) in Pc. rewrite Label in Pc. injection Pc as <-.
  change (fast = None /\ tag = 0) in Row. destruct Row as [-> ->].
  change (ObjectWords.header (W 0 dst) base None (address_of (addr (raw i)) q) 0). rewrite Addr.
  split; [vm_compute; discriminate|]. intros v m (_ & _ & A & B & C & D). now repeat split.
Qed.
Lemma necessary t a : accepts t a = true -> loaded t a -> represents_memory (W t a) (input t a) SelectFreeLink.empty ->
  t = 0 /\ a = dst.
Proof.
  intros Hit [Load _] Rep. destruct (selected _ _ Hit) as (os & x & Check).
  assert (Demand : ImageWords.needs raw (V t a) providers T i x base None dst 0).
  { exists i,n,f,(impl_symbol 0 (name_text n)),q.
    destruct checks as (_ & _ & _ & Label & Addr & _).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Label|]. split; [exact (eq_sym Addr)|]. now split. }
  destruct (Load i os x Check _ _ _ _ Demand) as [_ Read].
  destruct (Read _ _ Rep) as (_ & Tag & _ & Adapter).
  destruct Rep as (_ & _ & _ & A & _ & H). exact (conj (eq_trans (eq_sym H) Tag) (eq_trans (eq_sym A) Adapter)).
Qed.
Example refused : ~ loaded 135 dst /\ ~ loaded 0 0.
Proof.
  destruct checks as (_ & Hit & Miss & _). destruct memory as (_ & M & N). split; intro Load.
  - destruct (necessary _ _ Hit Load M) as [Bad _]. discriminate.
  - destruct (necessary _ _ Miss Load N) as [_ Bad]. discriminate.
Qed.
Definition first := mkFunctionCall FastPair.entryname FastPair.send [WPtr (mkPtr base (Fn n));WInt FastPair.wide] SelectFreeLink.empty (input 0 dst).
Definition arrived_at v := get_reg S64 RSI v = base /\ get_reg S64 RDX v = 8 /\
  represents_memory (W 0 dst) v SelectFreeLink.empty.
Lemma from_run k :
  (match run 0 dst k with Some (log,j,p,v) => log = [] /\ j = i /\ p = q /\ arrived_at v | _ => False end) ->
  exists v, reaches (files 0 dst) loc rel i first [] i q v /\ arrived_at v.
Proof.
  assert (Begin : reaches (files 0 dst) loc rel i first [] i 5 (input 0 dst)) by (apply begin_at; reflexivity).
  destruct (run 0 dst k) as [[[[log j] p] v]|] eqn:Steps; [|contradiction].
  intros (-> & -> & -> & Rest). exists v. exact (conj (MachineReplay.sound _ _ _ _ _ _ _ _ _ _ Begin _ _ _ _ Steps) Rest).
Qed.
Example arrived : exists v, reaches (files 0 dst) loc rel i first [] i q v /\ arrived_at v.
Proof. apply (from_run 45). vm_compute. repeat split; discriminate. Qed.
Example changed : (match run 135 dst 39 with Some (_,_,p,v) => nth_error ls p = Some SelectImport.fast_line /\
  represents_memory (W 135 dst) v SelectFreeLink.empty | _ => False end) /\
  (match run 0 0 44 with Some (_,_,p,v) => nth_error ls p = Some generic_line /\
  represents_memory (W 0 0) v SelectFreeLink.empty | _ => False end) /\ run 0 0 45 = None.
Proof. vm_compute. repeat split; discriminate. Qed.
