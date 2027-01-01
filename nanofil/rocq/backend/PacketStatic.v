(** A named call passes through a getter before it sends its arguments.
    The getter identifies the file whose private entry the loader must
    connect to the public adapter. *)
From Stdlib Require Import List Bool ZArith String.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Flow Amd64File Gimso SelectTerms SelectRuntime SelectCrossEdge
  FunctionImage ImageViews SelectInvoke SelectDriver SelectFamilies SelectImportLane Amd64Compiled SelectImport.
From Backend Require Joint PacketManifest DirectManifest Ownership NextChoice LibraryOffer NextBranch MarkRoute.
From Backend Require Import MarkCall.
From Backend Require JointFamilies PacketChoice SelectLibrarySpan SelectStubGetter.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable mark : id -> bool.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let fast := fast_object (shared_world V).
Hypothesis Pass : JointFamilies.checked_calls arms raw locate units relocate V providers library provide mark.
Hypothesis Scan : PacketManifest.providers_ok raw units V providers locate relocate = true.
Hypothesis Built : forall i, built (files i).
Hypothesis Load : Joint.PacketLoad raw V providers locate relocate.

(** A missing definition alone does not exclude an alias. We recover
    the emitted call and use the check on its thunk. *)
Lemma no_alias i n f block d args : find_direct n (program (files i)) = None ->
  In (IFunc f) (program (files i)) -> In block (fn_blocks f) ->
  In (Call d (Global n) args) (b_insts block) -> find_alias n (program (files i)) = None.
Proof.
  intros Direct F B I. pose proof Pass as [Checked Restrict]. pose proof (proj1 (forallb_forall _ _) Checked i (Ownership.full _ i)) as H.
  unfold Joint.file_check_with in H. apply andb_true_iff in H as [_ H].
  destruct (force_pieces _) as [os|]; [|discriminate]. apply andb_true_iff in H as [_ H].
  destruct (checked_call _ _ _ _ _ _ H F B I (MarkCall.named n d args)) as
    (p & pl & rc & ord & eb & off & idx & a & Act & S).
  set (x := Item p f pl rc (Instruction ord eb off (EPlain idx (PAbi a)))) in *.
  unfold Joint.selected_by in S. apply andb_true_iff in S as [_ S]. unfold Joint.choose_route in S.
  destruct (_ && fam_free _ x) eqn:Free.
  - apply andb_true_iff in Free as [_ Free].
    destruct (MarkRoute.external_call _ _ _ idx p f pl rc ord eb off true _ Act Free) as (_ & _ & _ & _ & _ & _ & _ & Alias & _). exact Alias.
  - destruct (Joint.outside _ x) eqn:Out.
    + destruct (MarkRoute.external_call _ _ _ idx p f pl rc ord eb off false _ Act Out) as (_ & _ & _ & _ & _ & _ & _ & Alias & _). exact Alias.
    + pose proof (Restrict i os _ _ _ _ idx p f pl rc ord eb off Act Direct) as No. fold x in No. rewrite No,orb_false_l in S.
      pose proof (MarkRoute.local_refused _ _ _ idx p f pl rc ord eb off (provide i) os _ Act Direct) as Refused.
      destruct (PacketChoice.packet_request x) as [[[[m [|r k]] dst] ys]|] eqn:Req in S.
      2: { destruct (DirectManifest.owner _ _) in S; [|discriminate].
           destruct (fast_object _ _) in S; [discriminate|].
           destruct (_ && _) eqn:Ok in S; [|discriminate].
           apply andb_true_iff in Ok as [Ok _]. apply andb_true_iff in Ok as [Span _].
           unfold Joint.long_outside in Span. rewrite Req in Span.
           unfold PacketChoice.packet_request,x in Req. unfold thunk_with,x in Span. cbn [action] in Req,Span.
           destruct (decode_named _) as [[[[pos d'] [|name tag]] xs]|] eqn:Dec; try discriminate.
           injection Req as <- -> _ _. destruct (nth_error _ _) in Span; [|discriminate].
           apply andb_true_iff in Span as [_ Span]. apply andb_true_iff in Span as [_ Check].
           destruct (force_pieces _) in Check; [|discriminate].
           destruct (SelectLibrarySpan.long_spec _ _ _ _ _ _ _ _ Check) as (_ & _ & _ & _ & Getter & _).
           destruct (SelectStubGetter.external_spec _ _ _ _ Getter) as (_ & _ & _ & Alias & _).
           apply named_spec in Dec. destruct Act; cbn [unmark invokes List.app] in Dec; unfold named_op in Dec; try discriminate;
             injection Dec; intros; subst; exact Alias. }
      all: exfalso; apply Bool.diff_true_false; rewrite <- Refused; symmetry; apply orb_true_iff.
      all: apply orb_true_iff in S as [Other|Local]; [now left|right; now apply andb_true_iff in Local as [Local _]].
Qed.

(** Two files can have the same IR environment. The getter address
    resolves to just one of them. *)
Lemma recover i j r site b q : let n := site_name site in
  fast n = None -> (exists f block, In (IFunc f) (program (files i)) /\ In block (fn_blocks f) /\
    In (Call (site_result site) (Global n) (site_args site)) (b_insts block)) ->
  getter_route files locate i j r n -> generic_route L (files i) (files j) site b q ->
  exists sig, NextChoice.check files owner locate relocate V i site sig = true /\ owner n = Some j /\
    NextChoice.shape (program (files j)) (callee b) site = true /\
    (find_fn (env (files i)) n = None /\ external_target (env (files i)) n = true /\ is_free_name n = false) /\
    forall D, FunctionImage.adapter_link (active_world V j D) (files j) (callee b).
Proof.
  intros n Miss (f & block & F & B & I) (_ & _ & x & X & Loc) (Link & _ & Found & Name & Pc).
  unfold L,NextChoice.links in Link. fold n in Link,Found,Name. destruct (find_fn _ _) eqn:Absent; [discriminate|].
  destruct (owner n) as [k|] eqn:Own; [|discriminate].
  assert (Mod : ge_module (env (files i)) = program (files i)) by exact (MarkRoute.module_eq raw V providers Built i).
  unfold find_fn in Absent. rewrite Mod in Absent.
  destruct (find_direct _ _) eqn:Direct; [discriminate|].
  pose proof (no_alias i n _ _ _ _ Direct F B I) as Alias.
  pose proof (DirectManifest.inspect raw (PacketManifest.provided raw units V providers locate relocate) i n f block _ _ Scan F B I) as Test.
  cbn [PacketManifest.provided] in Test. fold owner fast in Test.
  change (find_direct n (program (raw i)) = None) in Direct.
  change (find_alias n (program (raw i)) = None) in Alias.
  rewrite Own,Miss,Direct,Alias in Test.
  destruct (PacketManifest.packet_site raw V providers locate relocate i site Test) as (sig & _ & Check).
  destruct (NextBranch.positions raw owner locate relocate V i site sig Check) as (e & s & At & Send).
  destruct (NextBranch.static raw owner locate relocate V i site sig e s Built Check At Send) as
    (h & b' & q' & r' & base & _ & _ & Lower & Owner & _ & _ & (_ & _ & y & Y & To) & _ & Route & _ & _ & _ & Shape & _ & _ & Ext & Free & _).
  fold files n in Y,To,Shape,Owner,Route. rewrite X in Y. injection Y as <-. rewrite Loc in To. injection To as <- <-.
  destruct Route as (_ & _ & Def & _). fold n in Def. rewrite Found in Def. injection Def as Eq. rewrite <- Eq in Shape.
  exists sig. split; [exact Check|]. split; [congruence|]. split; [exact Shape|].
  split; [exact (conj eq_refl (conj Ext Free))|].
  rewrite Name in Pc. intro D. exact (proj2 (Load i site sig Check j base _ q Owner Lower Found Pc)).
Qed.
End Image.
