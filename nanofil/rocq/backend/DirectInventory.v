(** The loader supplies addresses for functions, global data and the
    [[origin]] records that tell the collector how many roots to scan.
    We check the counts against the compiler's frame plans in the initial
    machine and use preservation of those bytes at later calls. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Steps ExternalMachine.
From Backend Require Import Asm Plan Abi Layout EmitData Regs Amd64Machine Amd64Flow Amd64File
  Amd64Word Amd64Memory Amd64AuditWorld Amd64AuditInterface Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectImport SelectCrossEdge FunctionImage ImageViews SelectCrossEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition pin w n := match function_lower w n with Some _ => true | None => false end.
Definition foreign_fn w n := imported w n && pin w n.
Lemma pin_ok w n : pin w n = true -> exists b, function_lower w n = Some b.
Proof. unfold pin. destruct (function_lower w n); [eauto|discriminate]. Qed.
Lemma foreign_ok w n : foreign_fn w n = true -> imported w n = true /\ exists b, function_lower w n = Some b.
Proof. unfold foreign_fn. rewrite andb_true_iff. intros [A B]. exact (conj A (pin_ok w n B)). Qed.
Definition local_fn w n g := pin w n && match public_object g with
  | Some (FastAndGeneric sig _ _ _) => match fast_object w n with Some (k,_) => Z.eqb k sig | _ => false end
  | _ => true end.
Definition op_ok w md op := match op with
  | Let _ P Copy [Global n] => match find_direct n md,find_alias n md with
    | Some (Semantics.Defined g),_ => local_fn w n g
    | None,None => Validate.data_named md n || foreign_fn w n || match imported_data w n with Some _ => true | _ => false end
    | _,_ => true end
  | Call _ (Global n) _ => match find_direct n md,find_alias n md with
    | None,None => is_free_name n || foreign_fn w n | _,_ => true end
  | _ => true end.
Definition counts s info p := let read off := read_at S32 (bytes s) (info+off) in
  Z.eqb (read 16) (Zlength (fr_roots (pl_frame p))) && Z.eqb (read 36) (Zlength (pl_sites p)) && Z.eqb (read 40) (pl_nlocals p).
Definition record_ok s md f which (r : option (string * string) * Z * Z) := match r with
  | (Some (n,k),o,info) => String.eqb n (name_text (fn_name f)) && String.eqb k which &&
    match lower_function (module_symbols md) f with
    | Some pl => counts s info (if setjmp_func f then pl else share_param_lowers f pl)
    | None => true end
  | _ => false end.
Definition item_ok w md s it := match it with
  | IFunc f => forallb (fun block => forallb (op_ok w md) (b_insts block)) (fn_blocks f) &&
    forallb (fun which => existsb (record_ok s md f which) (origin_table w)) ["c";"n"] &&
    match function_interface (module_symbols md) f with
    | Some spec => stack_depth (bounds spec) <=? limit s | None => true end
  | IData n lk a items => negb (existsb (name_eqb n) (imported_data_names w)) &&
    match linkage_flags lk with
    | Some (_,flags) => match data_cache w n with Some (_,ro) => Bool.eqb ro (has_readonly flags) | None => false end
    | None => true end
  | _ => true end.
Definition check w md s := forallb (item_ok w md s) md.
Definition live m g := exists obj, object_region (global_id (payload_base g)) (m_regions m) = Some obj /\
  r_kind obj = GlobalData /\ r_life obj = Live.

(** A function can copy the address of imported data before the runtime
    fills the cache. If either word is zero, the runtime must show that
    the object is still live when the function starts. *)
Definition pending w md c := forall n g flag, value_only_import md n -> foreign_fn w n = false ->
  imported_data w n = Some (g,flag) -> let v := call_machine c in
  (SelectRuntime.word_at v (address g) = 0 \/ SelectRuntime.word_at v (address g+8) = 0) -> live (call_memory c) g.
Definition anchor w root origin := limit (call_machine origin) = limit (call_machine root) /\
  metadata_kept w (call_machine root) (call_machine origin).
Section Static.
Variable w : world.
Variable md : Syntax.module.
Variable root origin : function_call.
Hypothesis Checked : check w md (call_machine root) = true.
Lemma at_op f block op : In (IFunc f) md -> In block (fn_blocks f) -> In op (b_insts block) -> op_ok w md op = true.
Proof.
  intros F B I. pose proof (proj1 (forallb_forall _ _) Checked _ F) as H. cbn [item_ok] in H.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
  exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) H _ B) _ I).
Qed.
Lemma copied n : copies_global md n -> op_ok w md (Let n P Copy [Global n]) = true.
Proof. intros (f & block & d & F & B & I). exact (at_op _ _ _ F B I). Qed.
Lemma static : anchor w root origin ->
  (forall o info, listed w o info -> o <> 0 /\ SelectRuntime.word_at (call_machine origin) o = info) ->
  static_link w md (call_machine origin) (limit (call_machine origin)).
Proof.
  intros [Limit Keep] Listed. constructor.
  - intros n (Copy0 & _ & g & Direct). pose proof (copied _ Copy0) as C.
    cbn [op_ok] in C. rewrite Direct in C. apply pin_ok. unfold local_fn in C; apply andb_true_iff in C as [H _]; exact H.
  - intros n lk a items l flags In0 Link. pose proof (proj1 (forallb_forall _ _) Checked _ In0) as H.
    cbn [item_ok] in H. apply andb_true_iff in H as [_ H]. rewrite Link in H.
    destruct (data_cache w n) as [[g ro]|]; [|discriminate]. apply (proj1 (Bool.eqb_true_iff _ _)) in H. subst ro. eauto.
  - intros f In0 which Kind. pose proof (proj1 (forallb_forall _ _) Checked _ In0) as H.
    cbn [item_ok] in H. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ H].
    pose proof (proj1 (forallb_forall _ _) H _ Kind) as R. apply existsb_exists in R as ([[[[n k]|] o] info] & Found & Test); [|discriminate].
    cbn [record_ok] in Test. rewrite !andb_true_iff,!String.eqb_eq in Test. destruct Test as [[-> ->] Test].
    exists o,info. split; [exact Found|]. intros pl Lower. rewrite Lower in Test.
    unfold counts in Test. rewrite !andb_true_iff,!Z.eqb_eq in Test. unfold origin_counts.
    assert (Same : forall off, In off [16;36;40] -> read_at S32 (bytes (call_machine origin)) (info+off) =
      read_at S32 (bytes (call_machine root)) (info+off)).
    { intros off Off. apply read_at_agree. intros i I. change (0 <= i < 4) in I. apply Keep.
      right. left. exists o,info. split; [eexists; exact Found|]. destruct Off as [<-|[<-|[<-|[]]]]; lia. }
    rewrite (Same 16 ltac:(simpl;auto)),(Same 36 ltac:(simpl;auto)),(Same 40 ltac:(simpl;auto)). tauto.
  - exact Listed.
  - intros f spec In0 Interface. pose proof (proj1 (forallb_forall _ _) Checked _ In0) as H.
    cbn [item_ok] in H. apply andb_true_iff in H as [_ H]. rewrite Interface in H. rewrite Limit. now apply Z.leb_le.
Qed.
Lemma fast n g sig : local_fast md n g sig -> exists entry, fast_object w n = Some (sig,entry).
Proof.
  intros ([Copy0 _] & Direct & need & ws & res & Obj). pose proof (copied _ Copy0) as C.
  cbn [op_ok] in C. rewrite Direct in C. unfold local_fn in C. apply andb_true_iff in C as [_ C].
  rewrite Obj in C. destruct (fast_object w n) as [[k x]|]; [|discriminate]. apply Z.eqb_eq in C. subst. eauto.
Qed.
Lemma imports n : outside_name md n -> imported w n = true /\ exists b, function_lower w n = Some b.
Proof.
  intros ((f & b & d & args & F & B & I) & Direct & Alias & _ & _ & Free).
  pose proof (at_op _ _ _ F B I) as C. cbn [op_ok] in C. rewrite Direct,Alias,Free in C. now apply foreign_ok.
Qed.
Lemma own n lk a items : In (IData n lk a items) md -> existsb (name_eqb n) (imported_data_names w) = false.
Proof.
  intro I. pose proof (proj1 (forallb_forall _ _) Checked _ I) as H. cbn [item_ok] in H.
  apply andb_true_iff in H as [H _]. now apply negb_true_iff.
Qed.
Lemma values c K ro : cache_state w K (call_memory c) ro (call_machine c) -> pending w md c ->
  forall n, value_only_import md n -> (exists g flag, imported_data w n = Some (g,flag) /\ live (call_memory c) g) \/
    (imported w n = true /\ exists b, function_lower w n = Some b).
Proof.
  intros Cache Cold n Value. pose proof Value as (Copy0 & _ & Direct & Alias & Data & _).
  pose proof (copied _ Copy0) as C. cbn [op_ok] in C. rewrite Direct,Alias,Data in C.
  destruct (foreign_fn w n) eqn:Fn; [right; now apply foreign_ok|].
  destruct (imported_data w n) as [[g flag]|] eqn:G; [|discriminate]. left. exists g,flag. split; [reflexivity|].
  specialize (Cold _ _ _ Value Fn G). unfold imported_data in G. destruct (existsb _ _) in G; [|discriminate].
  destruct (Cache _ _ _ G) as (_ & _ & Loaded).
  destruct (Z.eq_dec (SelectRuntime.word_at (call_machine c) (address g)) 0) as [Z|A]; [apply Cold;auto|].
  destruct (Z.eq_dec (SelectRuntime.word_at (call_machine c) (address g+8)) 0) as [Z|B]; [apply Cold;auto|].
  destruct (Loaded A B) as (_ & _ & _ & _ & Live). exact Live.
Qed.
End Static.
