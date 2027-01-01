(** The selector counts instructions to find the call where a caller
    suspends. We follow the same count through fusion and allocation.
    This identifies the original operands even when two calls in the
    same block use the same symbol. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitInst Regs Amd64StaticUsesLines
  Amd64Survives Amd64EmitAllocation Amd64Compiled LocatedBranch SelectDriver SelectLayout
  SelectAccessSource SelectFamilies.
From Backend Require SelectDirect SelectDirectPlan SelectPacket SelectPollLayout SelectRep
  SelectObligations SelectCursorForm MarkCall LocatedAbi ResultCheck Amd64FullCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The ordinary layout relation hides the symbol table used by each
    instruction. We keep it here because it determines whether a call
    names an implementation or an entry. *)
Section Layout.
Variable sy : symbols.
Variable payload : list key.
Variable reads : nmap unit.

Local Definition lowered_at xs p := exists fi, fusion xs fi /\ lower_inst sy payload reads fi = Some p.
Local Definition selected_at xs e := selected_chunk xs e /\
  forall i p, e = EPlain i p -> lowered_at xs p.

Local Lemma plans xs fis pis : covers fusion xs fis ->
  all_some (lower_inst sy payload reads) fis = Some pis -> covers lowered_at xs pis.
Proof.
  intro C. revert pis. induction C as [|chunk fi rest fs F C IH]; intros pis Done.
  - injection Done as <-. constructor.
  - cbn [all_some] in Done. destruct (lower_inst _ _ _ _) as [p|] eqn:P; [|discriminate].
    destruct (all_some _ _) as [ps|]; [|discriminate]. injection Done as <-.
    constructor; [exists fi; now split|now apply IH].
Qed.

Local Lemma forget xs p : lowered_at xs p -> planned xs p.
Proof. intros (fi & F & L). exists fi,sy,payload,reads. now split. Qed.

Local Lemma ordinary_at xs i p : lowered_at xs p -> selected_at xs (EPlain i p).
Proof. intro L. split; [constructor; now apply forget|]. intros j q E. now injection E as -> ->. Qed.

Local Lemma flights counts xs pis idx acc : covers lowered_at xs pis ->
  exists es, build_einsts_rev counts idx pis acc = rev es ++ acc /\ covers selected_at xs es.
Proof.
  revert xs pis idx acc. fix IH 5. intros xs pis idx acc C.
  destruct C as [|chunk p rest ps P C].
  - exists []. split; [reflexivity|constructor].
  - pose proof (IH _ _ (idx+1)%Z (EPlain idx p::acc) C) as Keep.
    destruct C as [|next q tail qs Q T].
    + exists [EPlain idx p]. split; [reflexivity|]. constructor; [now apply ordinary_at|constructor].
    + cbn [build_einsts_rev]. destruct (try_fuse_flight _ _ _ _ _) as [e|] eqn:Fuse.
      * destruct (IH _ _ (idx+2)%Z (e::acc) T) as (es & E & S).
        exists (e::es). split; [rewrite E; cbn [rev]; now rewrite <- app_assoc|].
        rewrite app_assoc. constructor; [|exact S]. split.
        -- exact (flight _ _ _ _ _ _ _ (forget _ _ P) (forget _ _ Q) Fuse).
        -- unfold try_fuse_flight in Fuse. repeat match type of Fuse with
           | (match ?v with _ => _ end) = _ => destruct v end; try discriminate;
           injection Fuse as <-; discriminate.
      * destruct Keep as (es & E & S).
        exists (EPlain idx p::es). split; [cbn [rev]; rewrite <- app_assoc; exact E|].
        constructor; [now apply ordinary_at|exact S].
Qed.

Local Lemma position xs es off idx p : covers selected_at xs es ->
  nth_error es off = Some (EPlain idx p) -> exists chunk tail,
  skipn (preceding (firstn off es)) xs = chunk ++ tail /\ lowered_at chunk p.
Proof.
  intro C. revert off. induction C as [|chunk e rest more [Pick Lower] C IH]; intros [|off] E; try discriminate.
  - exists chunk,rest. split; [reflexivity|]. injection E as ->. now apply (Lower idx).
  - cbn [firstn]. unfold preceding. cbn [fold_right].
    rewrite <- (selected_length _ _ Pick),skipn_app,skipn_all2 by lia.
    rewrite Nat.add_comm,Nat.add_sub. exact (IH off E).
Qed.
End Layout.

Local Lemma window sy f pl n eb off idx p : lower_function sy f = Some pl ->
  nth_error (allocated_blocks pl) n = Some eb -> nth_error (eb_insts eb) off = Some (EPlain idx p) ->
  exists b chunk tail fi payload reads, nth_error (fn_blocks f) n = Some b /\
    skipn (preceding (firstn off (eb_insts eb))) (prepared_insts (b_insts b)) = chunk ++ tail /\
    fusion chunk fi /\ lower_inst sy payload reads fi = Some p.
Proof.
  intros Low Block At. destruct (lowered_blocks _ _ _ Low) as (payload & reads & _ & Blocks).
  rewrite allocated_blocks_map,nth_error_map in Block. set (counts := plan_read_counts_acc _ _) in Block.
  destruct (nth_error (pl_blocks pl) n) as [pb|] eqn:PB; [|discriminate]. injection Block as <-.
  assert (Pair : exists b, nth_error (fn_blocks f) n = Some b /\ block_lowered sy f (pl_return pl) payload reads b pb).
  { clear At. revert n PB. induction Blocks as [|x y xs ys A Rest IH]; intros [|n] PB; try discriminate.
    - injection PB as ->. now exists x.
    - exact (IH n PB). }
  destruct Pair as (b & B & _ & _ & _ & fis & F & L).
  destruct (fusion_chunks _ _ _ _ _ F) as (code & -> & Chunks).
  pose proof (plans _ _ _ _ _ _ Chunks L) as Plan.
  destruct (flights _ _ _ counts _ _ 0%Z [] Plan) as (es & Built & Body).
  pose proof (branch_choice counts pb) as Branch. rewrite Built,app_nil_r in Branch.
  destruct (branch_suffix _ _ _ _ Branch) as (_ & hidden & Split & _).
  rewrite !rev_involutive in Split. rewrite Split in Body.
  assert (Bound : off < List.length (eb_insts (build_eblock counts pb))) by (apply nth_error_Some; congruence).
  eapply position in Body; [|rewrite nth_error_app1 by exact Bound; exact At].
  rewrite firstn_app in Body. replace (off - List.length (eb_insts (build_eblock counts pb))) with 0 in Body by lia.
  rewrite app_nil_r in Body. destruct Body as (chunk & tail & Eq & fi & Pick & Lower).
  exists b,chunk,tail,fi,payload,reads. now repeat split.
Qed.

(** Seeking skips locations before the call but leaves every location
    after it in the suspended caller's continuation. *)
Local Lemma original xs k d n args tail :
  skipn k (prepared_insts xs) = Call d (Global n) args :: tail ->
  In (Call d (Global n) args) xs /\ exists rest, SelectDirect.seek k xs = Call d (Global n) args :: rest.
Proof.
  revert k. induction xs as [|i xs IH]; intros k E; [now rewrite skipn_nil in E|].
  destruct (unlocated i) eqn:Real.
  - assert (P : prepared_insts (i::xs) = prepared_check i :: prepared_insts xs) by (destruct i; easy).
    rewrite P in E. destruct k as [|k].
    + injection E as I _. destruct (Amd64FullCheck.prepared_cases i) as [->|(? & ? & ? & ? & ? & ? & -> & _)] in I;
        [subst i; split; [now left|now exists xs]|discriminate].
    + destruct (IH k E) as [M R]. split; [now right|]. destruct i; easy.
  - destruct i; try discriminate. destruct (IH k E) as [M R]. split; [now right|exact R].
Qed.

Lemma unpack d args sig : call_symbol_signature d args = Some sig ->
  SelectPacket.unpack (fast_args args) = Some args.
Proof.
  unfold call_symbol_signature,call_signature,signature,word_codes.
  destruct (ret_kinds _); [|discriminate]. destruct (all_some _ _); [|discriminate].
  destruct (all_some class_digit (map arg_class args)) as [digits|] eqn:D; [|discriminate].
  intros _. clear -D. revert digits D. induction args as [|[k v] args IH]; intros ds D; [reflexivity|].
  unfold fast_args in *. cbn [map arg_class all_some] in D. destruct k; try discriminate;
    destruct (all_some class_digit _) eqn:T; try discriminate;
    cbn [fast_args flat_map app SelectPacket.unpack]; rewrite (IH _ eq_refl); try reflexivity.
  assert (Same : value_eqb v v = true) by (destruct v; cbn; [apply name_eqb_true|apply Z.eqb_eq|apply name_eqb_true]; reflexivity).
  now rewrite Same.
Qed.

(** Both the private path and the public path emit a call, so the
    allocator must link the frame regardless of the return protocol. *)
Local Lemma reaches rc bs eb idx acts t q ws : In eb bs ->
  In (EPlain idx (PAbi acts)) (eb_insts eb) -> In (AInvoke t q ws) acts ->
  lines_reach_safepoint (reblocks_lines_acc rc bs []) = true.
Proof.
  intros B I Call. destruct (emitted_instruction rc _ [] _ _ B I) as (pre & post & ->).
  unfold lines_reach_safepoint. rewrite !existsb_app. apply orb_true_iff. right. apply orb_true_iff. left.
  cbn [reinst_lines rpinst_lines]. apply in_split in Call as (before & after & ->).
  rewrite flat_map_app. cbn [flat_map]. rewrite !existsb_app.
  apply orb_true_iff. right. apply orb_true_iff. left.
  destruct t,q; cbn [raction_lines]; try destruct (private_callee _ _);
    unfold rfast_call,rprivate_call; destruct (typed_locations _ _) as [[ls ns] nx];
    cbn [entry_call]; rewrite !existsb_app; cbn [existsb ins0 ins String.eqb orb]; repeat rewrite orb_true_r; reflexivity.
Qed.

Local Lemma framed sy f pl rc eb idx acts t q ws : allocated_context sy f pl = Some rc ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PAbi acts)) (eb_insts eb) ->
  In (AInvoke t q ws) acts -> rc_framed rc = true.
Proof.
  unfold allocated_context. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. intros C B I A. injection C as <-.
  exact (reaches _ _ _ _ _ _ _ _ B I A).
Qed.

(** The selected target is the one the module's symbol table chose.
    An entry can still lead to a definition in this file. No link
    assumption or restriction on result channels is needed here. *)
Theorem source_at md x j eb off idx acts t q ws :
  valid md = Some true -> In x (items md) ->
  action x = Instruction j eb off (EPlain idx (PAbi acts)) -> In (AInvoke t q ws) acts ->
  let n := MarkCall.symbol t in
  In (IFunc (fn x)) md /\ allocated_context (module_symbols md) (fn x) (lowered x) = Some (context x) /\
  rc_framed (context x) = true /\ (SelectRep.depth (context x) mod 16 = 0)%Z /\
  exists b d args sig c rest,
    nth_error (fn_blocks (fn x)) j = Some b /\
    SelectDirect.call_suffix b eb off = Call d (Global n) args :: rest /\
    In (Call d (Global n) args) (b_insts b) /\
    valid_inst md (temp_defs (fn x)) (Call d (Global n) args) = true /\
    call_symbol_signature d args = Some sig /\ direct_target (module_symbols md) n sig = Some t /\
    Abi.fast_result d = Some (q,c) /\ fast_args args = ws /\ SelectPacket.unpack ws = Some args /\
    unmark (EPlain idx (PAbi acts)) = EPlain idx (PAbi (MarkCall.invokes t q ws c)) /\
    forall payload reads, lower_inst (module_symbols md) payload reads (FPlain (Call d (Global n) args)) = Some (PAbi acts).
Proof.
  intros V M Act Invoke. apply item_origin in M as (i & f & pl & rc & At & _ & Low & C & Here).
  apply SelectObligations.actions in Here as (a & -> & Need). cbn [action] in Act. subst a.
  destruct Need as [E|[[_ E]|(k & block & B & [[_ E]|[(l & op & Op & E)|E]])]]; try discriminate.
  injection E as <- <- <- <-. apply nth_error_In in At. cbn [fn lowered context].
  split; [exact At|]. split; [exact C|]. split.
  - exact (framed _ _ _ _ _ _ _ _ _ _ C (nth_error_In _ _ B) (nth_error_In _ _ Op) Invoke).
  - split; [exact (SelectPollLayout.aligned _ _ _ _ C)|].
    destruct (window _ _ _ _ _ _ _ _ Low B Op) as (b & chunk & tail & fi & payload & reads & Block & Skip & F & L).
    destruct (SelectDirectPlan.origin _ _ _ _ _ _ _ _ L Invoke) as (d & args & sig & c & -> & Sg & T & R & W & _).
    rewrite (SelectCursorForm.plain _ _ F) in Skip.
    destruct (original _ _ _ _ _ _ Skip) as (I & rest & Suffix).
    exists b,d,args,sig,c,rest. split; [exact Block|]. split; [exact Suffix|]. split; [exact I|].
    split; [exact (ResultCheck.valid_call _ _ _ _ _ _ V At (nth_error_In _ _ Block) I)|].
    split; [exact Sg|]. split; [exact T|]. split; [exact R|]. split; [exact W|].
    split; [rewrite <- W; exact (unpack _ _ _ Sg)|]. split; [|intros; exact L].
    cbn [lower_inst] in L. rewrite Sg,T,R in L. cbv beta iota zeta in L.
    destruct (small_copy _ _ _ _) as [filter|] eqn:Small; injection L as <-; rewrite <- W; [|reflexivity].
    destruct (LocatedAbi.copy_filter _ _ _ _ _ Small) as (dst & src & len & ->). reflexivity.
Qed.
