(** A pointer takes two argument registers. We count its address and
    [[lower]] separately so that the caller and callee agree on which
    register holds the next argument. *)

From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Evidence.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Machine Amd64AllocatedHome
  Amd64AuditWorld Amd64Memory Amd64Asm Amd64Step Amd64File Amd64Procedure Amd64EmitStack Located Gimso
  SelectRep SelectInstall SelectHomes SelectMoves SelectReturn SelectFragment SelectDriver.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Fixpoint unpack (ws : list Plan.word) : option (list arg) := match ws with
  | [] => Some []
  | Wf W (SrcVal W src)::rest => option_map (cons (Arg W src)) (unpack rest)
  | Wf L (SrcVal L src)::rest => option_map (cons (Arg L src)) (unpack rest)
  | Wf Single (SrcVal Single src)::rest => option_map (cons (Arg Single src)) (unpack rest)
  | Wf Double (SrcVal Double src)::rest => option_map (cons (Arg Double src)) (unpack rest)
  | Wf L (SrcAddr src)::Wf L (SrcLower low)::rest =>
      if Validate.value_eqb src low then option_map (cons (Arg P src)) (unpack rest) else None
  | _ => None end.

Lemma unpack_spec ws args : unpack ws = Some args -> ws = Abi.fast_args args.
Proof.
  revert ws args. fix IH 1. intros [|[k src] rest] args; [now intros [= <-]|].
  cbn [unpack]. repeat match goal with
  | |- (if Validate.value_eqb ?v ?u then _ else _) = _ -> _ =>
      destruct (Validate.value_eqb v u) eqn:Same; [apply Evidence.value_eqb_eq in Same; subst u|discriminate]
  | |- option_map _ (unpack ?tail) = _ -> _ => destruct (unpack tail) eqn:Tail; [|discriminate]
  | |- match ?v with _ => _ end = _ -> _ => destruct v; try discriminate end.
  all: intros [= <-]; rewrite (IH _ _ Tail); reflexivity.
Qed.

Definition lane := (string * gpr)%type.
Definition bank : list lane := [("d",RDX);("c",RCX);("r8",R8);("r9",R9)].
Definition loc (r : lane) := LocReg (fst r).

Fixpoint loads rc ws (rs : list lane) := match ws,rs with
  | Wf _ src::tail,r::more => rword_reg_load rc src (fst r) ++ loads rc tail more
  | _,_ => [] end.

Lemma register_lines rc ws (rs : list lane) : (List.length ws <= List.length rs)%nat ->
  let ls := map loc (firstn (List.length ws) rs) in
  rtyped_stack_args_acc rc ws ls [] = [] /\ rprivate_stack_args_acc rc ws ls [] = [] /\
  rprivate_reg_args_acc rc ws ls [] = [] /\
  forall acc, rtyped_register_args_acc rc ws ls acc = rev acc ++ loads rc ws rs.
Proof.
  revert rs. induction ws as [|[k src] ws IH]; intros rs Len ls.
  - repeat split. intro acc. cbn [rtyped_register_args_acc loads]. unfold rev'. now rewrite <- rev_alt,app_nil_r.
  - destruct rs as [|r rs]; [cbn in Len; lia|]. destruct (IH rs ltac:(cbn in Len; lia)) as (A & B & C & D).
    split; [exact A|]. split; [exact B|]. split; [exact C|]. intro acc.
    unfold ls. cbn [firstn List.length map rtyped_register_args_acc loc loads].
    rewrite D,rev_append_rev,rev_app_distr,rev_involutive,app_assoc. reflexivity.
Qed.

Inductive packed rc s u e (R : Z -> cap -> Prop) : list arg -> list Values.word -> list Z -> Prop :=
| empty : packed rc s u e R [] [] []
| integer (half : bool) src x args xs zs : input_word half rc s u e src x ->
    packed rc s u e R args xs zs ->
    packed rc s u e R (Arg (if half then W else L) src::args)
      (WInt (wrap (width half) x)::xs) (wrap (width half) x::zs)
| pointer src x lw cap args xs zs : pair_input rc s u src x lw ->
    (forall ge, value_x ge e P src = Some (WPtr (mkPtr (wrap S64 x) cap))) ->
    wrap S64 lw = lw -> R lw cap -> packed rc s u e R args xs zs ->
    packed rc s u e R (Arg P src::args) (WPtr (mkPtr (wrap S64 x) cap)::xs) (wrap S64 x::lw::zs).

Definition arg_class (a : arg) := match a with Arg k _ => k end.

Section Words.
Context (rc : rctx) (s u : machine) (e : env) (R : Z -> cap -> Prop)
  (args : list arg) (xs : list Values.word) (zs : list Z).
Lemma packed_values ge : packed rc s u e R args xs zs -> map_option (arg_x ge e) args = Some xs.
Proof.
  intro Given. induction Given; [reflexivity| |]; cbn [map_option arg_x].
  - rewrite (input_value _ _ _ ge _ _ _ half H),IHGiven. reflexivity.
  - now rewrite H0,IHGiven.
Qed.

Lemma packed_size : packed rc s u e R args xs zs -> List.length xs = List.length args /\ List.length (Abi.fast_args args) = List.length zs.
Proof.
  intro Given. induction Given;
    [now split|destruct half|]; unfold Abi.fast_args in *; cbn; destruct IHGiven as [A B]; now rewrite A,B.
Qed.

Lemma packed_bank rs : packed rc s u e R args xs zs -> (List.length zs <= List.length rs)%nat ->
  bank_locations (map word_class (Abi.fast_args args)) (map fst rs) 0 0 =
    (map loc (firstn (List.length zs) rs),0,0).
Proof.
  intro Given. revert rs. induction Given; intros rs Fits; [reflexivity| |].
  - destruct rs as [|r rs]; [cbn in Fits; lia|]. specialize (IHGiven rs ltac:(cbn in Fits; lia)).
    unfold Abi.fast_args in *. destruct half; cbn; now rewrite IHGiven.
  - destruct rs as [|r [|q rs]]; try (cbn in Fits; lia). specialize (IHGiven rs ltac:(cbn in Fits; lia)).
    unfold Abi.fast_args in *. cbn. now rewrite IHGiven.
Qed.

Lemma packed_classes ps : packed rc s u e R args xs zs -> map (@fst class name) ps = map arg_class args ->
  map word_class (Abi.fast_params ps) = map word_class (Abi.fast_args args).
Proof.
  intro Given. revert ps. induction Given; intros [|[k n] ps] Eq; try discriminate; [reflexivity| |];
    injection Eq as -> Tail; specialize (IHGiven _ Tail); unfold Abi.fast_params,Abi.fast_args in *.
  - destruct half; cbn; now rewrite IHGiven.
  - cbn. now rewrite IHGiven.
Qed.
End Words.

(** When a parameter still lacks a value, its name must occur in
    the part of the argument list that we have yet to process. *)
Definition paired_at w (R : Z -> cap -> Prop) all ps src e := forall n,
  match lookup n src,lookup n e with
  | None,None => In (P,n) all -> In (P,n) ps
  | Some (Pointer addr low),Some (WPtr p) => In (P,n) all /\
      incoming w addr = Some (ptr_addr p) /\ exists lw, incoming w low = Some lw /\ R lw (ptr_cap p)
  | Some (Integer k l),Some x => ~ In (P,n) all /\ describes w (fun _ _ => False) (Integer k l) x
  | _,_ => False end.

Lemma paired_next w R all ps src e n k a x : paired_at w R all ((k,n)::ps) src e ->
  (match a,x with
  | Pointer addr low,WPtr p => In (P,n) all /\ incoming w addr = Some (ptr_addr p) /\
      exists lw, incoming w low = Some lw /\ R lw (ptr_cap p)
  | Integer j l,y => ~ In (P,n) all /\ describes w (fun _ _ => False) (Integer j l) y
  | _,_ => False end) -> paired_at w R all ps (put n a src) (put n x e).
Proof.
  intros Old New m. rewrite !lookup_put_name. destruct (name_eqb m n) eqn:E.
  - apply name_eqb_true in E. subst m. now destruct a,x.
  - specialize (Old m). destruct (lookup m src),(lookup m e); try assumption.
    intros Param. destruct (Old Param) as [Bad|Ok]; [injection Bad as _ ->; now rewrite (proj2 (name_eqb_true _ _) eq_refl) in E|assumption].
Qed.

Lemma packed_bind rc s u e R args xs zs w all ps ls src env :
  packed rc s u e R args xs zs -> map (@fst class name) ps = map arg_class args ->
  incl ps all -> (forall n k, In (k,n) all -> In (P,n) all -> k = P) ->
  Forall2 (fun l z => incoming w l = Some z) ls zs -> paired_at w R all ps src env ->
  paired_at w R all [] (sources ps ls src)
    (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine ps xs) env).
Proof.
  intro Given. revert ps ls src env. induction Given; intros [|[k n] ps] ls src0 env Eq Sub Unique Lines Old; try discriminate.
  - exact Old.
  - injection Eq as -> Tail. inversion Lines as [|l z more zs' Word Rest]; subst.
    pose proof (Sub _ (or_introl eq_refl)) as Member.
    destruct half; cbn [sources combine fold_left fst snd].
    all: eapply IHGiven; [exact Tail|intros a A; apply Sub; now right|exact Unique|exact Rest|eapply paired_next; [exact Old|]].
    all: split; [intro Bad; discriminate (Unique _ _ Member Bad)|].
    + cbn [describes]. rewrite Word. cbn [option_map width]. now rewrite wrap_wrap.
    + exact Word.
  - injection Eq as -> Tail. inversion Lines as [|addr z more zs' Word Rest]; subst.
    inversion Rest as [|low z tail ys Lower End]; subst. cbn [sources combine fold_left fst snd].
    eapply IHGiven; [exact Tail|intros a A; apply Sub; now right|exact Unique|exact End|].
    eapply paired_next; [exact Old|]. split; [apply Sub; now left|]. split; [exact Word|now exists lw].
Qed.

Fixpoint place (rs : list lane) (zs : list Z) u := match rs,zs with
  | r::more,z::tail => place more tail (set_reg S64 (snd r) z u)
  | _,_ => u end.

Lemma place_other rs zs u r : ~ In r (map snd rs) ->
  get_reg S64 r (place rs zs u) = get_reg S64 r u.
Proof.
  revert zs u. induction rs as [|q rs IH]; intros [|z zs] u Away; try reflexivity.
  cbn [place]. rewrite IH by (intro Bad; apply Away; now right).
  rewrite get_set_reg_other; [reflexivity|intro Bad; apply Away; left; congruence].
Qed.

Lemma placed_words rs zs u w : incl rs bank -> NoDup (map snd rs) ->
  (List.length zs <= List.length rs)%nat -> Forall (fun z => wrap S64 z = z) zs ->
  (forall r, In r (firstn (List.length zs) rs) -> get_reg S64 (snd r) (initial w) = get_reg S64 (snd r) (place rs zs u)) ->
  Forall2 (fun l z => incoming w l = Some z) (map loc (firstn (List.length zs) rs)) zs.
Proof.
  revert rs u. induction zs as [|z zs IH]; intros [|r rs] u Sub Unique Len Wide Read; try constructor; try (cbn in Len; lia).
  - assert (Reg : incoming w (loc r) = Some (get_reg S64 (snd r) (initial w))).
    { destruct (Sub r (or_introl eq_refl)) as [<-|[<-|[<-|[<-|[]]]]]; reflexivity. }
    inversion Unique. inversion Wide. rewrite Reg,(Read r (or_introl eq_refl)). cbn [place].
    rewrite place_other by assumption. rewrite get_set_reg_same by easy. now f_equal.
  - inversion Unique. inversion Wide. eapply IH; [intros q Q; apply Sub; now right|assumption|cbn in Len; lia|assumption|].
    intros q Q. exact (Read q (or_intror Q)).
Qed.

Lemma packet_inputs rc s u e R args xs zs f : packed rc s u e R args xs zs ->
  (List.length zs <= List.length bank)%nat -> map fst (fn_params f) = map arg_class args ->
  inputs f = map loc (firstn (List.length zs) bank).
Proof.
  intros Given Fits Params. unfold inputs,typed_locations.
  rewrite (packed_classes _ _ _ _ _ _ _ _ _ Given Params).
  change (form_short_regs Registers) with (map fst bank). now rewrite (packed_bank _ _ _ _ _ _ _ _ _ Given Fits).
Qed.

Lemma received rc s u e R args xs zs f w : packed rc s u e R args xs zs ->
  (List.length zs <= List.length bank)%nat -> map fst (fn_params f) = map arg_class args ->
  (forall n k, In (k,n) (fn_params f) -> In (P,n) (fn_params f) -> k = P) ->
  (forall r, In r bank -> get_reg S64 (snd r) (initial w) = get_reg S64 (snd r) (place bank zs u)) ->
  paired_at w R (fn_params f) [] (args_of f) (bindings f xs).
Proof.
  intros Given Fits Params Unique Read. unfold args_of,bindings.
  eapply packed_bind; [exact Given|exact Params|apply incl_refl|exact Unique| |now intros n].
  rewrite (packet_inputs _ _ _ _ _ _ _ _ _ Given Fits Params).
  eapply placed_words; [apply incl_refl| |exact Fits| |].
  - repeat constructor; cbn; intuition discriminate.
  - clear Fits Params Read. induction Given; constructor; try assumption.
    + apply wrap_wider. destruct half; cbn; lia.
    + apply wrap_wrap.
    + now constructor.
  - intros r Lane. apply Read. rewrite <- (firstn_skipn (List.length zs) bank). apply in_or_app. left. exact Lane.
Qed.

Definition lower_argument f xs src low cap := exists n addr p,
  In (P,n) (fn_params f) /\ lookup n src = Some (Pointer addr low) /\
  lookup n (bindings f xs) = Some (WPtr p) /\ cap = ptr_cap p.

Lemma packet_pair f xs w R {src} : paired_at w R (fn_params f) [] src (bindings f xs) ->
  paired w (lower_argument f xs src) src (bindings f xs).
Proof.
  intros All n. specialize (All n).
  destruct (lookup n src) as [[k l|addr low]|] eqn:Src,
    (lookup n (bindings f xs)) as [[z|p|d]|] eqn:Value; try contradiction; try exact I.
  all: try solve [destruct k; exact (proj2 All)].
  destruct All as (Param & Word & _). split; [exact Word|]. now exists n,addr,p.
Qed.

Lemma packet_root f xs w R n {src} : paired_at w R (fn_params f) [] src (bindings f xs) ->
  In (P,n) (fn_params f) -> exists addr low p lw,
  lookup n src = Some (Pointer addr low) /\ lookup n (bindings f xs) = Some (WPtr p) /\
  incoming w low = Some lw /\ R lw (ptr_cap p).
Proof.
  intros All Param. specialize (All n).
  destruct (lookup n src) as [[k l|addr low]|], (lookup n (bindings f xs)) as [[z|p|d]|];
    try contradiction; try solve [now elim (proj1 All Param)|now elim (All Param)].
  destruct All as (_ & _ & lw & Lower & Root). now exists addr,low,p,lw.
Qed.

(** The allocator keeps the argument registers free. Each move can
    therefore read the caller's original registers and spill slots. *)
Definition unchanged u v := bytes v = bytes u /\ mapped v = mapped u /\
  forall r, ~ In r (map snd bank) -> get_reg S64 r v = get_reg S64 r u.

Lemma put_lane u v r z : unchanged u v -> In r bank -> unchanged u (set_reg S64 (snd r) z v).
Proof.
  intros [B [M G]] Lane. split; [exact B|]. split; [exact M|]. intros q Away.
  rewrite get_set_reg_other; [now apply G|intro Eq; apply Away; subst q; now apply in_map].
Qed.

Lemma placed u rs zs : incl rs bank -> unchanged u (place rs zs u).
Proof.
  enough (forall v, unchanged u v -> incl rs bank -> unchanged u (place rs zs v)) by
    (apply H; repeat split; auto).
  revert zs. induction rs as [|r rs IH]; intros [|z zs] v Same Sub; try assumption.
  apply IH; [apply put_lane; [exact Same|apply Sub; now left]|intros q Q; apply Sub; now right].
Qed.

(** A stack argument passes through RAX. A private entry also uses
    RSI and RAX for the fifth and sixth words. None of these writes
    changes a register or a spill slot that supplies a later word. *)
Definition lanes : list lane := ("si",RSI)::("a",RAX)::bank.
Definition sources_intact rc s u v :=
  (forall d, 8 <= d <= depth rc -> contents s v d = contents s u d) /\ mapped v = mapped u /\
  get_reg S64 RBP v = get_reg S64 RBP u /\
  forall g, get_reg S64 (home_register g) v = get_reg S64 (home_register g) u.

Lemma bank_intact rc s u v : unchanged u v -> sources_intact rc s u v.
Proof.
  intros (B & M & G). split; [intros; unfold contents; now rewrite B|]. split; [exact M|].
  split; [apply G; cbn; intuition discriminate|intro g; apply G; destruct g; cbn; intuition discriminate].
Qed.

Local Ltac cases_lane H := destruct H as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].

Section Moves.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (rc : rctx) (u : machine).
Let s := call_machine c.
Hypothesis Area : exit_area rc s u.
Hypothesis BP : get_reg S64 RBP u = stack s - 8.

Lemma load_arg v r (half : bool) src x : In r lanes -> sources_intact rc s u v ->
  (match src with
  | Const z => x = z
  | Global _ => False
  | Tmp n => match nm_find n (rc_reg rc) with
      | Some g => x = get_reg S64 (home_register g) u
      | None => exists d, slot (rc_cx rc) (KTmp n) = Some d /\
          (if half then slot_ok rc s u d else 8 <= d <= depth rc) /\ x = contents s u d end end) ->
  moves a c lo l v (rload rc src (if half then W else L) (fst r))
    (set_reg S64 (snd r) (wrap (width half) x) v).
Proof.
  intros Lane (B & M & Base & G) Input. rewrite BP in Base.
  assert (Full : spells (reg64 (fst r)) (snd r)) by (cases_lane Lane; reflexivity).
  assert (Low : register (reg32 (fst r)) = Some (S32,snd r)) by (cases_lane Lane; reflexivity).
  unfold rload. replace (class_half (if half then W else L)) with (Some half) by (destruct half; reflexivity).
  destruct src as [n|z|]; [|subst x; now apply constant|contradiction].
  destruct (nm_find _ _) as [g|].
  - rewrite Input, <- G.
    eapply decoded_move with (i:=IMov (width half) (SReg (home_register g)) (snd r));
      [auto|cases_lane Lane; destruct g,half; reflexivity|intros; discriminate|].
    intro h. unfold get_reg. rewrite wrap_narrower by (destruct half; cbn; lia).
    rewrite <- zero_upper. reflexivity.
  - destruct Input as (d & Slot & Range & ->). unfold with_slot. rewrite Slot.
    rewrite <- B by (destruct half; [now apply slot_range in Range|exact Range]).
    destruct half.
    + apply (reload a c lo l s (conj (Z.le_refl _) eq_refl) rc v d true (reg64 (fst r)) (reg32 (fst r)) (snd r)); [|exact Base|exact Full|exact Low].
      destruct Range. constructor; try assumption. unfold accessible. now rewrite M.
    + rewrite wrap_small by apply read_at_range. exact (read_saved a c lo l rc u Area v d _ _ _ Range Full Base M eq_refl).
Qed.

Lemma load_lower v r src x lw : In r lanes -> sources_intact rc s u v -> pair_input rc s u src x lw ->
  moves a c lo l v (rlower_load rc src (reg64 (fst r))) (set_reg S64 (snd r) lw v).
Proof.
  intros Lane (B & M & Base & G) Input. destruct src as [n|z|]; [| |contradiction].
  - destruct Input as [_ (d & Slot & Range & ->)]. unfold rlower_load,lower_load,slot_load,with_slot. rewrite Slot.
    eapply read_saved; [exact Area|exact Range|cases_lane Lane; reflexivity|now rewrite Base|exact M|now apply B].
  - destruct Input as [_ ->]. eapply decoded_move with (i:=IMov S64 (SImm 0) (snd r));
      [auto|cases_lane Lane; reflexivity|intros; discriminate|reflexivity].
Qed.

Definition loadable (w : Plan.word) z := match w with Wf k src =>
  (k = W \/ k = L) /\ wrap S64 z = z /\
  forall v r, In r lanes -> sources_intact rc s u v ->
    moves a c lo l v (rword_reg_load rc src (fst r)) (set_reg S64 (snd r) z v) end.

(** A pointer can straddle the last register and the first stack
    slot. The caller must be able to load its two words separately. *)
Lemma packed_loads e R args xs zs : packed rc s u e R args xs zs ->
  Forall2 loadable (Abi.fast_args args) zs.
Proof.
  intro Given. induction Given; [constructor| |].
  - replace (Abi.fast_args (Arg (if half then W else L) src :: args)) with
      (Wf (if half then W else L) (SrcVal (if half then W else L) src)::Abi.fast_args args) by (destruct half; reflexivity).
    constructor; [|exact IHGiven]. split; [destruct half; auto|]. split.
    { apply wrap_small. pose proof (wrap_range (width half) x). destruct half; cbn in *; lia. }
    intros v r Lane Same. apply load_arg; [exact Lane|exact Same|].
    destruct src; try exact H. destruct H as [_ Where]. destruct (nm_find _ _); [exact Where|].
    destruct Where as (d & Slot & Ok & Eq). exists d. split; [exact Slot|]. split; [destruct half; [exact Ok|now apply slot_range in Ok]|exact Eq].
  - change (Abi.fast_args (Arg P src::args)) with (Wf L (SrcAddr src)::Wf L (SrcLower src)::Abi.fast_args args).
    constructor; [|constructor; [|exact IHGiven]].
    + split; [auto|]. split; [apply wrap_wrap|]. intros v r Lane Same. apply (load_arg v r false src x Lane Same).
      destruct src; [exact (proj1 H)|exact (proj1 H)|contradiction].
    + split; [auto|]. split; [assumption|]. intros v r Lane Same. exact (load_lower v r src x lw Lane Same H).
Qed.

Lemma run_packet {functions : FileCall.table} ge post tail e R args xs zs : packed rc s u e R args xs zs ->
  forall rs pc v, incl rs bank -> unchanged u v -> (List.length zs <= List.length rs)%nat ->
  fragment (FileCall.result functions) a c ge lo post tail (pc + List.length zs)%nat l (place rs zs v) ->
  fragment (FileCall.result functions) a c ge lo post (loads rc (Abi.fast_args args) rs ++ tail) pc l v.
Proof.
  intro Given. apply packed_loads in Given. induction Given as [|[k src] z ws zs Load Rest IH]; intros rs pc v Sub Same Fits Done.
  - destruct rs; cbn [List.length] in Done; now rewrite Nat.add_0_r in Done.
  - destruct rs as [|r rs]; [cbn in Fits; lia|]. pose proof (Sub _ (or_introl eq_refl)) as Lane.
    destruct Load as (_ & _ & Move). destruct (Move v r (or_intror (or_intror Lane)) (bank_intact _ _ _ _ Same))
      as (op & suf & ops & Line & Safe & Step).
    cbn [loads]. rewrite Line. split; [exact Safe|]. intro h. rewrite Step.
    exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    apply IH; [intros q Q; apply Sub; now right|now apply put_lane|cbn in Fits; lia|].
    cbn [List.length] in Done. rewrite Nat.add_succ_r in Done. exact Done.
Qed.
End Moves.

Lemma packet_lines rc s u e R args xs zs target (private : bool) : packed rc s u e R args xs zs ->
  (List.length zs <= List.length bank)%nat ->
  let call := fun ws => if private then rprivate_call rc ws target else rfast_call rc Registers ws (Some (sym target)) in
  call (Abi.fast_args args) = loads rc (Abi.fast_args args) bank ++ call [].
Proof.
  intros Given Fits call. pose proof (proj2 (packed_size _ _ _ _ _ _ _ _ Given)) as Len.
  assert (Loc : typed_locations (Abi.fast_args args) Registers =
    (map loc (firstn (List.length (Abi.fast_args args)) bank),0,0)).
  { unfold typed_locations. change (form_short_regs Registers) with (map fst bank).
    rewrite Len. now apply (packed_bank _ _ _ _ _ _ _ _ _ Given). }
  destruct (register_lines rc (Abi.fast_args args) bank ltac:(lia)) as (A & B & C & D).
  destruct private; unfold call,rfast_call,rprivate_call; rewrite Loc; rewrite ?A,?B,?C,D; reflexivity.
Qed.

Lemma load_shapes rc s u e R args xs zs rs code : packed rc s u e R args xs zs ->
  (List.length zs <= List.length rs)%nat ->
  let ls := loads rc (Abi.fast_args args) rs in
  List.length ls = List.length zs /\ Forall (fun line => uninterrupted (outside_code code) line = true) ls.
Proof.
  intro Given. revert rs. induction Given; intros rs Fits ls; [destruct rs; split; constructor| |].
  - destruct rs as [|r rs]; [cbn in Fits; lia|]. destruct (IHGiven rs ltac:(cbn in Fits; lia)) as [Size No].
    unfold ls. replace (Abi.fast_args (Arg (if half then W else L) src :: args)) with
      (Wf (if half then W else L) (SrcVal (if half then W else L) src)::Abi.fast_args args) by (destruct half; reflexivity).
    cbn [loads rword_reg_load]. unfold rload. replace (class_half (if half then W else L)) with (Some half) by (destruct half; reflexivity).
    destruct src as [n|z|]; [| |contradiction].
    + destruct H as [_ Loc]. destruct (nm_find _ _); [|destruct Loc as (d & Slot & _); unfold with_slot; rewrite Slot].
      all: split; [cbn [app List.length]; now rewrite Size|now constructor].
    + unfold load_const_reg. repeat match goal with |- context [if ?b then _ else _] => destruct b end.
      all: split; [cbn [app List.length]; now rewrite Size|now constructor].
  - destruct rs as [|r [|q rs]]; try (cbn in Fits; lia). destruct (IHGiven rs ltac:(cbn in Fits; lia)) as [Size No].
    unfold ls. change (Abi.fast_args (Arg P src::args)) with (Wf L (SrcAddr src)::Wf L (SrcLower src)::Abi.fast_args args).
    cbn [loads rword_reg_load]. destruct src as [n|z|]; [| |contradiction].
    + destruct H as [Addr (d & Low & _)]. unfold rlower_load,lower_load,slot_load,with_slot. rewrite Low.
      cbn [rload class_half]. destruct (nm_find _ _); [|destruct Addr as (k & Slot & _); unfold with_slot; rewrite Slot].
      all: split; [cbn [app List.length]; now rewrite Size|constructor; [reflexivity|now constructor]].
    + cbn [rload class_half]. unfold load_const_reg. repeat match goal with |- context [if ?b then _ else _] => destruct b end.
      all: split; [cbn [app List.length rlower_load lower_load]; now rewrite Size|constructor; [reflexivity|now constructor]].
Qed.

Lemma sent_classes rc s u e R args xs zs (ps : list (class * name)) :
  packed rc s u e R args xs zs -> map fst ps = map arg_class args ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) ps xs.
Proof.
  intro Given. revert ps. induction Given; intros [|[k n] ps] E; try discriminate; [constructor| |].
  all: injection E as K Rest; subst k; constructor; try now apply IHGiven.
  - destruct half; cbn [fst SelectMoves.width word_at_class]; do 2 f_equal; apply wrap_wrap.
  - reflexivity.
Qed.
