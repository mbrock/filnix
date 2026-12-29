(** The caller fills its outgoing stack slots before loading the
    argument registers. Each store writes a full word below the
    caller's spill slots and above the next return address. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64EmitStack Located Gimso
  SelectRep SelectFile SelectFragment SelectMoves SelectPacket.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Fixpoint stack_lines rc ws i := match ws with
  | [] => []
  | Wf _ src::tail => rword_reg_load rc src "a" ++
      ins "mov" "q" [reg "rax"; mem (8*i) "rsp"] :: stack_lines rc tail (i+1) end.

Fixpoint stack_values v p zs := match zs with
  | [] => True
  | z::tail => read_at S64 (bytes v) p = z /\ stack_values v (p+8) tail end.

(** Once the caller has passed the two slots that a private entry
    skips, both conventions emit the same stores. Neither emits any
    further register arguments. *)
Lemma stack_suffix rc ws : Forall (fun w => word_class w = W \/ word_class w = L) ws ->
  forall i, let ls := fst (fst (bank_locations (map word_class ws) [] 0 i)) in
  (forall acc, rtyped_stack_args_acc rc ws ls acc = rev acc ++ stack_lines rc ws i) /\
  (forall acc, rtyped_register_args_acc rc ws ls acc = rev acc) /\
  (2 <= i -> (forall acc, rprivate_stack_args_acc rc ws ls acc = rev acc ++ stack_lines rc ws i) /\
    forall acc, rprivate_reg_args_acc rc ws ls acc = rev acc).
Proof.
  intro Types. induction Types as [|[k src] ws Kind Types IH]; intros i ls.
  - cbn [rtyped_stack_args_acc rtyped_register_args_acc rprivate_stack_args_acc rprivate_reg_args_acc stack_lines].
    unfold rev'. repeat split; intros; rewrite <- rev_alt; now rewrite ?app_nil_r.
  - specialize (IH (i+1)). cbn [word_class] in Kind.
    assert (Int : float_class k = false) by (destruct Kind as [->| ->]; reflexivity).
    assert (Half : exists h, class_half k = Some h) by (destruct Kind as [->| ->]; eexists; reflexivity).
    unfold ls. cbn [map word_class bank_locations]. rewrite Int.
    destruct (bank_locations _ _ _ _) as [[more ns] nx]. cbn [fst] in IH |- *.
    destruct IH as (Stack & Reg & Private). split.
    + intro acc. cbn [rtyped_stack_args_acc stack_lines]. rewrite Stack,rev_append_rev,rev_app_distr,rev_involutive.
      rewrite <- !app_assoc. reflexivity.
    + split; [apply Reg|]. intro Range. destruct (Private ltac:(lia)) as [Store Load].
      assert (Skip : private_reg (Wf k src) (LocStack i) = None).
      { destruct Half as [h H]. unfold private_reg. cbn [word_class]. rewrite H.
        destruct (i =? 0) eqn:Zero, (i =? 1) eqn:One; try reflexivity; apply Z.eqb_eq in Zero || apply Z.eqb_eq in One; lia. }
      cbn [rprivate_stack_args_acc rprivate_reg_args_acc stack_lines]. rewrite Skip.
      split; [|apply Load]. intro acc. rewrite Store,rev_append_rev,rev_app_distr,rev_involutive.
      rewrite <- !app_assoc. reflexivity.
Qed.

(** The private entry leaves the first two stack slots unused. It
    takes those words from RSI and RAX after the ordinary register
    arguments have been loaded. *)
Definition extra : list lane := [("si",RSI);("a",RAX)].

Lemma private_suffix rc ws : Forall (fun w => word_class w = W \/ word_class w = L) ws ->
  let ls := fst (fst (bank_locations (map word_class ws) [] 0 0)) in
  rprivate_stack_args_acc rc ws ls [] = stack_lines rc (skipn 2 ws) 2 /\
  rprivate_reg_args_acc rc ws ls [] = loads rc ws extra.
Proof.
  intros Types ls. unfold ls. destruct ws as [|[k src] ws]; [now split|].
  inversion Types as [|? ? K T]; subst. cbn [word_class] in K.
  destruct ws as [|[j val] ws].
  { destruct K as [->| ->]; split; try reflexivity; lazy -[rev' rev_append rword_reg_load app];
      unfold rev'; rewrite <- rev_alt,rev_append_rev,!app_nil_r,rev_involutive; reflexivity. }
  inversion T as [|? ? J More]; subst. cbn [word_class] in J.
  destruct (proj2 (proj2 (stack_suffix rc ws More 2)) ltac:(lia)) as [Stores Loads].
  clear ls. destruct K as [->| ->], J as [->| ->];
    cbn [map word_class bank_locations float_class Z.add Pos.add];
    destruct (bank_locations (map word_class ws) [] 0 2) as [[ls' ns] nx]; cbn [fst] in *; split.
  all: try apply (Stores []).
  all: cbn [rprivate_reg_args_acc private_reg word_class class_half Z.eqb loads extra fst];
    rewrite Loads,!rev_append_rev,!rev_app_distr,!rev_involutive; cbn [rev app];
    destruct ws as [|[k src'] ws]; cbn [loads]; now rewrite app_nil_r.
Qed.

Lemma argument_lines rc ws rs : Forall (fun w => word_class w = W \/ word_class w = L) ws ->
  let ls := fst (fst (bank_locations (map word_class ws) (map fst rs) 0 0)) in
  let rest := skipn (List.length rs) ws in
  rtyped_stack_args_acc rc ws ls [] = stack_lines rc rest 0 /\
  rprivate_stack_args_acc rc ws ls [] = stack_lines rc (skipn 2 rest) 2 /\
  rprivate_reg_args_acc rc ws ls [] = loads rc rest extra /\
  forall acc, rtyped_register_args_acc rc ws ls acc = rev acc ++ loads rc ws rs.
Proof.
  revert ws. induction rs as [|r rs IH]; intros ws Types ls rest.
  - destruct (stack_suffix rc ws Types 0) as (Store & Reg & _).
    destruct (private_suffix rc ws Types) as [Private Move].
    split; [exact (Store [])|]. split; [exact Private|]. split; [exact Move|].
    intro acc. unfold ls. rewrite Reg. destruct ws as [|[k src] ws]; cbn [loads]; now rewrite app_nil_r.
  - destruct ws as [|[k src] ws].
    + repeat split. intro acc. cbn [rtyped_register_args_acc loads]. unfold rev'. now rewrite <- rev_alt,app_nil_r.
    + inversion Types as [|? ? K T]; subst. cbn [word_class] in K.
      assert (Int : float_class k = false) by (destruct K as [->| ->]; reflexivity).
      specialize (IH ws T). unfold ls,rest. cbn [map word_class bank_locations List.length skipn]. rewrite Int.
      destruct (bank_locations _ _ _ _) as [[more ns] nx]. cbn [fst] in IH |- *.
      destruct IH as (Store & Private & Move & Reg).
      split; [exact Store|]. split; [exact Private|]. split; [exact Move|].
      intro acc. cbn [rtyped_register_args_acc loads]. rewrite Reg,rev_append_rev,rev_app_distr,rev_involutive,app_assoc. reflexivity.
Qed.

Section Stores.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (rc : rctx) (u : machine).
Let s := call_machine c.

Lemma write_argument v d : 0 <= d < stack_slack -> 0 <= stack v + d ->
  limit s - stack_slack <= stack v + d -> stack v + d + 8 <= stack s ->
  accessible S64 (stack v + d) v = true ->
  moves a c lo l v [ins "mov" "q" [reg "rax"; mem d "rsp"]]
    (set_bytes (write_at S64 (bytes v) (stack v + d) (get_reg S64 RAX v)) v).
Proof.
  intros Bound Low Floor High Map.
  assert (Fits : fits_signed S32 d = true) by (apply fits_signed_iff; unfold stack_slack in Bound; cbn; lia).
  assert (Addr : effective_address (mkAddress RSP d) v = stack v + d).
  { change (wrap S64 (stack v + d) = stack v + d). apply wrap_small.
    pose proof (get_reg_range S64 RSP s). unfold stack in *. lia. }
  eapply decoded_move with (i:=IStore S64 RAX (mkAddress RSP d)); [auto| | |].
  - lazy -[fits_signed]. now rewrite Fits.
  - intros p n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. left. change (operand_size S64) with 8. fold s. lia.
  - intro h. cbn [Amd64Step.step]. now rewrite Addr, Map.
Qed.

(** Each successive store starts eight bytes higher. The rest of the
    stores therefore preserve the value just written, even if a later
    argument uses the same source register. *)
Lemma run_stack {functions : FileCall.table} ge post tail ws zs :
  Forall2 (loadable a c lo l rc u) ws zs ->
  forall i pc v top, sources_intact rc s u v ->
  0 <= i -> limit s - stack_slack <= stack v ->
  stack v + 8*i + 8 * Z.of_nat (List.length zs) <= top ->
  top <= stack v + stack_slack -> top <= stack s -> top <= at_slot s (depth rc) ->
  (forall p, stack v <= p -> p+8 <= top -> accessible S64 p v = true) ->
  (forall t, sources_intact rc s u t ->
    (forall r, r <> RAX -> get_reg S64 r t = get_reg S64 r v) ->
    (forall p, p < stack v + 8*i \/ top <= p -> bytes t p = bytes v p) ->
    stack_values t (stack v + 8*i) zs ->
    fragment (FileCall.result functions) a c ge lo post tail (pc + 2 * List.length zs)%nat l t) ->
  fragment (FileCall.result functions) a c ge lo post (stack_lines rc ws i ++ tail) pc l v.
Proof.
  intro Words. induction Words as [|[k src] z ws zs Load Rest IH]; intros i pc v top Same Pos Floor Fits Bound High Slots Map Done.
  - rewrite Nat.add_0_r in Done. apply Done; auto. exact I.
  - cbn [List.length] in Fits. destruct Load as (_ & Zed & Move).
    destruct (Move v ("a",RAX) (or_intror (or_introl eq_refl)) Same) as (op & suf & ops & Line & Safe & Step).
    set (w := set_reg S64 RAX z v). set (p := stack v + 8*i).
    assert (SP : stack w = stack v) by reflexivity.
    assert (Room : p+8 <= top) by (unfold p; lia).
    pose proof (proj1 (get_reg_range S64 RSP v)) as Low. fold (stack v) in Low.
    destruct (write_argument w (8*i) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      (Map p ltac:(unfold p; lia) Room)) as (op' & suf' & ops' & Eq & Store & Write).
    injection Eq as <- <- <-. cbn [fst snd] in Line,Step,Safe. cbn [stack_lines]. rewrite Line.
    split; [exact Safe|]. intro h. rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    split; [exact Store|]. intro h'. fold w. rewrite Write. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    rewrite SP. fold p. assert (Value : get_reg S64 RAX w = z) by (unfold w; rewrite get_set_reg_same by lia; exact Zed).
    rewrite Value. set (t := set_bytes (write_at S64 (bytes w) p z) w).
    assert (Away : forall q, q < p \/ p+8 <= q -> bytes t q = bytes v q).
    { intros q Q. apply write_bytes_outside. exact Q. }
    assert (Regs : forall r, r <> RAX -> get_reg S64 r t = get_reg S64 r v).
    { intros r Ne. change (get_reg S64 r w = get_reg S64 r v). now apply get_set_reg_other. }
    assert (Intact : sources_intact rc s u t).
    { destruct Same as (Cells & M & BP & Homes). split.
      - intros d Range. rewrite <- Cells by assumption. unfold contents. apply read_at_agree.
        intros j J. apply Away. change (0 <= j < 8) in J. unfold at_slot in *. lia.
      - split; [exact M|]. split; [now rewrite Regs by discriminate|].
        intro g. rewrite Regs by (destruct g; discriminate). apply Homes. }
    assert (Stack : stack t = stack v) by reflexivity.
    eapply (IH (i+1) (S (S pc)) t top Intact); try lia.
    + intros q A B. exact (Map q ltac:(lia) B).
    + intros out Kept Saved Bytes Values. replace (stack t + 8*(i+1)) with (p+8) in * by (unfold p; lia).
      replace (S (S pc) + 2 * List.length zs)%nat with (pc + 2 * List.length (z::zs))%nat by (cbn; lia).
      apply Done; [exact Kept|intros; now rewrite Saved,Regs by assumption| |].
      * intros q Q. rewrite Bytes by (unfold p in *; lia). apply Away. unfold p in *. lia.
      * split; [|exact Values]. fold p. rewrite (read_at_agree S64 (bytes out) (bytes t) p).
        -- unfold t. cbn [set_bytes bytes]. now rewrite read_write_at_same.
        -- intros j J. apply Bytes. change (0 <= j < 8) in J. lia.
Qed.

(** Once the stack words are in place, the caller loads the register
    arguments in order. Each load preserves the remaining sources. *)
Lemma run_registers {functions : FileCall.table} ge post tail ws zs :
  Forall2 (loadable a c lo l rc u) ws zs ->
  forall rs pc v, incl rs lanes -> sources_intact rc s u v ->
  (sources_intact rc s u (place rs zs v) ->
    fragment (FileCall.result functions) a c ge lo post tail (pc + List.length (loads rc ws rs))%nat l (place rs zs v)) ->
  fragment (FileCall.result functions) a c ge lo post (loads rc ws rs ++ tail) pc l v.
Proof.
  intro Words. induction Words as [|[k src] z ws zs Load Rest IH]; intros [|r rs] pc v Sub Same Done;
    try (cbn [loads List.length place] in Done; rewrite Nat.add_0_r in Done; exact (Done Same)).
  pose proof (Sub r (or_introl eq_refl)) as Lane.
  destruct Load as (_ & _ & Move). destruct (Move v r Lane Same) as (op & suf & ops & Line & Safe & Step).
  cbn [loads] in Done |- *. rewrite Line in Done |- *. split; [exact Safe|]. intro h. rewrite Step.
  exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  apply IH; [intros q Q; apply Sub; now right| |cbn [app List.length] in Done; now rewrite Nat.add_succ_r in Done].
  destruct Same as (Cells & Map & BP & Homes). split; [exact Cells|]. split; [exact Map|]. split.
  - rewrite get_set_reg_other; [exact BP|destruct Lane as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; discriminate].
  - intro g. rewrite get_set_reg_other; [apply Homes|destruct Lane as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; destruct g; discriminate].
Qed.
End Stores.
