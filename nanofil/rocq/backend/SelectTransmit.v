(** The caller reserves space below its frame and fills the stack
    slots before it loads the argument registers. We follow the words
    through the push of the return address so that the callee can
    read them relative to its own stack pointer. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditDecodeProof Amd64File Located Gimso SelectRep SelectFile SelectFragment
  SelectMoves SelectPacket SelectReservation SelectOutgoing SelectWire SelectCall SelectStack.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition holes (private : bool) := if private then 2%nat else 0%nat.
Definition extras (private : bool) := if private then extra else [].

Definition setup_lines rc private ws :=
  reserve (reservation ws) ++ stack_lines rc (skipn (holes private) (skipn 4 ws)) (Z.of_nat (holes private)) ++
  loads rc ws bank ++ loads rc (skipn 4 ws) (extras private).

Definition transmit rc private ws target := setup_lines rc private ws ++ direct_lines rc private [] target.

Lemma transmit_lines rc private ws target : Forall (fun w => word_class w = W \/ word_class w = L) ws ->
  direct_lines rc private ws target = transmit rc private ws target ++ release (reservation ws).
Proof.
  intro Types. destruct (argument_lines rc ws bank Types) as (Stack & Private & Move & Reg).
  specialize (Reg []). change (map fst bank) with (form_short_regs Registers) in *.
  unfold transmit,setup_lines,direct_lines,rprivate_call,rfast_call,reservation,typed_locations.
  destruct (bank_locations (map word_class ws) (form_short_regs Registers) 0 0) as [[ls n] nx].
  cbn [fst List.length bank rev app] in Stack,Private,Move,Reg.
  destruct private; rewrite ?Stack,?Private,?Move,Reg; unfold reserve,release;
    cbn [fst snd bank_locations map entry_call extras holes Z.of_nat];
    rewrite <- !app_assoc; try reflexivity.
  destruct (skipn 4 ws) as [|[k src] rest]; reflexivity.
Qed.

Lemma suffix_loads {A B} (P : A -> B -> Prop) xs ys i : Forall2 P xs ys -> Forall2 P (skipn i xs) (skipn i ys).
Proof. intro H. revert i. induction H; intros [|i]; cbn; auto using Forall2. Qed.

Lemma stack_equal u v p zs : (forall x, p <= x -> bytes v x = bytes u x) ->
  stack_values u p zs -> stack_values v p zs.
Proof.
  revert p. induction zs as [|z zs IH]; intros p Same Values; [exact I|].
  destruct Values as [Head Tail]. split; [|eapply IH; [|exact Tail]; intros; apply Same; lia].
  rewrite <- Head. apply read_at_agree. intros; apply Same; lia.
Qed.

Lemma place_bytes rs zs v : bytes (place rs zs v) = bytes v.
Proof. revert zs v. induction rs; intros [|z zs] v; try reflexivity. cbn [place]. now rewrite IHrs. Qed.

Lemma bank_read zs u v : (forall r, In r bank -> get_reg S64 (snd r) v = get_reg S64 (snd r) u) ->
  forall r, In r bank -> get_reg S64 (snd r) (place bank zs v) = get_reg S64 (snd r) (place bank zs u).
Proof.
  intros Same r Lane. specialize (Same r Lane).
  destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; destruct zs as [|a [|b [|c [|d zs]]]]; exact Same || reflexivity.
Qed.

Lemma reserve_step {functions : FileCall.table} {rt code} (a : addresses rt code) c ge lo post pc l u pop tail :
  0 < pop <= stack_slack - 16 -> pop <= stack u ->
  (forall v, stack v = stack u - pop -> bytes v = bytes u -> mapped v = mapped u ->
    (forall r, r <> RSP -> get_reg S64 r v = get_reg S64 r u) ->
    fragment (FileCall.result functions) a c ge lo post tail (S pc) l v) ->
  fragment (FileCall.result functions) a c ge lo post (reserve pop ++ tail) pc l u.
Proof.
  intros Room Bound Next. unfold reserve. rewrite Z.gtb_ltb,(proj2 (Z.ltb_lt _ _) (proj1 Room)).
  assert (Fits : fits_signed S32 pop = true).
  { apply fits_signed_iff. change (-2147483648 <= pop < 2147483648). unfold stack_slack in Room. lia. }
  assert (Decode : audit_decode (ins "sub" "q" [imm pop;reg "rsp"]) =
    Some (Ordinary (IBinary BSub S64 (SImm pop) RSP))).
  { lazy -[fits_signed]. now rewrite Fits. }
  split.
  - exists (Basic (Ordinary (IBinary BSub S64 (SImm pop) RSP))). split.
    + change (file_decode code (ins "sub" "q" [imm pop;reg "rsp"])) with
        (option_map Basic (audit_decode (ins "sub" "q" [imm pop;reg "rsp"]))). now rewrite Decode.
    + intros p n r T. rewrite file_attempted_basic in T. discriminate.
  - intro h. unfold file_step. cbn [app ins local_call extra_decode helper_form is_ret].
    rewrite (audit_decode_sound rt h _ _ u Decode).
    cbn [imm reg audit_step Amd64Step.step binary_writes advance_file next_pc resume_pc option_map].
    exists l. split; [apply rt_refl|]. left. split; [reflexivity|]. apply Next; try reflexivity.
    + unfold stack in *. rewrite get_reg_set_flags,get_set_reg_same by lia. cbn [binary_value].
      pose proof (get_reg_range S64 RSP u). cbn [source_value].
      rewrite wrap_wrap,(wrap_small S64 pop) by lia. now rewrite wrap_small by lia.
    + intros r Other. rewrite get_reg_set_flags. now apply get_set_reg_other.
Qed.

Section Setup.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (rc : rctx) (u : machine).
Let s := call_machine c.

Lemma stores_length ws zs : Forall2 (loadable a c lo l rc u) ws zs ->
  forall i, List.length (stack_lines rc ws i) = (2 * List.length zs)%nat.
Proof.
  intro Load. induction Load as [|[k src] z ws zs Head Rest IH]; intro i; [reflexivity|].
  destruct Head as (_ & _ & Move).
  destruct (Move u ("a",RAX) (or_intror (or_introl eq_refl)) ltac:(repeat split; auto)) as (op & suf & ops & Line & _).
  cbn [fst] in Line. cbn [stack_lines]. rewrite Line. cbn [app List.length]. rewrite IH. lia.
Qed.

Lemma run_setup {functions : FileCall.table} ge post tail private ws zs pc :
  let pop := reservation ws in let i := holes private in
  Forall2 (loadable a c lo l rc u) ws zs ->
  0 <= pop <= stack_slack - 16 -> pop <= stack u -> limit s <= stack u ->
  stack u <= stack s -> stack u <= at_slot s (depth rc) ->
  (forall p, stack u - pop <= p -> p+8 <= stack u -> accessible S64 p u = true) ->
  (forall v, sources_intact rc s u v -> stack v = stack u - pop ->
    (forall p, p < stack v \/ stack u <= p -> bytes v p = bytes u p) ->
    (forall r, In r bank -> get_reg S64 (snd r) v = get_reg S64 (snd r) (place bank zs u)) ->
    (forall h addr, 8 <= stack v -> overflow_words private (push_address (prepare private h (tls s) v) addr) (skipn 4 zs)) ->
    fragment (FileCall.result functions) a c ge lo post tail (pc + List.length (setup_lines rc private ws))%nat l v) ->
  fragment (FileCall.result functions) a c ge lo post (setup_lines rc private ws ++ tail) pc l u.
Proof.
  intros pop i Words Room Low Floor High Slots Access Done.
  assert (Types : Forall (fun w => float_class (word_class w) = false) ws).
  { clear -Words. induction Words as [|[k src] z ws zs Head Rest IH]; constructor; auto.
    destruct Head as [[->| ->] _]; reflexivity. }
  assert (Len : List.length ws = List.length zs) by (clear -Words; induction Words; cbn; auto).
  pose proof (proj1 (reservation_size _ Types)) as Size. fold pop in Size. rewrite Len in Size.
  destruct (Z.eq_dec pop 0) as [Zero|Nonzero].
  { assert (Short : (List.length zs <= 4)%nat).
    { pose proof (Z.div_mod (Z.of_nat (List.length zs - 4)+1) 2 ltac:(lia)).
      pose proof (Z.mod_pos_bound (Z.of_nat (List.length zs - 4)+1) 2 ltac:(lia)). lia. }
    assert (Lines : setup_lines rc private ws = loads rc ws bank).
    { unfold setup_lines. fold pop. rewrite Zero,(skipn_all2 (n:=4) ws) by lia. destruct private; cbn [holes skipn stack_lines reserve app loads]; now rewrite app_nil_r. }
    rewrite Lines in Done |- *. eapply (run_registers a c lo l rc u _ _ _ _ _ Words bank _ u);
      [intros r Lane; exact (or_intror (or_intror Lane))|repeat split; auto|].
    intro Intact. apply Done; [exact Intact| |intros; now rewrite place_bytes|auto|].
    - rewrite Zero,Z.sub_0_r. unfold stack. apply place_other. cbn; intuition discriminate.
    - rewrite skipn_all2 by lia. intros. destruct private; repeat split. }
  assert (Positive : 0 < pop <= stack_slack - 16) by lia. clear Room. rename Positive into Room.
  pose proof (suffix_loads _ _ _ 4 Words) as More.
  pose proof (suffix_loads _ _ _ i More) as Stores.
  assert (Fits : 8 * Z.of_nat i + 8 * Z.of_nat (List.length (skipn i (skipn 4 zs))) <= pop).
  { rewrite !length_skipn. unfold i,holes.
    pose proof (Z.div_mod (Z.of_nat (List.length zs - 4)+1) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (Z.of_nat (List.length zs - 4)+1) 2 ltac:(lia)).
    destruct private; lia. }
  unfold setup_lines in *. fold i pop in Done |- *. rewrite <- !app_assoc.
  apply reserve_step; [exact Room|exact Low|]. intros v SP B M Reg.
  assert (Intact : sources_intact rc s u v).
  { split; [intros; unfold contents; now rewrite B|]. split; [exact M|]. split;
      [apply Reg; discriminate|intro g; apply Reg; destruct g; discriminate]. }
  eapply (run_stack a c lo l rc u _ _ _ _ _ Stores _ _ v (stack u) Intact); fold s; try lia.
  - intros p A C. unfold accessible. rewrite M. apply Access; lia.
  - intros t Kept Saved Bytes Values.
    eapply (run_registers a c lo l rc u _ _ _ _ _ Words bank _ t); [intros r Lane; exact (or_intror (or_intror Lane))|exact Kept|].
    intro Next. eapply (run_registers a c lo l rc u _ _ _ _ _ More (extras private));
      [intros r Lane; destruct private; [destruct Lane as [<-|[<-|[]]]; cbn; auto|contradiction]|exact Next|].
    intro Out. rewrite !length_app,(stores_length _ _ Stores) in Done.
    assert (One : List.length (reserve pop) = 1%nat) by
      (unfold reserve; rewrite Z.gtb_ltb,(proj2 (Z.ltb_lt _ _) (proj1 Room)); reflexivity).
    rewrite One,!Nat.add_assoc,Nat.add_1_r in Done.
    set (out := place (extras private) (skipn 4 zs) (place bank zs t)) in *.
    assert (Stack : stack out = stack v).
    { unfold stack,out. rewrite !place_other, Saved by (destruct private; cbn; intuition discriminate). reflexivity. }
    apply Done; [exact Out|lia| | |].
    + intros p Range. unfold out. rewrite !place_bytes,Bytes,B by lia. reflexivity.
    + intros r Lane. unfold out. rewrite place_other.
      * apply bank_read; [|exact Lane]. intros q Q. rewrite Saved,Reg; try reflexivity;
          destruct Q as [<-|[<-|[<-|[<-|[]]]]]; discriminate.
      * destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; destruct private; cbn; intuition discriminate.
    + intros h addr Enough. set (pre := prepare private h (tls s) out).
      assert (Pre : stack pre = stack out) by (destruct private; reflexivity).
      assert (Keep : stack_values (push_address pre addr) (stack v + 8 * Z.of_nat i) (skipn i (skipn 4 zs))).
      { eapply stack_equal; [|exact Values]. intros x X. unfold push_address. cbn [bytes set_reg set_bytes].
        unfold write_at. rewrite write_bytes_outside.
        - replace (bytes pre) with (bytes out) by (destruct private; reflexivity). unfold out. now rewrite !place_bytes.
        - change (Z.of_nat (size_bytes S64)) with 8.
          rewrite wrap_small; [lia|pose proof (get_reg_range S64 RSP pre); fold (stack pre) in H; lia]. }
      unfold overflow_words. rewrite pushed_stack by lia. rewrite Pre,Stack.
      destruct private; unfold i,holes in Keep.
      * split.
        -- unfold pre,out. destruct (skipn 4 zs) as [|x [|y ys]]; [exact I| |];
             inversion More as [|[k src] z ws' zs' [_ [X _]] Rest]; subst; split; try exact I;
             try solve [change (get_reg S64 RSI (set_reg S64 RSI x (place bank zs t)) = x);
               rewrite get_set_reg_same by easy; exact X].
           inversion Rest as [|[k' src'] z ws'' zs'' [_ [Y _]] _]; subst.
           change (get_reg S64 RAX (set_reg S64 RAX y (set_reg S64 RSI x (place bank zs t))) = y).
           rewrite get_set_reg_same by easy. exact Y.
        -- replace (stack v - 8 + 24) with (stack v + 8 * Z.of_nat 2) by lia. exact Keep.
      * replace (stack v - 8 + 8) with (stack v + 8 * Z.of_nat 0) by lia. exact Keep.
Qed.
End Setup.

From Backend Require Import LocatedAllocation SelectEntry SelectReturn Amd64AuditWorld Amd64StaticUsesLines SelectHomes.

(** A call pushes the return address just below the arguments. The
    caller keeps its own frame above them, and the callee can read
    every argument from its incoming register or stack slot. *)
Theorem direct_transmit {functions : FileCall.table} md outer {rt code} (a : addresses rt code) c ge pc f st b rest j cs m fuel
    res name dst args xs zs R g first bs init pl rc u links d start target :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let s := call_machine c in
  let private := private_callee rc name in let ws := Abi.fast_args args in let pop := reservation ws in
  let saved := mkLFrame f st [] None (Exec b rest j) in let callers := (saved,mkPending res None)::cs in
  let resume := continuation private (pc + List.length (setup_lines rc private ws))%nat in
  lreachable ge lo start (mkLConfig (mkLFrame f st [] None
    (Exec b (Call res (Global name) args::rest) j)) cs m fuel) ->
  chain md outer cs s u links -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (lo_place lo f) rc s st u -> exit_area rc s u -> packed rc s u (view (lo_place lo f) st) R args xs zs ->
  find_fn ge name = Some (Semantics.Defined g) -> map fst (fn_params g) = map arg_class args -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P) ->
  (forall entry, packet_at g xs (direct_args md g) entry -> loaded (lo_place lo g) (bindings g xs) (init entry)) ->
  slot (rc_cx rc) KThread = Some d -> fits_signed S32 (-d) = true ->
  0 <= at_slot s d -> limit s - 16 <= at_slot s d -> 8 <= d -> accessible S64 (at_slot s d) u = true ->
  label_pc code target = Some dst -> (resume < List.length code)%nat ->
  (List.length zs <= 4)%nat \/ private = direct_mode md g ->
  0 <= pop <= stack_slack - 16 -> 8 <= stack u - pop -> stack u <= stack s -> limit s <= stack u ->
  (forall p, stack u - pop - 8 <= p -> p + 8 <= stack u -> accessible S64 p u = true) ->
  (stack s + 8 <= tls s \/ tls s + 24 <= stack u - pop - 8) -> read_at S64 (bytes u) (tls s) = limit s ->
  (forall p, private_word rc s p -> stack u <= p /\ p <= stack s) ->
  (rc_framed rc = true -> frame_link rc s <> 0 /\ frame_link rc s <> tls s + 16) ->
  fragment (FileCall.result functions) a c ge lo (fun dest next entry => dest = Some (Named target) /\
    next = entry_state g (init entry) first callers m fuel /\ caller_pc entry = address_of a resume /\
    stack entry = stack u - pop - 8 /\ stack u = get_reg S64 RBP entry - depth rc /\ mapped entry = mapped u /\
    (forall p, p < stack entry \/ stack u <= p -> bytes entry p = bytes u p) /\
    (suspended md outer cs s u links rc entry entry /\ chain md outer callers entry entry
      (if rc_framed rc then frame_link rc s :: links else links)) /\
    forall w, initial w = entry -> paired_at w R (fn_params g) [] (direct_args md g) (bindings g xs))
    (transmit rc private ws target) pc start u.
Proof.
  intros sy lo s private ws pop saved callers resume Prefix Chain Plan Ctx State Area Given Find Params Blocks Fixed Unique
    Loaded Slot Fits Low Floor D Map Label Bound Mode Room Enough High Limit Access Apart Read Slots Link.
  pose proof (body_frame _ _ _ _ _ State) as Frame. destruct Frame as (BP & SP & _ & _ & Words).
  pose proof (packed_loads a c lo start rc u Area BP _ _ _ _ _ Given) as Loads.
  unfold transmit. eapply (run_setup a c lo start rc u _ _ _ _ _ _ _ Loads Room); fold s ws pop; try lia.
  - intros; apply Access; lia.
  - intros v (Cells & M & Base & Reg) Stack Bytes Bank Extra.
    set (arrive := fun h => push_address (prepare private h (tls s) v) (address_of a resume)).
    assert (Incoming : forall h w, initial w = arrive h -> paired_at w R (fn_params g) [] (direct_args md g) (bindings g xs)).
    { intros h w Init. eapply direct_received; [exact Given|exact Params|exact Unique| |].
      - intros r Used. assert (Lane : In r bank).
        { rewrite <- (firstn_skipn (List.length zs) bank). apply in_or_app. left. exact Used. }
        rewrite Init,<- Bank by exact Lane. unfold arrive.
        destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; destruct private; reflexivity.
      - rewrite Init. destruct Mode as [Short|Mode].
        + rewrite skipn_all2 by lia. destruct (direct_mode md g); repeat split.
        + rewrite <- Mode. apply Extra. lia. }
    set (next := fun h => entry_state g (init (arrive h)) first callers m fuel).
    assert (Reach : forall h, lreachable ge lo start (next h)).
    { intro h. eapply rt_trans; [exact Prefix|]. apply rt_step. eapply suspend with (g:=g) (xs:=xs)
        (fr:=Semantics.mkFrame g (bindings g xs) (map (fun xs => (fst xs,None)) (local_objects g)) None
          (Enter (b_label first) None)); [exact (packed_values _ _ _ _ _ _ _ _ _ Given)|exact Find| |].
      - apply (packet_frame_at _ _ bs _); try assumption. apply (f_equal (@List.length class)) in Params. rewrite !length_map in Params.
        now rewrite (proj1 (packed_size _ _ _ _ _ _ _ _ Given)),Params.
      - apply Loaded. intros w Init. exact (packet_pair _ _ _ R (Incoming h w Init)). }
    apply (fast_entry a c ge lo _ _ rc d private target dst v start next Slot Fits); fold s; try assumption; try lia.
    + unfold contents. rewrite (read_at_agree S64 _ (bytes u)).
      * apply Words. right. right. left. exists d. auto.
      * intros. apply Bytes. right. destruct (Slots (at_slot s d) ltac:(left; exists KThread,d; auto)). fold s. lia.
    + unfold accessible. now rewrite M.
    + unfold accessible. rewrite M. apply Access; lia.
    + intro h. fold resume. fold (arrive h). split; [reflexivity|]. split; [reflexivity|]. split; [now apply saved_address|].
      assert (Pre : stack (prepare private h (tls s) v) = stack v) by (destruct private; reflexivity).
      assert (New : stack (arrive h) = stack u - pop - 8) by (unfold arrive; rewrite pushed_stack; lia).
      split; [exact New|]. split.
      * destruct private; change (stack u = get_reg S64 RBP v - depth rc); rewrite Base,BP,SP; reflexivity.
      * split; [destruct private; exact M|]. split.
        -- intros p Outside. unfold arrive,push_address. cbn [bytes set_reg set_bytes]. unfold write_at.
           rewrite write_bytes_outside.
           ++ destruct private; apply Bytes; lia.
           ++ change (Z.of_nat (size_bytes S64)) with 8. rewrite wrap_small; [lia|].
              pose proof (get_reg_range S64 RSP v). fold (stack v) in H. lia.
        -- split; [|apply Incoming]. eapply push_packet_frame with (before:=u) (pl:=pl); try eassumption; try lia.
           ++ destruct private; change (get_reg S64 RDI (set_reg S64 RDI (tls s) v) = tls s);
                rewrite get_set_reg_same by easy; apply wrap_wrap.
           ++ intros p H _. destruct private; now apply Bytes.
           ++ destruct private; exact Base.
           ++ intros r CS. destruct private,r; apply Reg.
Qed.
