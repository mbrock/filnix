(** Two callers read a double as an integer. One sends the same bits
    that the function returns. The other sends an arbitrary double,
    so the adapter must replace the argument in the first buffer cell. *)

From Stdlib Require Import List String ZArith Lia Relations Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalCalls ExternalMachine.
From Nanofil Require IRNotation.
From Backend Require Import Asm Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64File Gimso SelectRep SelectRuntime SelectFramed SelectContext SelectFramedSafety
  OpenIR SelectImport SelectMap SelectMapKeep SelectIndirectLink Amd64Compiled Amd64AuditCompiler Amd64ProcedureLoop.
From Backend Require SelectInv SelectRetained SelectMapStack SelectGenericSend SelectRebind.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Body.
Import IRNotation.
Definition target := ir_fn{ "export" "inner"() -> (RClass Double) { @"start": => ret #6442450961 } }.
Definition variadic := ir_fn{ "export" "many"(L %"x", L %"y") -> (RClass L) {
  @"start": %"cursor" : P = VaArgs #16 => ret %"x"
} }.
Definition caller := ir_fn{ "export" "caller"(P %"p") -> (RClass L) {
  @"start": %"q" : F = CheckFunction %"p"; rawcall %"r" : L = %"q"(L #6442450961) => ret %"r"
} }.
Definition double_caller := ir_fn{ "export" "caller"(P %"p", Double %"x") -> (RClass L) {
  @"start": %"q" : F = CheckFunction %"p"; rawcall %"r" : L = %"q"(Double %"x") => ret %"r"
} }.
End Body.
Import Body.
Definition library := [IFunc target;IFunc variadic].
Definition target_env := mkGenv library [] (fun _ _ => None).
Definition answer s := set_reg S64 RAX 0 (set_reg S64 RDX 8 (set_reg S64 RSP (stack s + 8)
  (set_bytes (write_at S64 (bytes s) (tls s + 128) 6442450961) s))).

Lemma effect_double ge site xs m : LocatedMemory.canonical_memory m ->
  Abi.result_ret (site_result site) = RClass L -> E_safe ge site xs m (Ret (WInt 6442450961)) m.
Proof.
  intros Canon Ret. exists [],m,[],[],[],[WInt 6442450961].
  split; [constructor|]. split; [intros s Bad; contradiction|]. split; [intros b Bad; contradiction|].
  split; [apply local_effect_refl|]. split; [exact Canon|]. split.
  - destruct (site_result site) as [|n k|ds]; try discriminate. injection Ret as ->. repeat split; cbn; lia.
  - constructor; [exact I|constructor].
Qed.

Lemma deliver w F label m s site program origin src k xs :
  (forall v m, represents_memory w v m -> m_regions m = []) ->
  (forall b t, lock_state w b t = released) -> (forall n, data_cache w n = None) ->
  ready w program origin -> outer F = call_machine origin ->
  let c := mkFunctionCall label target xs m s in
  site_result site = CResult (TAtom "r") L -> site_args site = [Arg k src] ->
  valid_context w F c -> entered_generic F w c [Arg L src] -> forall thread D, registered_generic w thread c F D ->
  delivered_generic F (rebind w D) target_env c (continuation F) (answer s) site (Ret (WInt 6442450961)) m.
Proof.
  intros EmptyHeap Released NoCache Ready Base c Result Args (Links & _ & _ & ((ls & End) & Frames) & Words & Rows)
    (Pc & _ & _ & Back & Limit & TLS & _ & Heap & Lock & _ & _ & _ & _ & _ & _ & _ & _ & _ & Packet)
    thread D ((Private & Number & _ & Roots & Sep & Hide & _) & _ & _ & _ & Pins & HandlePins).
  cbn [c call_machine call_arguments call_memory] in *.
  destruct xs as [|[z| |] xs]; try contradiction;
    destruct Packet as [(x & lw & Cell & Desc) Rest]; try contradiction.
  destruct xs; [|contradiction]. destruct Desc as (-> & -> & Canon).
  change (tls s = tls (outer F)) in TLS.
  assert (Same : forall x, ~ cc s x -> bytes (answer s) x = bytes s x).
  { intros x Away. unfold answer. cbn [bytes set_reg set_bytes]. unfold write_at.
    apply write_bytes_outside. unfold cc,cc_at in Away. cbn. lia. }
  assert (Change : private_change (call_machine origin) s (answer s)).
  { rewrite <- Base. intros x Out. split; [apply Same; unfold cc; rewrite TLS; tauto|reflexivity]. }
  pose proof (SelectRetained.private_metadata _ _ _ _ _ Ready Change) as Meta.
  assert (Word : forall q, (forall x, q <= x < q+8 -> ~ cc_at (tls (outer F)) x) -> same_word s (answer s) q).
  { intros q Away. split; [|reflexivity]. apply read_at_agree. intros i I. cbn in I.
    apply Same. unfold cc. rewrite TLS. apply Away. lia. }
  set (h := top_link (outer F) s) in *.
  assert (Head : top_link s s = h) by (unfold h,top_link; now rewrite TLS).
  assert (Top : top_link (outer F) (answer s) = h).
  { apply read_at_agree. intros i I. cbn in I. apply Same. unfold cc,cc_at. rewrite TLS. lia. }
  assert (Keep : forall p o, frame_chain s h (word_at s (h+8)) p o ->
    same_word s (answer s) p /\ same_word s (answer s) (p+8) /\
    forall i, ordinary s (word_at s o) i -> same_word s (answer s) (p+16+8*i)).
  { intros p o Path. destruct (Frames _ _ Path) as (_ & _ & _ & [[_ Away] Slots] & _).
    split; [apply Word; intros; apply Away; lia|]. split; [apply Word; intros; apply Away; lia|].
    intros i I. apply Word. intros. apply (proj2 (Slots i I)). lia. }
  assert (Origin : word_at (answer s) (h+8) = word_at s (h+8)).
  { destruct (Z.eq_dec h 0) as [Zero|NZ]; [|exact (proj1 (proj1 (proj2 (Keep _ _ (current _ _ _ NZ)))))].
    apply Word. rewrite Zero. intros x X. unfold cc_at,tls. pose proof (get_reg_range S64 RDI (outer F)). lia. }
  destruct (same_chain s (answer s) h (word_at s (h+8)) ls End
    (fun p o Path => conj (proj1 (proj1 (Keep _ _ Path))) (fun _ => proj1 (proj1 (proj2 (Keep _ _ Path)))))) as [Next Lift].
  assert (Stack : stack (answer s) = wrap S64 (stack s + 8)).
  { unfold answer,stack. rewrite !get_set_reg_other by easy. rewrite get_set_reg_same by easy. reflexivity. }
  pose proof (EmptyHeap _ _ (history _ _ _ _ _ _ _ Heap)) as Empty.
  eexists _,_,_,(-1),_,(Ret (WInt 6442450961)),(kept F),(readonly F),(arrays F).
  split; [rewrite Result,Args; reflexivity|]. split; [reflexivity|]. split; [lia|].
  split; [apply rt_step,step_next; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact I|]. split; [reflexivity|]. split; [intros n b Bad; contradiction|].
  split; [reflexivity|]. split.
  { split; [symmetry; exact Pc|]. split; [exact Stack|]. split; [reflexivity|].
    split; [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity|].
    change (top_link s (answer s) = top_link s s). rewrite Head. unfold top_link. now rewrite TLS. }
  split.
  { unfold SelectInv.callers_linked in Links |- *. cbn [c call_machine] in Links |- *.
    rewrite Head in Links |- *. rewrite Origin. intros p o Path. specialize (Lift _ _ Path).
    destruct (Links _ _ Lift) as (Low & Apart & Listed & Place & Order).
    rewrite (proj1 (proj1 (Keep _ _ Lift))),(proj1 (counts_kept _ _ _ _ Meta Listed)). auto. }
  split.
  { split; [reflexivity|]. split; [reflexivity|]. exists 6442450961,0,CNone.
    split; [|split; [left; left; split; [constructor|now left]|]; rewrite Result; now repeat split].
    split.
    - change (read_at S64 (write_at S64 (bytes s) (tls s+128) 6442450961) (tls s+128) = 6442450961).
      rewrite read_write_at_same. reflexivity.
    - change (read_at S64 (write_at S64 (bytes s) (tls s+128) 6442450961) (tls s+384) = 0).
      rewrite read_write_at_apart by (cbn; lia). exact (proj2 Cell). }
  split.
  { destruct Heap as [History Locks Caches Storage Published Apart Shadows Metadata].
    constructor.
    - exact (proj1 (private_stable _ _ _ Ready _ _ _ History Change)).
    - change (coherent (answer s) (lock_state w (bytes (answer s)) (tls (outer F)))). rewrite Released. repeat split; try constructor; easy.
    - change (caches_apart (outer F) (lock_state w (bytes (answer s)) (tls (outer F)))). rewrite Released. intros a Bad. contradiction.
    - intros t Map Step. apply Storage; [exact Map|]. rewrite <- Base in Change.
      intros x Out. rewrite (proj1 (Step x Out)). exact (conj (proj1 (Change x Out)) (proj2 (Step x Out))).
    - intros n g flag At. change (data_cache w n = Some (g,flag)) in At. rewrite NoCache in At. discriminate.
    - intros x H b obj K Found. rewrite Empty in Found. discriminate.
    - apply SelectRebind.rules_same. rewrite <- Base in Change.
      eapply shadow_transport; [exact Shadows| |auto|auto|reflexivity|reflexivity|reflexivity|now rewrite !Released|].
      + apply Storage; [reflexivity|intros; now split].
      + exact (private_shadow _ _ _ _ _ _ _ Apart Change).
    - exact (SelectRetained.keep_metadata _ _ _ _ Metadata Meta). }
  split; [apply Released|]. split; [exact Back|].
  split; [rewrite <- TLS; rewrite (proj1 (Word (tls s) ltac:(unfold cc_at; lia))); exact Limit|]. split.
  { unfold returned_slots. rewrite Top,Origin.
    split; [|split; [intros b Frozen id obj Eq Live At; split; [exact Live|now exists obj]|auto]].
    pose proof (helper_map w origin s (answer s) (kept F) (kept F) m m (word_at s (h+8))) as Move.
    cbn zeta in Move. rewrite <- Base in Move. fold h in Move.
    destruct Move as [[_ New] Slots].
    - split; [eapply SelectMapStack.lower_floor; [|split; [now exists ls|exact Frames]]; cbn [c call_machine]; lia|exact Words].
    - exact Meta.
    - intros p o Path. destruct (Keep _ _ Path) as [A [B C]]. auto.
    - intro NZ. exact (proj1 (proj2 (proj2 (Frames _ _ (current _ _ _ NZ))))).
    - intros x obj Live Found. split; [exact Live|now exists obj].
    - auto.
    - split; [split; [now exists ls|]|exact Slots]. intros p o Path. split; [|exact (proj2 (New _ _ Path))].
      rewrite Stack. eapply Z.le_trans; [apply Z.mod_le; [pose proof (get_reg_range S64 RSP s); unfold stack; lia|easy]|].
      exact (proj1 (Frames _ _ (Lift _ _ Path))). }
  split; [|intros _ _ count _ Space; exact Space]. constructor.
  - intros x X. split; [apply Same; intro Hit; apply (proj2 (Private x X)); right; now right|reflexivity].
  - intros p cap Root. replace (word_at (answer s) p) with (word_at s p).
    + exact (SelectRetained.home_change w _ _ _ _ _ _ s (answer s) _ _ (Roots p cap Root)
        eq_refl (fun _ H => conj H eq_refl) (fun _ _ H => H) (fun _ _ _ _ => eq_refl) Meta).
    + symmetry. apply Word. intros x X. rewrite <- TLS. intro Hit. apply (proj2 (Private x (proj1 (Number _ _ Root) x X))). right. now right.
  - intros x X. split; [exact (proj1 (Sep x X))|]. intros b obj K Found. rewrite Empty in Found. discriminate.
  - intros p o Path. change (linked_frame s (saved_origin s) p o) in Path.
    assert (NZ : top s <> 0) by (induction Path; assumption).
    unfold linked_frame,saved_origin in Path. rewrite (proj2 (Z.eqb_neq _ _) NZ) in Path.
    change (top s = h) in Head. rewrite Head in Path. destruct (Keep _ _ Path) as [A [B _]].
    split; [exact (proj1 A)|]. split; [exact (proj1 B)|]. intros q (i & I & Valid & Loc).
    apply Word. exact (proj2 (proj1 (proj2 (proj2 (proj1 Rows _ _ Path) i I)) q Loc)).
  - intros i Pin. exact (proj2 (proj1 (Pins i) Pin)).
  - exact Hide.
  - intros kind i Pin. exact (proj2 (proj1 (HandlePins kind i) Pin)).
Qed.

Definition md := [IFunc caller].
Definition inner := TAtom "inner".
Definition many := TAtom "many".
Definition ge := mkGenv md [(inner,mkPtr 4096 (Fn inner));(many,mkPtr 4160 (Fn many))] (fun _ _ => None).
Definition code := Eval vm_compute in match force_pieces (module_code_allocated md) with
  | Some os => output_lines os | None => [] end.

Example both_files : validated md /\ validated library /\ needs_dynamic md = true /\
  compiles_to_amd64 md code /\ exists lines, compiles_to_amd64 library lines.
Proof.
  do 3 (split; [vm_compute; reflexivity|]). split; [eexists; vm_compute; easy|].
  let os := eval vm_compute in (match force_pieces (module_code_allocated library) with
    | Some xs => xs | None => [] end) in
  exists (output_lines os),os; vm_compute; now repeat split.
Qed.

Definition world_at origin := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  (fun v m => m_regions m = [] /\ word_at v 4104 = 8193 /\ accessible S64 4176 v = true /\
    word_at v 4176 = 0 /\ accessible S64 4168 v = true /\ word_at v 4168 = 8195) (fun _ _ => released)
  (fun _ => (0,0)) (fun _ => None) (sample_origins "caller" origin) 2064
  (fun n => if name_eqb n inner then Some 4096 else if name_eqb n many then Some 4160 else None)
  (fun _ => False) (fun _ _ => False) (fun n => if name_eqb n inner then Some (4,8194) else None)
  (fun n => name_eqb n inner || name_eqb n many) [] empty_frame (0,0).
Definition adapter := "outside_double".
Definition variadic_entry := Layout.impl_symbol 0 "many".
Definition linkage_at code next := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (sample_address pc)
  | None => if String.eqb name adapter then Some 8193 else if String.eqb name variadic_entry then Some 8195 else None end)
  (fun name u => if String.eqb name adapter then Some (answer (push_address u (sample_address next))) else None)
  (fun name _ => if String.eqb name variadic_entry then Some CallbackExit else None).
Definition index_of x := Z.to_nat ((x-4096)/256).
Definition addresses_at code next (small : (List.length code < 200)%nat /\
    label_pc code adapter = None /\ label_pc code variadic_entry = None) : addresses (linkage_at code next) code.
Proof.
  refine (exact_addresses (linkage_at code next) code sample_address (fun x => if (Nat.ltb (index_of x) (List.length code) &&
    (sample_address (index_of x) =? x)) then Some (index_of x) else None) _ _
    (fun x => if x =? 8193 then Some adapter else if x =? 8195 then Some variadic_entry else None) _ _).
  - intros pc Bound. destruct small as [Size _]. change (0 <= sample_address pc < 18446744073709551616).
    unfold sample_address. lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold index_of. rewrite sample_inverse,Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - intros x n. destruct (Z.eqb_spec x 8193) as [->|_]; [|destruct (Z.eqb_spec x 8195) as [->|_]; [|discriminate]];
      intro E; injection E as <-; cbn [linkage_at symbol_address]; rewrite (proj1 (proj2 small)) || rewrite (proj2 (proj2 small)); now split.
  - intros name pc At. cbn [linkage_at symbol_address]. now rewrite At.
Defined.

Definition model := world_at 154.
Definition rt := linkage_at code 57.
Definition a : addresses rt code := addresses_at code 57 ltac:(split; [vm_compute; lia|now split]).
Definition double_md := [IFunc double_caller].
Definition double_code := Eval vm_compute in match force_pieces (module_code_allocated double_md) with
  | Some os => output_lines os | None => [] end.
Definition model_double := world_at 159.
Definition ge_double := mkGenv double_md (ge_globals ge) (fun _ _ => None).
Definition a_double := addresses_at double_code 60 ltac:(split; [vm_compute; lia|now split]).

Example double_file : validated double_md /\ needs_dynamic double_md = true /\
  compiles_to_amd64 double_md double_code /\ label_pc double_code ".Lcaller..origin_c" = Some 159%nat.
Proof. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [eexists; vm_compute; easy|reflexivity]. Qed.

Definition row := Binding (Layout.impl_symbol 4 "inner") target target_env.
Lemma shape f block q r args : In (IFunc f) md -> In block (fn_blocks f) ->
  In (RawCall r (Tmp q) args) (b_insts block) -> r = CResult (TAtom "r") L /\ args = [Arg L (Const 6442450961)].
Proof.
  intros [E|[]]. injection E as <-. intros [<-|[]] [Bad|[Eq|[]]]; [discriminate|].
  injection Eq as <- _ <-. now split.
Qed.

(** The same caller can reach either adapter. The variadic function
    requires two fixed arguments, so its adapter rejects this packet
    before taking a snapshot. The double returns normally. *)
Lemma linked_packet (floating : bool) :
  let program := if floating then double_md else md in
  let env := mkGenv program (ge_globals ge) (fun _ _ => None) in
  let lines := if floating then double_code else code in
  let world := world_at (if floating then 159 else 154) in
  let at_call := if floating then 59%nat else 56%nat in
  forall small, accounts E_safe world program (addresses_at lines (S at_call) small) env.
Proof.
  intros program env lines world at_call small.
  set (k := if floating then Double else L).
  set (src := if floating then Tmp (TAtom "x") else Const 6442450961).
  assert (Shape : forall f block q r args, In (IFunc f) program -> In block (fn_blocks f) ->
    In (RawCall r (Tmp q) args) (b_insts block) -> r = CResult (TAtom "r") L /\ args = [Arg k src]).
  { destruct floating; [|exact shape]. intros f b q r args [E|[]]. injection E as <-.
    intros [<-|[]] [Bad|[Eq|[]]]; [discriminate|]. injection Eq as <- _ <-. now split. }
  assert (Tag : forall sig, Abi.call_signature (CResult (TAtom "r") L) [Arg k src] = Some sig ->
    (sig =? 0) = false /\ (sig =? 4) = false).
  { destruct floating; intros sig H; injection H as <-; now split. }
  intros _ n base Pin. cbn [world world_at function_lower] in Pin. destruct (name_eqb n inner) eqn:E.
  2: { destruct (name_eqb n many) eqn:M; [|discriminate]. apply term_eqb_eq in M. subst n. injection Pin as <-.
       right. exists (Binding variadic_entry variadic target_env),0,variadic_entry. split.
       - do 4 (split; [destruct floating; reflexivity|]). split; [do 2 right; now left|]. exists 0,8195.
         split; [destruct floating; repeat split; discriminate|]. split.
         + right. do 3 (split; [reflexivity|]). split; [do 3 eexists; reflexivity|].
           split; [unfold size_modulus; cbn; lia|intros v m (_ & _ & Words); exact Words].
         + intros f b q r args Fn B At. destruct (Shape _ _ _ _ _ Fn B At) as [-> ->]. intros _ _ Bad. destruct floating; discriminate.
       - intros origin site cfg xs pc u F thread D sig _ _ (f & b & q & Fn & _ & B & At) Args Sig _ _.
         destruct (Shape _ _ _ _ _ Fn B At) as [Result Arg]. rewrite Arg,Result in Sig.
         cbn zeta. rewrite (proj1 (Tag _ Sig)). intros ys -> _ _. rewrite Arg. now repeat split. }
  apply term_eqb_eq in E. subst n. injection Pin as <-. right. exists row,4,adapter. split.
  - do 4 (split; [destruct floating; reflexivity|]). split; [do 5 right; now left|].
    exists 8194,8193. split; [destruct floating; repeat split; discriminate|]. split.
    { left. split; [reflexivity|]. split; [unfold Abi.never_signature; lia|].
      split; [do 3 eexists; reflexivity|intros v m (_ & H & _); exact H]. }
    intros f b q r args Fn B At. destruct (Shape _ _ _ _ _ Fn B At) as [-> ->]. intros _ _ Bad. destruct floating; discriminate.
  - intros origin site cfg xs pc u F thread D sig _ _ (f & b & q & Fn & _ & B & At) Args Sig _ _.
    destruct (Shape _ _ _ _ _ Fn B At) as [Result Arg]. rewrite Arg,Result in Sig.
    cbn zeta. rewrite (proj2 (Tag _ Sig)). intros ys -> (K & Bound & Valid & Prov & Here & Enter) Reg.
    destruct Prov as (_ & Ready & Base & _).
    change (nth_error lines pc = Some generic_line) in Here.
    assert (Only : forallb (fun i => match nth_error lines i with
      | Some (Ins "call" _ [OInd (OMem (LInt 8) _)]) => Nat.eqb i at_call
      | _ => true end) (seq 0 (List.length lines)) = true) by (destruct floating; vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in Only; [|rewrite in_seq; lia]. rewrite Here in Only.
    change (Nat.eqb pc at_call = true) in Only. apply Nat.eqb_eq in Only. subst pc.
    assert (Cell : buffer_args (site_args site) = [Syntax.Arg L src]) by (rewrite Arg; destruct floating; reflexivity).
    rewrite Cell in Enter. rewrite Arg. exists (Ret (WInt 6442450961)),(c_mem cfg). split.
    + pose proof (deliver world F adapter (c_mem cfg) (push_address u (sample_address (S at_call))) site
        program origin _ _ xs (fun v m H => proj1 H) (fun _ _ => eq_refl) (fun _ => eq_refl) Ready Base
        Result Arg Valid Enter thread D Reg) as Return. rewrite K in Return. exact Return.
    + apply LinkedIR.accept_library,effect_double; [|rewrite Result; reflexivity].
      destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canon & _). exact Canon.
Qed.

Example linked_float : accounts E_safe model md a ge.
Proof. exact (linked_packet false ltac:(split; [vm_compute; lia|now split])). Qed.

Example linked_double : accounts E_safe model_double [IFunc double_caller] a_double ge_double.
Proof. exact (linked_packet true ltac:(split; [vm_compute; lia|now split])). Qed.

(** The second caller sends enough arguments to run the function.
    Its adapter reads the address of the private body from a separate
    word. We check both addresses in the compiled file. *)
Module LocalAdapter.
Import IRNotation.
Definition full := ir_fn{ "export" "full"(P %"p") -> (RClass L) {
  @"start": %"q" : F = CheckFunction %"p"; rawcall %"r" : L = %"q"(L #6442450961, W #9) => ret %"r"
} }.
Definition file := [IFunc caller; IFunc variadic; IFunc full].
Definition assembly := Eval vm_compute in match force_pieces (module_code_allocated file) with
  | Some os => os | None => [] end.
Definition lines := Eval vm_compute in output_lines assembly.
Definition start := Eval vm_compute in match label_pc lines variadic_entry with Some pc => pc | None => 0%nat end.
Definition link := mkLinkage (fun s => option_map sample_address (label_pc lines s)) (fun _ _ => None) no_stops.
Definition cell := Eval vm_compute in match linked_word link (variadic_entry ++ ".body") 0 with
  | Some p => p | None => 0 end.
Definition private := Eval vm_compute in match Abi.lower_function (Abi.module_symbols file) variadic with
  | Some pl => Layout.impl_symbol (Plan.pl_sig pl) "many" | None => "" end.
Definition body_pc := Eval vm_compute in match label_pc lines private with Some pc => pc | None => 0%nat end.
Definition addresses_here : addresses link lines.
Proof.
  refine (exact_addresses link lines sample_address (fun x => if (Nat.ltb (index_of x) (List.length lines) &&
    (sample_address (index_of x) =? x)) then Some (index_of x) else None) _ _ (fun _ => None) _ _).
  - intros pc Bound. vm_compute in Bound. change (0 <= sample_address pc < 18446744073709551616).
    unfold sample_address. lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold index_of. rewrite sample_inverse,Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - discriminate.
  - intros name pc At. cbn [link symbol_address]. now rewrite At.
Defined.

Definition local_world := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  (fun v _ => (accessible S64 144 v = true /\ word_at v 144 = 0 /\
    accessible S64 136 v = true /\ word_at v 136 = sample_address start) /\
    accessible S64 cell v = true /\ word_at v cell = sample_address body_pc) (fun _ _ => released)
  (fun _ => (0,0)) (fun _ => None) [] 2064 (fun n => if name_eqb n many then Some 128 else None)
  (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0).
Definition local_env := mkGenv file [(many,mkPtr 128 (Fn many))] (fun _ _ => None).
End LocalAdapter.
Import LocalAdapter.

(** The second call reaches the link check. The first call alone would
    leave its premise false because it supplies only one argument. *)
Example body_required : In (IFunc full) file /\ find_direct many file = Some (Semantics.Defined variadic) /\
  variadic_func variadic = true /\ exists block q r args sig,
    In block (fn_blocks full) /\ In (RawCall r (Tmp q) args) (b_insts block) /\
    Abi.call_signature r args = Some sig /\ sig <> Abi.never_signature /\
    (List.length (fn_params variadic) <= List.length args <= 32)%nat.
Proof.
  split; [right; right; now left|]. split; [reflexivity|]. split; [reflexivity|].
  do 5 eexists. split; [left; reflexivity|]. split; [right; left; reflexivity|].
  split; [reflexivity|]. vm_compute. split; [discriminate|lia].
Qed.

Example pinned : validated file /\ compiles_to_amd64 file lines /\ needs_dynamic file = true /\
  (exists need ws res, Abi.public_object variadic = Some (Plan.GenericOnly need ws res)) /\
  Abi.weak_defined (Abi.module_symbols file) many = false /\ function_lower local_world many = Some 128 /\
  label_pc lines variadic_entry = Some start /\ linked_word link (variadic_entry ++ ".body") 0 = Some cell /\
  label_pc lines private = Some body_pc /\ (exists v m, represents_memory local_world v m) /\
  dynamic_links local_world file addresses_here local_env.
Proof.
  split; [vm_compute; reflexivity|]. split; [exists assembly; vm_compute; now repeat split|].
  split; [reflexivity|]. split; [do 3 eexists; reflexivity|]. do 5 (split; [reflexivity|]).
  split.
  { exists (mkMachine (fun _ => 0) (fun _ => false)
      (write_at S64 (write_at S64 (fun _ => 0) 136 (sample_address start)) cell (sample_address body_pc)) (fun _ => true)),
      (mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None)). vm_compute. now repeat split. }
  intros _. split.
  - intros n g b _ Pin. cbn [local_world function_lower] in Pin.
    destruct (name_eqb n many) eqn:E; [|discriminate]. apply term_eqb_eq in E. subst n. now injection Pin as <-.
  - split.
    + intros n g sig need ws res b Find Pin Obj. cbn [local_world function_lower] in Pin.
      destruct (name_eqb n many) eqn:E; [|discriminate]. apply term_eqb_eq in E. subst n.
      change (Some (Semantics.Defined variadic) = Some (Semantics.Defined g)) in Find. injection Find as <-. discriminate.
    + split; [intros; discriminate|]. split.
      2: { intros n g b f block q r args sig Find Pin. cbn [local_world function_lower] in Pin.
           destruct (name_eqb n many) eqn:E; [|discriminate]. apply term_eqb_eq in E. subst n.
           change (Some (Semantics.Defined variadic) = Some (Semantics.Defined g)) in Find. injection Find as <-.
           intros. exists cell. split; [reflexivity|]. intros v m [_ [Access Read]]. split; [exact Access|].
           intros pl pc Plan Label. vm_compute in Plan. injection Plan as <-.
           change (Some body_pc = Some pc) in Label. now injection Label as <-. }
      intros n g need ws res b _ _ Pin _. cbn [local_world function_lower] in Pin.
      destruct (name_eqb n many) eqn:E; [|discriminate]. apply term_eqb_eq in E. subst n. injection Pin as <-.
      exists (sample_address start). split; [reflexivity|]. split.
      * split; [vm_compute; discriminate|intros v m H; exact (proj1 H)].
      * intros pc Label. change (Some start = Some pc) in Label. now injection Label as <-.
Qed.
