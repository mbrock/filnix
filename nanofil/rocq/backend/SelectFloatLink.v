(** The caller sends an integer and reads a double as an integer.
    The two values have the same bits, so the adapter leaves the
    first buffer cell unchanged. It still returns the byte count. *)

From Stdlib Require Import List String ZArith Lia Relations Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalCalls ExternalMachine.
From Nanofil Require IRNotation.
From Backend Require Import Asm Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64File Gimso SelectRep SelectRuntime SelectFramed SelectContext SelectFramedSafety
  OpenIR SelectImport SelectMap SelectMapKeep SelectIndirectLink Amd64Compiled Amd64AuditCompiler Amd64ProcedureLoop.
From Backend Require SelectInv SelectRetained.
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
End Body.
Import Body.
Definition library := [IFunc target;IFunc variadic].
Definition target_env := mkGenv library [] (fun _ _ => None).
Definition answer s := set_reg S64 RAX 0 (set_reg S64 RDX 8 (set_reg S64 RSP (stack s + 8) s)).

Lemma effect_double ge site xs m : LocatedMemory.canonical_memory m ->
  Abi.result_ret (site_result site) = RClass L -> E_safe ge site xs m (Ret (WInt 6442450961)) m.
Proof.
  intros Canon Ret. exists [],m,[],[],[],[WInt 6442450961].
  split; [constructor|]. split; [intros s Bad; contradiction|]. split; [intros b Bad; contradiction|].
  split; [apply local_effect_refl|]. split; [exact Canon|]. split.
  - destruct (site_result site) as [|n k|ds]; try discriminate. injection Ret as ->. repeat split; cbn; lia.
  - constructor; [exact I|constructor].
Qed.

Lemma deliver w F label m s site :
  (forall v t m, represents_memory w v m -> bytes t = bytes v -> mapped t = mapped v ->
      represents_memory w t m /\ m_regions m = []) ->
  let c := mkFunctionCall label target [WInt 6442450961] m s in
  site_result site = CResult (TAtom "r") L -> site_args site = [Arg L (Const 6442450961)] ->
  valid_context w F c -> entered_generic F w c (site_args site) -> forall thread D, registered_generic w thread c F D ->
  delivered_generic F (rebind w D) target_env c (continuation F) (answer s) site (Ret (WInt 6442450961)) m.
Proof.
  intros Stable c Result Args (Links & _ & _ & ((ls & End) & Frames) & Words) (Pc & _ & _ & Back & Limit & TLS & _ & Heap & Lock & _ & _ & _ & _ & _ & _ & _ & _ & _ & Packet)
    thread D ((_ & _ & _ & Roots & Sep) & _ & _ & Pins).
  rewrite Args in Packet. destruct Packet as [(x & lw & Cell & -> & -> & _) _].
  eexists _,_,_,(-1),_,(Ret (WInt 6442450961)),(kept F),(readonly F),(arrays F).
  split; [rewrite Result,Args; reflexivity|]. split; [reflexivity|]. split; [lia|].
  split; [apply rt_step,step_next; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact I|]. split; [reflexivity|]. split; [intros n b Bad; contradiction|].
  split; [reflexivity|]. split.
  { split; [symmetry; exact Pc|]. split; [unfold answer,stack; rewrite !get_set_reg_other by easy;
      rewrite get_set_reg_same by easy; reflexivity|]. split; [reflexivity|].
    split; [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity|reflexivity]. }
  split.
  { intros p o Chain. apply Links. induction Chain; [now constructor|]. exact (parent _ _ _ _ _ IHChain H). }
  split.
  { split; [reflexivity|]. split; [reflexivity|]. exists 6442450961,0,CNone.
    split; [exact Cell|]. split; [left; left; split; [constructor|now left]|]. rewrite Result. now repeat split. }
  split.
  { destruct Heap as [History Locks Caches Storage Published Apart Shadows Metadata].
    destruct (Stable s (answer s) m History eq_refl eq_refl) as [Keep Empty].
    constructor; try assumption.
    - intros x H b obj K Found. rewrite Empty in Found. discriminate.
    - split; [intros lw b flag|intros lw n]; intros (d & r & a & _ & Found & _); rewrite Empty in Found; discriminate. }
  change (tls s = tls (outer F)) in TLS. split; [rewrite <- TLS; exact Lock|]. split; [exact Back|].
  split; [rewrite <- TLS; exact Limit|]. split.
  { set (h := top_link (outer F) s).
    split; [|intros b Word id obj Eq Live At; split; [exact Live|now exists obj]].
    destruct (same_chain s (answer s) h (word_at s (h+8)) ls End
      ltac:(intros; split; [reflexivity|intros; reflexivity])) as [Next Lift].
    split; [split; [now exists ls|]|].
    - intros p o Path. destruct (Frames _ _ (Lift _ _ Path)) as [Low Map]. split; [|exact Map].
      unfold answer,stack. rewrite !get_set_reg_other by easy. rewrite get_set_reg_same by easy.
      eapply Z.le_trans; [apply Z.mod_le; [pose proof (get_reg_range S64 RSP s); lia|easy]|exact Low].
    - destruct Words as [Words Aux].
      intros p o Path j J. eapply classified_more with (v:=s) (K:=kept F) (m:=m).
      + intros; now split.
      + intros b obj Keep At. split; [exact Keep|now exists obj].
      + exact (Words _ _ (Lift _ _ Path) j J). }
  split; [|intros _ _ count _ Space; exact Space]. constructor.
  - intros; now split.
  - intros p cap Root. exact (SelectRetained.home_change w _ _ _ _ _ _ s (answer s) _ _ (Roots p cap Root)
      eq_refl (fun _ H => conj H eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ => conj eq_refl eq_refl)).
  - exact Sep.
  - intros; split; [reflexivity|split; [reflexivity|intros; now split]].
  - intros i Pin. exact (proj2 (proj1 (Pins i) Pin)).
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

Definition model := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  (fun v m => m_regions m = [] /\ word_at v 4104 = 8193 /\ accessible S64 4176 v = true /\
    word_at v 4176 = 0 /\ accessible S64 4168 v = true /\ word_at v 4168 = 8195) (fun _ _ => released)
  (fun _ => (0,0)) (fun _ => None) (sample_origins "caller" 112) 2064
  (fun n => if name_eqb n inner then Some 4096 else if name_eqb n many then Some 4160 else None)
  (fun n => if name_eqb n inner then Some (4,8194) else None)
  (fun n => name_eqb n inner || name_eqb n many) [] empty_frame (0,0).
Definition adapter := "outside_double".
Definition variadic_entry := Layout.impl_symbol 0 "many".
Definition rt := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (sample_address pc)
  | None => if String.eqb name adapter then Some 8193 else if String.eqb name variadic_entry then Some 8195 else None end)
  (fun name u => if String.eqb name adapter then Some (answer (push_address u (sample_address 57))) else None)
  (fun name _ => if String.eqb name variadic_entry then Some CallbackExit else None).
Definition index_of x := Z.to_nat ((x-4096)/256).
Definition a : addresses rt code.
Proof.
  refine (Build_addresses rt code sample_address (fun x => if (Nat.ltb (index_of x) (List.length code) &&
    (sample_address (index_of x) =? x)) then Some (index_of x) else None) _ _
    (fun x => if x =? 8193 then Some adapter else if x =? 8195 then Some variadic_entry else None) _ _).
  - intros pc Bound. change (pc < 173)%nat in Bound. change (0 <= sample_address pc < 18446744073709551616).
    unfold sample_address. lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold index_of. rewrite sample_inverse,Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - intros x n. destruct (Z.eqb_spec x 8193) as [->|_]; [|destruct (Z.eqb_spec x 8195) as [->|_]; [|discriminate]];
      intro E; injection E as <-; now split.
  - intros name pc At. cbn [rt symbol_address]. now rewrite At.
Defined.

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
Example linked_float : accounts E_safe model md a ge.
Proof.
  intros _ n base Pin. cbn [model function_lower] in Pin. destruct (name_eqb n inner) eqn:E.
  2: { destruct (name_eqb n many) eqn:M; [|discriminate]. apply term_eqb_eq in M. subst n. injection Pin as <-.
       right. exists (Binding variadic_entry variadic target_env),0,variadic_entry. split.
       - do 4 (split; [reflexivity|]). split; [do 2 right; now left|]. exists 0,8195.
         split; [repeat split; discriminate|]. split.
         + right. do 3 (split; [reflexivity|]). split; [do 3 eexists; reflexivity|].
           split; [unfold size_modulus; cbn; lia|intros v m (_ & _ & Words); exact Words].
         + intros f b q r args Fn B At. destruct (shape _ _ _ _ _ Fn B At) as [-> ->]. intros _ _ Bad. discriminate.
       - intros origin site cfg xs pc u F thread D sig _ _ (f & b & q & Fn & _ & B & At) Args Sig _ _.
         destruct (shape _ _ _ _ _ Fn B At) as [Result Arg]. rewrite Arg,Result in Sig.
         change (Some 135 = Some sig) in Sig. injection Sig as <-. cbn zeta. intros ys -> _ _. rewrite Arg. now repeat split. }
  apply term_eqb_eq in E. subst n. injection Pin as <-. right. exists row,4,adapter. split.
  - do 4 (split; [reflexivity|]). split; [do 5 right; now left|].
    exists 8194,8193. split; [repeat split; discriminate|]. split.
    { left. split; [reflexivity|]. split; [unfold Abi.never_signature; lia|].
      split; [do 3 eexists; reflexivity|intros v m (_ & H & _); exact H]. }
    intros f b q r args Fn B At. destruct (shape _ _ _ _ _ Fn B At) as [-> ->]. intros _ _ Bad. discriminate.
  - intros origin site cfg xs pc u F thread D sig _ _ (f & b & q & Fn & _ & B & At) Args Sig _ _.
    destruct (shape _ _ _ _ _ Fn B At) as [Result Arg]. rewrite Arg in Args. rewrite Arg,Result in Sig.
    change (Some 135 = Some sig) in Sig. injection Sig as <-.
    change (Some [WInt 6442450961] = Some xs) in Args. injection Args as <-.
    cbn zeta. intros ys -> (K & Bound & Valid & _ & Here & Enter) Reg.
    change (nth_error code pc = Some generic_line) in Here.
    assert (Only : forallb (fun i => match nth_error code i with
      | Some (Ins "call" _ [OInd (OMem (LInt 8) _)]) => Nat.eqb i 56
      | _ => true end) (seq 0 (List.length code)) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in Only; [|rewrite in_seq; lia]. rewrite Here in Only.
    change (Nat.eqb pc 56 = true) in Only. apply Nat.eqb_eq in Only. subst pc.
    rewrite Arg. exists (Ret (WInt 6442450961)),(c_mem cfg). split.
    + pose proof (deliver model F adapter (c_mem cfg) (push_address u (sample_address 57)) site
        ltac:(intros v t m [Empty Word] Bytes Map; split; [split; [exact Empty|unfold word_at,accessible in *; now rewrite Bytes,Map]|exact Empty])
        Result Arg Valid Enter thread D Reg) as Return. rewrite K in Return. exact Return.
    + apply LinkedIR.accept_library,effect_double; [|rewrite Result; reflexivity].
      destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canon & _). exact Canon.
Qed.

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
  refine (Build_addresses link lines sample_address (fun x => if (Nat.ltb (index_of x) (List.length lines) &&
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
  (fun _ => None) (fun _ => false) [] empty_frame (0,0).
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
