(** Passing zero makes the caller enter the thunk. The thunk asks the
    [[getter]] for the function object and calls the address it reads
    there. The caller returns the imported function's answer. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64AuditDecode Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface
  Gimso SelectRuntime Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectTerms
  SelectImport SelectNine SelectStubExample.
From Backend Require SelectContext SelectStubGetter SelectFamilies SelectDriver SelectLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition row := Binding impl SelectNine.Body.nine target_env.
Definition table n := if name_eqb n inner then Some row else None.
Definition fallback name v := if String.eqb name impl
  then Some (answer (push_address v (sample_address 167))) else None.
Definition a := link fallback.
Definition input := zero.
Definition call := mkFunctionCall (symbol spec) SelectStubExample.Body.outer [WInt 0] ArenaEntry.m input.

Lemma implementation : honest_imports OpenIR.E_safe model (runtime fallback) a env table md.
Proof.
  intros origin site b xs m pc u F thread D (Resolved & Here & (out & Jump) & K & _ & Wire & Valid & Enter & _).
  cbn zeta. intro Reg.
  destruct Resolved as (Row & _ & _ & _ & _ & _ & _ & Result & _).
  unfold table in Row. destruct (name_eqb _ _); [|discriminate]. injection Row as <-.
  assert (PC : pc = 166%nat).
  { assert (Only : forallb (fun i => match nth_error code i,nth_error code (S i) with
      | Some (Ins "call" _ [OInd _]),Some (Ins "jmp" _ _) => Nat.eqb i 166
      | _,_ => true end) (seq 0 (List.length code)) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in Only.
    - rewrite Here,Jump in Only. now apply Nat.eqb_eq.
    - rewrite in_seq. split; [lia|]. apply nth_error_Some. rewrite Here. discriminate. }
  subst pc. change (SelectContext.continuation F = sample_address 167) in K.
  exists (Ret (WInt 9)),m. split.
  - pose proof (deliver model F impl xs m (push_address u (sample_address 167))
      ltac:(intros v t m0 [Empty Keep] B M; split; [split; [exact Empty|intros x H; rewrite B,M; now apply Keep]|exact Empty])
      Valid Enter thread D Reg) as Return. rewrite K in Return. exact Return.
  - apply LinkedIR.accept_library, effect_nine; [|symmetry; exact Result].
    destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canon & _). exact Canon.
Qed.

(** The same sequence of lines executes for every choice of undefined
    flags. In particular the call in the generic adapter at line 68
    never executes. *)
Definition route := (seq 5 16 ++ seq 30 4 ++ seq 136 32 ++ seq 195 5 ++ seq 34 10)%list.
Fixpoint follows (pcs : list nat) (pc : nat) (u : machine) : Prop := match pcs with
  | [] => False
  | i :: rest => i = pc /\ match nth_error code pc with
    | Some (Label (LSym _)) => follows rest (S pc) u
    | Some (Ins op suf args) => forall h, match file_step a h pc (Ins op suf args) u with
      | Some (Go j,v) => follows rest j v
      | Some (Halt (Procedure (Returned x)),v) => rest = [] /\ x = 0 /\ get_reg S64 RDX v = 9
      | _ => False end
    | _ => False end end.

Lemma trace : follows route 5 input.
Proof. vm_compute. repeat constructor. Qed.

Lemma on_route pc v : amd64_reaches a call pc v -> In pc route.
Proof.
  intros (hs & tick & Run).
  assert (Path : exists pcs, incl pcs route /\ follows pcs pc v).
  { induction Run as [pc Start|n pc u name _ (pcs & Sub & Path) Here|n pc u op suf args t j _ (pcs & Sub & Path) Here Step|
      n pc u op suf args why t j _ (pcs & Sub & Path) Here Step Back].
    - change (Some 5%nat = Some pc) in Start. injection Start as <-. exists route. split; [apply incl_refl|exact trace].
    - destruct pcs; [contradiction|]. cbn [follows] in Path. rewrite Here in Path.
      exists pcs. split; [intros i H; apply Sub; now right|exact (proj2 Path)].
    - destruct pcs; [contradiction|]. cbn [follows] in Path. rewrite Here in Path.
      specialize (proj2 Path (hs n pc)) as Next. rewrite Step in Next.
      exists pcs. split; [intros i H; apply Sub; now right|exact Next].
    - destruct why; try discriminate. destruct pcs; [contradiction|]. cbn [follows] in Path. rewrite Here in Path.
      specialize (proj2 Path (hs n pc)) as Next. rewrite Step in Next. contradiction. }
  destruct Path as ([|i pcs] & Sub & Path); [contradiction|]. apply Sub. left. exact (proj1 Path).
Qed.

Theorem returned : exists t, amd64_stops a call (Procedure (Returned 0)) t /\ get_reg S64 RDX t = 9.
Proof.
  set (hs := fun (_ _ : nat) (_ : flag) => false).
  enough (Run : forall pcs pc tick v, arrives a hs (call_label call) input tick pc v -> follows pcs pc v ->
    exists t, amd64_stops a call (Procedure (Returned 0)) t /\ get_reg S64 RDX t = 9).
  { eapply Run; [apply at_entry; reflexivity|exact trace]. }
  induction pcs as [|i pcs IH]; intros pc tick v Reach Path; [contradiction|].
  cbn [follows] in Path. destruct Path as [_ Step].
  destruct (nth_error code pc) as [[name|fixed|op suf args|dir]|] eqn:Here; try contradiction.
  - destruct name; try contradiction. eapply IH; [eapply at_label; eassumption|exact Step].
  - specialize (Step (hs tick pc)). destruct (file_step _ _ _ _ _) as [[[j|why] t]|] eqn:Go; try contradiction.
    + eapply IH; [eapply at_next; eassumption|exact Step].
    + destruct why; try contradiction. destruct why as [x| |]; try contradiction. destruct Step as [_ [-> Result]].
      exists t. split; [exists hs,tick,pc,v,op,suf,args; exact (conj Reach (conj Here Go))|exact Result].
Qed.

Lemma no_helpers pc l name v : amd64_reaches a call pc v -> nth_error code pc = Some l ->
  ((local_call code l = None /\ helper_form l = ins0 "call" [plt name]) \/
   (exists addr, file_decode code l = Some (Extra (Indirect addr)) /\
     let p := effective_address addr v in accessible S64 p v = true /\
     line_at a (word_at v p) = None /\ external_at a (word_at v p) = Some name)) ->
  ~ site input name v.
Proof.
  intros Reach Here [[Local Form]|(addr & _ & _ & _ & Target)] (_ & _ & _ & Kind).
  - assert (Only : forallb (fun i => match nth_error code i with
      | Some line => match local_call code line,helper_form line with
        | None,Ins "call" None [OPlt (LSym n)] => String.eqb n "pizlonated_inner"
        | _,_ => true end
      | None => false end) route = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in Only; [|exact (on_route _ _ Reach)].
    rewrite Here,Local,Form in Only. apply String.eqb_eq in Only. subst name.
    vm_compute in Kind. intuition discriminate.
  - cbn [a link exact_addresses external_at] in Target. destruct (_ =? _); [|discriminate]. injection Target as <-.
    vm_compute in Kind. intuition discriminate.
Qed.

Lemma admitted : ready_at_link model md call a.
Proof.
  split; [exact (outer_entry true)|]. intros pc l name v m _ _ _ Reach Here Actual _ [Site|[Listed _]].
  - contradiction (no_helpers _ _ _ _ Reach Here Actual Site).
  - unfold data_getter in Listed. rewrite Bool.andb_true_iff in Listed. destruct Listed as [_ Bad]. discriminate.
Qed.

Lemma linked_table : linked_imports model md a env table.
Proof.
  split.
  - intros n b. unfold table. destruct (name_eqb n inner) eqn:E; [|discriminate].
    apply term_eqb_eq in E. subst n. intros [= <-]. split.
    + refine (proj1 (SelectStubGetter.outside md code RefStrong inner SelectStubExample.Body.outer
        _ (CResult (TAtom "y") W) [Arg W (Tmp (TAtom "x"))] eq_refl (or_introl eq_refl)
        (or_intror (or_intror (or_introl eq_refl))) (or_introl eq_refl))).
    + repeat split; try discriminate.
      { intros (g & block & d & [E|[]] & B & I). injection E as <-.
        destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[]]. discriminate. }
      exists 135,8193. split; [reflexivity|]. split; [reflexivity|].
      apply same_entry. repeat split; discriminate.
  - intros n f b d args _ [E|[]] B I. injection E as <-.
    destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Eq|[]]. injection Eq as <- <- <-.
    exists row,135,8193. repeat split; [now left|].
    eexists. split; [vm_compute; reflexivity|]. split; [reflexivity|vm_compute; easy].
Qed.

Theorem imported_return : validated md /\ compiles_to_amd64 md code /\ honest model (runtime fallback) /\
  environment_of md (runtime fallback) env /\
  ready_at_link model md call a /\ returns_outside a call /\ SelectImport.links OpenIR.E_safe model table (runtime fallback) code a md env /\
  exists t, amd64_stops a call (Procedure (Returned 0)) t /\ get_reg S64 RDX t = 9.
Proof.
  split; [vm_compute; reflexivity|]. split; [eexists; vm_compute; easy|]. split; [apply linked|].
  split.
  { apply function_environment.
    - intros n (g & b & d & [E|[]] & B & I). injection E as <-.
      destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[]]. discriminate.
    - split; [reflexivity|]. split; [intros n p Bad; contradiction|intros; discriminate]. }
  split; [exact admitted|]. split; [reflexivity|]. split; [|exact returned].
  split; [exact linked_table|]. split; [exact implementation|]. split; [split; discriminate|].
  split.
  2: { intros n g (Found & Var & _). unfold md in Found. cbn [find_direct] in Found.
       destruct (name_eqb _ _) in Found; [injection Found as <-; discriminate|discriminate]. }
  intros (_ & _ & _ & _ & f & b & src & [E|[]] & B & I & _). injection E as <-.
  destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[]]. discriminate.
Qed.

Example outside_covered : SelectDriver.covered SelectFamilies.family md.
Proof.
  split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
    intros _ _ _ [<-|[<-|[<-|[]]]]; [intros []|intros []|intros [<-|[]]; exact I].
Qed.

(** The processor returns nine through the thunk. At every point along
    the way, each attempted access has an owner or a [[capability]]. *)
Example imported_safe :
  (exists t, amd64_stops a call (Procedure (Returned 0)) t /\ get_reg S64 RDX t = 9) /\
  forall pc v, amd64_reaches a call pc v -> recognised code pc /\ amd64_can_step a pc v /\
    exists ir, ir_reaches OpenIR.E_safe env call ir /\ forall access, amd64_attempts a pc v access ->
      owns FileCall.owned (runtime fallback) code call ir v access \/ capability_permits ir access.
Proof.
  destruct imported_return as (V & Built & Honest & Env & [Entry Sites] & Outside & Link & Returned).
  split; [exact Returned|]. intros pc v Reach.
  exact (SelectFamilies.safe OpenIR.E_safe model table md code ltac:(intro Needed; discriminate) V outside_covered Built
    _ a env call pc v Honest Env (SelectLibrary.fast_links _ _ _ _ _ _ _ _ Link
      (SelectLibrary.ordinary_links _ md _ eq_refl ltac:(SelectFamilies.closed_values)))
      (conj (or_introl eq_refl) (conj Entry Outside)) Sites Reach).
Qed.

(** Moving the caller's code puts its generic adapter at the address
    the object names. The same import table must now fail to link. *)
Definition shifted := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (8125 + Z.of_nat pc) | None => symbol_address (runtime fallback) name end)
  (call_helper (runtime fallback)) no_stops.

Definition collision_link : addresses shifted code.
Proof.
  refine (exact_addresses shifted code (fun pc => 8125 + Z.of_nat pc)
    (fun x => if (8125 <=? x) && (x <? 8327) then Some (Z.to_nat (x-8125)) else None)
    _ _ (fun _ => None) _ _).
  - intros pc Bound. change (pc < 202)%nat in Bound. change (0 <= 8125 + Z.of_nat pc < 18446744073709551616). lia.
  - intros x pc. change (List.length code) with 202%nat. destruct (_ && _) eqn:Test.
    + rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Test. split; [intros [= <-]|intros [_ <-]]; f_equal; lia.
    + rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in Test. split; [discriminate|intros [Bound <-]; lia].
  - discriminate.
  - intros name pc Here. cbn [shifted symbol_address]. now rewrite Here.
Defined.

Example local_refused : line_at collision_link 8193 = Some 68%nat /\ ~ linked_imports model md collision_link env table.
Proof.
  split; [reflexivity|]. intros [Rows _]. specialize (Rows inner row eq_refl).
  destruct Rows as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sig & entry & Fast & _ & Outside & _).
  change (Some (135,8193) = Some (sig,entry)) in Fast. injection Fast as <- <-. discriminate.
Qed.

(** The getters for getc and fgetc in glibc return one object. This
    example models their shared address and gives both names the same
    helper. It does not model the bytes that the helper reads. *)
Module Aliases.
Definition first := impl_symbol 1066 "getc".
Definition second := impl_symbol 1066 "fgetc".
Definition shared := mkLinkage (fun s => if String.eqb s first || String.eqb s second then Some 6924080 else None)
  (fun _ u => Some u) no_stops.

Definition targets : addresses shared [].
Proof.
  refine (exact_addresses shared [] Z.of_nat (fun _ => None) _ _
    (fun x => if x =? 6924080 then Some first else None) _ _).
  - cbn. lia.
  - cbn. split; [discriminate|lia].
  - intros x s. destruct (x =? 6924080) eqn:E; [|discriminate].
    apply Z.eqb_eq in E. subst x. intros [= <-]. now split.
  - discriminate.
Defined.

Import IRNotation.
Definition caller := ir_fn{ "export" "read2"(P %"stream") -> (RClass W) {
  @"start": call %"a" : W = $"getc"(P %"stream");
    call %"b" : W = $"fgetc"(P %"stream") => ret %"b"
} }.
Definition one := ir_fn{ "export" "getc"(P %"stream") -> (RClass W) { @"start": => ret #9 } }.
Definition two := ir_fn{ "export" "fgetc"(P %"stream") -> (RClass W) { @"start": => ret #9 } }.
Definition file := [IFunc caller].
Definition library := mkGenv [IFunc one; IFunc two] [] (fun _ _ => None).
Definition rows n := if name_eqb n (TAtom "getc") then Some (Binding first one library)
  else if name_eqb n (TAtom "fgetc") then Some (Binding second two library) else None.
Definition image := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  history (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) [] 2064
  (fun n => option_map (fun _ => 13570752) (rows n))
  (fun _ => False) (fun _ _ => False)
  (fun n => option_map (fun _ => (1066,6924080)) (rows n))
  (fun n => match rows n with Some _ => true | None => false end) [] empty_frame (0,0).
End Aliases.

Section SharedEntry.
Import Aliases.

Example two_names : outside_entry targets 6924080 first /\ ~ outside_entry targets 6924080 second /\
  entry_for targets 6924080 first /\ entry_for targets 6924080 second.
Proof.
  assert (One : outside_entry targets 6924080 first) by (repeat split; discriminate).
  split; [exact One|]. split; [intros [_ [Bad _]]; discriminate|]. split; [now apply same_entry|].
  split; [reflexivity|]. exists first. repeat split; discriminate.
Qed.

Lemma no_shared_copy n : ~ copies_global file n.
Proof.
  intros (f & block & d & [E|[]] & B & I). injection E as <-. destruct B as [<-|[]].
  destruct I as [Bad|[Bad|[]]]; discriminate.
Qed.

Example shared_imports : linked_imports image file targets (mkGenv file [] (fun _ _ => None)) rows.
Proof.
  split.
  - intros n b. unfold rows. destruct (name_eqb n (TAtom "getc")) eqn:E.
    + apply term_eqb_eq in E. subst n. intros [= <-]. split.
      * split; [exists caller; do 3 eexists; split; [now left|]; split; [left; reflexivity|left; reflexivity]|].
        repeat split. intros lk align items [Bad|[]]. discriminate.
      * repeat split; try discriminate. { intro Copy. now elim (no_shared_copy _ Copy). }
        exists 1066,6924080. split; [reflexivity|]. split; [reflexivity|exact (proj1 (proj2 (proj2 two_names)))].
    + destruct (name_eqb n (TAtom "fgetc")) eqn:G; [|discriminate].
      apply term_eqb_eq in G. subst n. intros [= <-]. split.
      * split; [exists caller; do 3 eexists; split; [now left|]; split; [left; reflexivity|right; left; reflexivity]|].
        repeat split. intros lk align items [Bad|[]]. discriminate.
      * repeat split; try discriminate. { intro Copy. now elim (no_shared_copy _ Copy). }
        exists 1066,6924080. split; [reflexivity|]. split; [reflexivity|exact (proj2 (proj2 (proj2 two_names)))].
  - intros n f block d args _ [E|[]] B I. injection E as <-. destruct B as [<-|[]].
    destruct I as [Eq|[Eq|[]]]; injection Eq as <- <- <-.
    + exists (Binding first one library),1066,6924080. repeat split; [now left|].
      eexists. split; [vm_compute; reflexivity|]. split; [reflexivity|vm_compute; easy].
    + exists (Binding second two library),1066,6924080. repeat split; [right; now left|].
      eexists. split; [vm_compute; reflexivity|]. split; [reflexivity|vm_compute; easy].
Qed.
End SharedEntry.

(** Six arguments stay live across four calls. The caller saves a
    pointer and an integer on the stack, then passes both to the last
    function. The intervening call must preserve the pointer's [[lower]]. *)
Module Pressure.
Import IRNotation.
Definition file := [IFunc ir_fn{ "export" "outer"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"f") -> (RClass L) {
  @"start": call %"q" : P = $"fetch"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"f");
    call %"i" : W = $"count"();
    call %"j" : W = $"measure"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"f");
    call %"r" : L = $"send"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"f", P %"q", W %"i") => ret %"r"
} }].
End Pressure.

Example spilled_results : validated Pressure.file /\ SelectDriver.covered SelectFamilies.family Pressure.file /\
  existsb (fun x => SelectFamilies.spilled x (TAtom "q") && SelectFamilies.spilled x (TAtom "i"))
    (SelectDriver.items Pressure.file) = true.
Proof.
  split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
    intros _ _ _ [<-|[]] [<-|[<-|[<-|[<-|[]]]]]; exact I.
Qed.

(** Both imports return their answer in XMM0. The first answer must
    survive the second call before the caller can add the two values. *)
Import IRNotation.
Definition mixed_results := [IFunc ir_fn{ "export" "both"() -> (RClass L) {
  @"start": call %"s" : Single = $"small"();
    call %"d" : Double = $"large"();
    %"a" : Double = (ExtF Single) %"s";
    %"b" : Double = Add %"a", %"d";
    %"r" : L = Cast %"b" => ret %"r"
} }].

Example floating_results : validated mixed_results /\ SelectDriver.covered SelectFamilies.family mixed_results.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
    intros _ _ _ [<-|[]] [<-|[<-|[<-|[<-|[<-|[]]]]]]; exact I.
Qed.

(** We check the labels before we expose the assembly list. This keeps
    the proof checker from comparing two copies of every emitted line. *)
Lemma build_ok program : match force_pieces (module_code_allocated program) with
  | Some os => Amd64Labels.unique_labels (output_lines os) | None => false end = true ->
  exists lines, compiles_to_amd64 program lines.
Proof.
  destruct (force_pieces _) as [os|] eqn:Code; [|discriminate].
  intro Unique. exists (output_lines os),os. auto.
Qed.

(** The caller takes the address of the same function it calls by name.
    The pointer must survive the call even though the caller discards
    the integer result. *)
Definition address_file := [IFunc ir_fn{ "export" "address"(W %"x") -> (RClass P) {
  @"start": %"p":P = Copy $"inner";
    call %"y" : W = $"inner"(W %"x") => ret %"p"
} }].

Definition address_env := mkGenv address_file [(inner,mkPtr 4096 (Fn inner))] (fun _ _ => None).

Example copied_and_called : copies_global address_file inner /\ outside_name address_file inner.
Proof.
  split.
  - do 3 eexists. split; [now left|]. split; [now left|now left].
  - split; [do 4 eexists; split; [now left|]; split; [now left|right; now left]|].
    repeat split. intros lk al items [Bad|[]]. discriminate.
Qed.

(** The linker places the header at 4080. The pointer in the IR must
    address the first word after that header, just as the [[getter]] does. *)
Example copied_address : exists base, function_lower model inner = Some base /\
  symbol_address (runtime fallback) (function_object_symbol (name_text inner)) = Some (base - 16) /\
  lookup inner (ge_globals address_env) = Some (mkPtr base (Fn inner)) /\
  SelectLibrary.linked_imports model address_file a address_env table.
Proof.
  destruct (initial_import _ _ _ (proj1 ready_outer) inner (proj1 (proj1 linked_table inner row eq_refl))) as [_ [base Lower]].
  exists base. split; [exact Lower|]. split; [exact (proj1 (linked_functions _ _ (linked fallback) _ _ Lower))|].
  destruct (pin _ _ Lower) as [_ ->]. split; [reflexivity|]. apply SelectLibrary.fast_table. split.
  - intros n b Row. destruct (proj1 linked_table _ _ Row) as (_ & _ & _ & _ & Rest).
    unfold table in Row. destruct (name_eqb n inner) eqn:E; [|discriminate]. apply term_eqb_eq in E. subst n.
    split; [exact (proj2 copied_and_called)|]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact Rest].
    intros _ base Lower'. destruct (pin _ _ Lower') as [_ ->]. reflexivity.
  - intros n f b d args _ [E|[]] B I. injection E as <-. destruct B as [<-|[]].
    destruct I as [Bad|[Eq|[]]]; [discriminate|]. injection Eq as <- <- <-.
    exists row,135,8193. repeat split; [now left|].
    eexists. split; [vm_compute; reflexivity|]. split; [reflexivity|vm_compute; easy].
Qed.

Example missing_address : let missing := mkGenv address_file [] (fun _ _ => None) in
  external_target missing inner = true /\ ~ SelectLibrary.linked_imports model address_file a missing table.
Proof.
  split; [reflexivity|]. intros [Rows _]. destruct (Rows inner row eq_refl) as (_ & _ & _ & Copy & _).
  discriminate (Copy (proj1 copied_and_called) 4096 eq_refl).
Qed.

Example address_safe : validated address_file /\ exists lines, compiles_to_amd64 address_file lines /\
  forall w imports, memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (SelectLibrary.links OpenIR.E_safe w imports) (SelectFamilies.sites w) address_file lines /\
  preserves_outcomes OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w)
    (FileCall.result (SelectRuntime.function_lower w)) (SelectLibrary.links OpenIR.E_safe w imports)
    (SelectFamilies.sites w) address_file lines.
Proof.
  assert (V : validated address_file) by (vm_compute; reflexivity).
  assert (Covered : SelectDriver.covered SelectFamilies.family address_file).
  { split; [intros g [E|[]]; injection E as <-; reflexivity|].
    split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
    intros _ _ _ [<-|[]] [<-|[<-|[]]]; exact I. }
  split; [exact V|]. destruct (build_ok address_file ltac:(vm_compute; reflexivity)) as [lines Built].
  exists lines. split; [exact Built|]. intros w imports. split.
  - exact (SelectFamilies.safe OpenIR.E_safe w imports address_file lines ltac:(intro Needed; discriminate) V Covered Built).
  - exact (SelectFamilies.outcomes OpenIR.E_safe w imports address_file lines ltac:(intro Needed; discriminate) V Covered Built).
Qed.

(** Both ends of the small-copy range use ordinary outside calls.
    The second call takes the pointer that the first call returns. *)
Definition copies := [IFunc ir_fn{ "export" "both"(P %"dest", P %"src") -> (RClass P) {
  @"start": call %"x" : P = $"memcpy"(P %"dest", P %"src", L #1);
    call %"r" : P = $"memmove"(P %"src", P %"x", L #16) => ret %"r"
} }].

Example copies_safe : validated copies /\ exists lines, compiles_to_amd64 copies lines /\
  forall w imports, memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (SelectLibrary.links OpenIR.E_safe w imports) (SelectFamilies.sites w) copies lines.
Proof.
  assert (V : validated copies) by (vm_compute; reflexivity).
  assert (Covered : SelectDriver.covered SelectFamilies.family copies).
  { split.
    - intros g [E|[]]. injection E as <-. reflexivity.
    - split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
      intros _ _ _ [<-|[]] [<-|[<-|[]]]; exact I. }
  split; [exact V|].
  destruct (build_ok copies ltac:(vm_compute; reflexivity)) as [lines Built].
  exists lines. split; [exact Built|]. intros w imports. exact (SelectFamilies.safe OpenIR.E_safe w imports copies lines ltac:(intro Needed; discriminate) V Covered Built).
Qed.

(** The pointer takes two integer registers. Both register banks fill up,
    so the caller and the thunk must agree on the order of the stack arguments. *)
Definition mixed_arguments := [IFunc ir_fn{ "export" "both"(P %"p", Double %"d", Single %"s", L %"i") -> (RClass L) {
  @"start": call %"r" : L = $"many"(L #1, Single %"s", P %"p", Double %"d", W %"i",
    Double %"d", L #3, Single %"s", Double %"d", Single %"s", Double %"d", Single %"s", Single %"s", Double %"d") => ret %"r"
} }].

Example mixed_arguments_safe : validated mixed_arguments /\ exists lines, compiles_to_amd64 mixed_arguments lines /\
  forall w imports, memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (SelectLibrary.links OpenIR.E_safe w imports) (SelectFamilies.sites w) mixed_arguments lines.
Proof.
  assert (V : validated mixed_arguments) by (vm_compute; reflexivity).
  assert (Covered : SelectDriver.covered SelectFamilies.family mixed_arguments).
  { split.
    - intros g [E|[]]. injection E as <-. reflexivity.
    - split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
      intros _ _ _ [<-|[]] [<-|[]]; exact I. }
  split; [exact V|].
  destruct (build_ok mixed_arguments ltac:(vm_compute; reflexivity)) as [lines Built].
  exists lines. split; [exact Built|]. intros w imports. exact (SelectFamilies.safe OpenIR.E_safe w imports mixed_arguments lines ltac:(intro Needed; discriminate) V Covered Built).
Qed.
