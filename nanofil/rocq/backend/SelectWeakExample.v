(** A file defines a weak function, two weak data objects and two
    aliases. We run the reader that takes the function's address.
    Its call goes through the procedure linkage table and lands in
    the same file, where the [[getter]] returns the function object. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64File Amd64Compiled Amd64AuditCompiler Gimso SelectRuntime Amd64Machine Amd64Word
  Amd64Memory Amd64Procedure SelectRep SelectTerms SelectWeak Amd64AuditDecode Amd64AuditInterface
  Amd64AuditWorld Amd64AuditTransfer Amd64AuditRegisters Amd64Checks Amd64Poll Amd64Published
  Amd64NativeHeap SelectFootprint PlainHandles SelectDriver.
From Backend Require Import SelectFamilies.
From Backend Require SelectImport SelectCrossRun SelectGetterExample.
From Backend Require SelectLibrary SelectGetterForm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A preempted symbol cannot have an address table for the given
    placement. Moving the line itself would describe a different link. *)
Lemma preempted rt code sym pc (placed : nat -> Z) :
  label_pc code sym = Some pc -> symbol_address rt sym <> Some (placed pc) ->
  ~ exists a : addresses rt code, address_of a = placed.
Proof. intros Label Other [a <-]. apply Other. exact (linked rt code a sym pc Label). Qed.

Module Body.
Import IRNotation.
Definition weak_fn := ir_fn{ "weak" "f"(W %"x") -> (RClass W) { @"start": => ret %"x" } }.
Definition reader := ir_fn{ "export" "read"() -> (RClass P) { @"start": %"p":P = Copy $"f" => ret %"p" } }.
Definition data := ir_fn{ "export" "data"() -> (RClass P) { @"start": %"p":P = Copy $"d" => ret %"p" } }.
Definition readonly := ir_fn{ "export" "readonly"() -> (RClass P) { @"start": %"p":P = Copy $"ro" => ret %"p" } }.
Definition alias_fn := ir_fn{ "export" "alias_fn"() -> (RClass P) { @"start": %"p":P = Copy $"af" => ret %"p" } }.
Definition alias_data := ir_fn{ "export" "alias_data"() -> (RClass P) { @"start": %"p":P = Copy $"ad" => ret %"p" } }.
End Body.
Definition md := [IFunc Body.reader; IFunc Body.weak_fn;
  IFunc Body.data; IFunc Body.readonly; IFunc Body.alias_fn; IFunc Body.alias_data;
  IData (TAtom "d") LWeak 8 [Zero 8]; IData (TAtom "ro") (LRo (TAtom "weak")) 8 [Zero 8];
  IAlias (TAtom "af") (TAtom "weak") (TAtom "f"); IAlias (TAtom "ad") (TAtom "weak") (TAtom "d")].
Definition code := Eval vm_compute in match force_pieces (module_code_allocated md) with
  | Some out => output_lines out | None => [] end.
Example built : validated md /\ compiles_to_amd64 md code.
Proof. split; [vm_compute; reflexivity|eexists; vm_compute; easy]. Qed.

Definition addr pc := 4096 + 64 * Z.of_nat pc.
Definition index_of x := Z.to_nat ((x-4096)/64).
Definition rt := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (addr pc) | None => sample_symbol [] name end) (fun _ _ => None) (fun _ _ => None).
Definition a : addresses rt code.
Proof.
  refine (exact_addresses rt code addr (fun x => if (Nat.ltb (index_of x) (List.length code) &&
    (addr (index_of x) =? x)) then Some (index_of x) else None) _ _ (fun _ => None) _ _).
  - intros pc Bound. change (pc < 787)%nat in Bound. change (0 <= addr pc < 18446744073709551616). unfold addr. lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. assert (Inv : index_of (addr pc) = pc).
      { unfold index_of,addr. replace (4096+64*Z.of_nat pc-4096) with (Z.of_nat pc*64) by lia.
        now rewrite Z.div_mul,Nat2Z.id by lia. }
      rewrite Inv,Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - intros; discriminate.
  - intros name pc At. cbn [rt symbol_address]. now rewrite At.
Defined.

Definition target := TAtom "f".
Definition base := addr 175 + 16.
Definition fnptr := mkPtr base (Fn target).
Definition global pc flag := mkPtr (addr pc+16) (object_cap (global_id (addr pc+16)) flag).
Definition env := mkGenv md [(target,fnptr);(TAtom "af",fnptr);(TAtom "d",global 696 false);
  (TAtom "ad",global 696 false);(TAtom "ro",global 735 true)] (fun _ _ => None).
Definition caches n := if name_eqb n (TAtom "d") then Some (Cache (addr 703) (addr 696+16),false)
  else if name_eqb n (TAtom "ro") then Some (Cache (addr 742) (addr 735+16),true) else None.
Definition origins (n : string) pc := [(Some (n,"c"),addr pc,addr (pc-11));
  (Some (n,"n"),addr (pc+15),addr (pc+4))].
Definition records := (origins "read" 101 ++ origins "f" 198 ++ origins "data" 317 ++ origins "readonly" 436 ++
  origins "alias_fn" 555 ++ origins "alias_data" 674)%list.

(** Before the reader runs, the loader writes the function's two
    entry addresses and signature into memory. It also tells the
    collector where each reader keeps its one pointer. The function
    that returns an integer needs no such slot. *)
Definition image := fold_right (fun pair mem => write_at S64 mem (fst pair) (snd pair))
  (fun x => match x with 9872 | 10832 | 23696 | 24656 | 31312 | 32272 | 38928 | 39888 | 46544 | 47504 => 1
                        | _ => bytes ArenaEntry.s x end)
  ([(base-16,base);(base-8,base+131*2^48);(base,addr 124);(base+8,addr 149);(base+16,135)] ++
   map (fun row => (snd (fst row),snd row)) records)%list.
Definition s := mkMachine (regs ArenaEntry.s) (fun _ => false) image (fun _ => true).
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) Body.reader) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition request := mkFunctionCall (symbol spec) Body.reader [] ArenaEntry.m s.
Definition fixed x := 32 <= x < 36 \/ base-16 <= x < base+24.
Definition history v m := m_regions m = [] /\ forall x, fixed x -> bytes v x = image x /\ mapped v x = true.
Definition model := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  history (fun _ _ => released) (fun _ => (0,0)) caches records 2064
  (fun n => if name_eqb n target then Some base else None) (fun _ => False) (fun _ _ => False)
  (fun n => if name_eqb n target then Some (135,addr 124) else None) (fun _ => false) [] empty_frame (0,0).

Lemma pin n b : function_lower model n = Some b -> n = target /\ b = base.
Proof.
  cbn [model function_lower]. destruct (name_eqb n target) eqn:E; [|discriminate].
  apply term_eqb_eq in E. intro Eq. now injection Eq as <-.
Qed.

Local Ltac cache_rows n := unfold caches; destruct (name_eqb n (TAtom "d")) eqn:D;
  [apply term_eqb_eq in D; subst n|destruct (name_eqb n (TAtom "ro")) eqn:R; [apply term_eqb_eq in R; subst n|discriminate]];
  intros [= <- <-].

Lemma pinned v m x : history v m -> base-16 <= x <= base+16 ->
  accessible S64 x v = true /\ word_at v x = read_at S64 image x.
Proof.
  intros [_ Keep] Range. split; [apply all_mapped_spec|apply read_at_agree];
    intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia.
Qed.

Lemma linked_image : honest model rt.
Proof.
  constructor; try (unfold contract; intros; contradiction); try (intros; contradiction);
    try (intros ? ? _; reflexivity);
    try (try unfold contract; try unfold atomic_update; intros; match goal with H : checked_input _ _ _ |- _ => apply checked_valid in H; contradiction end).
  - intros n g flag. cbn [model data_cache]. cache_rows n; vm_compute; easy.
  - intros n which o info Member. repeat (destruct Member as [E|Member]; [injection E as A B C D; subst; now split|]). contradiction.
  - reflexivity.
  - intros n b Row. destruct (pin _ _ Row) as [-> ->]. split; [reflexivity|]. intros v m Keep.
    destruct (pinned _ _ (base-16) Keep ltac:(lia)) as [M1 W1]. destruct (pinned _ _ (base-8) Keep ltac:(lia)) as [M2 W2].
    split; [vm_compute; easy|]. split; [reflexivity|]. exact (conj M1 (conj W1 (conj M2 W2))).
  - intros n sig entry Row. cbn [fast_object model] in Row. destruct (name_eqb n target) eqn:E; [|discriminate].
    apply term_eqb_eq in E. subst n. injection Row as <- <-. exists base,(addr 149). split; [reflexivity|].
    split; [reflexivity|]. split; [vm_compute; easy|]. intros v m Keep.
    destruct (pinned _ _ base Keep ltac:(lia)) as [M1 W1]. destruct (pinned _ _ (base+16) Keep ltac:(lia)) as [M2 W2].
    exact (conj M1 (conj W1 (conj M2 (conj W2 (pinned _ _ (base+8) Keep ltac:(lia)))))).
  - intros; discriminate.
  - intros v m [_ Keep]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros i I. change (0 <= i < 4) in I. apply Keep. unfold fixed. lia.
Qed.

(** The reader enters with no arguments and no live objects. The
    function object belongs to the loader, so its header and entry
    addresses remain readable even with an empty heap. *)
Local Ltac functions Member :=
  repeat (destruct Member as [E|Member]; [first [discriminate|injection E as <-]|]); try contradiction.

Lemma copied n : copies_global md n -> In n [target;TAtom "d";TAtom "ro";TAtom "af";TAtom "ad"].
Proof.
  intros (f & b & d & Member & Block & Inst). functions Member;
    destruct Block as [<-|[]]; try contradiction; destruct Inst as [Eq|[]]; injection Eq as <- <-; simpl; tauto.
Qed.

Lemma no_local n : ~ local_value md n.
Proof.
  intros [Copy [Kind _]]. pose proof (copied n Copy) as Cases. clear Copy.
  destruct Cases as [E|[E|[E|[E|[E|[]]]]]].
  all: subst n.
  all: vm_compute in Kind.
  all: discriminate Kind.
Qed.
Lemma no_value n : ~ value_only_import md n.
Proof.
  intros (Copy & _ & Direct & Alias & Data & _). destruct (copied _ Copy) as [<-|[<-|[<-|[<-|[<-|[]]]]]]; vm_compute in Direct,Alias,Data; discriminate.
Qed.
Lemma no_call n : ~ outside_name md n.
Proof.
  intros ((f & b & d & args & Member & Block & Inst) & _). functions Member;
    destruct Block as [<-|[]]; try contradiction; destruct Inst as [Bad|[]]; discriminate.
Qed.

Lemma environment : environment_of md rt env.
Proof.
  constructor.
  - split; [reflexivity|]. split; [|intros; discriminate].
    intros n p [E|[E|[E|[E|[E|[]]]]]]; injection E as <- <-; vm_compute; easy.
  - intros n lk align items link flags header Member. repeat (destruct Member as [E|Member];
      [first [discriminate|injection E as <- <- <- <-]|]); try contradiction;
      intros [= <- <-] Header; vm_compute in Header; injection Header as <-; vm_compute; reflexivity.
  - intros n h H. contradiction (no_local _ H).
  - intros n b flag H. contradiction (no_value _ H).
Qed.

Lemma values : weak_links model md env.
Proof.
  split; [|split].
  - intros n _ Copy g Find. destruct (copied _ Copy) as [E|[E|[E|[E|[E|[]]]]]]; subst n;
      vm_compute in Find; try discriminate Find. exists base. split; reflexivity.
  - intros n x Alias Copy _. destruct (copied _ Copy) as [E|[E|[E|[E|[E|[]]]]]]; subst n;
      vm_compute in Alias; try discriminate Alias.
    + injection Alias as <-. split; [intros g Find; exists base; split|]; reflexivity.
    + injection Alias as <-. split; [intros g Find; discriminate Find|reflexivity].
  - intros n b Value. contradiction (no_value n).
Qed.

Lemma linked_table : SelectLibrary.links OpenIR.E_safe model (fun _ => None) rt code a md env.
Proof.
  apply SelectLibrary.fast_links; [|exact values]. apply SelectImport.no_imports. split; [exact no_call|].
  split; [reflexivity|]. split.
  - intros (_ & _ & _ & _ & f & b & src & Member & Block & Inst & _). functions Member;
      destruct Block as [<-|[]]; try contradiction; destruct Inst as [Bad|[]]; discriminate.
  - intros n g (_ & _ & f & b & d & args & Member & Block & Inst). functions Member;
      destruct Block as [<-|[]]; try contradiction; destruct Inst as [Bad|[]]; discriminate.
Qed.

Lemma origins_ready : origin_tables model md s.
Proof.
  split.
  - intros f Member which Kind. functions Member; destruct Kind as [<-|[<-|[]]].
    all: eexists; eexists; split; [repeat first [left; reflexivity|right]|];
      intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; vm_compute; easy.
  - split.
    + intros o info (key & Member). repeat (destruct Member as [E|Member]; [injection E as A B C; subst; vm_compute; easy|]). contradiction.
    + intros x Meta. split; [reflexivity|]. change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)).
      destruct Meta as [Free|[(o & info & (key & Member) & Range)|[(n & b & Found & Range)|(? & BadOpaque & _)]]]; try contradiction.
      * change (2064-16 <= x < 2064) in Free. lia.
      * repeat (destruct Member as [E|Member]; [injection E as A B C; subst; unfold addr in Range; lia|]). contradiction.
      * destruct (pin _ _ Found) as [_ ->]. unfold function_bytes,base,addr in Range. lia.
Qed.

Lemma ready_reader : SelectRuntime.ready model md request.
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i Member Found. functions Member; vm_compute in Found; injection Found as <-; vm_compute; easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World s ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i Bad; contradiction|exact I]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [apply empty_callers; reflexivity|].
      split; [intros n; exact I|]. split.
      { intros n g flag. cbn [model data_cache]. cache_rows n.
        all: split; [reflexivity|]; split; [reflexivity|]; intros Bad; contradiction Bad; vm_compute; reflexivity. }
      split; [exact origins_ready|]. split; [apply empty_shadows|].
      split; [intros x Meta b obj Bad; contradiction|apply empty_registration].
  - split; [reflexivity|intros; now split].
  - intros n b x Row Range. destruct (pin _ _ Row) as [_ ->].
    change (~ (98304 <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). unfold function_bytes,base,addr in Range. lia.
  - exact (initial_bytes _ _ _ arena_ready).
  - exact (initial_regions _ _ _ arena_ready).
  - reflexivity.
  - split.
    + intros n lk al items link flags Member. repeat (destruct Member as [E|Member];
        [first [discriminate|injection E as <- <- <- <-]|]); try contradiction; intros [= <- <-]; eexists; now split.
    + intros n g flag. cbn [model data_cache]. cache_rows n; intros x Range;
        change (~ (98304 <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768) /\
          ~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)); cbn [address] in Range; unfold addr in Range; lia.
  - intros n H. contradiction (no_local _ H).
  - intros n g sig [H _]. contradiction (no_local _ H).
  - intros n H. contradiction (no_call _ H).
  - intros n H. contradiction (no_value _ H).
  - intros v t m [Region Keep] Change. split; [|reflexivity]. split; [exact Region|].
    intros x Fix. destruct (Change x) as [B M].
    + change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)). unfold fixed,base,addr in Fix. lia.
    + rewrite B,M. exact (Keep x Fix).
  - intros v t m K ro arr b obj x z value [Region _] _ _ Found. rewrite Region in Found. discriminate.
  - intros v t m K ro arr b obj x p lw [Region _] _ _ _ Found. rewrite Region in Found. discriminate.
  - apply flat_locals; [reflexivity|]. intros g Member. cbn [md In] in Member.
    repeat destruct Member as [E|Member]; try discriminate; try (injection E as <-; reflexivity). contradiction.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.

Lemma selected : covered family md.
Proof.
  split.
  - intros g Member. repeat (destruct Member as [E|Member]; [first [discriminate|injection E as <-; vm_compute; reflexivity]|]); contradiction.
  - split; [|vm_compute; reflexivity]. intros g p r bs b i Member.
    repeat (destruct Member as [E|Member]; [first [discriminate|injection E as <-]|]); try contradiction;
      intros _ _ _ [<-|[]] Inst; try contradiction; destruct Inst as [<-|[]]; exact I.
Qed.

(** The reader needs no help from the runtime. To check this, we
    follow its only call into the getter at line 144 and back to
    the reader at line 23. *)
Definition path := (seq 5 29 ++ seq 144 3)%list.
Lemma services : sites_for model md request a.
Proof.
  intros pc l name v m _ _ Outside Reach Here Actual.
  assert (Follows : SelectGetterExample.follows a (fun i => In i path) 33 146 0 32 5 s).
  { vm_compute. repeat first [split|intro|left; reflexivity|right|reflexivity]. }
  pose proof (SelectGetterExample.getter_only a (fun i => In i path) 33 146 request 32 pc v eq_refl eq_refl eq_refl
      Follows Outside Reach) as Bound.
  destruct Actual as [[Local Form]|(p & _ & _ & _ & Bad)]; [|discriminate].
  assert (Only : forallb (fun i => match nth_error code i with
      | Some line => match local_call code line,helper_form line with
        | None,Ins "call" None [OPlt (LSym _)] => false
        | _,_ => true end
      | None => false end) path = true) by (vm_compute; reflexivity).
  apply forallb_forall with (x:=pc) in Only; [|exact Bound]. rewrite Here,Local,Form in Only. discriminate.
Qed.

Lemma returns_pair : exists u v t, amd64_reaches a request 144 u /\ amd64_reaches a request 23 v /\
  reg64_at v RAX = base /\ reg64_at v RDX = base /\ amd64_stops a request (Procedure (Returned 0)) t /\
  reg64_at t RDX = base /\ reg64_at t RCX = base.
Proof.
  assert (Trace : match SelectCrossRun.execute a 18 5 s with
    | Some (Go j,u) => j = 144%nat /\ match SelectCrossRun.execute a 3 j u with
      | Some (Go k,v) => k = 23%nat /\ reg64_at v RAX = base /\ reg64_at v RDX = base /\
        match SelectCrossRun.execute a 11 k v with
        | Some (Halt (Procedure (Returned x)),t) => x = 0 /\ reg64_at t RDX = base /\ reg64_at t RCX = base
        | _ => False end
      | _ => False end
    | _ => False end) by (vm_compute; easy).
  destruct (SelectCrossRun.execute a 18 5 s) as [[[j|why] u]|] eqn:First; try contradiction. destruct Trace as [-> Trace].
  destruct (SelectCrossRun.execute a 3 144 u) as [[[k|why] v]|] eqn:Second; try contradiction. destruct Trace as [-> [AX [DX Trace]]].
  destruct (SelectCrossRun.execute a 11 23 v) as [[[j|why] t]|] eqn:Third; try contradiction.
  destruct why; try contradiction. destruct why as [x| |]; try contradiction. destruct Trace as [-> Result].
  assert (Start : arrives a SelectCrossRun.quiet (call_label request) s 0 5 s) by (apply at_entry; reflexivity).
  destruct (SelectCrossRun.executed a request _ _ _ 0 _ _ Start First) as [i Entry].
  destruct (SelectCrossRun.executed a request _ _ _ _ _ _ Entry Second) as [k Resume].
  exists u,v,t. split; [now exists SelectCrossRun.quiet,i|]. split; [now exists SelectCrossRun.quiet,k|].
  exact (conj AX (conj DX (conj (SelectCrossRun.executed a request _ _ _ _ _ _ Resume Third) Result))).
Qed.

Theorem weak_safe pc v : amd64_reaches a request pc v -> recognised code pc /\ amd64_can_step a pc v /\
  exists ir, ir_reaches OpenIR.E_safe env request ir /\ forall access, amd64_attempts a pc v access ->
    owns FileCall.owned rt code request ir v access \/ capability_permits ir access.
Proof.
  exact (SelectFamilies.safe OpenIR.E_safe model (fun _ => None) md code ltac:(intro Needed; discriminate) (proj1 built) selected (proj2 built)
    rt a env request pc v linked_image environment linked_table
    (conj (or_introl eq_refl) (conj ready_reader (eq_refl : returns_outside a request))) services).
Qed.

(** The address in the IR points just past the two header words.
    The processor finds the fast entry there and the generic entry
    in the next word. Neither entry comes from an imported function. *)
Example reader_image : honest model rt /\ environment_of md rt env /\
  SelectLibrary.links OpenIR.E_safe model (fun _ => None) rt code a md env /\
  SelectRuntime.ready model md request /\ returns_outside a request /\ sites_for model md request a /\
  represents_memory model s ArenaEntry.m /\ imported model target = false /\
  lookup target (ge_globals env) = Some (mkPtr base (Fn target)) /\
  label_pc code "pizlonatedFO_f" = Some 175%nat /\ base = address_of a 175 + 16 /\
  word_at s (base-16) = base /\ word_at s (base-8) = base + 131*2^48 /\
  label_pc code "pizlonatedFIP135_f" = Some 124%nat /\ word_at s base = address_of a 124 /\
  label_pc code ".Lf..generic" = Some 149%nat /\ word_at s (base+8) = address_of a 149 /\
  word_at s (base+16) = 135.
Proof.
  split; [exact linked_image|]. split; [exact environment|]. split; [exact linked_table|].
  split; [exact ready_reader|]. split; [reflexivity|]. split; [exact services|].
  split; [split; [reflexivity|intros; now split]|]. vm_compute; easy.
Qed.

(** Omitting the function or giving it another address breaks the
    first clause. Giving the alias a separate address breaks the second. *)
Lemma wrong_value ge : lookup target (ge_globals ge) <> Some fnptr -> ~ weak_links model md ge.
Proof.
  intros Bad [Direct _]. apply Bad.
  assert (Copy : copies_global md target).
  { exists Body.reader. do 2 eexists. split; [now left|]. split; [left; reflexivity|left; reflexivity]. }
  destruct (Direct target eq_refl Copy Body.weak_fn eq_refl) as (b & Row & Value).
  destruct (pin _ _ Row) as [_ ->]. exact Value.
Qed.

Definition changed xs := mkGenv md xs (fun _ _ => None).
Example missing_or_replaced : ~ weak_links model md (changed []) /\
  ~ weak_links model md (changed [(target,mkPtr 99999 (Fn target))]).
Proof. split; apply wrong_value; vm_compute; discriminate. Qed.

Example separate_alias : ~ weak_links model md
  (changed [(target,fnptr);(TAtom "af",mkPtr 99999 (Fn target))]).
Proof.
  intros [_ [Alias _]]. assert (Copy : copies_global md (TAtom "af")).
  { exists Body.alias_fn. do 2 eexists. split; [do 4 right; now left|]. split; [left; reflexivity|left; reflexivity]. }
  assert (Ord : ordinary_target md target) by (split; [reflexivity|left; now exists Body.weak_fn]).
  pose proof (proj2 (Alias (TAtom "af") target eq_refl Copy Ord)) as Same. vm_compute in Same. discriminate.
Qed.

Definition alias_file rest := IFunc Body.alias_data :: IAlias (TAtom "ad") (TAtom "weak") (TAtom "d") :: rest.
Example refused_targets : forallb (fun rest => negb (weak_ok (alias_file rest) (TAtom "ad")))
  [[]; [IAlias (TAtom "d") (TAtom "weak") target; IFunc Body.weak_fn];
   [IData (TAtom "d") (LTls (TAtom "export")) 8 [Zero 8]];
   [IData (TAtom "d") LExternWeak 8 []]] = true.
Proof. vm_compute; reflexivity. Qed.

(** A direct call to a weak definition still falls outside these
    getter rules. Such a call alone makes no demand on the value table. *)
Module Neighbours.
Import IRNotation.
Definition caller := ir_fn{ "export" "outer"(W %"x") -> (RClass W) {
  @"start": call %"y":W = $"f"(W %"x") => ret %"y" } }.
Definition different := ir_fn{ "weak" "f"(L %"x") -> (RClass L) { @"start": => ret %"x" } }.
Definition variable := ir_fn{ "weak" "f"(W %"x") -> (RClass W) {
  @"start": %"cursor":P = VaArgs #16 => ret %"x" } }.
End Neighbours.
Example refused_calls w ge : forall f, In f [Body.weak_fn;Neighbours.different;Neighbours.variable] ->
  let file := [IFunc Neighbours.caller;IFunc f] in
  weak_links w file ge /\ all_in_family family file = false.
Proof.
  intros f [<-|[<-|[<-|[]]]] file.
  all: split; [apply SelectLibrary.ordinary_links; [reflexivity|closed_values]|vm_compute; reflexivity].
Qed.
