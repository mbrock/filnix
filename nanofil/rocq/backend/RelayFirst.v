(** A function pointer sends a 64-bit integer to a variadic function
    whose first parameter takes 32 bits. The adapter binds seven to
    the parameter and preserves the original word for the variadic [[snapshot]].
    The first call leaves a stack map that the next call must preserve. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks Gimso Amd64NativeHeap
  Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectFootprint SelectRuntime SelectTerms
  SelectContext SelectMap SelectFramedSafety SelectCrossMap SelectImport SelectCrossEdge FunctionImage.
From Backend Require SelectFreeLink ImageViews PlainHandles.
From Backend Require Import SelectRebind SelectRetained SelectMapStack SelectMapOrigin SelectStack SelectFramed OpenIR Amd64Survives Amd64StaticUsesLines.
From Backend Require SelectInv LinkedIR SelectCrossCut.
Import ListNotations SelectContext SelectCrossMap.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectIndirectLink FileCuts.
From Backend Require ImageOrigin SelectGenericSend Receipt History.
From Backend Require Import GenericMiss ImageExtended.
From Backend Require BufferedOrigin.
From Backend Require BufferBody BufferEntry.
From Backend Require MachineReplay FastPair ImageFold BufferedEvent SelectVariadicStep.
From Backend Require Import SelectHeap LocatedMemory.
From Nanofil Require IRNotation.

Module Pair.
Import IRNotation.
Definition send := FastPair.send.
Definition narrow := ir_fn{ "export" "narrow"(W %"x") -> RVoid {
  @"entry": %"cursor" : P = VaArgs #8; call void $"sink"() => ret void
} }.
Definition sink := ir_fn{ "export" "sink"() -> RVoid { @"entry": => unreachable } }.
Definition src := [IFunc send; IFunc sink].
Definition dst := [IFunc narrow].
Definition a := Eval vm_compute in MachineReplay.listing src.
Definition b := Eval vm_compute in MachineReplay.listing dst.
Definition site := mkCallSite (TAtom "entry") (CResult (TAtom "r") L) (fn_name narrow)
  [Arg L (Tmp (TAtom "x"))] [] (JRet (Tmp (TAtom "r"))).
Definition impl := impl_symbol 0 "narrow".
Definition helper (n:string) v := if String.eqb n "filc_promote_args_to_heap" then
  Some (set_reg S64 RAX 81920 (set_reg S64 RDX 81920
    (set_bytes (write_at S64 (write_at S8 (write_at S64 (bytes v) 81904 81936) 81918 2) 81920 (word_at v 256)) v))) else None.
Definition runtime ls off := mkLinkage (fun n => match label_pc ls n with Some i => Some (off + Z.of_nat i)
  | None => if String.eqb n (function_object_symbol "narrow") then Some 4080 else None end)
  helper (fun _ _ => None).
Definition layout (ls : list line) off (ok : 0 <= off /\ off + Z.of_nat (List.length ls) < size_modulus S64) :
  addresses (runtime ls off) ls.
Proof.
  refine (exact_addresses _ ls (fun i => off + Z.of_nat i)
    (fun x => if (off <=? x) && (x <? off + Z.of_nat (List.length ls)) then Some (Z.to_nat (x-off)) else None)
    _ _ (fun _ => None) _ _).
  - intros i I. lia.
  - intros x i. destruct (_ && _) eqn:E.
    + rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E. split; [intros [= <-]; lia|intros [I J]; f_equal; lia].
    + rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in E. split; [discriminate|lia].
  - discriminate.
  - intros n i H. cbn [runtime symbol_address]. now rewrite H.
Defined.
Definition ga := mkGenv src [(fn_name narrow,mkPtr 4096 (Fn (fn_name narrow)))] (fun _ _ => None).
Definition gb := mkGenv dst [(fn_name sink,mkPtr 4192 (Fn (fn_name sink)))] (fun _ _ => None).
Definition bind := Binding impl narrow gb.
Definition out := Binding (impl_symbol 1 "sink") sink ga.
Definition row n := if name_eqb n (fn_name narrow) then Some bind else if name_eqb n (fn_name sink) then Some out else None.
Definition link : LinkedIR.links := fun _ n => option_map (fun r => (environment r,callee r)) (row n).
Definition A := File src a _ (layout a 16384 ltac:(vm_compute; split; discriminate || reflexivity)) ga (fun _ => None).
Definition B := File dst b _ (layout b 8192 ltac:(vm_compute; split; discriminate || reflexivity)) gb row.
Definition i : Fin.t 2 := Fin.F1.
Definition j : Fin.t 2 := Fin.FS Fin.F1.
Definition files (z : Fin.t 2) := if Fin.eq_dec z i then A else B.
Definition locate x := match line_at (addr A) x with Some p => Some (i,p) | None =>
  option_map (fun q => (j,q)) (line_at (addr B) x) end.
Definition no_reloc (_:Fin.t 2) (n:string) : option Z := if String.eqb n "pizlonatedFI1_sink" then Some 16566 else None.
Definition wide := 4294967303.
Definition data x := match x with
  | 4081 | 4089 => 16 | 4094 => 131 | 4096 | 4104 => 60 | 4097 | 4105 => 32
  | 8303 => 5 | 8304 => 32 | 8322 => 8 | 8337 => 9 | 2064 | 2320 => 2 | 1808 => 0
  | 16544 => 4 | 16559 => 5 | 16651 => 6 | 16666 => 7 | 1040 | 1296 => 1 | _ => bytes ArenaEntry.s x end.
Definition input := set_reg S64 R8 wide (set_reg S64 RDX 4096 (set_reg S64 RCX 4096 (set_bytes data ArenaEntry.s))).
Definition entryname := impl_symbol 2529 "send".
Definition first := mkFunctionCall entryname send [WPtr (mkPtr 4096 (Fn (fn_name narrow)));WInt wide] SelectFreeLink.empty input.
Definition run n := MachineReplay.replay files locate no_reloc n [] i 5 input.
Definition calls := run 96.
Definition u := match calls with Some ([_;into _ _ v _ _],_,_,_) => v | _ => input end.
Definition p := 58%nat.
Definition k := address_of (addr A) (S p).
Definition child := mkFunctionCall impl narrow [WInt wide] SelectFreeLink.empty (push_address u k).
Definition sent := call_machine child.
End Pair.
Import Pair.

(** The first file pins the function object. Both files use the same
    origin records when they scan the suspended callers. *)
Definition origins := [(Some ("send","c"),16543,1024);(Some ("send","n"),16558,1280);
  (Some ("sink","c"),16650,1536);(Some ("sink","n"),16665,1792);
  (Some ("narrow","c"),8321,2048);(Some ("narrow","n"),8336,2304)].
Definition promoted := SelectVariadicStep.promoted SelectFreeLink.empty [WInt wide] 81920.
Definition w := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True) (fun _ m => m_regions m = [] \/ m_regions m = m_regions promoted)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) origins 2576
  (fun n => if name_eqb n (fn_name narrow) then Some 4096 else
            if name_eqb n (fn_name sink) then Some 4192 else None)
  (fun _ => False) (fun _ _ => False) (fun _ => None)
  (fun n => name_eqb n (fn_name narrow) || name_eqb n (fn_name sink)) [] empty_frame (0,0).
Definition V := @ImageViews.constant 2 w.
Definition spec : interface.
Proof. let value := eval vm_compute in (function_interface (module_symbols src) send) in
  lazymatch value with Some ?x => exact x end. Defined.
Lemma pin n lo : function_lower w n = Some lo -> 4096 <= lo <= 4192.
Proof.
  cbn [w function_lower]. destruct (name_eqb n (fn_name narrow));
    [|destruct (name_eqb n (fn_name sink))]; try discriminate; intros [= <-]; lia.
Qed.
Lemma meta x : metadata w x -> 896 <= x < 16680.
Proof.
  intros [Free|[(o & info & (key & Rows) & Range)|[(n & lo & Found & Range)|(? & BadOpaque & _)]]]; try contradiction.
  - change (2576-16 <= x < 2576) in Free. lia.
  - repeat destruct Rows as [E|Rows]; try contradiction; injection E as H B C; subst; lia.
  - pose proof (pin _ _ Found). unfold function_bytes in Range. lia.
Qed.
Lemma no_copy n : ~ copies_global src n.
Proof. intros (g & bl & d & [E|[E|[]]] & B & I); injection E as <-; destruct B as [<-|[]]; [destruct I as [Bad|[Bad|[]]]; discriminate|contradiction]. Qed.
Lemma caller_ready : SelectRuntime.ready w src first.
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [repeat constructor|]].
    2: { intros g ix [E|[E|[]]] Found; injection E as <-.
      2: { vm_compute in Found. injection Found as <-. vm_compute;easy. }
      change (Some spec = Some ix) in Found.
      injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World input ArenaEntry.m (fun _ => false) (fun _ => Fn (fn_name narrow))).
    do 4 (split; [reflexivity|]).
    split; [|split; [reflexivity|split; [intros ix [Bad|[Bad|[Bad|[]]]]; discriminate|repeat split]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|].
      intros r [<-|[]]. right. exists (fn_name narrow). now split.
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [apply PlainHandles.empty_callers; reflexivity|].
      split.
      { unfold public_packet. cbn zeta. intro n. unfold paired in *.
        change (args_of (call_function first)) with ([(TAtom "x",Integer L (LocReg "r8"));(TAtom "fn",Pointer (LocReg "d") (LocReg "c"))]).
        change (bindings (call_function first) (call_arguments first)) with ([(TAtom "x",WInt wide);(TAtom "fn",WPtr (mkPtr 4096 (Fn (fn_name narrow))))]).
        cbn [Term.lookup]. destruct (name_eqb n (TAtom "x")); [reflexivity|].
        destruct (name_eqb n (TAtom "fn")); [|exact I]. split; [reflexivity|].
        exists 4096. split; [reflexivity|]. right. left. exists (fn_name narrow). vm_compute; repeat split; easy. }
      split; [intros n g flag; discriminate|]. split; [|split; [apply PlainHandles.empty_shadows|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]]].
      split.
      { intros f [E|[E|[]]] which Kind; injection E as Eq; subst f;
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
          [left; reflexivity| |right; left; reflexivity| |right;right;left;reflexivity| |right;right;right;left;reflexivity|];
          intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split; vm_compute; reflexivity. }
      split.
      * intros o info (key & Rows); repeat destruct Rows as [E|Rows]; try contradiction; injection E as H B C; subst; vm_compute; easy.
      * intros x Meta. split; [reflexivity|]. change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)).
        pose proof (meta _ Meta). lia.
  - first [reflexivity|left;reflexivity].
  - intros n lo x Row Range. pose proof (pin _ _ Row).
    change (~ (98304 <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). unfold function_bytes in Range. lia.
  - exact (initial_bytes _ _ _ arena_ready).
  - exact (initial_regions _ _ _ arena_ready).
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[Bad|[]]]; discriminate|intros; discriminate].
  - intros n [H _]. contradiction (no_copy n).
  - intros n g sig [[H _] _]. contradiction (no_copy n).
  - intros n ((g & bl & d & args & [E|[E|[]]] & B & I) & _); injection E as <-;
    destruct B as [<-|[]]; [destruct I as [Bad|[Bad|[]]]; discriminate|contradiction].
  - intros n [H _]. contradiction (no_copy n).
  - intros. now split.
  - intros v t m K ro arr b obj a z value Region; intros; split; [exact Region|reflexivity].
  - intros v t m K ro arr b obj a ptr lw Region; intros; split; [exact Region|reflexivity].
  - apply flat_locals; [reflexivity|]. intros g [E|[E|[]]]; injection E as <-; reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.

Definition saved_bytes := Footprint (fun x => 131328 <= x < 131408) (fun _ _ => False).
Definition frame := Context input (lent first) k [131336] saved_bytes (plain (fun _ => False))
  (fun _ => false) (arrays_of sent) (args_of narrow).
Lemma retained_image :
  SelectContext.retained w input ArenaEntry.m sent (kept frame) (readonly frame) (arrays frame).
Proof.
  constructor.
  - left. reflexivity.
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros g Bad. contradiction.
  - intros t Map Change. constructor; intros; contradiction.
  - intros n g flag. discriminate.
  - intros x P b obj Bad. contradiction.
  - apply PlainHandles.empty_shadows.
  - intros x X. pose proof (meta _ X) as Range.
    assert (All : forallb (fun y => (bytes sent y =? data y))
      (SelectCrossCut.region 2560 16 ++ SelectCrossCut.region 4080 136 ++
       flat_map (fun row => SelectCrossCut.region (snd (fst row)) 8 ++ SelectCrossCut.region (snd row) 44)%list origins) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=x) in All.
    + rewrite Z.eqb_eq in All. split;
        [exact All|reflexivity].
    + rewrite !in_app_iff. destruct X as [Free|[(o & info & (key & E) & R)|[(n & lo & Found & R)|(? & BadOpaque & _)]]]; try contradiction.
      * left. apply SelectCrossCut.within. exact Free.
      * right; right. apply in_flat_map. exists (key,o,info). split; [exact E|]. apply in_app_iff. destruct R; [left|right]; apply SelectCrossCut.within; cbn; lia.
      * right; left. pose proof (pin _ _ Found). unfold function_bytes in R. apply SelectCrossCut.within; cbn; lia.
Qed.

Lemma valid_stack : SelectImport.registration_valid w input child frame saved_bytes.
Proof.
  split.
  - intros x X. change (131328 <= x < 131408) in X. split; [exact X|].
    change (~ (98304 <= x < 131328 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
  - split; [intros p cap Bad; contradiction|]. split; [intros x X n g flag; discriminate|].
    split; [intros p cap Bad; contradiction|]. split; [apply PlainHandles.plain_separated; intros x X b obj Bad|split; intros i Bad]; contradiction.
Qed.

Lemma registered_stack : SelectImport.registered_at w input child frame saved_bytes.
Proof.
  split; [exact valid_stack|]. split.
  - intro x. split; [intro X; right; exact (proj1 valid_stack x X)|].
    intros [Bad|[X _]]; [contradiction|exact X].
  - split; [intros x cap; change (False <-> False \/ False); tauto|].
    split; [intros b; change (False <-> False \/ False); tauto|].
    split.
    + intros i. split; [intros Bad; contradiction|intros [_ [Bad _]]; contradiction].
    + intros h i. split; [intros Bad|intros [_ Bad]]; contradiction.
Qed.

Lemma one_row : rows w src input sent (top sent).
Proof.
  assert (Plan : exists pl rc, lower_function (module_symbols src) send = Some pl /\
    allocated_context (module_symbols src) send pl = Some rc /\
    frame_link rc input = 131336 /\ at_slot input (SelectRep.depth rc) = 131328).
  { eexists. eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. repeat split. }
  destruct Plan as (pl & rc & Lower & Ctx & Link & Floor).
  replace (top sent) with (frame_link rc input) by (rewrite Link; vm_compute; reflexivity).
  eapply local; [now left|exact Lower|exact Ctx|rewrite Link; discriminate| | |lia|].
  - rewrite Link. vm_compute in Lower. injection Lower as Eq; subst pl.
    split; [vm_compute;discriminate|]. split; [reflexivity|]. split; [eexists;left;reflexivity|].
    split; [intros;reflexivity|repeat split].
  - rewrite Floor. clear. vm_compute; discriminate.
  - rewrite Link. replace (word_at sent 131336) with (top input) by (vm_compute; reflexivity). constructor.
Qed.

Lemma outer_links v : surviving input v.
Proof. intros p o Link. assert (NZ : top input <> 0) by (induction Link; assumption). contradiction NZ. reflexivity. Qed.

Lemma slots : mapped_slots w input (kept frame) ArenaEntry.m sent.
Proof.
  split; [intros x X; reflexivity|].
  assert (Only : forall p o, frame_chain sent (top_link input sent) (word_at sent (top_link input sent+8)) p o -> p = 131336 /\ o = 16543).
  { intros p o Path. induction Path as [NZ|p o Path [-> _] NZ];
      [split|exfalso; apply NZ]; vm_compute; reflexivity. }
  split; [|split]; intros p o Path; destruct (Only _ _ Path) as [-> ->].
  - intros i I. change (0 <= i < 1) in I; assert (i=0) by lia; subst i;
      right;right;left;exists (fn_name narrow);vm_compute;reflexivity.
  - split; [vm_compute; congruence|].
    intros i (_ & _ & I). change (1 <= i < 1) in I; lia.
  - intros i (_ & _ & I). change (1 <= i < 1) in I; lia.
Qed.

Lemma caller_link : SelectInv.callers_linked w input sent sent.
Proof.
  intros p o Path. assert (Only : p = 131336 /\ o = 16543).
  { induction Path as [NZ|p o Path [-> _] NZ];
      [split|exfalso; apply NZ]; vm_compute; reflexivity. }
  destruct Only as [-> ->]. split; [vm_compute; discriminate|]. split; [right; vm_compute; discriminate|].
  split; [exists (Some ("send","c")); left; vm_compute; reflexivity|].
  split; [left; vm_compute; discriminate|]. intro Nonzero. exfalso. apply Nonzero.
  vm_compute; reflexivity.
Qed.

Lemma scan : context_slots w input (kept frame) ArenaEntry.m sent 131328.
Proof.
  split; [|exact (proj2 slots)]. split.
  - exists [131336]. vm_compute; easy.
  - intros p o Path. assert (Only : p = 131336 /\ o = 16543).
    { induction Path as [NZ|p o Path [-> _] NZ];
        [split|exfalso; apply NZ]; vm_compute; reflexivity. }
    destruct Only as [-> ->]. split; [lia|]. split; [reflexivity|].
    split; [reflexivity|]. split.
    + unfold frame_apart_at,cc_at. change (tls input) with 128. split; [split; [right;lia|intros;lia]|].
      intros ix I. change (0 <= ix < 1) in I; split; [right;lia|intros;lia].
    + split; [discriminate|]. split; [reflexivity|].
      split; [exists (Some ("send","c"));left;vm_compute;reflexivity|].
      clear. vm_compute; repeat split; intros; easy.
Qed.
Definition args0 := buffer_args (site_args site).
Lemma cells K : SelectGenericSend.packet_at child (home_lower w K ArenaEntry.m (readonly frame) sent) sent 0 args0 [WInt wide].
Proof. split; [exists wide,0;vm_compute;repeat split|exact I]. Qed.
Lemma arrived : entered_generic frame w child args0.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; reflexivity|].
  split; [intros; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; easy|]. split; [exact retained_image|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split; [intros x cap Bad; contradiction|]. split; [apply PlainHandles.plain_separated; intros x X b r Bad; contradiction|].
  split; [exact (initial_bytes _ _ _ caller_ready)|]. destruct (initial_regions _ _ _ caller_ready) as [Fit Empty].
  split; [exact Fit|]. split; [exact Empty|]. split; [apply sample_inline; reflexivity|].
  split; [vm_compute; lia|]. split; [vm_compute; reflexivity|apply cells].
Qed.
Definition receipt v := exists o t, Receipt.receipt (LinkedIR.E_link link) w ga gb frame saved_bytes child k v site o t.
Definition mode := BufferedOrigin.packet [WInt 7] [WInt wide].
Lemma instance : GenericMiss.miss files locate no_reloc V link i p u j 60 empty_frame first BufferedOrigin.ordinary saved_bytes child mode receipt.
Proof.
  exists child,site. eexists. exists frame,[WInt 7],(Some ([L],[])). eexists.
  split; [|repeat split;reflexivity].
  split; [reflexivity|]. split.
  { intros n b0 T. discriminate. }
  split; [vm_compute;reflexivity|]. split; [split; [vm_compute;lia|vm_compute;easy]|].
  split; [split; [vm_compute;reflexivity|intros z Ne; unfold files; destruct (Fin.eq_dec z i); [congruence|vm_compute;reflexivity]]|].
  exists [WInt wide],narrow,impl,135,input.
  split.
  - eexists _,(-1). split; [reflexivity|]. eapply rt_trans; [apply rt_step,open_core,step_next;reflexivity|].
    apply rt_step,open_core,step_next;reflexivity.
  - split; [split; [reflexivity|exists (TAtom "q"),4096;repeat split]|]. split; [reflexivity|].
    split; [exists send; eexists; exists (TAtom "q"); split; [now left|split; [now left|right;now left]]|].
    do 2 (split; [reflexivity|]). split; [left;reflexivity|]. split; [reflexivity|]. split; [right;vm_compute;easy|]. split; [vm_compute;easy|].
    do 2 (split; [vm_compute;reflexivity|]). do 8 (split; [reflexivity|]).
    split; [|split; [|split;[exact arrived|split;[exact registered_stack|vm_compute; easy]]]].
    + split; [exact caller_link|]. split; [intros x cap Bad; contradiction|].
      split; [intros x X;exact X|exact scan].
    + split; [|apply cells]. split; [vm_compute;reflexivity|]. split; [exact caller_ready|].
      split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute;easy|].
      split; [exact (outer_links sent)|]. split; [exact one_row|]. exact (proj1 slots).
Qed.
Definition units0 (_ : Fin.t 2) := O.
Definition log1 := [into i p u j 60].
Definition stack1 := [(Suspend i (S p) empty_frame first receipt,BufferedOrigin.ordinary)].
Lemma no_locals z f : In (IFunc f) (program (files z)) -> local_objects f = [].
Proof.
  unfold files. destruct (Fin.eq_dec z i); [intros [Eq|[Eq|[]]]|intros [Eq|[]]];
    injection Eq as <-; reflexivity.
Qed.

Theorem pushed : explains_extended files locate units0 no_reloc V link i first log1 stack1 j j saved_bytes child mode.
Proof.
  eapply missed_call; [apply start_at|exact instance|].
  cbn [child_account]. rewrite (flat_specialization files V link first no_locals). split.
  - apply room_of_requirements with (D:=saved_bytes). apply flat_locals; [reflexivity|].
    intros g [Eq|[]]. injection Eq as <-. reflexivity.
  - intros z n g flag w0 _ _ Row. discriminate.
Qed.
Definition mw := rebind w saved_bytes.
Lemma origins2 : origin_tables mw dst sent.
Proof.
  split.
  - intros f [E|[]] which Kind. injection E as <-. destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
      [do 4 right; left; reflexivity| |do 5 right;left;reflexivity|];
      intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split; vm_compute; reflexivity.
  - split.
    + intros o info (key & Rows); repeat destruct Rows as [E|Rows]; try contradiction; injection E as H B C; subst; vm_compute; easy.
    + intros x Meta. split; [reflexivity|]. change (~ (98304 <= x < 131328 \/ 128 <= x < 152 \/ 256 <= x < 768)).
      pose proof (meta _ Meta). lia.
Qed.
Lemma space : local_requirements mw dst child.
Proof. apply flat_locals; [reflexivity|]. intros g [E|[]]; injection E as <-; reflexivity. Qed.
Lemma ready_body : BufferBody.body mw dst child.
Proof.
  constructor.
  - left;reflexivity.
  - exact (initial_bytes _ _ _ caller_ready).
  - exact (initial_regions _ _ _ caller_ready).
  - reflexivity.
  - intros n lo x Row Range. pose proof (pin _ _ Row). rewrite (BufferEntry.buffer_loan child eq_refl).
    change (~ (98304 <= x < 131328 \/ 128 <= x < 152 \/ 256 <= x < 768)). unfold function_bytes in Range. lia.
  - split; [intros n lk a items l flags [Bad|[]];discriminate|intros;discriminate].
  - exact origins2.
  - exists (kept frame),(readonly frame). destruct valid_stack as (Bound & Number & Cache & Typed & Sep & Hidden & Act).
    split; [intros x H;rewrite (BufferEntry.buffer_loan child eq_refl);exact (conj (proj2 (Bound x H)) (Cache x H))|].
    split; [exact Number|]. split; [exact Sep|]. split; [exact Typed|].
    split; [intros i Bad; contradiction|]. split; [intros h i Bad; contradiction|exact (conj Hidden Act)].
  - exact space.
  - apply sample_inline;reflexivity.
  - intros;reflexivity.
Qed.
Lemma prior : SelectRetained.preservation mw dst child.
Proof.
  constructor.
  - exists (SelectCrossMap.live mw (kept frame) sent ArenaEntry.m).
    apply (scan_roots mw (kept frame) sent ArenaEntry.m).
    + destruct scan as [Shape [Words _]]. exact (conj Shape Words).
    + intros p0 o Path. assert (Only : p0 = 131336 /\ o = 16543).
      { induction Path as [NZ|p0 o Path [-> _] NZ]; [split|exfalso;apply NZ]; vm_compute; reflexivity. }
      destruct Only as [-> ->]. split; [vm_compute;congruence|]. intros ix (_ & _ & I). change (1 <= ix < 1) in I;lia.
    + apply PlainHandles.plain_authorized.
  - exact (proj1 (proj2 valid_stack)).
  - intros x X. exact (proj2 (proj1 valid_stack x X)).
  - exact origins2.
  - intros;discriminate.
  - intros; now split.
Qed.
Theorem packet_ready : BufferedOrigin.source mw dst child mode.
Proof.
  split; [now left|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact ready_body|]. split; [exact prior|].
  exists site,(Some ([L],[])),(kept frame),(readonly frame). eexists. split; [|reflexivity].
  split; [reflexivity|]. split; [vm_compute;easy|]. split; [reflexivity|]. split; [vm_compute;reflexivity|].
  split; [apply cells|]. split; [constructor;[exact I|constructor]|].
  constructor;[split;[vm_compute;easy|exact I]|constructor].
Qed.
