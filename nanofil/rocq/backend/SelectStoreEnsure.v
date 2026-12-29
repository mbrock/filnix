(** When the program first stores a pointer in an object, the
    runtime may have to allocate an [[aux]] array. The processor
    gets the address from the header or from the runtime and saves
    it in the same slot on both paths. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64StaticUsesLines Amd64LoopGuard
  Amd64Ensure Amd64Labels Amd64Aux Amd64Checks Amd64NativeHeap Amd64AuditDecode Amd64Asm
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectCopy SelectFile SelectFragment SelectMoves
  SelectStoreState SelectStoreSlow SelectStoreMoves SelectRoutes SelectStoreBarrier SelectEnsure SelectFootprint SelectScalar.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem ensure_array {OutsideStep : OpenIR.effect} {functions : FileCall.table} {rt os} (a : addresses rt (output_lines os)) c ge hs rep pc u
    w md K ro arrays s f st locals cs b ins j m fuel pl rc base block index v addr :
  let code := output_lines os in let cut := cuts os md in let l := at_inst f st locals cs b ins j m fuel in
  let run := segment FileCall.owned (FileCall.result functions) a hs ge (layout_of md) cut rep c in
  store_site a w md c f pl rc base m -> pending_store a w md c s l base ro K arrays u -> get_reg S64 RCX u = base ->
  unique_labels code = true -> amd64_reaches a c pc u ->
  placed_at code pc (rpointer_store_effect rc block index v addr AuxEnsure) ->
  (forall i, (pc < i < pc+10)%nat -> cut i = false) ->
  (forall t K' arr, amd64_reaches a c (pc+9)%nat t -> pending_store a w md c s l base ro K' arr t ->
    frame_words rc s u t -> get_reg S64 RDX t = arr base -> arr base <> 0 ->
    placed_at code (pc+9)%nat (slot_store (rc_cx rc) "rdx" KAux) -> run false l (pc+9)%nat t) -> run false l pc u.
Proof.
  intros code cut l run Site Pending C Labels Reach Here Inside Done.
  pose proof (site_ready _ _ _ _ _ _ _ _ _ Site) as Ready.
  destruct (site_object _ _ _ _ _ _ _ _ _ Site) as [obj [Found Life]].
  pose proof (retained _ _ _ _ _ _ _ _ _ _ _ Pending) as Ret.
  pose proof (retained_heap _ _ _ _ _ _ _ _ Ret) as Heap.
  pose proof (destination _ _ _ _ _ _ _ _ _ _ _ Pending K (current_roots _ _ _ _ _ _ _ _ _ _ _ Pending)) as Keep.
  pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap base obj Keep Found)) as Range.
  destruct (array_on _ _ _ _ _ Heap base obj Keep Found) as [Map Eq].
  assert (Own : FileCall.owned c m u (base-8) 8 Read).
  { eapply (original_header w md c l u K ro arrays base (object_cap base (ro base)) u (base-8) 8 obj);
      [exact Ret| |exact Found|reflexivity|reflexivity|reflexivity|lia|lia].
    left. left. split; [exact (RegionRoot _ _ _ _ Found)|now right]. }
  set (done := local_label (rc_cx rc) block index "haveaux").
  change (placed_at code pc ((aux_of_lower ++ [ins0 "jnz" [sym done]]) ++ slot_load (rc_cx rc) KThread "rdi" ++
    [Layout.ins "lea" "q" [Layout.mem (-16) "rcx";reg "rsi"];ins0 "call" [plt ensure_helper];
     Layout.ins "mov" "q" [reg "rax";reg "rdx"];label done] ++ slot_store (rc_cx rc) "rdx" KAux)) in Here.
  destruct (placed_split _ _ _ _ Here) as [Test Slow].
  change (List.length (aux_of_lower ++ [ins0 "jnz" [sym done]])) with 4%nat in Slow.
  destruct (placed_split _ _ _ _ Slow) as [_ Rest]. rewrite thread_length in Rest.
  destruct (placed_split _ _ _ _ Rest) as [Four Save]. cbn [List.length] in Save.
  replace (pc+4+1+4)%nat with (pc+9)%nat in Save by lia.
  pose proof (Four 3%nat _ eq_refl) as Label. pose proof (local_target _ _ _ Labels Label) as Target.
  replace (S (pc+4+1+3)) with (pc+9)%nat in Target by lia.
  eapply (ensure_test a hs ge (layout_of md) cut rep c l pc u base done (pc+9)%nat);
    [exact Reach|exact Test|exact Target|intros; apply Inside; lia|exact C|exact Range|exact Map|exact Own|].
  intros i y Route Arrive (B & M & R) D.
  assert (Y : pending_store a w md c s l base ro K arrays y).
  { eapply scratch_store; [exact Ready|exact Pending|exact B|exact M|]. intros. now apply R. }
  destruct Route as [[Nonzero ->]|[_ ->]]; rewrite Inside by lia.
  - apply (Done y K arrays Arrive Y); [unfold frame_words,contents; intros; now rewrite B|now rewrite D|now rewrite <- Eq|exact Save].
  - eapply load_thread; [exact Site|exact Y|exact Arrive|exact Slow|].
    intros Start Lines Arg TLS. rewrite Inside by lia.
    destruct (placed_cons _ _ _ _ Lines) as [Lea Calls]. destruct (placed_cons _ _ _ _ Calls) as [Call Tail].
    destruct (placed_cons _ _ _ _ Tail) as [Mov Last]. destruct (placed_cons _ _ _ _ Last) as [End _].
    set (p := set_reg S64 RDI (tls s) y). set (q := set_reg S64 RSI (base-16) p).
    eapply advance with (i:=Amd64AuditDecode.Lea (mkAddress RCX (-16)) RSI);
      [exact Start|exact Lea|reflexivity|reflexivity|discriminate|].
    intro h. exists None,(S (S (pc+4))),q. split.
    { assert (CX : get_reg S64 RCX p = base).
      { unfold p. rewrite get_set_reg_other by discriminate. unfold get_reg in *. now rewrite R by discriminate. }
      change (Some (Continue None,set_reg S64 RSI (wrap S64 (get_reg S64 RCX p + -16)) p) = Some (Continue None,q)).
      rewrite CX,wrap_small; [reflexivity|change (0 <= base + -16 < 2^64); lia]. }
    split; [reflexivity|]. intro Go. exists l. split; [apply rt_refl|rewrite Inside by lia].
    assert (Q : pending_store a w md c s l base ro K arrays q).
    { eapply scratch_store; [exact Ready|exact Arg|reflexivity|reflexivity|]. intros. now apply regs_set_reg_other. }
    eapply slow_store with (name:=ensure_helper); [exact Site|exact Q| | |exact Go|exact Call|].
    + unfold tls,q. rewrite get_set_reg_other by discriminate. exact TLS.
    + left. split; [reflexivity|]. unfold reg64_at,q. rewrite get_set_reg_same by easy.
      rewrite wrap_small; [lia|change (0 <= base-16 < 2^64); lia].
    + intros z K' arr At After Words Result _. destruct (Result eq_refl) as [Value NZ].
      rewrite Inside by lia. eapply advance with (i:=Ordinary (IMov S64 (SReg RAX) RDX));
        [exact At|exact Mov|reflexivity|reflexivity|discriminate|].
      intro h'. set (t := set_reg S64 RDX (get_reg S64 RAX z) z).
      exists None,(S (S (S (S (pc+4))))),t. split; [reflexivity|]. split; [reflexivity|].
      intro Moved. exists l. split; [apply rt_refl|rewrite Inside by lia].
      eapply label_next; [exact Moved|exact End|]. rewrite Inside by lia.
      replace (S (S (S (S (S (pc+4)))))) with (pc+9)%nat by lia. intro Finish.
      apply (Done t K' arr Finish); [| | |exact NZ|exact Save].
      * eapply scratch_store; [exact Ready|exact After|reflexivity|reflexivity|]. intros. now apply regs_set_reg_other.
      * intros d Bound. change (contents s z d = contents s u d). rewrite (Words d Bound).
        unfold contents,q,p. cbn [bytes set_reg]. now rewrite B.
      * unfold t. rewrite get_set_reg_same by easy. rewrite wrap_small by apply get_reg_range. symmetry. exact Value.
Qed.
