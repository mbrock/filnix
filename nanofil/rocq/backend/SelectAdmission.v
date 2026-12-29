(** The loader checks every lower register in the public signature.
    We follow the signature one word at a time to show that these
    checks give the same argument evidence as a suspended caller. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Asm Amd64Checks Amd64NativeHeap Amd64AuditInterface Amd64AuditWorld Amd64AuditOperand
  Amd64Step Amd64Procedure Amd64File Gimso SelectTerms SelectRep SelectStack SelectInstall SelectHomes
  SelectFunctionRoot SelectRuntime SelectFramed SelectReturn SelectContext.
Import ListNotations.
Local Open Scope Z_scope.

Lemma original_lower w rt K m ro s lw cap : honest w rt -> represents_memory w s m ->
  selection_root (function_lower w) m ro lw cap -> consumed K m cap -> home_lower w K m ro s lw cap.
Proof.
  intros Honest History [Root|(n & -> & Pin)] Used.
  - left. left. split; [exact Root|]. inversion Root; subst; [now left|].
    right. unfold object_cap in Used. destruct (ro lw); destruct Used as (obj & Found & Keep); exact Keep.
  - right. exists n. split; [reflexivity|]. split; [exact Pin|].
    exact (proj2 (linked_functions _ _ Honest _ _ Pin) s m History).
Qed.

Section Public.
Context (w : SelectRuntime.world) (rt : linkage) (K : Z -> Prop) (u : Amd64AuditWorld.world).
Let env := Amd64AuditWorld.World (initial u) (objects u) (read_only u) (fun _ => CNone).
Let root := fun low cap => exists lw, incoming env low = Some lw /\
  home_lower w K (objects u) (read_only u) (initial u) lw cap.

Lemma public_values ps xs ls src e : honest w rt -> represents_memory w (initial u) (objects u) ->
  arguments (function_lower w) u ps xs ls ->
  (forall p, In (WPtr p) xs -> consumed K (objects u) (ptr_cap p)) ->
  (forall n short r, In (Wf L (SrcSlot (KLower (KTmp n))), LocReg short) (combine (fast_params ps) ls) ->
    sized_register S64 (reg (reg64 short)) = Some r ->
    selection_root (function_lower w) (objects u) (read_only u) (root_word u r) (authority u r)) ->
  paired env root src e -> paired env root (sources ps ls src)
    (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine ps xs) e).
Proof.
  intros Honest History. revert xs ls src e. induction ps as [|[k n] ps IH]; intros [|x xs] ls src e H Used Roots Old;
    try contradiction; try solve [destruct k; contradiction]; [now destruct ls|].
  destruct k,x,ls as [|loc ls]; try contradiction.
  - apply IH; [exact (proj2 H)|intros; apply Used; now right| |apply paired_put; [assumption|exact (proj1 H)]].
    intros y short r InT. apply (Roots y short r). now right.
  - apply IH; [exact (proj2 H)|intros; apply Used; now right| |apply paired_put; [assumption|exact (proj1 H)]].
    intros y short r InT. apply (Roots y short r). now right.
  - destruct ls as [|low ls]; [contradiction|]. destruct H as (A & B & Rest).
    apply IH; [exact Rest|intros; apply Used; now right| |apply paired_put; [assumption|split; [exact A|]]].
    + intros y short r InT. apply (Roots y short r). right. now right.
    + specialize (Used p (or_introl eq_refl)). destruct low as [short|x|i]; [|contradiction|].
      * cbn [incoming_cap] in B. destruct (sized_register S64 (reg (reg64 short))) as [r|] eqn:Reg; [|contradiction].
        exists (root_word u r). split; [cbn [incoming]; now rewrite Reg|].
        eapply original_lower; [exact Honest|exact History|rewrite B; apply (Roots n short r); [right; now left|exact Reg]|exact Used].
      * eexists. split; [reflexivity|]. exact (original_lower _ _ _ _ _ _ _ _ Honest History B Used).
Qed.
End Public.

(** A thread may already have saved pointers on its stack when it
    starts this program. The loader checks those pointers before the
    program makes its first call. *)
Definition initial_context c K ro := Context c (caller_pc (call_machine c)) []
  (Footprint (fun _ => False) (fun _ _ => False)) K ro (arrays_of (call_machine c)) (args_of (call_function c)).

(** The runtime accepts calls that the processor can reach from this
    entry in this file. The same promise need not hold in a second file. *)
Definition file_sites w md c := forall rt code (addrs : line_addresses rt code) pc l name v m,
  honest w rt -> compiles_to_amd64 md code -> returns_outside addrs c ->
  amd64_reaches addrs c pc v -> nth_error code pc = Some l ->
  ((local_call code l = None /\ helper_form l = ins0 "call" [plt name]) \/
   (exists a, file_decode code l = Some (Extra (Indirect a)) /\
      let p := effective_address a v in accessible S64 p v = true /\
      line_at addrs (word_at v p) = None /\ external_at addrs (word_at v p) = Some name)) ->
  represents_memory w v m -> site (call_machine c) name v ->
  coherent v (lock_state w (bytes v) (tls (call_machine c))) -> valid_call w name v /\ borrows w c name v.

Definition admitted w md c := let s := call_machine c in
  static_link w md s (limit s) /\ outermost w c s (limit s) /\
  file_sites w md c /\ In (IFunc (call_function c)) md /\ variadic_func (call_function c) = false /\
  (exists spec, function_interface (module_symbols md) (call_function c) = Some spec /\
    call_label c = symbol spec /\ limit s < stack s - stack_depth (bounds spec) + 16) /\
  exists K ro, caller_roots w K ro s (call_memory c) (call_arguments c) /\
    entered (initial_context c K ro) w c.

Theorem ready_entered w rt md c : honest w rt -> SelectRuntime.ready w md c -> admitted w md c.
Proof.
  intros Honest Ready. unfold admitted. cbn zeta.
  destruct (initial_call _ _ _ Ready) as [[Member (spec & u & Interface & Label & Mem & State &
    (Placed & (K & Heap & Apart & Roots & Data & (Records & Listed & Space) & Shadows & Protect) & Room & Back)
    & Var & Inputs & Args)] [Classes Depths]].
  destruct (initial_data _ _ _ Ready) as [Defs Cache].
  split.
  - constructor; try assumption. intros rt' H. split; [exact (linked_data _ _ H)|].
    split; [exact (linked_origins _ _ H)|]. intros n b Pin. exact (proj1 (linked_functions _ _ H n b Pin)).
  - split.
    + constructor; try assumption.
      * reflexivity.
      * intros x M. split; reflexivity.
      * exact (function_space _ _ _ Ready).
      * exists (module_symbols md),spec,u. split; [exact Interface|]. split; [symmetry; exact Label|].
        split; [symmetry; exact State|]. split; [exact Placed|]. split; [exact Room|].
        split; [exact Back|]. split; [exact Inputs|now symmetry].
      * exact (private_stable _ _ _ Ready).
      * exact (payload_stable _ _ _ Ready).
      * exact (pointer_stable _ _ _ Ready).
    + split; [exact (accepts_site _ _ _ Ready)|]. split; [exact Member|]. split; [exact Var|].
      split; [exists spec; split; [exact Interface|split; [exact Label|now rewrite State]]|].
      exists K,(read_only u). split; [exact Roots|].
      unfold entered. cbn [initial_context outer continuation links kept readonly arrays saved].
      split; [reflexivity|]. split.
      * rewrite State. change (limit (initial u) - 8 <= Amd64AuditWorld.sp u).
        pose proof (call_extent _ _ Placed). lia.
      * split; [rewrite State; exact (call_aligned _ _ Placed)|]. split; [intros x Loan; reflexivity|].
        split; [now left|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply Z.le_refl|].
        split.
        -- constructor; try assumption.
           ++ exact (initial_history _ _ _ Ready).
           ++ rewrite (initial_generation _ _ _ Ready). split; [constructor|].
              split; [intros x Bad; contradiction|]. split; [auto|constructor].
           ++ rewrite (initial_generation _ _ _ Ready). intros g Bad. contradiction.
           ++ now rewrite State,Mem.
           ++ intros x M. split; reflexivity.
        -- split; [exact (initial_generation _ _ _ Ready)|]. split; [reflexivity|].
           split; [intros p cap Bad; contradiction|]. split; [intros x Bad; contradiction|].
           split; [exact (initial_bytes _ _ _ Ready)|]. destruct (initial_regions _ _ _ Ready) as [Fit Empty].
           split; [exact Fit|]. split; [exact Empty|]. split; [exact Classes|].
           unfold packet_at. cbn [initial_context wire kept readonly]. rewrite State,Mem.
           refine (public_values w rt K u _ _ _ [] [] Honest _ Args _ _ (fun _ => I)).
           ++ rewrite <- State,<- Mem. exact (initial_history _ _ _ Ready).
           ++ intros p InP. rewrite <- Mem. exact (proj1 (proj1 (proj2 (proj2 (proj2 Roots))) p InP)).
           ++ intros n short r Pair Reg. apply (call_roots _ _ Placed).
              unfold function_interface in Interface. destruct (lower_function _ _) as [pl|] eqn:Plan; [|discriminate].
              destruct (pl_return pl) eqn:Mode; try discriminate. destruct (selected_emitter _ _ _) as [em|]; [|discriminate].
              injection Interface as <-. apply incoming_register_spec. exists n,short. split; [|exact Reg].
              rewrite Mode,(lowered_words _ _ _ Plan). unfold body_params. now rewrite Var.
Qed.

Corollary prepared_entered w md rt code (a : line_addresses rt code) c :
  honest w rt -> prepared (SelectRuntime.ready w) md a c -> admitted w md c /\ returns_outside a c.
Proof. intros Honest [_ [Ready Outside]]. exact (conj (ready_entered _ _ _ _ Honest Ready) Outside). Qed.
