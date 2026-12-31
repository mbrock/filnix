(** The fixed adapter calls the fast address in the function object.
    We follow that indirect call in the image and give the private
    prologue the machine with the actual return address on its stack. *)
From Backend Require BufferEntry FixedSender FixedScan FixedActivation FixedPosition FixedLanding
  FixedStart FixedAnchor SelectHomes ProviderCursor ImageLibraryLines BufferedPrefix BufferedInitial
  SelectLocalStart.
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Labels
  Amd64LoopGuard Amd64AuditCompiler Amd64Compiled Located Gimso SelectTerms SelectRep SelectFile
  SelectFragment SelectRuntime SelectGenericEntry SelectGenericLines SelectGenericRead
  SelectImport SelectCrossEdge FunctionImage SelectDriver SelectLayout SelectRoutes BufferedOrigin SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma call {rt code} (a : addresses rt code) (mode:routing a) c (continue:nat -> machine -> Prop) pc t q n :
  let s := call_machine c in let base := get_reg S64 RSI t in
  let u := push_address t (address_of a (S pc)) in
  nth_error code pc = Some fast_line -> stays mode fast_line t ->
  symbol_address rt (function_object_symbol (name_text n)) = Some (base-16) ->
  accessible S64 base t = true -> line_at a (word_at t base) = Some q ->
  (S pc < List.length code)%nat -> 8 <= stack t <= stack s -> limit s - stack_slack <= stack t - 8 ->
  accessible S64 (stack t - 8) t = true -> reaches mode c pc t ->
  (reaches mode c q u -> continue q u) -> ProviderCursor.cursor a mode c continue pc t.
Proof.
  intros s base u Line Stay Link Map Target Next Range Low Push Reach Done.
  assert (D : file_decode code fast_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
  assert (Addr : effective_address (mkAddress RSI 0) t = base).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range. reflexivity. }
  assert (SP : wrap S64 (stack t - 8) = stack t - 8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP t). unfold stack in *. lia. }
  eapply ProviderCursor.local; [exact Line|exact Stay| |].
  - eexists. split; [exact D|]. intros p z r [Read|[_ Write]].
    + injection Read as <- <- <-. do 4 right. split; [reflexivity|]. split; [reflexivity|].
      exists n,(base-16). split; [exact Link|]. right. right. left. cbn [access_address]. lia.
    + change (Some (wrap S64 (stack t - 8),8,Syntax.Write) = Some (p,z,r)) in Write.
      rewrite SP in Write. injection Write as <- <- <-. left. left. fold s. intuition lia.
  - intro h. assert (Step : file_step a h pc fast_line t = Some (Go q,u)).
    { rewrite (extra_decoded a h pc _ _ t D). cbn [extra_step]. unfold word_at in Target. rewrite Addr,Map,Target.
      unfold enter_local,u,push_address. fold (stack t). apply Nat.ltb_lt in Next. now rewrite Next,SP,Push. }
    left. exists q,u. split; [exact Step|]. apply ProviderCursor.handoff,Done. eapply reach_step; eassumption.
Qed.

Theorem enter {count} (files : Fin.t count -> file) locate relocate i w c how os family p
    (mode : routing (addr (files i))) (continue : nat -> machine -> Prop) :
  let A := files i in let md := program A in let s := call_machine c in let f := call_function c in
  built A -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> all_in_family family md = true -> honest w (rt A) ->
  FixedActivation.target w A c -> fixed_ready w md c how -> fixed_buffer c = true ->
  label_pc (code A) (call_label c) = Some p ->
  (forall t, foreign files locate relocate i fast_line t = None -> stays mode fast_line t) ->
  forall (a:addresses (rt A) (output_lines os)), A = File md (output_lines os) (rt A) a (env A) (table A) ->
  (forall b q K ro, ready w md b -> FixedAnchor.anchor w md os a how c b (call_machine b) ->
    BufferedInitial.packet w c b K ro ->
    label_pc (code A) (call_label b) = Some q -> reaches mode c q (call_machine b) -> continue q (call_machine b)) ->
  ProviderCursor.cursor (addr A) mode c continue p s.
Proof.
  intros A md s f Built Pieces Unique All Honest Target Ready Fixed Label Local a Eq Next.
  assert (Code : code A = output_lines os) by (exact (f_equal code Eq)).
  assert (B : built (File md (output_lines os) (rt A) a (env A) (table A))) by (now rewrite <- Eq).
  assert (T : FixedActivation.target w (File md (output_lines os) (rt A) a (env A) (table A)) c) by (now rewrite <- Eq).
  destruct (FixedStart.strong w md os _ a (env A) (table A) family c how B Pieces Unique All Honest T Ready) as
    (site & xs & words & K & ro & tag & need & ws & res & dst & Cells & _ & Obj & At & Receive).
  fold f in Obj. rewrite Code,At in Label. injection Label as <-.
  pose proof Ready as ([_ Room] & site0 & xs0 & (Member & _ & Name & _) & _).
  pose proof Target as (Pin & q0 & _ & _ & pl & Plan & rc & Ctx & _).
  specialize (Room pl rc Plan Ctx). fold s f in Room. fold f in Member,Name.
  unfold BufferEntry.label in Name. rewrite Obj in Name. injection Name as Name.
  change ((".L" ++ name_text (fn_name f) ++ "..generic")%string = call_label c) in Name.
  pose proof (proj1 Cells) as Check. unfold BufferEntry.check in Check. rewrite !andb_true_iff in Check.
  destruct Check as [[[[_ _] _] Result] _]. change (BufferEntry.result_ok (fn_ret f) = true) in Result.
  assert (Kinds : In (fn_ret f) [RVoid; RClass W; RClass L; RClass P; RClass Double]).
  { destruct (fn_ret f) as [k| | |]; try destruct k; cbn in Result |- *; intuition discriminate. }
  destruct (FixedPosition.position os md family f tag need ws res Pieces Unique All Member Obj) as
    [_ (j & Public & Body & _)]. rewrite Name,At in Public. injection Public as <-. rewrite Name in Body.
  destruct (split_entry (call_label c) _ _ _ _ _ Obj Kinds) as (_ & Need & Words & _ & _ & Split).
  rewrite Split in Body. set (pop := stack_bytes (SelectHomes.stack_words f)) in *.
  set (lines := BufferedPrefix.prefix (call_label c) need ws pop).
  assert (Parts : prologue (call_label c) need ws pop = lines ++ [fast_line]).
  { unfold lines,BufferedPrefix.prefix,prologue. now rewrite <- !app_assoc. }
  rewrite Parts,<- app_assoc,<- Code in Body. destruct (placed_split _ _ _ _ Body) as [Prefix Rest].
  destruct (placed_cons _ _ _ _ Rest) as [Call Tail].
  set (pc := (dst + List.length lines)%nat) in *.
  assert (Bound : (S pc < List.length (code A))%nat).
  { destruct (placed_split _ _ _ _ Tail) as [_ Report]. destruct (placed_cons _ _ _ _ Report) as [Mark _].
    assert (S pc + List.length (epilogue (call_label c) res pop) < List.length (code A))%nat by
      (apply nth_error_Some;congruence). lia. }
  (* The trace is polymorphic in the IR state. A snapshot witness rules
     out permissions granted by any particular body instruction. *)
  set (l := mkLConfig (mkLFrame f (fun _ => CWord (WInt 0)) (SelectLocalStart.pending f) None
    (Snapshot (call_arguments c) (fn_name f))) [] (call_memory c) (-1)).
  pose proof (BufferedPrefix.read (addr A) (layout_of md) l w md c how site xs words K ro pl rc Ready Plan Ctx Cells) as Trace.
  unfold lender,buffered in Trace. unfold fixed_buffer in Fixed. apply andb_true_iff in Fixed as [Is _].
  rewrite Is,orb_true_r in Trace. fold f s pop in Trace. rewrite <- Need,<- Words in Trace.
  refine (ProviderCursor.walk (addr A) mode c continue (layout_of md) l (fn_name f) eq_refl eq_refl _ _ _ _ Prefix
    (ImageLibraryLines.plain mode lines _) (proj1 (SelectRouting.extends mode) c dst ltac:(fold A;now rewrite Code)) Trace _).
  { unfold lines. rewrite Words. apply BufferedPrefix.ordinary. }
  intros t (h & zs & Read & Install) Reach.
  destruct (FixedLanding.landing files locate relocate i w c how tag need ws res h t Target Ready Honest Obj Install)
    as (q & Fast & Access & Line & Stay).
  specialize (Receive h zs t Read Install). fold f pop in Receive. rewrite Parts,length_app in Receive.
  replace (dst + (List.length lines + List.length [fast_line]))%nat with (S pc) in Receive by (unfold pc;cbn;lia).
  assert (Addr : address_of a = address_of (addr A)) by (exact (f_equal (fun B => address_of (addr B)) (eq_sym Eq))).
  rewrite Addr in Receive. destruct Receive as (Private & Anchor & Packet).
  destruct Install as (Pos & _ & SP & Map & Reg & _).
  pose proof (proj1 (proj2 (proj2 (FixedSender.bounds _ _ _ _ Ready)))) as Low. fold s in Low.
  assert (Saved : stack (ready_bank c s need h) = stack s - 8).
  { change (wrap S64 (wrap S64 (stack s - 8)) = stack s - 8).
    rewrite wrap_wrap. apply wrap_small. pose proof (get_reg_range S64 RSP s). unfold stack in *. lia. }
  rewrite Saved in SP.
  refine (call (addr A) mode c continue pc t q (fn_name f) Call (Local _ Stay) _ Access Line Bound
    ltac:(fold s;lia) ltac:(fold s;lia) _ Reach _).
  - rewrite Reg by (cbn;intuition discriminate). exact (proj1 (linked_functions _ _ Honest _ _ Pin)).
  - apply (FixedScan.stack_word w md c how _ _ Ready); [intros x _; now rewrite Map|fold s;lia|fold s;lia].
  - exact (Next _ q K ro Private Anchor Packet Fast).
Qed.
