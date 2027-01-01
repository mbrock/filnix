(** Returning a tuple must leave the callee able to unlink its frame.
    The result sits above the saved return address. The caller keeps
    its frame links and the thread's top word outside that area. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64ProcedureFlow Amd64Frame
  Amd64AllocatedHome Amd64Flight SelectRep SetjmpSites SetjmpExit SetjmpResult SelectBuffer SelectBufferStore.
From Backend Require SelectReturn ResultArea.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The result stores and the byte clear leave the base register alone.
    Each line also has the same meaning in the procedure interpreter. *)
Lemma prefix_frame rt hs rc c n lend u ws t :
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) ->
  frame_placed (rc_cx rc) u -> regs u RBP = stack (entry c) - 8 ->
  returns_at rc (entry c) u (base c) -> loan lend c n -> Z.of_nat (List.length ws) = n ->
  forward rt hs (prefix rc ws) None u = Some (None,t,[]) ->
  Forall shared_line (prefix rc ws) /\ get_reg S64 RBP t = get_reg S64 RBP u.
Proof.
  intros Layout Fits Placed Bp (d & Slot & _ & Cell) Loan Len Run.
  pose proof (ceiling _ _ _ Loan) as Top.
  assert (Pos : 0 <= base c) by apply (proj1 (get_reg_range S64 RDI (SelectTerms.call_machine c))).
  assert (Fill : fills (base c) n (rbuffer_words_acc rc ws eight [])).
  { apply fills_words; [unfold eight; lia|unfold eight; lia|exact Pos|exact Top|apply fills_loads; constructor]. }
  unfold prefix,stores,slot_load,with_slot in *. rewrite Slot in Run |- *. split.
  - apply Forall_cons; [intros ? ? ?; reflexivity|]. apply Forall_app.
    split; [exact (proj1 Fill)|]. constructor; [intros ? ? ?; reflexivity|constructor].
  - cbn [app forward] in Run. unfold flow_step at 1 in Run.
    rewrite (load_pointer_word _ _ _ _ "rax" RAX _ Layout Fits Placed Slot eq_refl) in Run.
    unfold slot_address in Run. rewrite Bp in Run. unfold at_slot in Cell.
    rewrite Cell,record_empty,forward_app in Run.
    set (v := set_reg S64 RAX (base c) u) in *.
    assert (Ax : get_reg S64 RAX v = base c).
    { unfold v. rewrite get_set_reg_same by reflexivity. apply wrap_small,get_reg_range. }
    destruct (forward rt _ (rbuffer_words_acc _ _ _ _) None v) as [[[dst y] tr]|] eqn:E in Run; [|discriminate].
    destruct (proj2 Fill _ _ _ _ _ _ Ax E) as (-> & -> & _ & _ & BP & _).
    rewrite record_empty in Run. cbn [forward] in Run.
    change (flow_step rt _ clear y) with
      (let q := effective_address (mkAddress RAX 0) y in if immediate_fits S8 0 && accessible S8 q y
       then Some (None : option string,set_bytes (write_at S8 (bytes y) q 0) y,[] : calls) else None) in Run.
    cbv zeta in Run. destruct (immediate_fits _ _ && _) in Run; [|discriminate].
    injection Run as <-. unfold v in BP. rewrite get_set_reg_other in BP by discriminate. exact BP.
Qed.

Definition off_top s x := x < tls s + 16 \/ tls s + 24 <= x.
Definition apart rc s u (W : Z -> Prop) := rc_framed rc = true -> at_exit rc s u /\
  (forall x, W x -> off_top s x) /\
  (forall q, linked_from u (top_link s s) q -> forall x, q <= x < q+16 -> ~ W x).

(** Only a linked frame needs a runtime update. Its parent and the saved
    thread live below the result, and the caller protects the rest of
    the list. No setjmp registry is needed to run the update. *)
Lemma pop rt hs rc s u t (W : Z -> Prop) :
  SelectReturn.exit_area rc s u -> get_reg S64 RBP u = stack s - 8 ->
  apart rc s u W -> (forall x, W x -> stack s + 8 <= x) ->
  (forall x, ~ W x -> bytes t x = bytes u x) -> mapped t = mapped u ->
  get_reg S64 RBP t = get_reg S64 RBP u ->
  exists v, forward rt hs (rframe_pop rc) None t = Some (None,v,[]) /\
    get_reg S64 RBP v = stack s - 8 /\ mapped v = mapped u /\
    (forall x, (rc_framed rc = true -> off_top s x) -> bytes v x = bytes t x).
Proof.
  intros Area BP Apart Above Same Map Bp. destruct (rc_framed rc) eqn:F.
  2: { exists t. unfold rframe_pop. rewrite F. repeat split; auto. now rewrite Bp. }
  destruct (Apart F) as (Exit & ThreadAway & Links).
  destruct Exit as [_ (d & Slot & Range & Thread) Base Parent Top [Old Back] _ High].
  assert (Word : forall a, a+8 <= stack s + 8 \/ a = top_word (tls s) ->
    read_at S64 (bytes t) a = read_at S64 (bytes u) a).
  { intros a A. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. intro X.
    pose proof (Above _ X). pose proof (ThreadAway _ X). unfold off_top,top_word in *. lia. }
  assert (Exit : at_exit rc s t).
  { constructor.
    - now rewrite Bp.
    - exists d. split; [exact Slot|]. split; [exact Range|]. rewrite Word; [exact Thread|]. left. unfold at_slot. lia.
    - exact Base.
    - rewrite Word; [exact Parent|]. left. unfold frame_link,at_slot. lia.
    - rewrite Word; [exact Top|]. now right.
    - split; rewrite Word; try assumption; left; lia.
    - destruct Area as [P L Lim R A Fit Open Saves Link]. constructor; try assumption.
      intros q Q. unfold accessible. rewrite Map. now apply Open.
    - intros q Q. apply High. refine (proj2 (linked_moves u t _ _ q) Q).
      intros a A. split; apply read_at_agree; intros i I; change (0 <= i < 8) in I; apply Same, (Links a A); lia. }
  destruct (top_pop rt hs rc s t F Exit) as (v & Run & B & M & Bytes).
  exists v. split; [exact Run|]. split; [exact B|]. split; [congruence|].
  intros x X. rewrite Bytes. apply unlinked_only. unfold top_word. specialize (X eq_refl). unfold off_top in X. lia.
Qed.
