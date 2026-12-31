(** The imported function returns nine without changing the heap. Its
    machine implementation writes the return address that the file
    runner leaves implicit, then restores the stack pointer. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalCalls ExternalMachine.
From Nanofil Require IRNotation.
From Backend Require Import Asm Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64File Gimso SelectRep SelectRuntime SelectFramed SelectContext SelectFramedSafety
  OpenIR SelectImport SelectMap SelectMapKeep.
From Backend Require SelectInv SelectRetained SelectRebind.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Body.
Import IRNotation.
Definition nine := ir_fn{ "export" "inner"(W %"x") -> (RClass W) { @"start": => ret #9 } }.
End Body.
Import Body.
Definition target_env := mkGenv [IFunc nine] [] (fun _ _ => None).
Definition answer s := set_reg S64 RAX 0 (set_reg S64 RDX 9 (set_reg S64 RSP (stack s + 8) s)).

Lemma effect_nine ge site xs m : LocatedMemory.canonical_memory m ->
  Abi.result_ret (site_result site) = RClass W -> E_safe ge site xs m (Ret (WInt 9)) m.
Proof.
  intros Canon Ret. exists [],m,[],[],[],[WInt 9].
  split; [constructor|]. split; [intros s Bad; contradiction|]. split; [intros b Bad; contradiction|].
  split; [apply local_effect_refl|]. split; [exact Canon|]. split.
  - destruct (site_result site) as [|n k|ds]; try discriminate. injection Ret as ->. repeat split; cbn; lia.
  - constructor; [exact I|constructor].
Qed.

Lemma deliver w F label xs m s :
  (forall v t m, represents_memory w v m -> bytes t = bytes v -> mapped t = mapped v ->
      represents_memory w t m /\ m_regions m = []) ->
  let c := mkFunctionCall label nine xs m s in
  valid_context w F c -> entered F w c -> forall thread D, registered_at w thread c F D ->
  delivered_with F (rebind w D) target_env c (continuation F) (answer s) (Ret (WInt 9)) m.
Proof.
  intros Stable c (Links & _ & _ & ((ls & End) & Frames) & Words) (Pc & _ & _ & Back & _ & Limit & TLS & _ & Heap & Lock & _ & _ & _ & _ & _ & _ & Args & _)
    thread D ((_ & _ & _ & Roots & Sep & Hide & _) & _ & _ & _ & Pins & HandlePins).
  cbn [c call_function call_arguments nine fn_params] in Args.
  inversion Args as [|p x ps ys Cast Tail]; subst. inversion Tail; subst.
  destruct x as [i| |]; try discriminate.
  eexists _,(-1),_,(kept F),(readonly F),(arrays F).
  split; [reflexivity|]. split; [lia|].
  split; [apply rt_step,step_next; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact I|]. split; [reflexivity|]. split; [intros n b Bad; contradiction|].
  split; [reflexivity|]. split.
  { split; [symmetry; exact Pc|]. split; [unfold answer,stack; rewrite !get_set_reg_other by easy;
      rewrite get_set_reg_same by easy; reflexivity|]. split; [reflexivity|].
    split; [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity|reflexivity]. }
  split.
  { intros p o Chain. apply Links. induction Chain; [now constructor|]. exact (parent _ _ _ _ _ IHChain H). }
  split; [repeat split|]. split.
  { destruct Heap as [History Locks Caches Storage Published Apart Shadows Metadata].
    destruct (Stable s (answer s) m History eq_refl eq_refl) as [Keep Empty].
    constructor; try assumption.
    - intros x H b obj K Found. rewrite Empty in Found. discriminate.
    - apply SelectRebind.rules_same. eapply shadow_transport; [exact Shadows| |auto|auto|reflexivity|reflexivity|reflexivity|reflexivity|auto].
      apply Storage; [reflexivity|intros; now split]. }
  change (tls s = tls (outer F)) in TLS. split; [rewrite <- TLS; exact Lock|]. split; [exact Back|].
  split; [rewrite <- TLS; exact Limit|]. split.
  { set (h := top_link (outer F) s).
    split; [|split; [intros b Word id obj Eq Live At; split; [exact Live|now exists obj]|auto]].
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
      + auto.
      + exact (Words _ _ (Lift _ _ Path) j J). }
  split; [|intros _ _ count _ Space; exact Space]. constructor.
  - intros; now split.
  - intros p cap Root. exact (SelectRetained.home_change w _ _ _ _ _ _ s (answer s) _ _ (Roots p cap Root)
      eq_refl (fun _ H => conj H eq_refl) (fun _ _ H => H) (fun _ _ _ _ => eq_refl) (fun _ _ => conj eq_refl eq_refl)).
  - exact Sep.
  - intros; split; [reflexivity|split; [reflexivity|intros; now split]].
  - intros key Pin. exact (proj2 (proj1 (Pins key) Pin)).
  - exact Hide.
  - intros k key Pin. exact (proj2 (proj1 (HandlePins k key) Pin)).
Qed.
