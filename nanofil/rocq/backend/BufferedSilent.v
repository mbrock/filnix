(** When a copy shares its source register, the machine does nothing.
    The private [[frame]] keeps all its words while the public IR
    advances to a shorter suffix of the block. *)
From Backend Require RootEntry SelectLocalPrefix RootDemand OpenLocated BufferedBase
  BufferedOrigin BufferedLet BufferedSettle.
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectFamilies SelectIdentity SelectRouting SelectTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Silent.
Context (how : BufferedOrigin.binding).
Context (effect : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.
Lemma step sites c root x l pc u : BufferedOrigin.buffered c = true ->
  force_pieces (module_code_allocated md) = Some os ->
  site os md x l pc -> BufferedBase.current w md os a how ge sites [] c root l pc u ->
  OpenLocated.open_reached effect md ge c l -> fam_silent x = true ->
  exists y next, lreachable ge lo l next /\ site os md y next pc /\ BufferedBase.current w md os a how ge sites [] c root next pc u /\
    lc_mem next = lc_mem l /\ (remaining next < remaining l)%nat.
Proof.
  intros test Built (X & Fn & List & Match) Inv Reach Ok.
  destruct (silent_spec x Ok) as (n & eb & k & idx & i & Act & Lines & Case).
  assert (No : resumes os md x = []) by (unfold resumes; now rewrite Lines).
  unfold matches in Match. rewrite Act in Match. destruct Inv as [Start Outside Origin Program Path Replay Back Anchor _ Phase Roots LocalState ReserveSpace].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ test Start Anchor) as Setup.
  pose proof (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Setup)) as Member.
  assert (Fresh : ~ resume_suffix md os pc).
  { destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction.
    destruct Match as [[-> _]|[Bad _]]; [exact (fresh_cut _ _ Built _ X)|rewrite No in Bad; contradiction]. }
  destruct Phase as [[_ Phase]|[Resume _]]; [|contradiction].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s0 CurrentFrame] _|l pc u r z Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & Locals & Neg & _).
    cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals.
    subst f doom. destruct pt as [|name [pred|]|]; try contradiction.
    pose proof (SelectInv.here _ _ _ _ _ _ _ _ CurrentFrame) as State.
    destruct Match as [[-> At]|[Bad _]]; [|rewrite No in Bad; contradiction].
    destruct At as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & Form).
    assert (Src : source g = [i]) by (destruct Case as [d [[]|] src o args cls Same Test|]; exact Form).
    rewrite Src in Point. injection Point as -> -> ->.
    assert (Al : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (rewrite <- app_assoc; exact Aligned).
    destruct (suffix_site os md x X List n b eb (pre ++ [g]) post B E Al) as (_ & locs & rest & Parts & Skip & Next).
    rewrite <- app_assoc in Parts. cbn [app] in Parts. rewrite Parts in *.
    rewrite flat_map_app,Prefix in Next. cbn [flat_map] in Next. rewrite Pick,app_nil_r,flat_map_app in Next.
    unfold emitted in Lines. rewrite Act in Lines. cbn [flat_map] in Next. rewrite Lines,!app_nil_r in Next.
    set (here := at_inst (fn x) st locals cs (b_label b) (i :: locs ++ rest) (b_jump b) m fuel).
    set (last := at_inst (fn x) st locals cs (b_label b) rest (b_jump b) m fuel).
    pose proof (BufferedLet.typed w md ge c here how Program Start Path) as Reads.
    destruct (silent_path w md os a ge (proj1 Program) x root s0 st locals cs b locs rest m fuel u i
      X Case Skip CurrentFrame Reads) as (results & Local & Flow).
    assert (Site : exists y, site os md y last (start os x)) by (unfold start; rewrite Act; now apply Next).
    pose proof (local_run _ _ _ _ _ Local) as Steps.
    destruct Site as [y Site]. exists y,last. split; [exact Steps|]. split; [exact Site|]. split.
    + destruct (RootEntry.paths _ _ _ _ _ _ _ Program Member Local Path Replay Reach) as (Later & Again & _).
      constructor; try assumption.
      * intros; repeat split; auto; discriminate.
      * left. split; [now exists x|].
        apply running; [repeat split; auto; discriminate|exists s0; destruct CurrentFrame; constructor; assumption|now exists x].
      * destruct Roots as (K & ro & arrays & Retained & Homes & Active & Suspended & Rows & Lock).
        exists K,ro,arrays. split; [destruct Retained; constructor; assumption|].
        split; [exact Homes|]. split; [|exact (conj Suspended (conj Rows Lock))].
        destruct Program as (Valid & Plain & Keep & Env).
        exact (RootDemand.local_demands_member w md ge c s0 here u last u K ro results Valid Plain Keep Env
          Member Path Local Flow State State (fun _ _ => conj eq_refl eq_refl) eq_refl Active).
      * pose proof (SelectLocalState.active_base _ _ _ _ State) as Base.
        refine (SelectLocalState.carry w md c here u last u s0 LocalState eq_refl eq_refl eq_refl
          ltac:(discriminate) ltac:(discriminate) _ (fun _ _ H => H) Base Base _).
        2: { intros. split; auto. }
        destruct Case; change (SelectLocalPrefix.declarations rest = SelectLocalPrefix.declarations (locs ++ rest));
        symmetry; now apply skip_declarations.
    + split; [reflexivity|]. cbn [remaining last at_inst lf_at lc_frame List.length]. rewrite length_app. lia.
  - contradiction.
Qed.

(** The driver repeats this step until it finds a machine instruction. *)
Theorem silent (m : routing a) c : BufferedOrigin.buffered c = true ->
  force_pieces (module_code_allocated md) = Some os -> BufferedSettle.silent effect w md os a ge m c how.
Proof.
  intros Test Built inner x l p u. exact (step _ c inner x l p u Test Built).
Qed.
End Silent.
Print Assumptions silent.
