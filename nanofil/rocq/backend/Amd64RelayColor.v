(** We prove that all the possible orders choose
    the same registers. The allocator places the
    two addresses in different registers. The
    word and the next counter can trade places
    in the order and still share R10. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Regs RegsProof Amd64PatchBlocks Amd64PatchLive
  Amd64WordMoves Amd64MovesBlocks Amd64CopyBlocks Amd64CopyRegisters Amd64CopyIntervals
  Amd64Overlay Amd64RelayReads Amd64RelayBlocks Amd64RelayWeights Amd64RelayRegisters
  Amd64RelayIntervals Amd64EmitColor.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Open Scope nat_scope.

Definition relay_partners := collect_phi_partners (relay_rblocks []) (ZMap.empty (list nat)).

Lemma relay_coloring pr pt y a :
  13 < pt -> 13 <= y < pt -> 13 <= a < pt ->
  colors_as relay_register (relay_order pr) (register_ranges pt y a)
    [] copy_polls relay_partners init_reg_slots (ZMap.empty hreg).
Proof.
  intros Late Word Derived.
  destruct (separate_intervals 9 y (3+pt) (5+pt) ltac:(lia) ltac:(lia)) as [L R].
  destruct pr; repeat split.

  all: first [eapply first_free; [reflexivity|] |
              eapply second_free; [reflexivity| |reflexivity]].
  all: try change (ivals_disjoint [(13,a)] (ivals_union [(9,y)] [(3+pt,5+pt)]) = false).
  all: try change (ivals_disjoint [(13,a)] (ivals_union [(3+pt,5+pt)] [(9,y)]) = false).
  all: rewrite ?L, ?R.
  all: first [apply overlap_first; lia |apply reuse_before; lia|apply reuse_after; lia].
Qed.

Theorem relay_color pr pt y a :
  13 < pt -> 13 <= y < pt -> 13 <= a < pt ->
  color_candidates (relay_order pr) (register_ranges pt y a)
    [] copy_polls relay_partners init_reg_slots (ZMap.empty hreg) = relay_homes pr.
Proof.
  intros Late Word Sum.
  exact (colors_as_result _ _ _ _ _ _ _ _ (relay_coloring pr pt y a Late Word Sum)).
Qed.
