(** An ordinary binding suffices for a named call from a public adapter
    or a direct entry. Neither path needs to classify the bindings of
    unrelated callers in the same image. *)
From Backend Require JointFamilies SendCut DirectChild PacketStep BufferedOrigin.

Theorem ordinary_with {extra count loader} {arms : JointFamilies.tests count}
    raw locate units relocate V providers library provide marks start first
    (Named : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first)
    i D c (Plain : BufferedOrigin.fixed_buffer c = false) :
  JointFamilies.DirectRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary /\
  JointFamilies.PacketRow_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary.
Proof.
  pose proof Named as (Good & Place & _ & _ & Laws & _ & Check & _ & _ & _ & Runtime & _).
  split.
  - exact (DirectChild.ordinary_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first Good Place Laws Check Runtime i D c Plain).
  - exact (PacketStep.ordinary_with (loader:=loader) (extra:=extra) raw locate units relocate V providers library provide marks start first Named i D c Plain).
Qed.
Definition ordinary {extra count} {arms : JointFamilies.tests count} := @ordinary_with extra count None arms.
