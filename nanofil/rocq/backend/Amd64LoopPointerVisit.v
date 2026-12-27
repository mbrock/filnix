(** A trace event can identify an instruction deep inside a
    [[raw-access|raw access]]. We locate the start of the same
    visit even if an earlier branch skipped some of the code.
    The preceding [[check]] then supplies the access permission
    for the address at that entry. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Machine
  Amd64Flow Amd64Access Amd64Guarded Amd64Gimso Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64LoopPointerEntry.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The static condition covers the whole access, including its
    internal labels. The permission comes from the machine state
    at the guard on this particular visit. *)
Theorem region_authorized fuel rt hs entry pre cx side size rights al raw post s why t tr n pc out :
  let prefix := guard_lines cx side size rights al in
  let code := pre ++ prefix ++ raw ++ post in
  let lo := List.length pre + List.length prefix in
  let hi := lo + List.length raw in
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  single_entry code entry lo hi = true ->
  lo <= pc < hi -> nth_error tr n = Some (Z.of_nat pc,out) ->
  exists k first,
    k <= n /\ nth_error tr k = Some (Z.of_nat lo,first) /\
    stays_inside lo hi tr (S k) n /\
    forall failure m a base c x need,
      let j := guard_start k prefix in
      let u := at_event s tr j in
      let v := at_event s tr k in
      guarded rt (flags_from hs j (List.length pre)) u prefix raw failure
        m a base c size rights al x need ->
      List.length prefix <= k /\
      (exists start, nth_error tr j = Some (Z.of_nat (List.length pre),start)) /\
      access_res m a c size rights al = Some ok /\
      get_reg S64 RAX v = a /\ get_reg S64 RCX v = base /\
      bytes v = bytes u /\ authorized m c x need v.
Proof.
  intros prefix code lo hi Run Checked Inside Seen.
  destruct (loop_visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Checked Inside Seen)
    as (k & first & Before & At & Stay).
  exists k,first. split; [exact Before|]. split; [exact At|]. split; [exact Stay|].
  intros failure m a base c x need.
  exact (visit_authorized fuel rt hs entry pre cx side size rights al raw post
    s why t tr k first failure m a base c x need Run At).
Qed.
