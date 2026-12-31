(** The linker chooses a library entry by its printed name. We recover the
    numeric signature before applying the same contract to either caller.
    No top theorem uses this route yet. *)
From Stdlib Require Import String List Ascii ZArith Lia.
From Backend Require Import Asm Layout Text Amd64Flow Amd64ProcedureLoop Amd64File
  SelectCrossEdge FunctionImage LibraryMixed SelectImport LibraryOffer.
From Backend Require PizlonatePollProof ImageBinding BufferedOrigin BufferedEvent SelectContext SelectFramedSafety SelectImportPacket.
From Backend Require Import DeliveryDesign.
From Nanofil Require Import ExternalMachine.
From Backend Require SelectOutsideForm SelectFile.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Lemma unsigned fuel n s : prefix "-" s = false -> prefix "-" (digits fuel n s) = false.
Proof.
  revert n s. induction fuel as [|fuel IH]; intros n s H; [exact H|].
  cbn [digits]. destruct (Z.div_eucl _ _) as [q r]. destruct (q =? 0); [|apply IH].
  all: destruct (Z.to_nat r) as [|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]; reflexivity.
Qed.

Lemma signed x y : decimal x = decimal y -> x = y.
Proof.
  assert (Neg : forall n, n < 0 -> decimal n = "-" ++ decimal (-n)).
  { intros n N. unfold decimal.
    destruct (Z.ltb_spec n 0), (Z.ltb_spec (-n) 0); try lia; reflexivity. }
  assert (Pos : forall n, 0 <= n -> prefix "-" (decimal n) = false).
  { intros n P. unfold decimal. destruct (Z.ltb_spec n 0); [lia|]. now apply unsigned. }
  intros E. destruct (Z_lt_ge_dec x 0), (Z_lt_ge_dec y 0).
  - rewrite (Neg x),(Neg y) in E by lia. injection E as Eq.
    apply PizlonatePollProof.decimal_injective in Eq; lia.
  - pose proof (Pos y ltac:(lia)) as H. rewrite <- E,Neg in H by lia. destruct (decimal (-x)); discriminate.
  - pose proof (Pos x ltac:(lia)) as H. rewrite E,Neg in H by lia. destruct (decimal (-y)); discriminate.
  - apply PizlonatePollProof.decimal_injective; auto; lia.
Qed.

Lemma same_tag x y n : impl_symbol x n = impl_symbol y n -> x = y.
Proof.
  unfold impl_symbol. injection 1 as E. apply signed.
  assert (App : forall s t, list_ascii_of_string (s ++ t) =
    (list_ascii_of_string s ++ list_ascii_of_string t)%list).
  { induction s; intros; cbn; [reflexivity|now rewrite IHs]. }
  apply (f_equal list_ascii_of_string) in E. rewrite !App in E. apply app_inv_tail in E.
  apply (f_equal string_of_list_ascii) in E. now rewrite !string_of_list_ascii_of_string in E.
Qed.

Theorem buffered_thunk w rt code (a : addresses rt code) ge lib md origin how
    site b xs m k u F thread D :
  let inner := invoke b xs m u k in let child := SelectTerms.call_machine inner in let args := ExternalMachine.site_args site in
  per_entry (extra:=extra) w a ge lib md origin how -> identified w a ge lib site b u ->
  SelectContext.continuation F = k ->
  SelectRep.limit child <= SelectRep.stack child + 2 * SelectImportPacket.import_pop args + SelectImportPacket.import_alloc args + 40 ->
  SelectContext.wire F = SelectRep.args_of (callee b) -> SelectFramedSafety.valid_context w F inner ->
  SelectContext.entered F w inner -> BufferedOrigin.fast w md origin how F inner ->
  registered_at w thread inner F D -> answer (extra:=extra) rt w ge site xs m F D inner k u (symbol_name b).
Proof.
  intros inner child args Grant Id Cont Limit Wire Valid Enter FastSource Reg.
  apply (Grant site b xs m k u F thread D); [|exact Reg].
  destruct Id as ((r & Row & Key & Fast & _ & Word & Ext & Params & Result) & Find & External & Free &
    Name & Fixed & Ret & Args & (sig & Tag & Sym) & Lower & Addr & Access & Entry).
  rewrite Word,Key in Entry. rewrite Key in Ext,Sym.
  split.
  - exists r. split; [exact Row|]. split.
    + unfold tag_ok. rewrite Tag. apply Z.eqb_eq. symmetry. exact (same_tag _ _ _ Sym).
    + do 6 (split; [assumption|]). right. repeat (first [assumption|split]).
  - do 12 (split; [assumption|]). exact FastSource.
Qed.

Theorem thunk_corollary w rt code (a : addresses rt code) ge lib md origin :
  per_entry (extra:=extra) w a ge lib md origin BufferedOrigin.ordinary -> LibraryOffer.contract (extra:=extra) w a ge lib md origin.
Proof.
  intros Grant site b xs m pc u F thread D
    (Id & _ & _ & Cont & Limit & Wire & Valid & Enter & Prov) k inner Reg.
  apply (buffered_thunk w rt code a ge lib md origin BufferedOrigin.ordinary site b xs m k u F thread D);
    try assumption.
  apply BufferedOrigin.fast_fixed; [|exact Prov].
  exact (BufferedEvent.fixed _ _ _ (proj1 (proj2 Prov))).
Qed.

(** The theorem covers the call that passes the handler to `atexit`, until that call returns or stops. It makes no claim about the handler's own run, which the library starts after `main` returns or inside `exit`. *)
Theorem direct_delivery {count} files locate units relocate i w L origin how p u site b xs m F thread D lib r :
  let A := files i in let n := site_name site in let name := SelectOutsideForm.target n (signature r) in
  let l := ins0 "call" [sym name] in let k := address_of (addr A) (S p) in
  let inner := invoke b xs m u k in
  @admitted count files locate units relocate i w L origin how p u site b xs m F thread D lib r ->
  per_entry (extra:=extra) w (addr A) (env A) lib (program A) origin how ->
  foreign files locate relocate i l u = None /\ outside_call files locate relocate i l = Some (key n r) /\
  forall h, let run := file_step (addr A) h p (routed_line files locate relocate i l) u in
    (exists v, run = Some (Go (S p),v) /\ receive (extra:=extra) w (env A) site xs m F D inner k v) \/
    (exists why, run = Some (Halt (RuntimeStop (key n r) why),u) /\
      SelectFile.runtime_exception (RuntimeStop (key n r) why) u).
Proof.
  intros A n name l k inner
    (Row & _ & _ & Bound & _ & _ & _ & Entry & Reg) Grant.
  pose proof (Grant site b xs m k u F thread D Entry Reg) as Answer.
  destruct Entry as [(s & Found & _ & Key & _ & _ & _ & Ext & [Miss (service & Seen & Plain & Other & _)] & _) _].
  rewrite Row in Found. injection Found as <-. rewrite Ext in Seen. injection Seen as <-.
  destruct (ImageBinding.reroutes _ _ _ _ _ _ _ Bound) as (y & Route & At & Native).
  rewrite Ext in At. injection At as <-. split; [exact (ImageBinding.missed _ _ _ _ _ _ _ u Bound)|].
  split; [exact Route|]. intros h. unfold l,name,n,routed_line. rewrite Route,external_plt,Plain
    by (try exact Other; try exact Native; exact (proj2 (@external_linked _ _ (addr (files i)) _ _ Ext))).
  unfold answer in Answer. rewrite Key in Answer. unfold helper_result,without_return,runtime_stop.
  destruct (call_helper _ _ _) as [v|] eqn:Call.
  - left. exists v. split; [reflexivity|exact Answer].
  - destruct Answer as (why & Halt & Allowed). right. exists why. now rewrite Halt.
Qed.
End PrivateRoots.
