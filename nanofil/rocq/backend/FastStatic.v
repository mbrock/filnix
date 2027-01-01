(** A fast call can skip the local [[thunk]] when another file
    defines the requested symbol. The import table and the linker
    must agree on the function at that address. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews SelectCrossEntry.
From Backend Require Resolution DirectManifest NextChoice PacketManifest SelectPacket ImageRedirect PacketChoice DirectCheck LibraryChoice LibraryOffer SelectOutsideForm.
Import ListNotations.
Local Open Scope string_scope.
Section Static.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.

(** The checked export supplies the provider's label. We use that
    label for both the machine jump and the IR call. *)
Lemma resolve i D x site sig pair j : let n := site_name site in let A := files i in
  ImageRedirect.request x = Some (n,sig,site_result site,site_args site) ->
  PacketChoice.route raw locate units relocate V providers library i x = true ->
  owner n = Some j -> fast_object (shared_world V) n = Some pair -> outside_name (program A) n ->
  exists b h r dst, table A n = Some b /\
    (find_fn (env A) n = None /\ external_target (env A) n = true /\ is_free_name n = false) /\
    fn_name (callee b) = n /\ fn_ret (callee b) = Abi.result_ret (site_result site) /\
    map fst (fn_params (callee b)) = map SelectPacket.arg_class (site_args site) /\ symbol_name b = impl_symbol sig (name_text n) /\
    fast_object (active_world V i D) n = Some (sig,dst) /\ overrides files units i (SelectOutsideForm.target n sig) h r /\
    direct_route L A (files h) site b r /\ find_fn (env (files h)) n = Some (Semantics.Defined (callee b)).
Proof.
  intros n A Req Test Own Fast Outside. unfold PacketChoice.route in Test. fold owner in Test.
  pose proof (PacketChoice.numeric x) as Num. rewrite Req in Num.
  destruct (PacketChoice.packet_request x) as [[[[name [s|]] res] ys]|]; try discriminate.
  injection Num as <- <- <- <-.
  rewrite Own,Fast in Test. unfold LibraryChoice.check in Test. fold owner in Test. rewrite Req,Own in Test.
  apply andb_true_iff in Test as [Row Route].
  destruct (DirectCheck.sound files units V i D x Route) as (other & key & tag & d & args & dst & q & Found & Object & Over).
  rewrite Req in Found. injection Found as <- <- <- <-.
  destruct (DirectManifest.row_sound raw units V providers i n _ _ sig dst Outside Row Object)
    as (b & k & At & Missing & External & Free & Name & Ret & Params & Symbol & Env & Def & Ex).
  destruct (PacketManifest.same_fast raw V providers i n sig dst Object) as [Tbl Effect].
  unfold DirectManifest.export in Ex. rewrite !andb_true_iff,negb_true_iff,<-not_true_iff_false,Fin.eqb_eq,Nat.eqb_eq,!Resolution.has_spec in Ex.
  destruct Ex as [[[[Ne Unit] Global] Alias] Label].
  destruct (label_pc (code (raw k)) (impl_symbol sig (name_text n))) as [r|] eqn:Pc; [|discriminate].
  assert (Other : overrides files units i (SelectOutsideForm.target n sig) k r).
  { split; [exact Ne|]. split; [exact Unit|]. split; [exact (proj1 (proj2 (proj2 Over)))|].
    split; [exact Global|]. exists (impl_symbol sig (name_text n)). auto. }
  exists b,k,r,dst. split; [exact (eq_trans Tbl At)|]. split; [auto|]. split; [exact Name|]. split; [exact Ret|].
  split; [exact Params|]. split; [exact Symbol|]. split; [exact Object|]. split; [exact Other|]. split; [|exact Def].
  split; [|split; [exact Env|rewrite Symbol; exact Pc]].
  refine (eq_trans Effect _). change (DirectManifest.lookup raw V providers (env (raw i)) n = Some (env (raw k),callee b)).
  unfold DirectManifest.lookup. unfold DirectManifest.imports_at in At. rewrite Missing in At |- *. now rewrite At,<-Env.
Qed.
End Static.
