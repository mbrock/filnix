(** A [[getter]] can supply a generic entry for a fixed or a variadic
    function. We check every direct call in the reader before offering
    the runtime a contract for that name. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews
  SelectPacket LibraryMixed LibraryGeneric.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint ImageRedirect LibraryOffer SelectLibrary.
From Backend Require Provider Catalog.
Import ListNotations.

Inductive tail_policy := ExactArgs | ModeWord | FormatArgs.
Local Open Scope string_scope.
Definition registration n lib version :=
  if String.eqb lib Catalog.dso then
    match find (fun row => term_eqb n (TAtom (fst row))) Catalog.declarations with
    | Some (s,(W,ks,var,v)) => if String.eqb v version then
        if var then match s with
          | "open" | "open64" => Some (ks, ModeWord)
          | "fprintf" => Some (ks, FormatArgs)
          | _ => None end
        else Some (ks, ExactArgs)
      else None
    | _ => None end
  else None.
Definition no_mode args := match args with
  | [Arg P _; Arg W (Const flags)] =>
      Z.eqb (Z.land flags 64) 0 && negb (Z.eqb (Z.land flags 4259840) 4259840)
  | _ => false end.
Definition tail_ok policy args (tail : list class) := match policy,tail with
  | ExactArgs,[] | ModeWord,[W] | FormatArgs,_ => true
  | ModeWord,[] => no_mode args
  | _,_ => false end.
Definition admits r policy d args :=
  compatible r d args && SelectLibrary.generic_capable d args &&
  tail_ok policy args (skipn (List.length (params r)) (map arg_class args)).
Definition scan md n r policy := forallb (fun it => match it with
  | IFunc f => forallb (fun b => forallb (fun op => match op with
    | Call d (Global k) args => negb (term_eqb k n) || admits r policy d args
    | _ => true end) (b_insts b)) (fn_blocks f)
  | _ => true end) md.
Definition allowed r policy (args:list arg) := exists tail,
  map arg_class args = (params r ++ tail)%list /\ tail_ok policy args tail = true /\
  (exists d, Abi.result_ret d = RClass W /\ SelectLibrary.generic_capable d args = true).

Lemma checked md n r policy : result r = RClass W -> scan md n r policy = true ->
  Provider.sites md n (allowed r policy).
Proof.
  intros Result Check f block d args Fn Block CallAt. unfold scan in Check.
  apply forallb_forall with (x:=IFunc f) in Check; [|exact Fn].
  apply forallb_forall with (x:=block) in Check; [|exact Block].
  apply forallb_forall with (x:=Call d (Global n) args) in Check; [|exact CallAt].
  rewrite term_eqb_refl in Check. cbn [negb orb] in Check.
  unfold admits,compatible in Check. rewrite !andb_true_iff in Check.
  destruct Check as [[[Ret Prefix] Capable] Tail].
  destruct (DirectManifest.ret_dec _ _) as [Eq|]; [|discriminate].
  destruct (list_eq_dec _ _ _) as [Same|]; [|discriminate].
  assert (Res : Abi.result_ret d = RClass W) by now rewrite <- Eq.
  split; [exact Res|]. eexists. split; [|split; [exact Tail|now exists d]].
  rewrite Same at 1. now rewrite firstn_skipn.
Qed.

Lemma mode_required r args : params r = [P;W] -> allowed r ModeWord args ->
  no_mode args = true \/ map arg_class args = [P;W;W].
Proof.
  intros Prefix (tail & Shape & Check & _). rewrite Shape,Prefix.
  destruct tail as [|k rest]; [now left|]. right. destruct k; try discriminate.
  destruct rest; [reflexivity|discriminate].
Qed.

Lemma fixed_exact r args : allowed r ExactArgs args -> map arg_class args = params r.
Proof. intros ([|k rest] & Shape & Check & _); [now rewrite Shape,app_nil_r|discriminate]. Qed.

Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable below : id -> bool.
Variable i : id.
Variable D : footprint.
Let A := NextChoice.image raw (DirectManifest.owner providers) V i.
Let w := active_world V i D.

(** A static observation cannot show that the same header survives
    every call. The loader protects the words and the provider serves
    packets for the selected entry. *)
Lemma grant c how x n sig d args r policy lib version abort :
  Joint.choose_route raw units V providers locate relocate library below i x = Joint.generic ->
  ImageRedirect.request x = Some (n,sig,d,args) -> library i n = Some r ->
  registration n lib version = Some (params r,policy) ->
  result r = RClass W -> scan (program A) n r policy = true ->
  (forall obj key, function_lower w n = Some obj -> external_at (addr A) (destination r) = Some key ->
    generic_header w obj (destination r) /\
    Provider.service w (program A) (addr A) (env A) n r key (allowed r policy) abort) ->
  Joint.grant raw units V providers locate relocate library below i D c how x.
Proof.
  intros Route Request Row Registered Result Check Law. unfold Joint.grant. cbn zeta. rewrite Route,Request.
  pose proof (checked _ _ _ _ Result Check) as Sites.
  destruct (BufferedOrigin.buffered c) eqn:Buf; intros r' obj key Found Base Entry;
    rewrite Row in Found; injection Found as <-;
    destruct (Law obj key Base Entry) as [Header Serve]; split; [exact Header| |exact Header|].
  - exact (Provider.answer _ _ _ _ _ _ _ _ abort Sites Serve c how).
  - exact (Provider.fixed _ _ _ _ _ _ _ _ abort c Sites Serve Buf).
Qed.
End Image.
