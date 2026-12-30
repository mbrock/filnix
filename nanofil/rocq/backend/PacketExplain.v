(** The processor records a call without recording its IR arguments. We
    classify all the calls that could explain each transfer in this example. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  SelectStack SelectMap SelectFramedSafety FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime
  PacketPlacement PacketSpace PacketLinks PacketFirst PacketStates PacketFacts PacketScan.
From Backend Require PacketRoot SelectLibrary SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import PacketReplay PacketInputs PacketHeld PacketSurvive PacketDelivery PacketIR Amd64NativeHeap.
From Backend Require SelectRetained SelectGenericSend SelectFramed OpenIR LinkedRows.
From Backend Require Import PacketAccounts PacketPost.
From Backend Require Import PacketMode PacketReceive ImageGetter.
From Backend Require Import PacketGetter.
Definition describes d pc s (rest : list (@suspended 2)) caller D c : Prop := match d with
  | Home => rest = [] /\ caller = src /\ D = empty_frame /\ c = first
  | Getter => caller = src /\ c = first /\ exists f, rest = [f] /\ base_frame f 202 /\ get_state pc s (accepts f)
  | Leaf => caller = dst /\ exists hs m0 f, rest = [f] /\ base_frame f 297 /\ c = targetcall hs xs m0 /\ m_regions m0 = [] /\
      (exists si C th, asked hs si binding xs m0 C th D) /\ forall ks, accepts f (answer ks)
  end.
Definition file_of d := match d with Home => src | _ => dst end.
Definition justified d log i pc s := i = file_of d /\ (exists rest j D c, account log rest i j D c) /\
  forall rest j D c, account log rest i j D c -> describes d pc s rest j D c.
Lemma host log pc s : justified Home log src pc s -> account log [] src src empty_frame first.
Proof. intros (_ & (rest & j & D & c & Why) & All). destruct (All _ _ _ _ Why) as (-> & -> & -> & ->). exact Why. Qed.
Local Opaque get_in before answer.
Lemma inspect log rest i j D c : account log rest i j D c -> match log with
 | [] => rest = [] /\ j = src /\ D = empty_frame /\ c = first
 | into a pc s b t :: tail => exists R D0 origin, account tail R a a D0 origin /\
   ((exists n, overrides pair units a n b t) \/ nth_error (code (pair a)) pc = Some SelectImport.fast_line \/
    (exists site0 bind vs m0 C th, let call := invoke bind vs m0 s (address_of (addr (pair a)) (S pc)) in
      SelectLibrary.generic_ask (rebind shared D0) (program (pair a)) (addr (pair a)) (table (pair a)) origin site0 bind vs m0 pc s C th D /\
      j = b /\ c = call /\ rest = Suspend a (S pc) D0 origin (generic_receives lookup (pair a) (pair b) (rebind shared D0) D C call (address_of (addr (pair a)) (S pc)) site0 vs m0) :: R) \/
    (exists n accept l, getter_route pair locate a b t n /\ nth_error (code (pair a)) pc = Some l /\ helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] /\
     getter_request pair (rebind shared D0) origin a b n l s accept /\ j = a /\ c = origin /\ rest = Suspend a (S pc) D0 origin accept :: R))
 | back a b q t :: tail => exists f j0 D0 c0, account tail (f::rest) a j0 D0 c0 /\ j = owner f /\ D = FunctionImage.saved f /\ c = parent f
 end.
Proof.
  intro Why. destruct Why.
  - repeat split.
  - do 3 eexists. split; [eassumption|left; eexists; eassumption].
  - do 3 eexists. split; [eassumption|right; left]. match goal with H : SelectCrossEdge.ask _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact (proj1 (proj2 (proj1 H))) end.
  - do 3 eexists. split; [eassumption|right; right; left]. do 6 eexists. split; [eassumption|repeat split].
  - do 3 eexists. split; [eassumption|right; right; right]. do 3 eexists. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|repeat split].
  - do 4 eexists. split; [eassumption|repeat split].
Qed.
From Backend Require PacketAsk.
Lemma getting log hs h l v : justified Home log src 201 (get_in hs) -> nth_error (code A) 201 = Some l ->
  step pair locate relocate src 201 h l (get_in hs) = Some (next dst r (Some (into src 201 (get_in hs) dst r)),v) ->
  justified Getter (into src 201 (get_in hs) dst r :: log) dst r v.
Proof.
  intros J At Step. split; [reflexivity|]. split.
  - do 4 eexists. eapply FunctionImage.get with (n:=name) (l:=ins0 "call" [plt "pizlonated_leaf"]);
      [exact (host _ _ _ J)|exact (proj1 (proj2 PacketAsk.packet_entry))|reflexivity|reflexivity|].
    eapply getter_pair_request with (b:=41040). left. split; [left; exact PacketLinks.outside|]. repeat split.
  - intros rest j D c Why. destruct (inspect _ _ _ _ _ _ Why) as (R & D0 & origin & Prev & Cases).
    destruct (proj2 (proj2 J) _ _ _ _ Prev) as (-> & _ & -> & ->).
    destruct Cases as [(n & Bad)|[Bad|[(si & b & vs & m0 & C & th & Ask & _)|(n & acc & line & Route & _ & _ & Request & -> & -> & ->)]]].
    + exact (False_rect _ (no_override _ _ _ _ Bad)).
    + discriminate.
    + destruct Ask as (_ & _ & _ & _ & _ & _ & _ & Bad & _). discriminate.
    + split; [reflexivity|]. split; [reflexivity|]. eexists. split; [reflexivity|]. split; [repeat split|].
      exact (begin_get _ _ _ _ _ _ _ Route Request At Step).
Qed.
Lemma entering log hs v : justified Home log src p (before hs) ->
  justified Leaf (into src p (before hs) dst q :: log) dst q v.
Proof.
  intro J. split; [reflexivity|]. split.
  - do 4 eexists. eapply FunctionImage.generic_push with (r:=r);
      [exact (host _ _ _ J)|exact (PacketInputs.ask hs)|exact (proj1 (proj2 PacketAsk.packet_entry))|exact (proj1 (proj2 (proj2 PacketAsk.packet_entry)))|repeat split].
  - intros rest j D c Why. destruct (inspect _ _ _ _ _ _ Why) as (R & D0 & origin & Prev & Cases).
    destruct (proj2 (proj2 J) _ _ _ _ Prev) as (-> & _ & -> & ->).
    destruct Cases as [(n & Bad)|[Bad|[(si & b & vs & m0 & C & th & Ask & -> & -> & ->)|(n & acc & line & Route & At & Bad & _)]]].
    + exact (False_rect _ (no_override _ _ _ _ Bad)).
    + discriminate.
    + change (asked hs si b vs m0 C th D) in Ask. destruct (shape _ _ _ _ _ _ _ _ Ask) as (-> & _ & _ & _ & Empty).
      pose proof (values _ _ _ _ _ _ _ Ask) as Eq. subst vs. split; [reflexivity|]. exists hs,m0. eexists.
      split; [reflexivity|]. split; [repeat split|]. split; [reflexivity|]. split; [exact Empty|]. split; [now exists si,C,th|]. intro ks. exact (receive hs ks _ _ _ _ _ _ _ Ask).
    + change (Some SelectIndirectLink.generic_line = Some line) in At. injection At as <-. discriminate.
Qed.
