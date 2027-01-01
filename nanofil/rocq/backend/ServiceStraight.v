(** The caller can compute with the service result before returning.
    We check the possible sites at each fallthrough address once, so
    the caller need not predict the register values in a reply. *)
From Stdlib Require Import List Bool Arith.
From Nanofil Require Import Syntax Values Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64File Amd64Compiled Amd64AuditCompiler
  Amd64ProcedureLoop Located LocatedAllocation Gimso SelectDriver SelectWindows SelectInv
  SelectRouting SelectCompare SelectImportLane ServiceRequest.
From Backend Require ServiceImmediate ServiceGuard ServiceBack ServiceScalar SelectDynamicForm
  SelectFamilies SelectDirect SelectArith SelectExtend SelectALU SelectAdjust SelectAddress
  BufferedLet BufferedAdd BufferedInteger BufferedPlain BufferedPositionRows.
Import ListNotations.

Definition families := [SelectArith.fam_add; fam_compare; SelectExtend.fam_extend; SelectALU.fam_alu;
  SelectFamilies.fam_flight; SelectFamilies.fam_copy; SelectAdjust.fam_adjust; SelectAddress.fam_address].

(** An erased instruction can share its address with another item.
    We require every candidate to pass, including possible resumptions.
    Entry labels cannot match an executing source frame. *)
Definition candidates os md pc := filter (fun x => match SelectDriver.action x with
  | Instruction _ _ _ _ => existsb (Nat.eqb pc) (start os x :: resumes os md x)
  | Terminator _ _ => Nat.eqb pc (start os x)
  | _ => false end) (items md).

Fixpoint suffix os md count pc :=
  let xs := candidates os md pc in
  match xs with
  | [] => false
  | _ :: _ => match count with
    | O => forallb SelectFamilies.fam_return xs
    | S k => forallb (fun x => if existsb (fun fam => fam x) families
        then suffix os md k (pc + length (emitted x)) else false) xs
    end
  end.

Definition check os md count x := match count with
  | O => ServiceImmediate.check x
  | S _ => suffix os md count (finish os x) end.

Lemma candidate os md y z pc lab body jump : SelectDriver.site os md y z pc ->
  lf_at (lc_frame z) = Exec lab body jump -> In y (candidates os md pc).
Proof.
  intros (Y & _ & _ & At) Point. apply filter_In. split; [exact Y|].
  unfold SelectDriver.matches in At. rewrite Point in At. destruct (SelectDriver.action y); try contradiction.
  - apply existsb_exists. exists pc. split; [|apply Nat.eqb_refl].
    destruct At as [[-> _]|[Resume _]]; [now left|now right].
  - now apply Nat.eqb_eq.
Qed.

Section Path.
Context (extra : list Values.ptr) (svc : OpaqueService.service) (L : LinkedIR.links)
  (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : Amd64Flow.linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a) (c : function_call).
Hypothesis Program : program_ok md ge.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Stay : forall y, In y (items md) -> SelectFamilies.fam_return y = true -> stays_on route (emitted y).

Lemma rows : Forall (BufferedLet.scalar w md os a ge route) families.
Proof.
  destruct Program as (V & P & R & _). unfold families.
  constructor; [exact (BufferedAdd.scalar_add w md os a ge route V P R Built)|].
  constructor; [exact (BufferedInteger.run_compare_by w md os a ge route V P R Built)|].
  constructor; [exact (BufferedInteger.run_extend_by w md os a ge route V P R Built)|].
  constructor; [exact (BufferedInteger.run_alu_by w md os a ge route V P R Built)|].
  constructor; [exact (BufferedPlain.flight w md os a ge route Built V)|].
  constructor; [exact (BufferedPlain.copy w md os a ge route Built V)|].
  constructor; [exact (BufferedPositionRows.adjustment_row w md os a ge route Built V)|].
  constructor; [exact (BufferedPositionRows.address_row w md os a ge route Built V P R)|constructor].
Qed.

Local Abbreviation last := (fun next i => exists y, SelectFamilies.fam_return y = true /\
  SelectDriver.site os md y next i /\ stays_on route (emitted y)).

Lemma sound count : forall z pc lab body jump,
  suffix os md count pc = true -> lf_at (lc_frame z) = Exec lab body jump ->
  (exists y, SelectDriver.site os md y z pc) -> ServiceScalar.path extra svc L w md os a ge route c count last z pc.
Proof.
  induction count as [|k IH]; intros z pc lab body jump Test Point (y & Site);
    pose proof (candidate _ _ _ _ _ _ _ _ Site Point) as Hit;
    cbn [suffix] in Test; destruct (candidates os md pc) as [|h t]; try contradiction;
    rewrite forallb_forall in Test; specialize (Test y Hit).
  - exists y. split; [exact Test|]. split; [exact Site|exact (Stay y (proj1 Site) Test)].
  - destruct (existsb (fun fam => fam y) families) eqn:Ok; [|discriminate].
    apply existsb_exists in Ok as (fam & Member & Accept). exists fam,y.
    split; [exact (proj1 (Forall_forall _ _) rows fam Member)|]. split; [exact Accept|]. split; [exact Site|].
    intros results next j v _ Fall End _ Next _ _ _ _ _ _ _.
    destruct Fall as (f & st & locals & cs & b & i & locs & rest & br & m & fuel & _ & _ & _ & out & Eq).
    subst j next. eapply IH; [exact Test|reflexivity|exact Next].
Qed.

(** The checked call determines the first site. Each scalar rule then
    supplies a site for the actual successor, even when the result
    occupies the same register as an earlier argument. *)
Theorem continues count st locals lab body jump m fuel x n eb k op idx dst p sig argv size cells need results addr tmp tail xs :
  let f := fn x in let l := cursor f st locals [] lab body jump m fuel in
  let q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs in
  let lower := cursor f (ServiceGuard.checked_store st q) locals [] lab (code q :: tail) jump m fuel in
  SelectDriver.site os md x l (start os x) -> body = Let tmp F CheckFunction [Tmp p] :: code q :: tail ->
  SelectDriver.action x = Instruction n eb k op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> check os md count x = true ->
  ServiceBack.continues extra svc L w md os a ge route c lower (continuation lower q) (call_machine c)
    (finish os x) (fun z j _ => ServiceScalar.path extra svc L w md os a ge route c count last z j).
Proof.
  intros f l q lower Site Body Act Dec Family Test.
  assert (Point : lf_at (lc_frame l) = Exec lab (Let tmp F CheckFunction [Tmp p] :: code q :: tail) jump)
    by (unfold l; rewrite Body; reflexivity).
  destruct count as [|count].
  - destruct (ServiceImmediate.site_after os md x l n eb k op idx dst p sig argv size cells need results tmp lab tail jump
      Site Point Act Dec Family Test) as (Ret & Start & Member & Next).
    split; [exists (ServiceImmediate.exit_item x n eb); now split|].
    intros ev out t next _ _ _ _ _ _ _. exists (ServiceImmediate.exit_item x n eb).
    split; [exact Ret|]. split; [apply Next; reflexivity|exact (Stay _ Member Ret)].
  - destruct (ServiceImmediate.group_after os md x l n eb k op idx dst p sig argv size cells need results tmp lab tail jump
      Site Point Act Dec Family) as (b & pre & g & post & B & E & Align & Prefix & Pick & Label & Jump & Rest & Real).
    destruct Site as (X & _ & Listed & _). rewrite Rest in Real.
    destruct (SelectDirect.call_successor os md x n eb b pre g post k op X Listed Act B E Align Prefix Pick Real)
      as ([_ Begin] & Next).
    split; [exact Begin|]. intros ev out t next _ _ _ _ _ _ _.
    apply (sound (S count) next (finish os x) lab tail jump Test eq_refl).
    apply Next; [reflexivity|]. now rewrite <- Label,<- Rest,<- Jump.
Qed.
End Path.
