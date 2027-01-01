(** A buffered call and its return address share an allocated item.
    The caller can start the call only at the first line. We check
    the status instruction at the return address so that the ordinary
    register continuation cannot enter the call a second time. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout EmitObject Emit Regs Fuse Amd64Word Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64LoopGuard Amd64AuditWorld Amd64AuditInterface
  Amd64AuditCompiler Amd64Compiled Amd64Survives Amd64StaticUsesLines Amd64AllocatedHome Amd64Labels
  Amd64EmitListing Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment
  SelectStack SelectCall SelectReturn SelectEntry SelectInstall SelectHomes SelectDriver SelectInv
  SelectRetained ResultArea ResultExit SelectBuffer SelectCopy SelectWindows SelectLayout SelectTerms
  SelectRouting SelectReservation SelectRoutes.
From Backend Require SelectSavedDriver SelectSavedSuspend SelectSavedSend SelectSavedBuffer SelectSavedStatus
  SelectSavedBody SelectFamilies SelectMapEntry SelectLocalPrefix SelectLibraryRoom SelectDirect SelectInvoke.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module D := SelectSavedDriver.
Module S := SelectSavedSuspend.

Definition image_ok g p r n ws :=
  match SelectSavedBuffer.image_for g p r with
  | None => false
  | Some im => let src := SelectSavedBody.actual g n in
    (buffer_bytes n + ResultArea.packet n ws + 16 + Z.max 0 (depth r) <=? stack_slack) &&
    parameters im (allocated_placement g p r) src (incoming_registers p) &&
    fits_signed S32 (depth r) && SelectSavedBuffer.checked r im && origin_image g r im &&
    free_homes r (allocated_placement g p r) && SelectMapEntry.check_entry_slots r p im src
  end.

Definition child md g n ws :=
  let sy := module_symbols md in
  match local_objects g, fn_blocks g, lower_function sy g with
  | [], mkBlock _ [] _ _ :: _, Some p =>
    match allocated_context sy g p with
    | Some r => negb (setjmp_func g) && image_ok g p r n ws
    | None => false end
  | _,_,_ => false end.

(** A register return tests AL. A buffered return compares a byte
    on the stack. Either sequence may start by releasing arguments. *)
Definition status code pc := match nth_error code pc with
  | Some (Ins "cmp" _ _) => true
  | Some (Ins "add" _ _) => match nth_error code (S pc) with Some (Ins "cmp" _ _) => true | _ => false end
  | _ => false end.

Lemma different code pc rc pop ch : status code pc = true ->
  placed_at code pc (release pop ++ rfast_result rc Registers ch) -> False.
Proof.
  unfold status,release. destruct (pop >? 0) eqn:Pop; intros Test Here.
  - apply placed_cons in Here as [First More]. rewrite First in Test.
    destruct ch; apply placed_cons in More as [Next _]; rewrite Next in Test; discriminate.
  - destruct ch; apply placed_cons in Here as [First _]; rewrite First in Test; discriminate.
Qed.

Definition window_ok os md x (lines : list line) :=
  let next := (start os x + List.length lines)%nat in
  match resumes os md x with
  | [j] => Nat.eqb j next && Nat.ltb j (finish os x) && status (output_lines os) j
  | _ => false end.

Lemma window_spec os md x lines : window_ok os md x lines = true ->
  exists j, resumes os md x = [j] /\ j = (start os x + List.length lines)%nat /\
    (j < finish os x)%nat /\ status (output_lines os) j = true.
Proof.
  unfold window_ok. destruct (resumes _ _ _) as [|j [|k tail]]; try discriminate.
  rewrite !andb_true_iff,Nat.eqb_eq,Nat.ltb_lt. intros [[Eq Lt] Test]. now exists j.
Qed.

Definition equal_actions (xs ys : list Plan.action) : {xs = ys} + {xs <> ys}.
Proof.
  assert (Names : forall n m : name, {n = m} + {n <> m}).
  { intros n m. destruct (term_eqb n m) eqn:E; [left; now apply term_eqb_eq|right; intro Eq; subst m; now rewrite term_eqb_refl in E]. }
  repeat first [apply Names | apply Z.eq_dec | apply Bool.bool_dec | decide equality].
Defined.

Definition shape (xs : list Plan.action) := match xs with
  | [_;_;AInvoke (TImplementation _ tag) (Buffer n) _;AResult _ (ChSlots ks);_] => Some (tag,n,ks)
  | _ => None end.

Definition check os md allow x := match action x with
  | Instruction block eb off (EPlain _ (PAbi acts)) =>
    match nth_error (fn_blocks (fn x)) block, shape acts with
    | Some b, Some (tag,n,ks) =>
      match SelectDirect.call_suffix b eb off with
      | Call (CTuple rs) (Global name) args :: rest =>
        match lower_inst (module_symbols md) [] nm_empty (FPlain (Call (CTuple rs) (Global name) args)) with
        | Some (PAbi actual) => if equal_actions actual acts then
          rc_framed (context x) && (allow || match local_objects (fn x) with [] => true | _ => false end) &&
          (match rest with Loc _ _ :: _ => false | _ => true end) &&
          (match SelectLocalPrefix.declarations rest with [] => true | _ => SelectLibraryRoom.nesting md end) &&
          existsb (fun it => match it with
            | IFunc g => name_eqb name (fn_name g) &&
              (if equal_actions acts (S.actions g tag n args (ChSlots ks)) then
                child md g n (fast_args args) && window_ok os md x
                  (SelectSavedSend.setup (context x) n (fast_args args) ++ [area_call (fn_name g) tag])
               else false)
            | _ => false end) md else false
        | _ => false end
      | _ => false end
    | _,_ => false end
  | _ => false end.

(** The sole return address follows the push. No other item can
    supply a cut between the reservation and that address. *)
Lemma interior os md x lines : force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> window_ok os md x lines = true ->
  forall j, (start os x < j < start os x + List.length lines)%nat -> cuts os md j = false.
Proof.
  intros Built X Check j Range. destruct (window_spec _ _ _ _ Check) as (k & Eq & -> & Lt & _).
  apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
  unfold window. rewrite Eq,Nat.sub_diag. cbn [skipn find].
  rewrite (proj2 (Nat.ltb_lt (start os x) (start os x + List.length lines)%nat) ltac:(lia)),length_firstn.
  unfold finish in Lt. lia.
Qed.

Section Site.
Context {rt os} (a : addresses rt (output_lines os)) (w : SelectRuntime.world) (md : Syntax.module)
  (ge : genv) (allow : bool) (mode : routing a).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.

(** At an instruction site the arriving and promoted phases have the
    wrong source position. A register resume has the wrong status
    test. The running phase therefore supplies the active frame. *)
Lemma running_site x block eb off op lines c l pc u :
  action x = Instruction block eb off op -> window_ok os md x lines = true ->
  site os md x l pc -> inv_by w md os a ge allow mode c l pc u ->
  pc = start os x /\ instruction_at x block eb off op (lf_at (lc_frame l)) /\ frame_ready l /\
  exists parent, borrowed c parent /\ active_frame w md os a c (call_machine parent) l u.
Proof.
  intros Act Check (X & Fn & List & Match) [_ _ _ _ _ _ Phase _ _ _ _].
  destruct (window_spec _ _ _ _ Check) as (j & Resumes & _ & Inside & Test).
  unfold matches in Match. rewrite Act in Match.
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Frame [base State] [y [Y Start]]|
    l pc u caller d Resume [_ (pop & _ & [Here _] & _)] _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct (lf_at (lc_frame l)) as [|label [pred|]|] eqn:Pt; try contradiction.
    destruct Match as [[Eq At]|[Bad _]].
    + split; [exact Eq|]. split; [exact At|]. split; [exact Frame|].
      destruct (SelectInvoke.current_call w md os a c base _ _ (continuation _ _ _ _ _ _ _ _ State))
        as (parent & -> & [Same|[Borrow _]]); exists parent; split; auto. now left.
    + subst pc. exfalso. apply (SelectFamilies.fresh_cut md os Built y Y). exists x. split; [exact X|].
      split; [exact Bad|]. rewrite Resumes in Bad. destruct Bad as [<-|[]]. exact Inside.
  - destruct (lf_at (lc_frame l)) as [|label [pred|]|]; try contradiction.
    destruct Match as [[-> _]|[Bad _]].
    + now elim (SelectFamilies.fresh_cut md os Built x X).
    + rewrite Resumes in Bad. destruct Bad as [<-|[]]. exact (False_rect _ (different _ _ _ _ _ Test Here)).
Qed.

(** Alignment counts instructions after removing source locations.
    We put back the leading locations and require the next real
    instruction to start the continuation saved by the caller. *)
Theorem packet x block eb off idx b rs g tag n args ks rest c l pc u :
  let call := Call (CTuple rs) (Global (fn_name g)) args in
  let acts := S.actions g tag n args (ChSlots ks) in
  let lines := SelectSavedSend.setup (context x) n (fast_args args) ++ [area_call (fn_name g) tag] in
  action x = Instruction block eb off (EPlain idx (PAbi acts)) -> nth_error (fn_blocks (fn x)) block = Some b ->
  SelectDirect.call_suffix b eb off = call::rest -> real_head rest ->
  lower_inst (module_symbols md) [] nm_empty (FPlain call) = Some (PAbi acts) ->
  rc_framed (context x) = true -> (allow = false -> local_objects (fn x) = []) ->
  (SelectLocalPrefix.declarations rest <> [] -> SelectLibraryRoom.nesting md = true) ->
  In (IFunc g) md -> child md g n (fast_args args) = true -> window_ok os md x lines = true ->
  site os md x l pc -> inv_by w md os a ge allow mode c l pc u -> D.packet a w md allow x c l pc u.
Proof.
  intros call acts lines Act B Source Head Lower Framed Caller Nest G Child Window Site Inv.
  destruct (running_site _ _ _ _ _ _ _ _ _ _ Act Window Site Inv) as (-> & At & Frame & parent & Borrow & Active).
  destruct Site as (X & Fn & List & _).
  pose proof (position_lines _ _ _ _ _ List _ _ _ (instruction_position os _ _ _ _ _ _ Act At)) as Placed.
  destruct At as (blk & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (SelectDirect.call_source _ _ _ _ _ _ _ _ Align Prefix Pick eq_refl)
    as (lead & i & trail & Src & Skip & Trail & Tail).
  rewrite Source in Tail. injection Tail as Step Rest. subst i.
  pose proof Head as Real. rewrite Rest in Head. apply SelectDirect.no_prefix in Head; [subst trail|exact Trail].
  cbn [app] in Rest. rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point.
  destruct l as [[f st locals doom pt] cs m fuel]. pose proof (proj1 Frame) as Doom.
  cbn [lc_frame lf_fn lf_doomed lf_at] in Fn,Doom,Point. subst f doom pt.
  assert (Code : emitted x = lines ++ SelectSavedStatus.suffix (context x) n (fast_args args) ks).
  { unfold emitted. rewrite Act. unfold lines,SelectSavedSend.setup. rewrite <- app_assoc.
    exact (SelectSavedStatus.emitted (context x) (eb_label eb) (Text.decimal idx) (fn_name g) tag n (fast_args args) ks). }
  unfold child in Child. destruct (local_objects g) eqn:Free; [|discriminate].
  destruct (fn_blocks g) as [|[name phis insts jump] bs] eqn:Blocks; [discriminate|].
  destruct phis; [|discriminate]. destruct (lower_function _ _) as [p|] eqn:P; [|discriminate].
  destruct (allocated_context _ _ _) as [r|] eqn:R; [|discriminate].
  rewrite andb_true_iff,negb_true_iff in Child. destruct Child as [Plain Image].
  refine (D.packet_at_site a w md allow x c parent st locals cs b (flat_map source pre) lead rs g args rest m fuel u
    eb idx [] nm_empty tag n ks G Plain (nth_error_In _ _ B) _ Skip (nth_error_In _ _ E) _ Lower _ _ Framed Free Caller
    (fun _ => Nest) _ _ Borrow Frame Active _ (interior _ _ _ _ Built X Window)).
  - rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. now rewrite Src,<- !app_assoc,Rest.
  - rewrite (proj1 (proj2 (proj2 (proj2 Align)))),flat_map_app. apply in_or_app. right. cbn [flat_map]. rewrite Pick. now left.
  - unfold emitted in Placed. rewrite Act in Placed. exact Placed.
  - exists idx,tag,(ChSlots ks),[],nm_empty,block,eb,b,pre,group,post,off.
    split; [cbn [lc_frame lf_store lf_locals]; now rewrite Rest|]. split; [exact X|]. split; [exact Act|].
    split; [exact B|]. split; [exact E|]. split; [exact Align|]. split; [exact Prefix|]. split; [exact Pick|].
    split; [now rewrite <- Rest|]. split; [rewrite Src; apply in_or_app; right; now left|exact Lower].
  - intros first tail Eq. rewrite Blocks in Eq. now injection Eq as <- <-.
  - intros pl rc Plan Ctx. rewrite P in Plan. injection Plan as <-. rewrite R in Ctx. injection Ctx as <-.
    unfold image_ok in Image. destruct (SelectSavedBuffer.image_for _ _ _) as [im|] eqn:I; [|discriminate].
    rewrite !andb_true_iff,Z.leb_le in Image. destruct Image as [[[[[[Size Params] Fits] Saved] Origin] Homes] Map].
    split; [exact Size|]. exists im. repeat split; assumption.
  - rewrite Code in Placed. exact (proj1 (placed_split _ _ _ _ Placed)).
Qed.
End Site.

(** The check reads the source call and repeats its lowering. Both
    the emitted actions and the chosen child must agree with that
    result. The driver supplies the site and invariant at each cut. *)
Theorem covered {rt os} (a : addresses rt (output_lines os)) hs E w md ge allow enabled allowed x :
  force_pieces (module_code_allocated md) = Some os -> check os md allow x = true ->
  D.covered a hs E w md ge allow enabled allowed x.
Proof.
  intros Built. unfold check. destruct (action x) as [| |block eb off op| |] eqn:Act; try discriminate.
  destruct op as [idx [|acts]|]; try discriminate.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate].
  destruct (shape acts) as [[[tag n] ks]|] eqn:Shape; [|discriminate].
  destruct (SelectDirect.call_suffix _ _ _) as [|i rest] eqn:Source; [discriminate|].
  destruct i as [| | | |[| |rs] [| |name] args| | | | | |]; try discriminate.
  destruct (lower_inst _ _ _ _) as [[|actual]|] eqn:Lower; try discriminate.
  destruct (equal_actions actual acts) as [->|]; [|discriminate].
  rewrite !andb_true_iff. intros [[[[Framed Caller] Head] Nest] Found].
  apply existsb_exists in Found as ([g| | |] & G & Found); try discriminate.
  apply andb_true_iff in Found as [Name Found]. apply term_eqb_eq in Name. subst name.
  destruct (equal_actions acts _) as [Eq|]; [|discriminate]. subst acts.
  apply andb_true_iff in Found as [Child Window]. right. right. right. split.
  - exists block,eb,off,idx,g,tag,n,args,ks. exact Act.
  - intros c l pc u _ _ Site Inv.
    refine (packet a w md ge allow (FileRun a hs) Built x block eb off idx b rs g tag n args ks rest c l pc u
      Act B Source _ Lower Framed _ _ G Child Window Site Inv).
    + destruct rest as [|i rest]; [exact I|]. destruct i; try exact I; discriminate.
    + intros ->. now destruct (local_objects (fn x)).
    + destruct (SelectLocalPrefix.declarations rest); [contradiction|auto].
Qed.
