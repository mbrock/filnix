(** The caller keeps its arguments until the adapter reads them.
    The callee receives the converted values. When it returns, the IR
    checks that the result fits the space the caller expects. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Amd64Machine Amd64File Amd64ProcedureLoop Amd64Flow
  Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectAdapterFrame
  Amd64StaticUsesLines SelectDriver SelectInv SelectEntry SelectGenericWords.
Import ListNotations.
Local Open Scope Z_scope.

Lemma conversion g res args xs ys : (List.length (fn_params g) <= List.length args)%nat ->
  In (fn_ret g) [RVoid; RClass W; RClass L; RClass P; RClass Double] -> convert (fn_params g) args xs = Some ys ->
  indirect_call_conv g res args xs = Some (Converted ys (pd_conv (converted_pending res (fn_ret g)))).
Proof.
  intros Enough Ret Eq. unfold indirect_call_conv. cbv zeta. rewrite length_map.
  apply Nat.ltb_ge in Enough. rewrite Enough. unfold convert in Eq.
  change (map (fun a => match a with Arg k _ => k end) (firstn (length (fn_params g)) args)) with
    (map SelectPacket.arg_class (firstn (length (fn_params g)) args)).
  rewrite Eq. destruct Ret as [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity.
Qed.

Lemma suspend ge lo f st locals b rest j cs m fuel res q n base args g xs ys first bs init :
  let e := view (lo_place lo f) st in let pd := converted_pending res (fn_ret g) in
  let saved := mkLFrame f st locals None (Exec b rest j) in
  lookup q e = Some (WPtr (mkPtr base (Fn n))) -> function_check_res ge (mkPtr base (Fn n)) = Some ok ->
  map_option (arg_x ge e) args = Some xs -> find_fn ge n = Some (Semantics.Defined g) ->
  (length (fn_params g) <= length args)%nat -> In (fn_ret g) [RVoid; RClass W; RClass L; RClass P; RClass Double] ->
  convert (fn_params g) args xs = Some ys -> length ys = length (fn_params g) ->
  fn_blocks g = first :: bs -> variadic_func g = false -> loaded (lo_place lo g) (bindings g ys) init ->
  lstep ge lo (mkLConfig (mkLFrame f st locals None (Exec b (RawCall res (Tmp q) args :: rest) j)) cs m fuel)
    (entry_state g init first ((saved,pd)::cs) m fuel).
Proof.
  intros e pd saved Q Checked Args Find Enough Ret Eq Len Blocks Fixed Load. subst e.
  set (fr := Semantics.mkFrame g (bindings g ys) (map (fun xs => (fst xs,None)) (local_objects g)) None
    (Enter (b_label first) None)).
  assert (Frame : packet_frame g (ys,xs) = Some fr).
  { unfold packet_frame. rewrite Blocks,Fixed,<- Len,Nat.ltb_irrefl,firstn_all. reflexivity. }
  eapply lstep_call with (s0:=st) (suspended:=frame_of lo saved)
    (c':=mkConfig fr ((frame_of lo saved,pd)::callers_of lo cs) m fuel);
    [apply loses_same|apply step_next|reflexivity|exact Load].
  cbn -[view lookup map_option find_fn function_check_res indirect_call_conv packet_frame]. rewrite Q.
  cbn -[view map_option find_fn function_check_res indirect_call_conv packet_frame]. rewrite Args,Checked.
  cbn -[find_fn indirect_call_conv packet_frame]. rewrite Find,(conversion g res args xs ys Enough Ret Eq).
  cbn -[packet_frame]. now rewrite Frame.
Qed.

Lemma save_adapter w md os {rt} (a : addresses rt (output_lines os)) c inner f st pt b rest j cs m fuel pl rc s u ls entry d resume :
  let outer := call_machine c in let lf := mkLFrame f st [] None (Exec b rest j) in
  let g := call_function inner in let pd := converted_pending (SelectImportLane.binding_of rc d) (fn_ret g) in
  backed c u -> call_machine inner = entry -> borrowed c inner ->
  (stack outer + 8 <= tls entry \/ tls entry + 24 <= stack entry) ->
  active_frame w md os a c s (mkLConfig (mkLFrame f st [] None pt) cs m fuel) u ->
  adapter_link md outer cs s u ls rc entry (stack_bytes (SelectHomes.stack_words g)) -> rc_framed rc = true -> frame_link rc s <> 0 ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> SelectImportLane.dynamic_home (lo_place (layout_of md) f) rc d ->
  local_objects f = [] -> adapter_window md os a lf cs rc (SelectImportLane.binding_of rc d) g entry resume -> variadic_func g = false -> returns_to w md os a c entry g ((lf,pd)::cs).
Proof.
  intros outer lf g pd Back Machine Borrow Apart State Link Framed NZ Plan Ctx Home Objects Window.
  intros Fixed. right. left. split; [exact Fixed|]. exists inner,rc,d,resume,s,u,ls. split; [now symmetry|]. split; [exact Borrow|]. split; [exact Apart|].
  split; [reflexivity|]. split; [now exists pl|]. split; [exact Home|]. split; [exact Window|].
  split; [exact Link|]. split; [exact Framed|]. split; [exact NZ|]. split; [exact Back|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Objects|]. split; [intros; discriminate|]. intros. destruct State. constructor; assumption.
Qed.
