(** The two files exchange a converted integer. Removing the provider
    from scope leaves the machine step unchanged, but rules out a
    cursor at the caller's instruction. This checks the offer only.
    The example lacks the callee's origin records, so it fails the
    inventory check that the full handler requires. *)
From Stdlib Require Import List ZArith String Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64ProcedureLoop Amd64File SelectTerms SelectRuntime
 SelectImport SelectCrossEdge FunctionImage ImageExtended FastPair FastEntry FastFrame FastReplay.
From Backend Require Hit HitCursor NativeEntry BufferedOrigin Separate.
Import ListNotations.
Definition provider (_:name) := Some j.
Definition alone (z:Fin.t 2) := if Fin.eq_dec z i then true else false.
Lemma tag : HitCursor.tag_checked files locate V link i u.
Proof.
 exists provider,[fn_name narrow],false,(site_result site),(site_args site),sig.
 split.
 - intros n z f t x Eq _ Found Obj. injection Eq as <-.
   change (fast_object w n = Some (t,x)) in Obj.
   unfold w in Obj. cbn [fast_object] in Obj. destruct (name_eqb n (fn_name narrow)) eqn:E;try discriminate.
   apply term_eqb_eq in E. subst n. injection Obj as <- <-.
   change (Some (Semantics.Defined narrow) = Some (Semantics.Defined f)) in Found. injection Found as <-. now split.
 - split.
   + intros n x Lower. change (function_lower w n = Some x) in Lower. unfold w in Lower. cbn [function_lower] in Lower.
     destruct (name_eqb n (fn_name narrow)) eqn:E;try discriminate. apply term_eqb_eq in E. now left.
   + vm_compute;repeat split.
Qed.
Lemma selected : exists accept, HitCursor.offer files locate no_reloc V link first (fun _ => true) i empty_frame first p u j 5 accept.
Proof.
 eexists. split.
 - split;[reflexivity|]. split.
   + split;[reflexivity|]. intros z Ne. unfold files. destruct (Fin.eq_dec z i);[congruence|reflexivity].
   + split;[unfold FileCuts.pushable;vm_compute;repeat split;lia || discriminate || reflexivity|]. split;[vm_compute;discriminate || reflexivity|exact tag].
 - exists saved_bytes,child,receipt. split;[exact instance|]. split;[|reflexivity].
   rewrite (flat_specialization files V link first FastReplay.no_locals). split.
   + apply room_of_requirements with (D:=saved_bytes). apply flat_locals;[reflexivity|].
     intros g [Eq|[]]. injection Eq as <-. reflexivity.
   + intros z n g flag w0 _ _ Row. discriminate.
Qed.
Theorem excluded : NativeEntry.called_at files locate units0 no_reloc V link i first j saved_bytes child BufferedOrigin.ordinary /\
 ~ HitCursor.cursor files locate units0 no_reloc V link first alone i empty_frame first p u.
Proof.
 split;[exact (proj1 Separate.separate)|]. intro C.
 assert (Line : nth_error (code (files i)) p = Some fast_line) by reflexivity.
 assert (Step : FunctionImage.step files locate no_reloc i p (fun _ => false) fast_line u = Some (next j 5 (Some (into i p u j 5)),sent)).
 { assert (Away : foreign files locate no_reloc i fast_line u = Some (j,5%nat)) by (vm_compute;reflexivity).
   unfold FunctionImage.step. rewrite Away. unfold enter_local.
   match goal with |- context[if ?test then _ else _] => assert (T : test = true) by (vm_compute;reflexivity); rewrite T end.
   reflexivity. }
 destruct (HitCursor.focus files locate units0 no_reloc V link first alone i empty_frame first p u _ _ _ _ C Line Step)
  as (accept & [(There & _) _] & _). discriminate.
Qed.
