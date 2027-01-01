(** The same library name can occur at several calls. The provider
    sees a source instruction, but no evidence that execution reached
    it. We therefore check the result at every occurrence, including
    calls in dead blocks. This certificate only helps prove a provider
    contract. It does not restrict which images the linker accepts. *)
From Stdlib Require Import List.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax ExternalMachine.
From Backend Require Import SelectCrossEdge.
From Backend Require Abi DirectManifest Ownership.

(** A helper that ignores its arguments needs only the result class.
    In particular, this test grants no permission to read a packet. *)
Definition agrees n result op := match op with
  | Call d (Global target) _ => if term_eqb target n then
      if DirectManifest.ret_dec (Abi.result_ret d) result then true else false
    else true
  | _ => true end.

Section Image.
Context {count : nat} (raw : Fin.t count -> file).

(** Each file can contain calls to the same service. *)
Definition check n result := forallb (DirectManifest.scan_by raw (fun _ => agrees n result))
  (Ownership.enumerate count).

(** The source membership in a generic request identifies one of the
    instructions covered by the scan. *)
Theorem checked n result i site : check n result = true -> site_name site = n ->
  (exists f block, In (IFunc f) (program (raw i)) /\ In block (fn_blocks f) /\
    In (Call (site_result site) (Global (site_name site)) (site_args site)) (b_insts block)) ->
  Abi.result_ret (site_result site) = result.
Proof.
  intros Good <- (f & block & F & B & Call).
  pose proof (DirectManifest.inspect raw (fun _ => agrees (site_name site) result) i _ f block _ _ Good F B Call) as Same.
  cbn [agrees] in Same. rewrite term_eqb_refl in Same.
  destruct (DirectManifest.ret_dec _ _) in Same; [assumption|discriminate].
Qed.
End Image.
