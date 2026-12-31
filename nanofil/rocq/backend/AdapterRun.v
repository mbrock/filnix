(** Before a function asks another file for a global address, the
    garbage collector must be able to find its pointers. We run the
    generated code up to the call to the [[getter]] and check where
    the function saved its pointers and both return addresses. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Located Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectHelper
  SelectImportedExample ViewFiles ViewReady ViewCold LockHeap LockHelpers LockReady ColdOrigin AdapterFiles AdapterReady.
From Backend Require SelectCold ImageOrigin FunctionImage PlainHandles.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Abbreviation execute := (replay files locate reloc).
Definition reached := FunctionImage.reaches files locate reloc src origin.
Definition before := match execute 83 [] src 74 input with Some (_,_,_,u) => u | _ => input end.
Lemma arrived : reached [] src 42 before.
Proof.
  assert (T : match execute 83 [] src 74 input with Some ([],i,p,_) => i = src /\ p = 42%nat | _ => False end) by (vm_compute; easy).
  unfold before. destruct (execute 83 [] src 74 input) as [[[[[|e es] i] p] u]|] eqn:R; try contradiction.
  destruct T as [-> ->]. eapply replay_steps; [|exact R]. apply FunctionImage.begin_at. reflexivity.
Qed.
Definition point := mkLConfig (mkLFrame read_g (fun _ => CCap CNone) [] None
  (match fn_blocks read_g with b::_ => Exec (b_label b) (skipn 1 (b_insts b)) (b_jump b) | [] => Enter key None end)) [] memory 1.
Definition stores := fold_left (fun b av => write_at S64 b (fst av) (snd av))
  [(131392,11);(131384,12);(131376,13);(131328,0);(131336,0);(131344,0);(131352,0);
   (131360,3072);(131368,3072);(131320,61024);(131312,0);(131264,128);(131200,0);
   (131208,35072);(144,131200);(131304,0);(131216,0);(131296,0);(131224,0);
   (131288,0);(131232,0);(131280,0);(131240,0);(131272,3072);(131248,3072);(131216,3072)] (bytes input).
Lemma private_stores : private_change input input before.
Proof.
  intros x Outside. split; [|reflexivity].
  change (~ (98304 <= x < 131400 \/ 144 <= x < 152 \/ 256 <= x < 768)) in Outside.
  change (stores x = bytes input x). unfold stores. cbn [fold_left fst snd].
  unfold write_at. repeat rewrite write_bytes_outside by (cbn; lia). reflexivity.
Qed.
Lemma retained : retained_on (world_at src) AdapterFiles.caller origin point before none (fun _ => false) (arrays_of input).
Proof.
  apply retained_change_by with (v:=input); [apply source_preservation; exact admitted| |reflexivity|exact private_stores].
  constructor.
  - exact initial_input.
  - apply clean.
  - intros g Bad. contradiction.
  - intros t _ _. constructor; intros; contradiction.
  - exact first_cache.
  - intros x Meta b r Bad. contradiction.
  - apply PlainHandles.empty_shadows.
  - intros x X. split; reflexivity.
  - constructor; [intros x X|intros p cap Bad|apply PlainHandles.plain_separated; intros x X b r Bad
      |intros p o Link|intros i Bad|intros b Bad|intros k i Bad];
      try contradiction; repeat split; reflexivity.
  - intros b Bad. contradiction.
Qed.
Lemma one p o : linked_frame before (passed before) p o -> p = top before /\ o = passed before.
Proof. intro Link. induction Link as [H|p o Link [-> ->] NZ]; [auto|contradiction NZ; reflexivity]. Qed.
Lemma roots : SelectCold.entry_roots (world_at src) origin point none before.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; easy|].
  split.
  { intros p o Link. pose proof (proj1 (one p o Link)) as P. clear Link. subst p.
    change (131200 <= 131200 /\ 0 <> 131200). lia. }
  split; [split; [vm_compute; easy|split; [vm_compute; easy|split; [vm_compute; easy|now exists []]]]|].
  split; [|apply PlainHandles.plain_roots; intros b r Bad; contradiction]. split; [left; reflexivity|].
  intros p o Link. destruct (one p o Link) as [P O]. clear Link. subst p o. split; [apply Z.le_refl|].
  split; [eexists; now left|]. intros i Index. change (5 < 2^32-1 /\ 0+0 <= 5 /\ 5-0-0 <= i < 5-0) in Index. lia.
Qed.
