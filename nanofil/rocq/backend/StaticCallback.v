(** A static table can hold the only reference to a function. The
    second file publishes such a table before the first file starts.
    Its warm [[getter]] cache forces the caller to retain the table,
    so the [[capability]] in its shadow must name a registered function. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Amd64Published Asm Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64Poll
  Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks
  Amd64GetterCache SelectTerms SelectRep Gimso SelectHeap SelectFootprint SelectRuntime SelectCall.
From Backend Require PlainHandles.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require ResolutionControl ImageEnvironment ImageBuild FastPair.
Local Open Scope list_scope.
Definition callback := fn_name FastPair.narrow.
Definition source i := if Nat.eqb i 0 then ArenaEntry.md else
  [IFunc FastPair.narrow; IData key LLocal 8 [Sym callback 0]].
Definition text i := match force_pieces (module_code_allocated (source i)) with Some xs => output_lines xs | _ => [] end.
Definition listings := Eval vm_compute in (text O,text 1%nat).
Definition lines i := if Nat.eqb i 0 then fst listings else snd listings.
Definition names := ResolutionControl.names lines.
(** We place the function header, data header and cache at the addresses
    used below. At offset 1154 the initialization helper returns to a
    label, so we mark that label instead of the instruction after it. *)
Definition position a := match a with 1076 => 4080 | 1115 => 48 | 1121 => 16 | _ => 50000+a end.
Definition points i := map (fun r => (Z.to_pos (position (Z.pos (fst r))),xorb (Pos.eqb (fst r) 1154) (snd r))) (ResolutionControl.points lines i).
Definition labels i := map (fun r => (fst r,position (snd r))) (names i).
Definition data := ImageEnvironment.Row key (Some 1%nat) [] (ImageEnvironment.Data (Cache 16 64) false).
Definition fnrow := ImageEnvironment.Row callback (Some 1%nat) [] (ImageEnvironment.Function 4096).
Definition symbols (on:bool) := ImageEnvironment.Table labels (data::if on then [fnrow] else [])
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => [(Some ("f","c"),896,1024); (Some ("f","n"),960,1280)]) 2064.
Definition check on := ImageBuild.check (symbols on) 0 source lines points 2.
(** The old item check ignored the contents of this initializer.
    We mask it only for that check. Replay still compiles the actual
    relocation and compares every emitted line. *)
Definition previous md i rs it := ImageEnvironment.item_ok md i rs
  (match it with IData n lk a [Sym _ _] => IData n lk a [Zero 8] | _ => it end).
Definition before : bool.
Proof.
  let body := eval unfold check, ImageBuild.check, ImageBuild.check_file, ImageEnvironment.candidate in (check false) in
  let test := eval pattern ImageEnvironment.item_ok in body in
  lazymatch test with ?f _ => exact (f previous) end.
Defined.
Example tables : before = true /\ check false = false /\ check true = true.
Proof. vm_compute. repeat split. Qed.

(** The primary word at 64 and its shadow at 96 both point to the
    function object. Neither word changes when we add the missing row. *)
Definition obj := mkRegion (global_id 64) 72 GlobalData Live.
Definition mem0 := mkMem (fun x => if x =? 65 then 16 else 0) [obj]
  (fun a => if a =? 64 then Fn callback else CNone) (fun _ => None).
Definition state := set_bytes (fun x => match x with
  | 16 | 24 => 64 | 48 => 72 | 56 => 96 | 65 | 97 | 4081 | 4089 => 16 | 4094 => 131
  | _ => bytes ArenaEntry.s x end) ArenaEntry.s.
Definition root := mkFunctionCall (call_label ArenaEntry.c) ArenaEntry.f [] mem0 state.
Example physical : arrays_of state (global_id 64) = 96 /\ word_at state 64 = 4096 /\ word_at state 96 = 4096 /\ function_header state 4096.
Proof. vm_compute; repeat split; easy. Qed.
Definition w on := ImageEnvironment.view_of (symbols on) O
  (SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True) (fun _ _ => True) (fun _ _ => released)
    (fun _ => (64,64)) (fun _ => None) [] 2064 (fun _ => None) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0)).
(** Both cache words are nonzero. Any proposed entry proof must
    therefore account for the function pointer in the retained table. *)
Example refused : ~ ready (w false) ArenaEntry.md root.
Proof.
  intro R. destruct (initial_call _ _ _ R) as [[_ (spec & u & _ & _ & _ & _ & (_ & (K & _ & _ & _ & _ & _ & Cache0 & _ & [_ Shadow] & _) & _) & _)] _].
  destruct (Cache0 key (Cache 16 64) false eq_refl) as (_ & _ & Warm).
  destruct (Warm ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as (_ & _ & Keep & _).
  assert (Ref : shadow_ref K mem0 (arrays_of state) state 4096 (Fn callback)).
  { exists (global_id 64),obj,64. split; [exact Keep|]. vm_compute; repeat split; easy. }
  discriminate (proj1 Shadow _ _ Ref).
Qed.
(** We retain just the table. Private writes to the stack or thread
    record cannot change the table, its shadow or the function header. *)
Definition keep := plain (fun b => b = global_id 64).
Lemma pos a : pointer_position (addr (global_id 64)) obj a -> a = 64.
Proof. intros [L [H _]]. change (64 <= a) in L. change (a+8 <= 72) in H. lia. Qed.
Lemma outside_read t a : private_change state state t ->
  (48 <= a <= 96 \/ 4080 <= a <= 4088) -> read_at S64 (bytes t) a = read_at S64 (bytes state) a.
Proof.
  intros Ch Range. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply (proj1 (Ch (a+i) ltac:(
    change (~ (98304 <= a+i < 131400 \/ 144 <= a+i < 152 \/ 256 <= a+i < 768)); lia))).
Qed.
Lemma direct t a q : private_change state state t -> ~ box_at mem0 (arrays_of state) t (global_id 64) a q.
Proof.
  intros Ch (r & Found & P & _ & Align & Read). change (Some obj = Some r) in Found. injection Found as <-.
  apply pos in P. subst a. change (read_at S64 (bytes t) 96 = q+1) in Read.
  rewrite outside_read in Read by (assumption || lia). change (4096 = q+1) in Read. assert (q = 4095) by lia. subst q. discriminate.
Qed.
Lemma heap : private_heap state keep mem0 (fun _ => false) (arrays_of state) state.
Proof.
  intros t Map Ch. constructor; unfold keep.
  - intros b r Hb Found. change (b = global_id 64) in Hb. subst b. change (Some obj = Some r) in Found. injection Found as <-.
    assert (Flag : read_at S8 (bytes t) 62 = read_at S8 (bytes state) 62).
    { apply read_at_agree. intros i I. change (0 <= i < 1) in I.
      apply (proj1 (Ch (62+i) ltac:(change (~ (98304 <= 62+i < 131400 \/ 144 <= 62+i < 152 \/ 256 <= 62+i < 768)); lia))). }
    constructor.
    + reflexivity.
    + vm_compute; easy.
    + change (accessible S64 48 t = true). unfold accessible. rewrite Map. reflexivity.
    + change (read_at S64 (bytes t) 48 = 72). rewrite outside_read by (assumption || lia). reflexivity.
    + change (accessible S8 62 t = true). unfold accessible. rewrite Map. reflexivity.
    + change (Z.testbit (read_at S8 (bytes t) 62) 2 = false). now rewrite Flag.
    + change (Z.testbit (read_at S8 (bytes t) 62) 1 = false). now rewrite Flag.
    + discriminate.
    + reflexivity.
    + change (accessible S64 56 t = true). unfold accessible. rewrite Map. reflexivity.
    + change (bytes (set_reg S64 RCX (addr (global_id 64)) t)) with (bytes t). change (addr (global_id 64)-8) with 56. rewrite outside_read by (assumption || lia). reflexivity.
  - intros b r d s -> -> _ _ Bad. contradiction.
  - intros b r Hb Found x. change (b = global_id 64) in Hb. subst b. change (Some obj = Some r) in Found. injection Found as <-.
    change (64 <= x < 72 -> bytes t x = (if x =? 65 then 16 else 0) /\ 0 <= (if x =? 65 then 16 else 0) < 256).
    intro Range. rewrite (proj1 (Ch x ltac:(change (~ (98304 <= x < 131400 \/ 144 <= x < 152 \/ 256 <= x < 768)); lia))).
    destruct (Z.eq_dec x 64) as [->|N64]; [vm_compute;easy|].
    destruct (Z.eq_dec x 65) as [->|N]; [vm_compute;easy|].
    assert (x = 66 \/ x = 67 \/ x = 68 \/ x = 69 \/ x = 70 \/ x = 71) by lia.
    repeat match goal with H : _ \/ _ |- _ => destruct H end; subst; vm_compute; easy.
  - intros. rewrite Map. reflexivity.
  - intros b r Hb _. change (b = global_id 64) in Hb. subst b. split; [unfold accessible; rewrite Map; reflexivity|].
    unfold Amd64Aux.aux_address,arrays_of. change (read_at S64 (bytes t) 56 mod 2^48 = 96).
    rewrite outside_read by (assumption || lia). reflexivity.
  - intros b r Hb Found x [_ Range] d s -> Other. change (b = global_id 64) in Hb. subst b. change (Some obj = Some r) in Found. injection Found as <-.
    change (Some obj = Some s) in Other. injection Other as <-. change (96 <= x < 104) in Range.
    split; [right; change (72 <= x);lia|contradiction].
  - intros b r Hb Found a P. change (b = global_id 64) in Hb. subst b. change (Some obj = Some r) in Found. injection Found as <-.
    apply pos in P. subst a. change (shadow_on keep mem0 (fun _ => false) t 96 64 64).
    unfold shadow_on. cbv zeta. rewrite (outside_read t (96+(64-64)) Ch ltac:(lia)).
    do 5 (split; [first [unfold accessible; rewrite Map; reflexivity|vm_compute;easy]|]).
    right. left. exists callback. split; [reflexivity|]. change (function_header t 4096).
    unfold function_header,accessible. rewrite Map. rewrite (outside_read t (4096-16) Ch ltac:(lia)), (outside_read t (4096-8) Ch ltac:(lia)). vm_compute; easy.
  - intros b r Hb Found. change (b = global_id 64) in Hb. subst b. change (Some obj = Some r) in Found. injection Found as <-. reflexivity.
  - intros b a q -> Box. contradiction (direct t a q Ch Box).
  - intros k i Bad. contradiction.
  - intros k i h j Bad. contradiction.
  - intros x Bad. now elim (PlainHandles.plain_word _ _ Bad).
Qed.
Lemma pin n b : function_lower (w true) n = Some b -> b = 4096.
Proof.
  change (option_map (fun r => ptr_addr (ImageEnvironment.pointer r))
    (ImageEnvironment.alone (if name_eqb n callback then [fnrow] else [])) = Some b -> b = 4096).
  destruct (name_eqb n callback); [|discriminate]. now intros [= <-].
Qed.
Lemma cache n g flag : data_cache (w true) n = Some (g,flag) -> g = Cache 16 64 /\ flag = false.
Proof.
  change (option_map snd (ImageEnvironment.alone (if name_eqb n key then [(key,(Cache 16 64,false))] else [])) = Some (g,flag) -> g = Cache 16 64 /\ flag = false).
  destruct (name_eqb n key); [|discriminate]. now intros [= <- <-].
Qed.
Lemma high x : metadata (w true) x -> 896 <= x < 98304.
Proof.
  intros [Free|[(o & info & (k & E) & Range)|[(n & b & Found & Range)|(? & BadOpaque & _)]]]; try contradiction.
  - change (2048 <= x < 2064) in Free. lia.
  - destruct E as [E|[E|[]]]; injection E as A B C; subst; unfold sample_address in *; lia.
  - rewrite (pin _ _ Found) in Range. unfold function_bytes in Range. lia.
Qed.
Lemma apart x : protected_word (w true) state keep mem0 (arrays_of state) state x -> x < 48 \/ 104 <= x.
Proof.
  intros [R|Meta|Frame|n g flag Entry Range|g Bad|u b r a lw Change D F P NZ Lower _ Range].
  - change (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768) in R. lia.
  - pose proof (high _ Meta). lia.
  - destruct Frame as (p & o & _ & HighP & Range). change (131400+8 <= p) in HighP.
    destruct Range as [[Range|(i & [Lo _] & Range)]|(q & Aux & Range)]; try lia.
    pose proof (storage_floor _ (131400+8) p o q (131400+8) (Z.le_refl _) ltac:(lia) Aux) as Low.
    change (131400+8 <= q) in Low. lia.
  - destruct (cache _ _ _ Entry) as [-> _]. cbn [address] in Range. lia.
  - contradiction.
  - change (b = global_id 64) in D. subst b. change (Some obj = Some r) in F. injection F as <-.
    apply pos in P. subst a. change (lw = resolved u (read_at S64 (bytes u) 96)) in Lower.
    rewrite (outside_read u 96 Change ltac:(lia)) in Lower. change (lw = 4096) in Lower. lia.
Qed.
(** The added row supplies the missing lower bound for the same call.
    This proves entry readiness without assuming a runtime contract. *)
Example accepted : ready (w true) ArenaEntry.md root.
Proof.
  constructor; try solve [intro Bad; exfalso; now apply Bad].
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i [E|[]] Found. injection E as <-.
         change (Some ArenaEntry.spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|].
    exists ArenaEntry.spec, (Amd64AuditWorld.World state mem0 (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor.
      * vm_compute. easy.
      * reflexivity.
      * vm_compute. easy.
      * vm_compute. easy.
      * left. vm_compute. easy.
      * intros r Bad. contradiction.
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists keep. split; [exact heap|].
      split.
      { intros x R b r Hb F. change (b = global_id 64) in Hb. subst b. change (Some obj = Some r) in F. injection F as <-.
        change (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768) in R.
        split; [right; change (72 <= x); lia|intros [_ A]; change (96 <= x < 104) in A; lia]. }
      split.
      { apply no_frames; [reflexivity|]. apply PlainHandles.plain_roots. intros b r Hb _. change (b = global_id 64) in Hb. subst b.
        apply (registered (w true) _ _ _ _ key (Cache 16 64) false eq_refl). repeat split. }
      split; [intros n; exact I|]. split.
      { intros n g flag E. destruct (cache _ _ _ E) as [-> ->].
        split; [reflexivity|split; [reflexivity|]]. intros _ _. repeat split. exists obj. repeat split. }
      split.
      { split.
        - intros fn [E|[]] which Kind. injection E as Eq. subst fn.
          destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
            [left; reflexivity| |right; left; reflexivity|];
            intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split.
        - split; [intros o info (k & [E|[E|[]]]); injection E as A B C; subst; vm_compute; easy|].
          intros x Meta. split; [reflexivity|]. pose proof (high _ Meta).
          change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia. }
      split.
      { apply PlainHandles.plain_shadow. split; [intros lw b flag|split; intros lw n]; intros (d & r & a & -> & F & P & _ & L & C);
          change (Some obj = Some r) in F; injection F as <-; apply pos in P; subst a.
        - destruct flag; discriminate.
        - change (Fn callback = Fn n) in C. injection C as <-. change (4096 = lw) in L. now subst lw.
        - discriminate. }
      split; [|apply empty_registration]. intros x Word b r Hb F. change (b = global_id 64) in Hb. subst b. change (Some obj = Some r) in F. injection F as <-.
      pose proof (apart x Word) as A. split; [change (x < 48 \/ 72 <= x); lia|].
      split; [intros [_ R]; change (96 <= x < 104) in R; lia|].
      intros a q Box. exfalso. eapply (direct state a q); [intros; now split|exact Box].
  - exact I.
  - intros n b x Row Range. rewrite (pin _ _ Row) in Range. unfold function_bytes in Range.
    change (~ (98304 <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia.
  - intro x. change (0 <= (if x =? 65 then 16 else 0) < 256). destruct (x =? 65); lia.
  - split; intros b r F; change ((if oid_eqb (global_id 64) b then Some obj else None) = Some r) in F;
      destruct (oid_eqb _ _) eqn:E; try discriminate; apply oid_eqb_eq in E; subst b; injection F as <-; vm_compute; easy.
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[]]; discriminate|].
    intros n g flag E x. destruct (cache _ _ _ E) as [-> _].
    change (16 <= x < 32 -> ~ (98304 <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768) /\
      ~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia.
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n g sig (((h & b & d & [E|[]] & B & I) & _) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n ((h & b & d & args & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros n ((h & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[]]. contradiction.
  - intros. now split.
  - intros. now split.
  - intros. now split.
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.
