(** This module lowers CertiRocq λANF modules prepared by [AnfLower.prepare]
    into the standalone 32-bit Software Fault Isolation intermediate
    representation of [SfiIr.v]. Register allocation, stack-frame layout,
    and structured [Backend.Asm.line] emission live in [SfiEmit.v], decoupled
    from λANF. *)

From Stdlib Require Import String ZArith List Ascii Bool.
From Nanofil Require Import Term Maps.
From Backend Require Import Text Order Asm.
From Anf Require Import AnfLower SfiIr SfiEmit.
Import ListNotations.
Local Open Scope Z_scope.

(** ## CFG generation from λANF *)

Record ncl := mkncl {
  nc_cl : cl;
  nc_tbl : list (nat * (Z * Z))  (* arity -> (lo, count) *)
}.

Record nst := mknst {
  ns_next_v : Z;
  ns_next_b : Z;
  ns_blocks : list nblock
}.

Record nbc := mknbc {
  nb_cur : Z;
  nb_cphis : list Z;
  nb_cinsts : list ninst;  (* reversed *)
  nb_env : ZMap.t nop;
  nb_root : Z;
  nb_seg : Z;
  nb_budget : Z;
  nb_ccold : bool;
  nb_fheads : ZMap.t Z      (* absorbed/root function id -> block id *)
}.

Definition nfresh_v (s : nst) : Z * nst :=
  (ns_next_v s, mknst (ns_next_v s + 1) (ns_next_b s) (ns_blocks s)).

Fixpoint nfresh_vn (n : nat) (s : nst) : list Z * nst :=
  match n with
  | O => ([], s)
  | S n' => let (k, s) := nfresh_v s in let (ks, s) := nfresh_vn n' s in (k :: ks, s)
  end.

Definition nfresh_b (s : nst) : Z * nst :=
  (ns_next_b s, mknst (ns_next_v s) (ns_next_b s + 1) (ns_blocks s)).

Fixpoint nfresh_bn (n : nat) (s : nst) : list Z * nst :=
  match n with
  | O => ([], s)
  | S n' => let (k, s) := nfresh_b s in let (ks, s) := nfresh_bn n' s in (k :: ks, s)
  end.

Definition nb_emit (ins : list ninst) (b : nbc) : nbc :=
  mknbc (nb_cur b) (nb_cphis b) (rev_append ins (nb_cinsts b))
        (nb_env b) (nb_root b) (nb_seg b) (nb_budget b) (nb_ccold b) (nb_fheads b).

Definition nb_bind (x : Z) (v : nop) (b : nbc) : nbc :=
  mknbc (nb_cur b) (nb_cphis b) (nb_cinsts b)
        (ZMap.add x v (nb_env b)) (nb_root b) (nb_seg b) (nb_budget b) (nb_ccold b) (nb_fheads b).

Definition nb_set_budget (n : Z) (b : nbc) : nbc :=
  mknbc (nb_cur b) (nb_cphis b) (nb_cinsts b)
        (nb_env b) (nb_root b) (nb_seg b) n (nb_ccold b) (nb_fheads b).

Definition nb_after (env : ZMap.t nop) (b : nbc) : nbc :=
  mknbc (nb_cur b) (nb_cphis b) (nb_cinsts b)
        env (nb_root b) (nb_seg b) 0 (nb_ccold b) (nb_fheads b).

Definition nb_next (l : Z) (phis : list Z) (cold : bool) (b : nbc) : nbc :=
  mknbc l phis [] (nb_env b) (nb_root b) (nb_seg b) (nb_budget b) cold (nb_fheads b).

Definition nfinish (b : nbc) (j : njump) (s : nst) : nst :=
  mknst (ns_next_v s) (ns_next_b s)
        (mknb (nb_cur b) (nb_cphis b) (rev (nb_cinsts b)) j (nb_ccold b) :: ns_blocks s).

Definition nop_eqb (a b : nop) : bool :=
  match a, b with
  | NV x, NV y => x =? y
  | NC x, NC y => x =? y
  | _, _ => false
  end.

Definition nval_of (c : cl) (b : nbc) (x : Z) : res nop :=
  match ZMap.find x (nb_env b) with
  | Some v => Ok v
  | None =>
      match ZMap.find x (cl_kv c) with
      | Some (KW w) => Ok (NC w)
      | Some (KInt z) =>
          if small z then Ok (NC (2 * z + 1))
          else match ZMap.find x (cl_kw c) with
               | Some w => Ok (NC w)
               | None => Err ("a constant not in the pool: " ++ decimal x)%string
               end
      | Some _ =>
          match ZMap.find x (cl_kw c) with
          | Some w => Ok (NC w)
          | None => Err ("a constant not in the pool: " ++ decimal x)%string
          end
      | None =>
          match ZMap.find x (cl_fns c) with
          | Some fi =>
              match fi_fid fi with
              | Some k => Ok (NC (2 * k + 1))
              | None => Err ("a function used as a value without a fid: " ++ decimal x)%string
              end
          | None => Err ("an unbound variable " ++ decimal x)%string
          end
      end
  end.

Fixpoint nvals (c : cl) (b : nbc) (xs : list Z) : res (list nop) :=
  match xs with
  | [] => Ok []
  | x :: xs' => let? v := nval_of c b x in let? vs := nvals c b xs' in Ok (v :: vs)
  end.

Definition nmem_op (v : nop) (vs : list nop) : bool := existsb (nop_eqb v) vs.

Definition nlive_vals (c : cl) (b : nbc) (xs : list Z) : res (list nop) :=
  let? vs := nvals c b (filter (fun x => ZMap.mem x (nb_env b)
                                         || negb (ZMap.mem x (cl_fns c) || ZMap.mem x (cl_kv c))) xs) in
  Ok (rev (fold_left (fun acc v => match v with
                                   | NC _ => acc
                                   | NV _ => if nmem_op v acc then acc else v :: acc
                                   end) vs [])).

Definition nrebind (xs : list Z) (olds news : list nop) (env : ZMap.t nop) : ZMap.t nop :=
  let pairs := combine olds news in
  fold_left
    (fun env x =>
       match ZMap.find x env with
       | Some v =>
           match find (fun p => nop_eqb (fst p) v) pairs with
           | Some (_, v') => ZMap.add x v' env
           | None => env
           end
       | None => env
       end) xs env.

Fixpoint nstore_roots (i : Z) (vs : list nop) : list ninst :=
  match vs with
  | [] => []
  | v :: vs' => NStoreRoot i v :: nstore_roots (i + 1) vs'
  end.

Fixpoint nload_roots (i : Z) (ks : list Z) : list ninst :=
  match ks with
  | [] => []
  | k :: ks' => NLoadRoot k i :: nload_roots (i + 1) ks'
  end.

Definition nseg_head (c : cl) (n : Z) (xs : list Z) (b : nbc) (s : nst) : res (nbc * nst) :=
  if n <=? 0 then Ok (b, s)
  else
    let? vs := nlive_vals c b xs in
    let (lslow, s) := nfresh_b s in
    let (lcont, s) := nfresh_b s in
    let s := nfinish b (NBranchReserve n lslow lcont vs) s in
    let (ks_slow, s) := nfresh_vn (length vs) s in
    let slow_is := nstore_roots 0 vs
                   ++ [NCallRt None "anf_lower_reserve"%string [NC n] (Z.of_nat (length vs)) true]
                   ++ nload_roots 0 ks_slow in
    let s := nfinish (nb_emit slow_is (nb_next lslow [] true b))
                     (NGoto lcont (map NV ks_slow)) s in
    let (ks, s) := nfresh_vn (length vs) s in
    let news := map NV ks in
    Ok (nb_set_budget n (nb_after (nrebind xs vs news (nb_env b))
                                  (nb_next lcont ks (nb_ccold b) b)), s).

Definition nfast_slow (ins : list ninst) (ok v : nop) (f : string) (args : list nop)
  (b : nbc) (s : nst) : nbc * nop * nst :=
  let (ls, s) := nfresh_b s in
  let (lj, s) := nfresh_b s in
  let (kr, s) := nfresh_v s in
  let (kc, s) := nfresh_v s in
  let b1 := nb_emit ins b in
  (* Branch to ls when ok == 0; fall through to lj with v. *)
  let (lf, s) := nfresh_b s in
  let s := nfinish b1 (NBranch ok lf ls) s in
  let s := nfinish (nb_next lf [] (nb_ccold b) b) (NGoto lj [v]) s in
  let s := nfinish (nb_emit [NCallRt (Some kc) f args 0 false] (nb_next ls [] true b))
                   (NGoto lj [NV kc]) s in
  (nb_next lj [kr] (nb_ccold b) b, NV kr, s).

Definition nstr_eqb_inline (a w : nop) (b : nbc) (s : nst) : nbc * nop * nst :=
  let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in
  let (k3, s) := nfresh_v s in let (k4, s) := nfresh_v s in
  let (l1, s) := nfresh_b s in let (l2, s) := nfresh_b s in
  let (l2j, s) := nfresh_b s in let (ls, s) := nfresh_b s in
  let (lj, s) := nfresh_b s in let (kr, s) := nfresh_v s in
  let b1 := nb_emit [NCmp k1 CEq a w; NAlu k2 AOr a w; NAlu k3 AAnd (NV k2) (NC 1);
                     NAlu k4 AOr (NV k1) (NV k3)] b in
  let s := nfinish b1 (NBranch (NV k4) l1 l2) s in
  let s := nfinish (nb_next l1 [] (nb_ccold b) b) (NGoto lj [NV k1]) s in
  let (ha, s) := nfresh_v s in let (na, s) := nfresh_v s in let (wa, s) := nfresh_v s in
  let (hb, s) := nfresh_v s in let (nb, s) := nfresh_v s in let (wb, s) := nfresh_v s in
  let (sa, s) := nfresh_v s in let (ea, s) := nfresh_v s in
  let (sb, s) := nfresh_v s in let (eb, s) := nfresh_v s in
  let (both, s) := nfresh_v s in let (dh, s) := nfresh_v s in
  let (dn, s) := nfresh_v s in let (df, s) := nfresh_v s in
  let (sh, s) := nfresh_v s in let (dec, s) := nfresh_v s in
  let (ok, s) := nfresh_v s in let (ew, s) := nfresh_v s in
  let (nd, s) := nfresh_v s in let (v2, s) := nfresh_v s in
  let is2 :=
    [NLoadArena ha a 0; NLoadArena na a 4; NLoadArena wa a 8;
     NLoadArena hb w 0; NLoadArena nb w 4; NLoadArena wb w 8;
     NAlu sa AAnd (NV ha) (NC 768); NCmp ea CEq (NV sa) (NC 256);
     NAlu sb AAnd (NV hb) (NC 768); NCmp eb CEq (NV sb) (NC 256);
     NAlu both AAnd (NV ea) (NV eb);
     NCmp dh CNe (NV ha) (NV hb); NCmp dn CNe (NV na) (NV nb);
     NAlu df AOr (NV dh) (NV dn);
     NCmp sh CUle (NV na) (NC 4); NAlu dec AOr (NV df) (NV sh);
     NAlu ok AAnd (NV both) (NV dec);
     NCmp ew CEq (NV wa) (NV wb); NAlu nd AXor (NV df) (NC 1);
     NAlu v2 AAnd (NV nd) (NV ew)] in
  let s := nfinish (nb_emit is2 (nb_next l2 [] (nb_ccold b) b)) (NBranch (NV ok) l2j ls) s in
  let s := nfinish (nb_next l2j [] (nb_ccold b) b) (NGoto lj [NV v2]) s in
  let (kc, s) := nfresh_v s in
  let s := nfinish (nb_emit [NCallRt (Some kc) "anf_p_str_eqb"%string [a; w] 0 false]
                            (nb_next ls [] true b))
                   (NGoto lj [NV kc]) s in
  (nb_next lj [kr] (nb_ccold b) b, NV kr, s).

Definition nselect01 (k : Z) (c : nop) (w0 w1 : Z) (s : nst) : list ninst * nst :=
  let (k1, s) := nfresh_v s in
  ([NAlu k1 AMul c (NC (w1 - w0)); NAlu k AAdd (NV k1) (NC w0)], s).

Definition nbind_bool (c : cl) (x : Z) (cv : nop) (b : nbc) (s : nst) : nbc * nst :=
  let (k, s) := nfresh_v s in
  let (ins, s) := nselect01 k cv (cl_false c) (cl_true c) s in
  (nb_bind x (NV k) (nb_emit ins b), s).

Definition nbind_comparison (c : cl) (x : Z) (r : nop) (b : nbc) (s : nst) : nbc * nst :=
  let (kl, s) := nfresh_v s in let (kg, s) := nfresh_v s in
  let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in
  let (k3, s) := nfresh_v s in let (k, s) := nfresh_v s in
  let (is1, s) := nselect01 k1 (NV kl) 0 (cl_lt c - cl_eq c) s in
  let (is2, s) := nselect01 k2 (NV kg) 0 (cl_gt c - cl_eq c) s in
  (nb_bind x (NV k)
     (nb_emit ([NCmp kl CSlt r (NC 0); NCmp kg CSgt r (NC 0)] ++ is1 ++ is2
               ++ [NAlu k3 AAdd (NV k1) (NV k2); NAlu k AAdd (NV k3) (NC (cl_eq c))]) b), s).

Definition nint_cmp (a b : nop) (bc0 : nbc) (s : nst) : nbc * nop * nst :=
  let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in
  let (kg, s) := nfresh_v s in let (kl, s) := nfresh_v s in let (kr, s) := nfresh_v s in
  nfast_slow [NAlu k1 AAnd a b; NAlu k2 AAnd (NV k1) (NC 1);
              NCmp kg CSgt a b; NCmp kl CSlt a b; NAlu kr ASub (NV kg) (NV kl)]
             (NV k2) (NV kr) "anf_p_cmp"%string [a; b] bc0 s.

Definition nint_ne (a b : nop) (bc0 : nbc) (s : nst) : nbc * nop * nst :=
  let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in let (kn, s) := nfresh_v s in
  nfast_slow [NAlu k1 AOr a b; NAlu k2 AAnd (NV k1) (NC 1); NCmp kn CNe a b]
             (NV k2) (NV kn) "anf_p_cmp"%string [a; b] bc0 s.

Definition nint_op1 (mk : nop -> nst -> list ninst * nop * nop * nst) (f : string) (a : nop)
  (b : nbc) (s : nst) : nbc * nop * nst :=
  let '(ins, ok, v, s) := mk a s in nfast_slow ins ok v f [a] b s.

Definition nmk_succ (a : nop) (s : nst) : list ninst * nop * nop * nst :=
  let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in
  let (k3, s) := nfresh_v s in let (kv, s) := nfresh_v s in
  ([NAlu k1 AAnd a (NC 1); NCmp k2 CNe a (NC 2147483647);
    NAlu k3 AAnd (NV k1) (NV k2); NAlu kv AAdd a (NC 2)], NV k3, NV kv, s).

Definition nmk_pred (a : nop) (s : nst) : list ninst * nop * nop * nst :=
  let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in
  let (k3, s) := nfresh_v s in let (kv, s) := nfresh_v s in
  ([NAlu k1 AAnd a (NC 1); NCmp k2 CNe a (NC (-2147483647));
    NAlu k3 AAnd (NV k1) (NV k2); NAlu kv ASub a (NC 2)], NV k3, NV kv, s).

Definition nmk_pred0 (a : nop) (s : nst) : list ninst * nop * nop * nst :=
  let (k1, s) := nfresh_v s in let (kd, s) := nfresh_v s in
  let (kz, s) := nfresh_v s in let (kz2, s) := nfresh_v s in let (kv, s) := nfresh_v s in
  ([NAlu k1 AAnd a (NC 1); NAlu kd ASub a (NC 2); NCmp kz CEq a (NC 1);
    NAlu kz2 AShl (NV kz) (NC 1); NAlu kv AAdd (NV kd) (NV kz2)], NV k1, NV kv, s).

Definition nmk_neg (a : nop) (s : nst) : list ninst * nop * nop * nst :=
  let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in
  let (k3, s) := nfresh_v s in let (kv, s) := nfresh_v s in
  ([NAlu k1 AAnd a (NC 1); NCmp k2 CNe a (NC (-2147483647));
    NAlu k3 AAnd (NV k1) (NV k2); NAlu kv ASub (NC 2) a], NV k3, NV kv, s).

Definition nmk_half (a : nop) (s : nst) : list ninst * nop * nop * nst :=
  let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in let (kv, s) := nfresh_v s in
  ([NAlu k1 AAnd a (NC 1); NAlu k2 AShr a (NC 1); NAlu kv AOr (NV k2) (NC 1)], NV k1, NV kv, s).

Definition nmk_double (one : bool) (a : nop) (s : nst) : list ninst * nop * nop * nst :=
  let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in
  let (k3, s) := nfresh_v s in let (kd, s) := nfresh_v s in let (kv, s) := nfresh_v s in
  ([NAlu k1 AAnd a (NC 1); NCmp k2 CSlt a (NC 1073741824); NAlu k3 AAnd (NV k1) (NV k2);
    NAlu kd AShl a (NC 1); NAlu kv (if one then AAdd else ASub) (NV kd) (NC 1)], NV k3, NV kv, s).

Definition nmk_max0 (a : nop) (s : nst) : list ninst * nop * nop * nst :=
  let (k1, s) := nfresh_v s in let (kc, s) := nfresh_v s in
  let (km, s) := nfresh_v s in let (ka, s) := nfresh_v s in let (kv, s) := nfresh_v s in
  ([NAlu k1 AAnd a (NC 1); NCmp kc CSlt a (NC 1); NAlu km ASub (NV kc) (NC 1);
    NAlu ka AAnd a (NV km); NAlu kv AOr (NV ka) (NV kc)], NV k1, NV kv, s).

Definition nmk_lowbyte (a : nop) (s : nst) : list ninst * nop * nop * nst :=
  let (k1, s) := nfresh_v s in let (kv, s) := nfresh_v s in
  ([NAlu k1 AAnd a (NC 1); NAlu kv AAnd a (NC 511)], NV k1, NV kv, s).

Definition nint_addsub (add : bool) (a b : nop) (bc0 : nbc) (s : nst) : nbc * nop * nst :=
  let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in let (kb, s) := nfresh_v s in
  let (kr, s) := nfresh_v s in let (x1, s) := nfresh_v s in let (x2, s) := nfresh_v s in
  let (x3, s) := nfresh_v s in let (ko, s) := nfresh_v s in let (kn, s) := nfresh_v s in
  let (ok, s) := nfresh_v s in
  nfast_slow
    [NAlu k1 AAnd a b; NAlu k2 AAnd (NV k1) (NC 1); NAlu kb ASub b (NC 1);
     NAlu kr (if add then AAdd else ASub) a (NV kb);
     NAlu x1 AXor a (NV kr);
     (if add then NAlu x2 AXor (NV kb) (NV kr) else NAlu x2 AXor a (NV kb));
     NAlu x3 AAnd (NV x1) (NV x2); NCmp ko CSlt (NV x3) (NC 0);
     NAlu kn AXor (NV ko) (NC 1); NAlu ok AAnd (NV k2) (NV kn)]
    (NV ok) (NV kr) (if add then "anf_p_add"%string else "anf_p_sub"%string) [a; b] bc0 s.

Definition nint_minmax (max : bool) (a b : nop) (bc0 : nbc) (s : nst) : nbc * nop * nst :=
  let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in let (kc, s) := nfresh_v s in
  let (km, s) := nfresh_v s in let (kd, s) := nfresh_v s in let (ka, s) := nfresh_v s in
  let (kv, s) := nfresh_v s in
  nfast_slow
    [NAlu k1 AAnd a b; NAlu k2 AAnd (NV k1) (NC 1);
     NCmp kc (if max then CSgt else CSlt) a b;
     NNeg km (NV kc); NAlu kd ASub a b; NAlu ka AAnd (NV kd) (NV km); NAlu kv AAdd b (NV ka)]
    (NV k2) (NV kv) (if max then "anf_p_max"%string else "anf_p_min"%string) [a; b] bc0 s.

Definition npick (vs : list nop) (ins : list nat) : list nop :=
  map (fun i => nth i vs (NC 1)) ins.

Definition nprim_inline (c : cl) (t : string) (x : Z) (vs : list nop) (b : nbc) (s : nst)
  : option (nbc * nst) :=
  let bindv r := let '(b, v, s) := r in (nb_bind x v b, s) in
  let tf (cc : ncc) (r : nbc * nop * nst) :=
    let '(b, v, s) := r in
    let (k, s) := nfresh_v s in
    nbind_bool c x (NV k) (nb_emit [NCmp k cc v (NC 0)] b) s in
  match vs with
  | [a] =>
      if String.eqb t "nf_succ"%string then Some (bindv (nint_op1 nmk_succ "anf_p_succ"%string a b s))
      else if String.eqb t "nf_pred"%string then Some (bindv (nint_op1 nmk_pred "anf_p_pred"%string a b s))
      else if String.eqb t "nf_pred0"%string then Some (bindv (nint_op1 nmk_pred0 "anf_p_pred0"%string a b s))
      else if String.eqb t "nf_neg"%string then Some (bindv (nint_op1 nmk_neg "anf_p_neg"%string a b s))
      else if String.eqb t "nf_max0"%string then Some (bindv (nint_op1 nmk_max0 "anf_p_max0"%string a b s))
      else if String.eqb t "nf_ascii_of_nat"%string then Some (bindv (nint_op1 nmk_lowbyte "anf_p_lowbyte"%string a b s))
      else if String.eqb t "nf_id"%string then Some (nb_bind x a b, s)
      else None
  | [a; a2] =>
      if String.eqb t "nf_add"%string then Some (bindv (nint_addsub true a a2 b s))
      else if String.eqb t "nf_sub"%string then Some (bindv (nint_addsub false a a2 b s))
      else if String.eqb t "nf_max"%string then Some (bindv (nint_minmax true a a2 b s))
      else if String.eqb t "nf_min"%string then Some (bindv (nint_minmax false a a2 b s))
      else if String.eqb t "nf_eqb"%string then Some (tf CEq (nint_ne a a2 b s))
      else if String.eqb t "nf_ltb"%string then Some (tf CSlt (nint_cmp a a2 b s))
      else if String.eqb t "nf_leb"%string then Some (tf CSle (nint_cmp a a2 b s))
      else if String.eqb t "nf_compare"%string then
        let '(b, r, s) := nint_cmp a a2 b s in Some (nbind_comparison c x r b s)
      else if String.eqb t "nf_ascii_eqb"%string then
        let (k, s) := nfresh_v s in Some (nbind_bool c x (NV k) (nb_emit [NCmp k CEq a a2] b) s)
      else if String.eqb t "nf_ascii_compare"%string then
        let (kg, s) := nfresh_v s in let (kl, s) := nfresh_v s in let (kr, s) := nfresh_v s in
        Some (nbind_comparison c x (NV kr)
                (nb_emit [NCmp kg CSgt a a2; NCmp kl CSlt a a2; NAlu kr ASub (NV kg) (NV kl)] b) s)
      else None
  | _ => None
  end.

Fixpoint nchain (v : nop) (cases : list (Z * Z)) (b : nbc) (s : nst) : nst :=
  match cases with
  | [] => nfinish b NUnreachable s
  | [(_, l)] => nfinish b (NGoto l []) s
  | (k, l) :: rest =>
      let (kn, s) := nfresh_b s in
      let s := nfinish b (NBranchCmp CEq v (NC k) l kn) s in
      nchain v rest (nb_next kn [] (nb_ccold b) b) s
  end.

Definition nbox_dispatch (v : nop) (boxes : list (Z * Z)) (b : nbc) (s : nst) : nst :=
  match boxes with
  | _ :: _ :: _ =>
      let (kh, s) := nfresh_v s in
      let (ko, s) := nfresh_v s in
      let b := nb_emit [NLoadArena kh v 0; NAlu ko AAnd (NV kh) (NC 255)] b in
      nchain (NV ko) boxes b s
  | _ => nchain v boxes b s
  end.

Fixpoint nsplit_arms (c : cl) (arms : list (Z * Z)) : res (list (Z * Z) * list (Z * Z)) :=
  match arms with
  | [] => Ok ([], [])
  | (t, l) :: arms' =>
      let? k := ctor_of c t in
      let? (imms, boxes) := nsplit_arms c arms' in
      if c_arity k =? 0 then Ok ((2 * c_ord k + 1, l) :: imms, boxes)
      else if 256 <=? c_ord k then Err "a boxed ordinal above 255"%string
      else Ok (imms, (c_ord k, l) :: boxes)
  end.

Definition nrole_dispatch (c : cl) (r0 : Z) (v : nop) (arms : list (Z * Z)) (b : nbc) (s : nst) : nst :=
  let has r := existsb (fun a => role_of (cl_roles c) (fst a) =? r) arms in
  let '(lu, s) :=
    if forallb has (kin_roles r0) then (0, s)
    else let (ku, s) := nfresh_b s in (ku, nfinish (nb_next ku [] true b) NUnreachable s) in
  let arm r := match find (fun a => role_of (cl_roles c) (fst a) =? r) arms with
               | Some (_, l) => l | None => lu end in
  let two w r_eq r_ne (s : nst) :=
    nfinish b (NBranchCmp CEq v (NC w) (arm r_eq) (arm r_ne)) s in
  let then_test w r_eq (s : nst) :=
    let (ln, s) := nfresh_b s in
    (nb_next ln [] (nb_ccold b) b, nfinish b (NBranchCmp CEq v (NC w) (arm r_eq) ln) s) in
  if (r0 =? r_O) || (r0 =? r_S) then two 1 r_O r_S s
  else if (r0 =? r_N0) || (r0 =? r_Npos) then two 1 r_N0 r_Npos s
  else if (r0 =? r_empty) || (r0 =? r_string) then two 1 r_empty r_string s
  else if r0 =? r_ascii then nfinish b (NGoto (arm r_ascii) []) s
  else if (r0 =? r_xI) || (r0 =? r_xO) || (r0 =? r_xH) then
    let (b2, s) := then_test 3 r_xH s in
    let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in let (k3, s) := nfresh_v s in
    let '(b3, odd, s) := nfast_slow [NAlu k1 AAnd v (NC 1); NAlu k2 AAnd v (NC 2); NAlu k3 AShr (NV k2) (NC 1)]
                                    (NV k1) (NV k3) "anf_p_odd"%string [v] b2 s in
    nfinish b3 (NBranch odd (arm r_xI) (arm r_xO)) s
  else
    let (b2, s) := then_test 1 r_Z0 s in
    let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in
    let '(b3, pos, s) := nfast_slow [NAlu k1 AAnd v (NC 1); NCmp k2 CSgt v (NC 1)]
                                    (NV k1) (NV k2) "anf_p_zpos"%string [v] b2 s in
    nfinish b3 (NBranch pos (arm r_Zpos) (arm r_Zneg)) s.

Definition nascii_insts (c : cl) (k : Z) (vs : list nop) (s : nst) : list ninst * nst :=
  let '(ins, acc, _, s) :=
    fold_left (fun r v =>
                 let '(ins, acc, i, s) := r in
                 let (kb, s) := nfresh_v s in let (ks, s) := nfresh_v s in let (ko, s) := nfresh_v s in
                 (ins ++ [NCmp kb CEq v (NC (cl_true c)); NAlu ks AShl (NV kb) (NC i); NAlu ko AOr acc (NV ks)],
                  NV ko, i + 1, s)) vs ([], NC 0, 1, s) in
  (ins ++ [NAlu k AOr acc (NC 1)], s).

Definition ncollecting (c : cl) (x : Z) (f : string) (args : list nop) (live : list Z) (e : exp)
  (b : nbc) (s : nst) : res (nbc * nst) :=
  let? lvs := nlive_vals c b live in
  let (r, s) := nfresh_v s in
  let (ks, s) := nfresh_vn (length lvs) s in
  let ins := nstore_roots 0 lvs
            ++ [NCallRt (Some r) f args (Z.of_nat (length lvs)) true]
            ++ nload_roots 0 ks in
  let env := ZMap.add x (NV r) (nrebind live lvs (map NV ks) (nb_env b)) in
  let b := nb_after env (nb_emit ins b) in
  nseg_head c (Z.min (need c e) seg_cap) (x :: live) b s.

Definition nrepresent (c : cl) (x r : Z) (vs : list nop) (live : list Z) (e : exp) (b : nbc) (s : nst)
  : res (nbc * nst) :=
  let bindv res := let '(b, v, s) := res in Ok (nb_bind x v b, s) in
  match vs with
  | [] =>
      if r =? r_xH then Ok (nb_bind x (NC 3) b, s) else Ok (nb_bind x (NC 1) b, s)
  | [a] =>
      if (r =? r_Npos) || (r =? r_Zpos) then Ok (nb_bind x a b, s)
      else if r =? r_S then bindv (nint_op1 nmk_succ "anf_p_succ"%string a b s)
      else if r =? r_Zneg then bindv (nint_op1 nmk_neg "anf_p_neg"%string a b s)
      else if r =? r_xI then bindv (nint_op1 (nmk_double true) "anf_p_xI"%string a b s)
      else if r =? r_xO then bindv (nint_op1 (nmk_double false) "anf_p_xO"%string a b s)
      else Err "a represented constructor with one field"%string
  | [a; a2] =>
      if r =? r_string then ncollecting c x "anf_p_str_cons"%string [a; a2] live e b s
      else Err "a represented constructor with two fields"%string
  | _ =>
      if r =? r_ascii then
        let (k, s) := nfresh_v s in
        let (ins, s) := nascii_insts c k vs s in
        Ok (nb_bind x (NV k) (nb_emit ins b), s)
      else Err "a represented constructor with the wrong number of fields"%string
  end.

Definition nproject (c : cl) (x r n : Z) (a : nop) (live : list Z) (e : exp) (b : nbc) (s : nst)
  : res (nbc * nst) :=
  let bindv res := let '(b, v, s) := res in Ok (nb_bind x v b, s) in
  if (r =? r_Npos) || (r =? r_Zpos) then Ok (nb_bind x a b, s)
  else if r =? r_S then bindv (nint_op1 nmk_pred "anf_p_pred"%string a b s)
  else if r =? r_Zneg then bindv (nint_op1 nmk_neg "anf_p_neg"%string a b s)
  else if (r =? r_xI) || (r =? r_xO) then bindv (nint_op1 nmk_half "anf_p_half"%string a b s)
  else if r =? r_ascii then
    let (k1, s) := nfresh_v s in let (k2, s) := nfresh_v s in
    Ok (nbind_bool c x (NV k2) (nb_emit [NAlu k1 AShr a (NC (n + 1)); NAlu k2 AAnd (NV k1) (NC 1)] b) s)
  else if r =? r_string then
    if n =? 0 then
      let (k, s) := nfresh_v s in
      Ok (nb_bind x (NV k) (nb_emit [NCallRt (Some k) "anf_p_str_head"%string [a] 0 false] b), s)
    else ncollecting c x "anf_p_str_tail"%string [a] live e b s
  else Err "a projection of a represented constructor without fields"%string.

Definition ndispatch (c : cl) (v : nop) (arms : list (Z * Z)) (b : nbc) (s : nst) : res nst :=
  match arms with
  | [] => Ok (nfinish b NUnreachable s)
  | (t, _) :: _ =>
      match ZMap.find t (cl_roles c) with
      | Some r => Ok (nrole_dispatch c r v arms b s)
      | None =>
          let? k := ctor_of c t in
          let '(has_imm, has_box, _) :=
            match ZMap.find (c_ind k) (cl_inds c) with Some i => i | None => (true, true, 0) end in
          let? (imms, boxes) := nsplit_arms c arms in
          if has_imm && has_box then
            let (li, s) := nfresh_b s in
            let (lb, s) := nfresh_b s in
            let s := nfinish b (NBranchBit0 v li lb) s in
            let s := nchain v imms (nb_next li [] (nb_ccold b) b) s in
            Ok (nbox_dispatch v boxes (nb_next lb [] (nb_ccold b) b) s)
          else if has_box then Ok (nbox_dispatch v boxes b s)
          else Ok (nchain v imms b s)
      end
  end.

Definition ntbl_lookup (nc : ncl) (n : nat) : Z * Z :=
  match find (fun p => Nat.eqb (fst p) n) (nc_tbl nc) with
  | Some (_, p) => p
  | None => (0, 0)
  end.

Fixpoint ngen (nc : ncl) (e : exp) (b : nbc) (s : nst) {struct e} : res nst :=
  let c := nc_cl nc in
  match e with
  | Econstr x t ys e' =>
      if ZMap.mem x (cl_kv c) then ngen nc e' b s
      else
      let? k := ctor_of c t in
      let ar := c_arity k in
      let r := role_of (cl_roles c) t in
      if negb (r =? r_plain) then
        let? vs := nvals c b ys in
        let? (b, s) := nrepresent c x r vs (zremove x (fv_exp e')) e' b s in
        ngen nc e' b s
      else if ar =? 0 then ngen nc e' (nb_bind x (NC (2 * c_ord k + 1)) b) s
      else
        let? (b, s) := if ar + 1 <=? nb_budget b then Ok (b, s)
                        else nseg_head c (Z.max (ar + 1) (Z.min (need c e) seg_cap)) (fv_exp e) b s in
        let? vs := nvals c b ys in
        if negb (Z.of_nat (length vs) =? ar) then Err "a constructor with the wrong number of fields"%string
        else if 256 <=? c_ord k then Err "a boxed ordinal above 255"%string
        else
          let (kx, s) := nfresh_v s in
          let b := nb_set_budget (nb_budget b - (ar + 1))
                     (nb_bind x (NV kx) (nb_emit [NAllocBox kx (ar * 1024 + c_ord k) vs] b)) in
          ngen nc e' b s
  | Eproj x t n y e' =>
      let r := role_of (cl_roles c) t in
      if negb (r =? r_plain) then
        let? a := nval_of c b y in
        let? (b, s) := nproject c x r n a (zremove x (fv_exp e')) e' b s in
        ngen nc e' b s
      else
        let? vy := nval_of c b y in
        let (kx, s) := nfresh_v s in
        let b := nb_bind x (NV kx) (nb_emit [NLoadArena kx vy (4 * (n + 1))] b) in
        ngen nc e' b s
  | Ecase x arms =>
      let? vx := nval_of c b x in
      let (ls, s) := nfresh_bn (length arms) s in
      let? s := ndispatch c vx (combine (map fst arms) ls) b s in
      (fix go (l : list (Z * exp)) (lbs : list Z) (s : nst) : res nst :=
         match l, lbs with
         | (_, e1) :: l', lb :: lbs' =>
             let? s := ngen nc e1 (nb_next lb [] (nb_ccold b) b) s in go l' lbs' s
         | _, _ => Ok s
         end) arms ls s
  | Eletapp x f _ ys live e' =>
      let? vs := nvals c b ys in
      let? lvs := nlive_vals c b live in
      let (r, s) := nfresh_v s in
      let (ks, s) := nfresh_vn (length lvs) s in
      let nr := Z.of_nat (length lvs) in
      let? call_i :=
        match ZMap.find f (cl_fns c) with
        | Some fi =>
            if negb (Nat.eqb (length (fi_xs fi)) (length vs)) then
              Err ("a call of " ++ decimal f ++ " with the wrong number of arguments")%string
            else if negb (fi_root fi =? f) then Err ("a call of the absorbed function " ++ decimal f)%string
            else Ok (NCallDirect r (fi_name fi) vs nr)
        | None =>
            let? vf := nval_of c b f in
            let n := length vs in
            let '(lo, cnt) := ntbl_lookup nc n in
            Ok (NCallInd r n lo cnt vf vs nr)
        end in
      let ins := nstore_roots 0 lvs ++ [call_i] ++ nload_roots 0 ks in
      let env := ZMap.add x (NV r) (nrebind live lvs (map NV ks) (nb_env b)) in
      let b := nb_after env (nb_emit ins b) in
      let? (b, s) := nseg_head c (Z.min (need c e') seg_cap) (x :: live) b s in
      ngen nc e' b s
  | Eapp f _ ys =>
      let? vs := nvals c b ys in
      match ZMap.find f (cl_fns c) with
      | Some fi =>
          if fi_root fi =? nb_root b then
            if negb (Nat.eqb (length (fi_xs fi)) (length vs)) then
              Err "a jump with the wrong number of arguments"%string
            else
              match ZMap.find f (nb_fheads b) with
              | Some lh => Ok (nfinish b (NGoto lh vs) s)
              | None => Err ("missing cluster head for " ++ decimal f)%string
              end
          else if negb (Nat.eqb (length (fi_xs fi)) (length vs)) then
            Err ("a call of " ++ decimal f ++ " with the wrong number of arguments")%string
          else if negb (fi_root fi =? f) then
            Err ("a call of the absorbed function " ++ decimal f)%string
          else Ok (nfinish b (NTailDirect (fi_name fi) vs) s)
      | None =>
          let? vf := nval_of c b f in
          let n := length vs in
          let '(lo, cnt) := ntbl_lookup nc n in
          Ok (nfinish b (NTailInd n lo cnt vf vs) s)
      end
  | Ehalt x =>
      let? v := nval_of c b x in
      Ok (nfinish b (NRet v) s)
  | Efun _ _ => Err "a nested Efun"%string
  | Eprim x p ys live e' =>
      if ZMap.mem x (cl_kv c) then ngen nc e' b s
      else
      let? vs := nvals c b ys in
      let? t := match ZMap.find p (cl_prims c) with
                | Some t => Ok t
                | None => Err ("an unknown primitive " ++ decimal p)%string
                end in
      match prim_kind t with
      | None => Err ("a primitive the runtime does not know: " ++ t)%string
      | Some (PInl _) =>
          match nprim_inline c t x vs b s with
          | Some (b, s) => ngen nc e' b s
          | None => Err ("a primitive with the wrong number of arguments: " ++ t)%string
          end
      | Some (PRt f ins) =>
          let (k, s) := nfresh_v s in
          ngen nc e' (nb_bind x (NV k) (nb_emit [NCallRt (Some k) f (npick vs ins) 0 false] b)) s
      | Some (PRtBool f ins) =>
          match String.eqb f "anf_p_str_eqb"%string, npick vs ins with
          | true, [a; w] =>
              let '(b, v, s) := nstr_eqb_inline a w b s in
              let (b, s) := nbind_bool c x v b s in ngen nc e' b s
          | _, _ =>
              let (k, s) := nfresh_v s in
              let (b, s) := nbind_bool c x (NV k)
                              (nb_emit [NCallRt (Some k) f (npick vs ins) 0 false] b) s in
              ngen nc e' b s
          end
      | Some (PRtCmp f ins) =>
          let (k, s) := nfresh_v s in
          let (b, s) := nbind_comparison c x (NV k)
                          (nb_emit [NCallRt (Some k) f (npick vs ins) 0 false] b) s in
          ngen nc e' b s
      | Some (PPair f g ins) =>
          let? (b, s) := if 3 <=? nb_budget b then Ok (b, s)
                          else nseg_head c (Z.max 3 (Z.min (need c e) seg_cap)) (fv_exp e) b s in
          let? vs := nvals c b ys in
          let (k1, s) := nfresh_v s in
          let (k2, s) := nfresh_v s in
          let (kp, s) := nfresh_v s in
          let b := nb_set_budget (nb_budget b - 3)
                     (nb_bind x (NV kp)
                        (nb_emit [NCallRt (Some k1) f (npick vs ins) 0 false;
                                  NCallRt (Some k2) g (npick vs ins) 0 false;
                                  NAllocBox kp (cl_pair c) [NV k1; NV k2]] b)) in
          ngen nc e' b s
      | Some (PAlloc f ins lists) =>
          let args := npick vs ins ++ (if lists then [NC (cl_nil c); NC (cl_cons c)] else []) in
          let? (b, s) := ncollecting c x f args live e' b s in
          ngen nc e' b s
      end
  | Eprim_val _ _ => Err "a primitive value (integers, floats, strings of the kernel)"%string
  end.

Definition ngen_body (nc : ncl) (fheads : ZMap.t Z) (root seg f lh : Z) (xs : list Z) (body : exp)
  (s : nst) : res nst :=
  let (ks, s) := nfresh_vn (length xs) s in
  let env := fold_left (fun env p => ZMap.add (fst p) (NV (snd p)) env)
                       (combine xs ks) (ZMap.empty nop) in
  let b := mknbc lh ks [] env root seg 0 false fheads in
  let? (b, s) := nseg_head (nc_cl nc) (Z.min (need (nc_cl nc) body) seg_cap) xs b s in
  ngen nc body b s.


Definition build_nfunc (nc : ncl) (name : string) (root : Z) (xs : list Z) (body : exp)
  (members : list fdef) : res nfunc :=
  let s := mknst 1 1 [] in
  let (lentry, s) := nfresh_b s in
  let (lroot, s) := nfresh_b s in
  let '(fheads, mheads, s) :=
    fold_left (fun acc fd =>
                 let '(fh, mh, s) := acc in
                 let (lh, s) := nfresh_b s in
                 (ZMap.add (fd_f fd) lh fh, (fd, lh) :: mh, s))
              members (ZMap.add root lroot (ZMap.empty Z), [], s) in
  let (ps, s) := nfresh_vn (length xs) s in
  let entry_b := mknb lentry [] (match ps with [] => [] | _ => [NEntryArgs ps] end)
                      (NGoto lroot (map NV ps)) false in
  let s := mknst (ns_next_v s) (ns_next_b s) [entry_b] in
  let? s := ngen_body nc fheads root 0 root lroot xs body s in
  let? (s, _) :=
    fold_left (fun acc p =>
                 let? (s, seg) := acc in
                 let '(fd, lh) := p in
                 let? s := ngen_body nc fheads root seg (fd_f fd) lh (fd_xs fd) (fd_body fd) s in
                 Ok (s, seg + 1)) (rev mheads) (Ok (s, 1)) in
  let bs := rev (ns_blocks s) in
  let ordered := filter (fun b => negb (nb_cold b)) bs ++ filter nb_cold bs in
  Ok (mknf name (length xs) ordered).

(** ## Top-Level λANF to SFI IR Lowering

    The entry point [lower_anf_to_sfi_ir] translates prepared λANF functions,
    closure dispatch tables, and pooled constants into an [SfiIr.sfi_ir_module].
    The wrappers [lower_native_chunks], [lower_native_lines], and [lower_native]
    then invoke [SfiEmit] to produce structured [Backend.Asm.line] streams or
    AT&T assembly text. *)

Definition lower_anf_to_sfi_ir_with (do_absorb : bool) (cs : list term) : res (sfi_ir_module * counts) :=
  let? pr := prepare_with do_absorb cs in
  let c := pr_cl pr in
  let tbl :=
    map (fun n =>
           let cnt := Z.of_nat (length (filter (fun fd => Nat.eqb (length (fd_xs fd)) n) (pr_esc_fds pr))) in
           (n, (pr_tbl_lo pr n, cnt))) (pr_arities pr) in
  let nc := mkncl c tbl in
  let? main_nf := build_nfunc nc "anf_run"%string 0 [] (pr_main pr) (pr_members pr 0) in
  let? funcs_r :=
    fold_left (fun acc fd =>
                 let? fs := acc in
                 let f := fd_f fd in
                 if pr_rootf pr f =? f then
                   let? nf := build_nfunc nc (pr_name_of pr f) f (fd_xs fd) (fd_body fd) (pr_members pr f) in
                   Ok (nf :: fs)
                 else Ok fs) (pr_fds pr) (Ok []) in
  let tables :=
    map (fun n =>
           let es := map (fun fd => pr_name_of pr (fd_f fd))
                         (filter (fun fd => Nat.eqb (length (fd_xs fd)) n) (pr_esc_fds pr)) in
           mksfitbl n (pr_tbl_lo pr n) es)
        (pr_arities pr) in
  let pool_ws := rev (pl_words (pr_pool pr)) in
  Ok (mksfimod main_nf (rev funcs_r) tables pool_ws, pr_counts pr).

Definition lower_anf_to_sfi_ir (cs : list term) : res (sfi_ir_module * counts) :=
  lower_anf_to_sfi_ir_with true cs.

Definition lower_native_chunks (cs : list term) : res (list (list line) * counts) :=
  let? (m, cnts) := lower_anf_to_sfi_ir cs in
  Ok (emit_sfi_module_chunks m, cnts).

Definition lower_native_lines (cs : list term) : res (list line * counts) :=
  let? (m, cnts) := lower_anf_to_sfi_ir cs in
  Ok (emit_sfi_module_lines m, cnts).

Definition lower_native (cs : list term) : res (list parts * counts) :=
  let? (chunks, cnts) := lower_native_chunks cs in
  Ok (map lines_parts chunks, cnts).
