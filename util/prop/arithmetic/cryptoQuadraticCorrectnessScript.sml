(* Refine executable BN254 and BLS12-381 coefficient-pair arithmetic to Fp2.
   The f2add_rep, f2mul_rep and f2sqr_rep families preserve fp2_rep.
   bn254_f2inv_rep and bls12381_f2inv_rep require a represented nonzero
   element and identify the mathematical inverse; division similarly requires
   a nonzero divisor. bls12381_f2eq_rep proves exact equality testing and
   bls12381_f2sgn0_coefficients specifies the coefficient-parity sign rule. *)

Theory cryptoQuadraticCorrectness
Ancestors
  cryptoQuadraticField cryptoQuadraticArithmetic cryptoField
  bn254Correctness bn254FieldCorrectness bls12381FieldCorrectness
  bn254 bls12381 pairingQuadraticFields namedPrimes namedPrimeFields
  fieldInstances field ring polyModuloRing polynomial arithmetic

Theorem bn254_fadd_closed[local]:
  bn254$fadd x y < bn254p
Proof
  simp[bn254Theory.fadd_def, bn254_moduli_positive, MOD_LESS]
QED

Theorem bn254_fmul_closed[local]:
  bn254$fmul x y < bn254p
Proof
  simp[bn254Theory.fmul_def, bn254_moduli_positive, MOD_LESS]
QED

Theorem bn254_f2zero_rep:
  fp2_rep bn254_p bn254$f2zero bn254_fp2.sum.id
Proof
  simp[fp2_rep_def, bn254Theory.f2zero_def, bn254_fp2_def,
       bn254_fp2_poly_def, poly_mod_ring_ids, bn254_p_def]
QED

Theorem bn254_f2one_rep:
  fp2_rep bn254_p bn254$f2one bn254_fp2.prod.id
Proof
  simp[fp2_rep_def, bn254Theory.f2one_def, bn254_fp2_def,
       bn254_fp2_poly_def, poly_mod_ring_ids, poly_deg_def,
       poly_one, GF_eval, bn254_p_def]
QED

Theorem bls12381_f2zero_rep:
  fp2_rep bls12381_p bls12381$f2zero bls12381_fp2.sum.id
Proof
  simp[fp2_rep_def, bls12381Theory.f2zero_def, bls12381_fp2_def,
       bls12381_fp2_poly_def, poly_mod_ring_ids, bls12381_p_def]
QED

Theorem bls12381_f2one_rep:
  fp2_rep bls12381_p bls12381$f2one bls12381_fp2.prod.id
Proof
  simp[fp2_rep_def, bls12381Theory.f2one_def, bls12381_fp2_def,
       bls12381_fp2_poly_def, poly_mod_ring_ids, poly_deg_def,
       poly_one, GF_eval, bls12381_p_def]
QED

Theorem bn254_f2add_rep:
  fp2_rep bn254_p ab u /\ fp2_rep bn254_p cd v ==>
  fp2_rep bn254_p (bn254$f2add ab cd) (bn254_fp2.sum.op u v)
Proof
  PairCases_on `ab` >> PairCases_on `cd` >>
  rw[fp2_rep_def, bn254Theory.f2add_def, bn254Theory.fadd_def,
     bn254_params] >>
  `0 < bn254_p` by metis_tac[bn254_moduli_positive, bn254_params] >>
  simp[MOD_LESS,
       bn254_fp2_def, bn254_fp2_poly_def,
       fp2_of_pair_add, bn254_p_prime]
QED

Theorem bls12381_f2add_rep:
  fp2_rep bls12381_p ab u /\ fp2_rep bls12381_p cd v ==>
  fp2_rep bls12381_p (bls12381$f2add ab cd) (bls12381_fp2.sum.op u v)
Proof
  PairCases_on `ab` >> PairCases_on `cd` >>
  rw[fp2_rep_def, bls12381Theory.f2add_def, bls12381Theory.fadd_def,
     bls12381_moduli] >>
  `0 < bls12381_p` by
    metis_tac[bls12381_moduli_positive, bls12381_moduli] >>
  simp[MOD_LESS,
       bls12381_fp2_def, bls12381_fp2_poly_def,
       fp2_of_pair_add, bls12381_p_prime]
QED

Theorem bn254_f2neg_rep:
  fp2_rep bn254_p ab u ==>
  fp2_rep bn254_p (bn254$f2neg ab) (bn254_fp2.sum.inv u)
Proof
  PairCases_on `ab` >>
  rw[fp2_rep_def, bn254Theory.f2neg_def] >>
  `ab0 < bn254p /\ ab1 < bn254p` by metis_tac[bn254_params] >>
  metis_tac[bn254_fneg_closed, bn254_fneg_field, bn254_params,
            bn254_base_field_def, bn254_fp2_def, bn254_fp2_poly_def,
            fp2_of_pair_neg, bn254_p_prime]
QED

Theorem bls12381_f2neg_rep:
  fp2_rep bls12381_p ab u ==>
  fp2_rep bls12381_p (bls12381$f2neg ab) (bls12381_fp2.sum.inv u)
Proof
  PairCases_on `ab` >>
  rw[fp2_rep_def, bls12381Theory.f2neg_def] >>
  `ab0 < bls12381p /\ ab1 < bls12381p` by
    metis_tac[bls12381_moduli] >>
  metis_tac[bls12381_fneg_closed, bls12381_fneg_field, bls12381_moduli,
            bls12381_base_field_def, bls12381_fp2_def,
            bls12381_fp2_poly_def, fp2_of_pair_neg, bls12381_p_prime]
QED

Theorem bn254_f2sub_add_neg[local]:
  a < bn254p /\ b < bn254p /\ c < bn254p /\ d < bn254p ==>
  bn254$f2sub (a,b) (c,d) =
  bn254$f2add (a,b) (bn254$f2neg (c,d))
Proof
  rw[bn254Theory.f2sub_def, bn254Theory.f2add_def,
     bn254Theory.f2neg_def] >>
  simp[bn254_fsub_field, bn254_fadd_field, bn254_fneg_field]
QED

Theorem bls12381_f2sub_add_neg[local]:
  a < bls12381p /\ b < bls12381p /\
  c < bls12381p /\ d < bls12381p ==>
  bls12381$f2sub (a,b) (c,d) =
  bls12381$f2add (a,b) (bls12381$f2neg (c,d))
Proof
  rw[bls12381Theory.f2sub_def, bls12381Theory.f2add_def,
     bls12381Theory.f2neg_def] >>
  simp[bls12381_fsub_field, bls12381_fadd_field, bls12381_fneg_field]
QED

Theorem bn254_f2sub_rep:
  fp2_rep bn254_p ab u /\ fp2_rep bn254_p cd v ==>
  fp2_rep bn254_p (bn254$f2sub ab cd)
    (bn254_fp2.sum.op u (bn254_fp2.sum.inv v))
Proof
  PairCases_on `ab` >> PairCases_on `cd` >> strip_tac >>
  `ab0 < bn254p /\ ab1 < bn254p /\
   cd0 < bn254p /\ cd1 < bn254p` by
    (fs[fp2_rep_def] >> metis_tac[bn254_params]) >>
  metis_tac[bn254_f2sub_add_neg, bn254_f2add_rep, bn254_f2neg_rep]
QED

Theorem bls12381_f2sub_rep:
  fp2_rep bls12381_p ab u /\ fp2_rep bls12381_p cd v ==>
  fp2_rep bls12381_p (bls12381$f2sub ab cd)
    (bls12381_fp2.sum.op u (bls12381_fp2.sum.inv v))
Proof
  PairCases_on `ab` >> PairCases_on `cd` >> strip_tac >>
  `ab0 < bls12381p /\ ab1 < bls12381p /\
   cd0 < bls12381p /\ cd1 < bls12381p` by
    (fs[fp2_rep_def] >> metis_tac[bls12381_moduli]) >>
  metis_tac[bls12381_f2sub_add_neg, bls12381_f2add_rep,
            bls12381_f2neg_rep]
QED

Theorem bn254_f2mul_rep:
  fp2_rep bn254_p ab u /\ fp2_rep bn254_p cd v ==>
  fp2_rep bn254_p (bn254$f2mul ab cd) (bn254_fp2.prod.op u v)
Proof
  PairCases_on `ab` >> PairCases_on `cd` >>
  rw[fp2_rep_def, bn254Theory.f2mul_def, LET_THM] >>
  `ab0 < bn254p /\ ab1 < bn254p /\
   cd0 < bn254p /\ cd1 < bn254p` by metis_tac[bn254_params] >| [
    metis_tac[bn254_fsub_closed, bn254_fmul_closed, bn254_params],
    metis_tac[bn254_fsub_closed, bn254_fmul_closed, bn254_fadd_closed,
              bn254_params],
    asm_simp_tac std_ss
      [bn254_fsub_field, bn254_fadd_closed, bn254_fmul_closed] >>
    rewrite_tac
      [bn254_fadd_field, bn254_fmul_field, bn254_base_field_def] >>
    asm_simp_tac std_ss
      [bn254_fp2_def, bn254_fp2_poly_def, fp2_of_pair_mult,
       bn254_p_prime, fp2_karatsuba, GF_field, GF_element]
  ]
QED

Theorem bls12381_f2mul_rep:
  fp2_rep bls12381_p ab u /\ fp2_rep bls12381_p cd v ==>
  fp2_rep bls12381_p (bls12381$f2mul ab cd) (bls12381_fp2.prod.op u v)
Proof
  PairCases_on `ab` >> PairCases_on `cd` >>
  rw[fp2_rep_def, bls12381Theory.f2mul_def, LET_THM] >>
  `ab0 < bls12381p /\ ab1 < bls12381p /\
   cd0 < bls12381p /\ cd1 < bls12381p` by metis_tac[bls12381_moduli] >| [
    metis_tac[bls12381_fsub_closed, bls12381_fmul_closed, bls12381_moduli],
    metis_tac[bls12381_fsub_closed, bls12381_fmul_closed,
              bls12381_fadd_closed, bls12381_moduli],
    asm_simp_tac std_ss
      [bls12381_fsub_field, bls12381_fadd_closed, bls12381_fmul_closed] >>
    rewrite_tac
      [bls12381_fadd_field, bls12381_fmul_field, bls12381_base_field_def] >>
    asm_simp_tac std_ss
      [bls12381_fp2_def, bls12381_fp2_poly_def, fp2_of_pair_mult,
       bls12381_p_prime, fp2_karatsuba, GF_field, GF_element]
  ]
QED

Theorem bn254_f2sqr_rep:
  fp2_rep bn254_p ab u ==>
  fp2_rep bn254_p (bn254$f2sqr ab) (bn254_fp2.prod.op u u)
Proof
  PairCases_on `ab` >>
  rw[fp2_rep_def, bn254Theory.f2sqr_def, LET_THM] >>
  `ab0 < bn254p /\ ab1 < bn254p` by metis_tac[bn254_params] >| [
    metis_tac[bn254_fmul_closed, bn254_params],
    metis_tac[bn254_fmul_closed, bn254_params],
    asm_simp_tac std_ss [bn254_fsub_field] >>
    rewrite_tac
      [bn254_fadd_field, bn254_fmul_field, bn254_base_field_def] >>
    asm_simp_tac std_ss
      [bn254_fp2_def, bn254_fp2_poly_def, fp2_of_pair_mult,
       bn254_p_prime, fp2_square_coefficients, GF_field, GF_element]
  ]
QED

Theorem bls12381_f2sqr_rep:
  fp2_rep bls12381_p ab u ==>
  fp2_rep bls12381_p (bls12381$f2sqr ab) (bls12381_fp2.prod.op u u)
Proof
  PairCases_on `ab` >>
  rw[fp2_rep_def, bls12381Theory.f2sqr_def, LET_THM] >>
  `ab0 < bls12381p /\ ab1 < bls12381p` by
    metis_tac[bls12381_moduli] >| [
    metis_tac[bls12381_fsub_closed, bls12381_fmul_closed, bls12381_moduli],
    metis_tac[bls12381_fmul_closed, bls12381_moduli],
    asm_simp_tac std_ss [bls12381_fsub_field, bls12381_fmul_closed] >>
    rewrite_tac
      [bls12381_fadd_field, bls12381_fmul_field, bls12381_base_field_def] >>
    asm_simp_tac std_ss
      [bls12381_fp2_def, bls12381_fp2_poly_def, fp2_of_pair_mult,
       bls12381_p_prime] >>
    AP_TERM_TAC >>
    simp_tac bool_ss
      [pairTheory.PAIR_EQ, GF_add, GF_mult, crypto_mod_mul_rreduce] >>
    simp_tac bool_ss [Once MULT_COMM, GSYM TIMES2] >>
    simp_tac bool_ss [crypto_mod_mul_rreduce, MULT_COMM]
  ]
QED

Theorem bn254_f2muls_rep:
  fp2_rep bn254_p ab u /\ s < bn254_p ==>
  fp2_rep bn254_p (bn254$f2muls ab s)
    (bn254_fp2.prod.op u (fp2_of_pair bn254_p (s,0)))
Proof
  PairCases_on `ab` >> rw[fp2_rep_def, bn254Theory.f2muls_def] >| [
    metis_tac[bn254_fmul_closed, bn254_params],
    metis_tac[bn254_fmul_closed, bn254_params],
    simp[bn254_fmul_field, bn254_base_field_def, bn254_fp2_def,
         bn254_fp2_poly_def, fp2_of_pair_scale, bn254_p_prime]
  ]
QED

Theorem bls12381_f2muls_rep:
  fp2_rep bls12381_p ab u /\ s < bls12381_p ==>
  fp2_rep bls12381_p (bls12381$f2muls ab s)
    (bls12381_fp2.prod.op u (fp2_of_pair bls12381_p (s,0)))
Proof
  PairCases_on `ab` >> rw[fp2_rep_def, bls12381Theory.f2muls_def] >| [
    metis_tac[bls12381_fmul_closed, bls12381_moduli],
    metis_tac[bls12381_fmul_closed, bls12381_moduli],
    simp[bls12381_fmul_field, bls12381_base_field_def, bls12381_fp2_def,
         bls12381_fp2_poly_def, fp2_of_pair_scale, bls12381_p_prime]
  ]
QED

Theorem bls12381_f2inv_rep:
  fp2_rep bls12381_p ab u /\ u <> bls12381_fp2.sum.id ==>
  fp2_rep bls12381_p (bls12381$f2inv ab)
    ((Invertibles bls12381_fp2.prod).inv u)
Proof
  PairCases_on `ab` >> simp_tac std_ss [fp2_rep_def] >>
  strip_tac >> qpat_x_assum `u = _` SUBST_ALL_TAC >>
  `ab0 < bls12381p /\ ab1 < bls12381p` by
    metis_tac[bls12381_moduli] >>
  `Field bls12381_fp2` by
    metis_tac[bls12381_fp2_finite_field, FiniteField_def] >>
  qabbrev_tac
    `n = bls12381$fadd (bls12381$fmul ab0 ab0) (bls12381$fmul ab1 ab1)` >>
  `n < bls12381p` by metis_tac[bls12381_fadd_closed] >>
  `n <> 0` by
    (mp_tac (Q.INST
       [`p` |-> `bls12381_p`, `a` |-> `ab0`, `b` |-> `ab1`]
       fp2_norm_nonzero) >>
     fs[Abbr`n`, bls12381_fadd_field, bls12381_fmul_field,
        bls12381_base_field_def, bls12381_fp2_def,
        bls12381_fp2_poly_def, bls12381_p_prime]) >>
  `bls12381$finv n < bls12381p /\
   (n * bls12381$finv n) MOD bls12381p = 1` by
    (irule bls12381_finv_product >> decide_tac) >>
  `bls12381$fmul ab0 (bls12381$finv n) < bls12381_p /\
   bls12381$fneg (bls12381$fmul ab1 (bls12381$finv n)) < bls12381_p` by
    metis_tac[bls12381_fmul_closed, bls12381_fneg_closed,
              bls12381_moduli] >>
  `fp2_of_pair bls12381_p
     ((GF bls12381_p).prod.op ab0 (bls12381$finv n),
      (GF bls12381_p).sum.inv
        ((GF bls12381_p).prod.op ab1 (bls12381$finv n))) =
   (Invertibles bls12381_fp2.prod).inv
     (fp2_of_pair bls12381_p (ab0,ab1))` by
    (mp_tac (Q.INST
       [`p` |-> `bls12381_p`, `a` |-> `ab0`, `b` |-> `ab1`,
        `k` |-> `bls12381$finv n`] fp2_of_pair_inverse_witness) >>
     fs[Abbr`n`, bls12381_moduli, bls12381_fadd_field,
        bls12381_fmul_field, bls12381_base_field_def, bls12381_fp2_def,
        bls12381_fp2_poly_def, bls12381_p_prime, GF_mult, GF_add]) >>
  qunabbrev_tac `n` >>
  asm_simp_tac std_ss [bls12381Theory.f2inv_def, LET_THM, fp2_rep_def] >>
  asm_simp_tac std_ss [bls12381_fneg_field, bls12381_fmul_closed] >>
  rewrite_tac[bls12381_fmul_field, bls12381_base_field_def] >>
  fs[bls12381_fmul_field, bls12381_base_field_def]
QED

Theorem bn254_f2inv_rep:
  fp2_rep bn254_p ab u /\ u <> bn254_fp2.sum.id ==>
  fp2_rep bn254_p (bn254$f2inv ab)
    ((Invertibles bn254_fp2.prod).inv u)
Proof
  PairCases_on `ab` >> simp_tac std_ss [fp2_rep_def] >>
  strip_tac >> qpat_x_assum `u = _` SUBST_ALL_TAC >>
  `ab0 < bn254p /\ ab1 < bn254p` by metis_tac[bn254_params] >>
  `Field bn254_fp2` by
    metis_tac[bn254_fp2_finite_field, FiniteField_def] >>
  qabbrev_tac
    `n = bn254$fadd (bn254$fmul ab0 ab0) (bn254$fmul ab1 ab1)` >>
  `n < bn254p` by metis_tac[bn254_fadd_closed] >>
  `n <> 0` by
    (mp_tac (Q.INST
       [`p` |-> `bn254_p`, `a` |-> `ab0`, `b` |-> `ab1`]
       fp2_norm_nonzero) >>
     fs[Abbr`n`, bn254_fadd_field, bn254_fmul_field,
        bn254_base_field_def, bn254_fp2_def,
        bn254_fp2_poly_def, bn254_p_prime]) >>
  `bn254$finv n < bn254p /\
   (n * bn254$finv n) MOD bn254p = 1` by
    (irule bn254_finv_product >> decide_tac) >>
  `bn254$fmul ab0 (bn254$finv n) < bn254_p /\
   bn254$fneg (bn254$fmul ab1 (bn254$finv n)) < bn254_p` by
    metis_tac[bn254_fmul_closed, bn254_fneg_closed, bn254_params] >>
  `fp2_of_pair bn254_p
     ((GF bn254_p).prod.op ab0 (bn254$finv n),
      (GF bn254_p).sum.inv
        ((GF bn254_p).prod.op ab1 (bn254$finv n))) =
   (Invertibles bn254_fp2.prod).inv
     (fp2_of_pair bn254_p (ab0,ab1))` by
    (mp_tac (Q.INST
       [`p` |-> `bn254_p`, `a` |-> `ab0`, `b` |-> `ab1`,
        `k` |-> `bn254$finv n`] fp2_of_pair_inverse_witness) >>
     fs[Abbr`n`, bn254_params, bn254_fadd_field,
        bn254_fmul_field, bn254_base_field_def, bn254_fp2_def,
        bn254_fp2_poly_def, bn254_p_prime, GF_mult, GF_add]) >>
  `bn254$fmul (bn254$finv n) ab0 < bn254_p /\
   bn254$fmul (bn254$finv n) (bn254$fneg ab1) < bn254_p` by
    metis_tac[bn254_fmul_closed, bn254_params] >>
  `(GF bn254_p).prod.op (bn254$finv n) ab0 =
     (GF bn254_p).prod.op ab0 (bn254$finv n) /\
   (GF bn254_p).prod.op (bn254$finv n) ((GF bn254_p).sum.inv ab1) =
     (GF bn254_p).sum.inv
       ((GF bn254_p).prod.op ab1 (bn254$finv n))` by
    (irule fp2_inverse_order >>
     fs[GF_field, GF_element, bn254_params, bn254_p_prime]) >>
  qunabbrev_tac `n` >>
  asm_simp_tac std_ss [bn254Theory.f2inv_def, LET_THM, fp2_rep_def] >>
  asm_simp_tac std_ss [bn254_fneg_field, bn254_fmul_closed] >>
  rewrite_tac[bn254_fmul_field, bn254_base_field_def] >>
  fs[bn254_fmul_field, bn254_base_field_def]
QED

Theorem bn254_f2div_rep:
  fp2_rep bn254_p ab u /\ fp2_rep bn254_p cd v /\
  v <> bn254_fp2.sum.id ==>
  fp2_rep bn254_p (bn254$f2div ab cd)
    (bn254_fp2.prod.op u ((Invertibles bn254_fp2.prod).inv v))
Proof
  rw[bn254Theory.f2div_def] >>
  metis_tac[bn254_f2mul_rep, bn254_f2inv_rep]
QED

Theorem bls12381_f2div_rep:
  fp2_rep bls12381_p ab u /\ fp2_rep bls12381_p cd v /\
  v <> bls12381_fp2.sum.id ==>
  fp2_rep bls12381_p (bls12381$f2div ab cd)
    (bls12381_fp2.prod.op u ((Invertibles bls12381_fp2.prod).inv v))
Proof
  rw[bls12381Theory.f2div_def] >>
  metis_tac[bls12381_f2mul_rep, bls12381_f2inv_rep]
QED

Theorem bn254_f2div2_rep:
  fp2_rep bn254_p bn254$f2div2
    ((Invertibles bn254_fp2.prod).inv (fp2_of_pair bn254_p (2,0)))
Proof
  `Field bn254_fp2 /\ Ring bn254_fp2` by
    metis_tac[bn254_fp2_finite_field, FiniteField_def, field_is_ring] >>
  `2 < bn254_p /\ 0 < bn254_p` by simp[bn254_p_def] >>
  `fp2_of_pair bn254_p (2,0) IN bn254_fp2.carrier` by
    simp[bn254_fp2_def, bn254_fp2_poly_def, fp2_of_pair_carrier] >>
  `fp2_of_pair bn254_p (2,0) <> bn254_fp2.sum.id` by
    simp[bn254_fp2_def, poly_mod_ring_ids, fp2_of_pair_cases] >>
  `bn254_fp2.prod.id IN bn254_fp2.carrier` by
    metis_tac[ring_one_element] >>
  `fp2_rep bn254_p (bn254$f2muls bn254$f2one 2)
     (fp2_of_pair bn254_p (2,0))` by
    metis_tac[bn254_f2muls_rep, bn254_f2one_rep, ring_mult_lone] >>
  `(Invertibles bn254_fp2.prod).inv (fp2_of_pair bn254_p (2,0))
     IN bn254_fp2.carrier` by
    metis_tac[field_inv_element, field_nonzero_eq] >>
  rewrite_tac[bn254Theory.f2div2_def] >>
  metis_tac[bn254_f2div_rep, bn254_f2one_rep, ring_mult_lone]
QED

Theorem bls12381_f2exp_loop_rep:
  !b e acc u v.
    fp2_rep bls12381_p b u /\ fp2_rep bls12381_p acc v ==>
    fp2_rep bls12381_p (bls12381$f2exp_loop b e acc)
      (bls12381_fp2.prod.op v (bls12381_fp2.prod.exp u e))
Proof
  ho_match_mp_tac bls12381Theory.f2exp_loop_ind >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `Ring bls12381_fp2` by
    metis_tac[bls12381_fp2_finite_field, FiniteField_def, field_is_ring] >>
  `u IN bls12381_fp2.carrier /\ v IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  Cases_on `e = 0`
  >- (gvs[] >>
      ONCE_REWRITE_TAC [bls12381Theory.f2exp_loop_def] >>
      simp[ring_exp_0, ring_mult_rone]) >>
  `fp2_rep bls12381_p (bls12381$f2mul b b) (bls12381_fp2.prod.op u u) /\
   fp2_rep bls12381_p (bls12381$f2mul acc b) (bls12381_fp2.prod.op v u)` by
    metis_tac[bls12381_f2mul_rep] >>
  `bls12381_fp2.prod.exp (bls12381_fp2.prod.op u u) (e DIV 2)
     IN bls12381_fp2.carrier` by
    metis_tac[ring_exp_element, ring_mult_element] >>
  `bls12381_fp2.prod.exp u e =
     if ODD e then
       bls12381_fp2.prod.op u
         (bls12381_fp2.prod.exp (bls12381_fp2.prod.op u u) (e DIV 2))
     else bls12381_fp2.prod.exp (bls12381_fp2.prod.op u u) (e DIV 2)` by
    metis_tac[fp2_exp_half] >>
  Cases_on `ODD e` >>
  ONCE_REWRITE_TAC [bls12381Theory.f2exp_loop_def] >>
  asm_simp_tac std_ss [] >>
  metis_tac[ring_mult_assoc]
QED

Theorem bls12381_f2exp_rep:
  fp2_rep bls12381_p b u ==>
  fp2_rep bls12381_p (bls12381$f2exp b e) (bls12381_fp2.prod.exp u e)
Proof
  strip_tac >>
  `Ring bls12381_fp2` by
    metis_tac[bls12381_fp2_finite_field, FiniteField_def, field_is_ring] >>
  `u IN bls12381_fp2.carrier` by metis_tac[fp2_rep_bls12381_carrier] >>
  `bls12381_fp2.prod.exp u e IN bls12381_fp2.carrier` by
    metis_tac[ring_exp_element] >>
  rewrite_tac[bls12381Theory.f2exp_def] >>
  metis_tac[bls12381_f2exp_loop_rep, bls12381_f2one_rep, ring_mult_lone]
QED

Theorem bls12381_f2eq_rep:
  fp2_rep bls12381_p ab u /\ fp2_rep bls12381_p cd v ==>
  (bls12381$f2eq ab cd <=> u = v)
Proof
  PairCases_on `ab` >> PairCases_on `cd` >>
  simp[fp2_rep_def, bls12381Theory.f2eq_def, fp2_of_pair_injective]
QED

Theorem bls12381_f2sgn0_coefficients:
  fp2_rep bls12381_p ab u ==>
  bls12381$f2sgn0 ab =
    if poly_coeff (GF bls12381_p) u 0 = 0 then
      poly_coeff (GF bls12381_p) u 1 MOD 2
    else poly_coeff (GF bls12381_p) u 0 MOD 2
Proof
  PairCases_on `ab` >> simp_tac std_ss [fp2_rep_def] >>
  strip_tac >> qpat_x_assum `u = _` SUBST_ALL_TAC >>
  rewrite_tac[fp2_of_pair_coefficients] >>
  Cases_on `ab0 = 0` >>
  simp[bls12381Theory.f2sgn0_def, LET_THM]
QED
