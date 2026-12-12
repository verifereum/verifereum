(* Refine BN254 13-coefficient polynomial arithmetic and Fp12 inversion.
   fp13_polynomial_degree connects executable and mathematical degrees.
   bn254_poly12_inv_rep proves that inversion of a represented nonzero Fp12
   tuple represents the quotient-field inverse; bn254_poly12_div_rep proves
   multiplication by that inverse for represented operands and nonzero divisor.
   Polynomial-support and bounded-loop lemmas justify the executable algorithm,
   retaining BN254's rounded-quotient policy rather than BLS's Euclidean loop. *)

Theory cryptoDegree12Inverse
Ancestors
  cryptoDegree12Arithmetic bn254 polynomial polyWeak polyRing polyField
  cryptoDegree12Field cryptoField fieldInstances field ring namedPrimes
  polyGCD arithmetic list
  cryptoDegree12BlsInverse pairingDegree12Fields bn254Degree12Certificate
  polyMonic polyDivision polyModuloRing polyIrreducible
  cryptoDegree12Multiplication

Theorem fp13_degree_chop_snoc:
  poly_deg (GF p) (poly_chop (GF p) (SNOC (h:num) xs)) =
    if h = 0 then poly_deg (GF p) (poly_chop (GF p) xs)
    else LENGTH xs
Proof
  Cases_on `h = 0` >- simp[fp12_chop_snoc_zero] >>
  `poly_chop (GF p) (SNOC h xs) = SNOC h xs` by
   (REWRITE_TAC[poly_chop_eq] >> simp[poly_lead_def, GF_eval]) >>
  simp[poly_deg_def]
QED

Theorem fp13_polynomial_degree:
  poly_deg (GF p) (poly_chop (GF p) (bn254$poly13_to_list t)) =
    bn254$poly13_deg t
Proof
  PairCases_on `t` >>
  REWRITE_TAC[bn254Theory.poly13_to_list_def, bn254Theory.poly13_deg_def] >>
  `[t0;t1;t2;t3;t4;t5;t6;t7;t8;t9;t10;t11;t12] =
   SNOC t12 (SNOC t11 (SNOC t10 (SNOC t9 (SNOC t8 (SNOC t7
     (SNOC t6 (SNOC t5 (SNOC t4 (SNOC t3 (SNOC t2 (SNOC t1
       (SNOC t0 []))))))))))))` by simp[SNOC] >>
  pop_assum SUBST1_TAC >>
  PURE_REWRITE_TAC[fp13_degree_chop_snoc] >>
  simp[poly_chop_def, poly_deg_def, LENGTH_SNOC]
QED

Theorem fp13_polynomial_coefficients:
  EVERY (\c. c < p) (bn254$poly13_to_list t) ==>
  !k. k < 13 ==>
  poly_coeff (GF p) (poly_chop (GF p) (bn254$poly13_to_list t)) k =
    bn254$poly13_get t k
Proof
  strip_tac >>
  `Weak (GF p) (bn254$poly13_to_list t)` by
    fs[weak_def_alt, GF_eval] >>
  rpt strip_tac >> REWRITE_TAC[bn254Theory.poly13_get_def] >>
  asm_simp_tac std_ss[poly_coeff_chop] >>
  irule poly_coeff_as_element >> conj_tac
  >- (PairCases_on `t` >> simp[bn254Theory.poly13_to_list_def]) >>
  simp[bn254Theory.poly13_to_list_length]
QED

Theorem fp13_canonical_support:
  EVERY (\c. c < p) (bn254$poly13_to_list t) /\
  bn254$poly13_deg t < k /\ k < 13 ==>
  bn254$poly13_get t k = 0
Proof
  strip_tac >>
  `poly_coeff (GF p) (poly_chop (GF p) (bn254$poly13_to_list t)) k =
   bn254$poly13_get t k` by
    metis_tac[fp13_polynomial_coefficients] >>
  metis_tac[poly_coeff_nonzero, poly_coeff_zero, poly_zero, GF_zero,
            fp13_polynomial_degree]
QED

(* The complete outer sweep is a coefficientwise convolution subtraction,
   with exactly the executable's left-associated conditional subtractions.
   No degree budget or coefficient bound is needed for this loop invariant. *)
Theorem fp13_mulsub_outer_coefficients:
  !out a b i k. k < 13 ==>
  bn254$poly13_get (bn254$poly13_mulsub_outer out a b i) k =
  FOLDL
    (\acc n. bn254$fsub acc
      (bn254$fmul (bn254$poly13_get a n)
        (bn254$poly13_get b (k-n))))
    (bn254$poly13_get out k) (GENLIST (\j. i+j) (k+1-i))
Proof
  ho_match_mp_tac bn254Theory.poly13_mulsub_outer_ind >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC[bn254Theory.poly13_mulsub_outer_def] >>
  simp_tac std_ss[LET_THM] >> IF_CASES_TAC
  >- (`k+1-i = 0` by decide_tac >> simp[]) >>
  Cases_on `k < i`
  >- (`k+1-i = 0 /\ k+1-(i+1) = 0 /\ i <= 12` by decide_tac >>
      fs[fp13_mulsub_inner_coefficients] >>
      `k-i = 0 /\ k+1-i = 0` by decide_tac >> simp[]) >>
  `i <= 12 /\ i <= k /\ k+1-i = SUC(k-i) /\
   k+1-(i+1) = k-i` by decide_tac >>
  qpat_x_assum `!a_i out'. _`
    (mp_tac o Q.SPECL
      [`bn254$poly13_get a i`,
       `bn254$poly13_mulsub_inner out (bn254$poly13_get a i) b i 0`]) >>
  asm_simp_tac bool_ss[] >>
  disch_then (mp_tac o Q.SPEC `k`) >>
  asm_simp_tac bool_ss[] >> disch_then SUBST1_TAC >>
  asm_simp_tac bool_ss[fp13_mulsub_inner_coefficients] >>
  asm_simp_tac std_ss
    [ADD_CLAUSES, GENLIST_CONS, FOLDL, combinTheory.o_DEF] >>
  `( \j:num. i+1+j) = (\x. SUC(i+x))` by
   (REWRITE_TAC[FUN_EQ_THM] >> gen_tac >>
    CONV_TAC (DEPTH_CONV BETA_CONV) >> decide_tac) >>
  asm_rewrite_tac[]
QED

Theorem fp13_mulsub_coefficients:
  k < 13 ==>
  bn254$poly13_get (bn254$poly13_mulsub out a b) k =
  FOLDL
    (\acc n. bn254$fsub acc
      (bn254$fmul (bn254$poly13_get a n)
        (bn254$poly13_get b (k-n))))
    (bn254$poly13_get out k) (GENLIST (\j:num. j) (k+1))
Proof
  simp[bn254Theory.poly13_mulsub_def, fp13_mulsub_outer_coefficients]
QED

Theorem fp13_safe_el_closed:
  0 < p /\ EVERY (\c. c < p) xs ==>
  bls12381$safe_el k xs < p
Proof
  REWRITE_TAC[fp12_safe_el_bound, EVERY_EL] >>
  rpt strip_tac >> IF_CASES_TAC >> metis_tac[]
QED

Theorem fp13_weak_add_coefficient:
  !xs ys k.
  0 < p /\ EVERY (\c. c < p) xs /\ EVERY (\c. c < p) ys ==>
  bls12381$safe_el k (weak_add (GF p) xs ys) =
    (bls12381$safe_el k xs + bls12381$safe_el k ys) MOD p
Proof
  Induct >> Cases_on `ys` >> Cases_on `k` >>
  simp[weak_add_def, bls12381Theory.safe_el_def, EVERY_DEF, GF_eval,
       LESS_MOD, fp13_safe_el_closed]
QED

Theorem fp13_weak_cmult_coefficient:
  !xs k.
  bls12381$safe_el k (weak_cmult (GF p) h xs) =
    (h * bls12381$safe_el k xs) MOD p
Proof
  Induct >> Cases_on `k` >>
  simp[weak_cmult_def, bls12381Theory.safe_el_def, GF_eval]
QED

Theorem fp13_shift_coefficient:
  bls12381$safe_el 0 (poly_shift (GF p) xs 1) = 0 /\
  bls12381$safe_el (SUC k) (poly_shift (GF p) xs 1) =
    bls12381$safe_el k xs
Proof
  Cases_on `xs` >>
  simp[poly_shift_1_cons, poly_shift_of_zero, GF_zero,
       bls12381Theory.safe_el_def]
QED

Theorem fp13_weak_mult_closed:
  1 < p /\ EVERY (\c. c < p) xs /\ EVERY (\c. c < p) ys ==>
  EVERY (\c. c < p) (weak_mult (GF p) xs ys)
Proof
  strip_tac >>
  `Ring (GF p) /\ Weak (GF p) xs /\ Weak (GF p) ys` by
    fs[GF_ring, weak_def_alt, GF_eval] >>
  `Weak (GF p) (weak_mult (GF p) xs ys)` by
    metis_tac[weak_mult_weak] >>
  fs[weak_def_alt, GF_eval]
QED

Theorem fp13_sum_zero_genlist[local]:
  !n. SUM (GENLIST (\j:num. 0n) n) = 0
Proof
  Induct >> simp[GENLIST_CONS, combinTheory.o_DEF]
QED

Theorem fp13_convolution_coefficient:
  !xs ys k.
  1 < p /\ EVERY (\c. c < p) xs /\ EVERY (\c. c < p) ys ==>
  bls12381$safe_el k (weak_mult (GF p) xs ys) =
    SUM (GENLIST
      (\n. bls12381$safe_el n xs * bls12381$safe_el (k-n) ys)
      (k+1)) MOD p
Proof
  Induct
  >- simp[weak_mult_def, bls12381Theory.safe_el_def,
          fp13_sum_zero_genlist] >>
  rpt gen_tac >> strip_tac >>
  `0 < p /\ Ring (GF p) /\ h < p /\
   Weak (GF p) xs /\ Weak (GF p) ys` by
    fs[GF_ring, weak_def_alt, GF_eval] >>
  `Weak (GF p) (weak_cmult (GF p) h ys) /\
   Weak (GF p) (poly_shift (GF p) (weak_mult (GF p) xs ys) 1)` by
    metis_tac[weak_cmult_weak, weak_mult_weak, poly_shift_weak, GF_element] >>
  `EVERY (\c. c < p) (weak_cmult (GF p) h ys) /\
   EVERY (\c. c < p)
     (poly_shift (GF p) (weak_mult (GF p) xs ys) 1)` by
    fs[weak_def_alt, GF_eval] >>
  `EVERY (\c. c < p) xs` by fs[EVERY_DEF] >>
  Cases_on `k` >>
  asm_simp_tac (srw_ss())
    [weak_mult_def, fp13_weak_add_coefficient,
     fp13_weak_cmult_coefficient, fp13_shift_coefficient,
     bls12381Theory.safe_el_def, GENLIST_CONS, combinTheory.o_DEF,
     MOD_PLUS] >>
  simp[ADD_CLAUSES, GENLIST_CONS, combinTheory.o_DEF,
       bls12381Theory.safe_el_def]
QED

Theorem fp13_bn_sub_field[local]:
  x < bn254_p /\ y < bn254_p ==>
  bn254$fsub x y =
    (GF bn254_p).sum.op x ((GF bn254_p).sum.inv y) /\
  bn254$fsub x y < bn254_p
Proof
  `0 < bn254_p` by simp[bn254_p_def] >>
  `bn254$bn254p = bn254_p` by
    simp[bn254Theory.bn254p_def, bn254_p_def] >>
  simp[bn254Theory.fsub_def, crypto_field_sub,
       crypto_field_sub_closed, GF_eval]
QED

Theorem fp13_bn_add_field[local]:
  bn254$fadd x y = (GF bn254_p).sum.op x y /\
  bn254$fadd x y < bn254_p
Proof
  simp[bn254Theory.fadd_def, bn254Theory.bn254p_def, bn254_p_def, GF_eval]
QED

Theorem fp13_bn_sub_add:
  x < bn254_p /\ y < bn254_p /\ z < bn254_p ==>
  bn254$fsub (bn254$fsub x y) z = bn254$fsub x (bn254$fadd y z)
Proof
  strip_tac >>
  `Ring (GF bn254_p) /\
   x IN (GF bn254_p).carrier /\ y IN (GF bn254_p).carrier /\
   z IN (GF bn254_p).carrier` by
    simp[GF_ring, GF_eval, bn254_p_def] >>
  asm_simp_tac std_ss
    [fp13_bn_sub_field, fp13_bn_add_field, ring_neg_add,
     ring_add_assoc, ring_neg_element]
QED

Theorem fp13_bn_sub_fold_map:
  !ns x. x < bn254_p ==>
  FOLDL (\acc n. bn254$fsub acc (f n MOD bn254_p)) x ns =
    bn254$fsub x (SUM (MAP f ns) MOD bn254_p)
Proof
  Induct
  >- simp[bn254Theory.fsub_def, bn254Theory.bn254p_def,
          bn254_p_def, LESS_MOD] >>
  rpt gen_tac >> strip_tac >>
  `0 < bn254_p` by simp[bn254_p_def] >>
  `f h MOD bn254_p < bn254_p /\
   SUM (MAP f ns) MOD bn254_p < bn254_p` by simp[] >>
  `bn254$fsub x (f h MOD bn254_p) < bn254_p` by
    metis_tac[fp13_bn_sub_field] >>
  asm_simp_tac (srw_ss())
    [FOLDL, fp13_bn_sub_add, fp13_bn_add_field, GF_eval, MOD_PLUS]
QED

Theorem fp13_mulsub_convolution:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list out) /\ k < 13 ==>
  bn254$poly13_get (bn254$poly13_mulsub out a b) k =
    bn254$fsub (bn254$poly13_get out k)
      (SUM (GENLIST
        (\n. bn254$poly13_get a n * bn254$poly13_get b (k-n))
        (k+1)) MOD bn254_p)
Proof
  strip_tac >>
  `bn254$poly13_get out k < bn254_p` by
    metis_tac[fp13_get_closed] >>
  `!x y. bn254$fmul x y = (x*y) MOD bn254_p` by
    simp[bn254Theory.fmul_def, bn254Theory.bn254p_def, bn254_p_def] >>
  asm_simp_tac (srw_ss())
    [fp13_mulsub_coefficients, fp13_bn_sub_fold_map,
     MAP_GENLIST, combinTheory.o_DEF]
QED

Theorem fp13_safe_el_get:
  n < 13 ==>
  bls12381$safe_el n (bn254$poly13_to_list t) = bn254$poly13_get t n
Proof
  simp[fp12_safe_el_bound, bn254Theory.poly13_to_list_length,
       bn254Theory.poly13_get_def]
QED

Theorem fp13_convolution_generators:
  k < 13 ==>
  GENLIST
    (\n. bls12381$safe_el n (bn254$poly13_to_list a) *
         bls12381$safe_el (k-n) (bn254$poly13_to_list b)) (k+1) =
  GENLIST
    (\n. bn254$poly13_get a n * bn254$poly13_get b (k-n)) (k+1)
Proof
  strip_tac >>
  simp_tac std_ss[LIST_EQ_REWRITE, LENGTH_GENLIST] >>
  rpt strip_tac >> `x < 13 /\ k-x < 13` by decide_tac >>
  asm_simp_tac std_ss[EL_GENLIST, fp13_safe_el_get]
QED

Theorem fp13_chop_mult:
  Ring (GF p) /\ EVERY (\c. c < p) xs /\ EVERY (\c. c < p) ys ==>
  poly_mult (GF p) (poly_chop (GF p) xs) (poly_chop (GF p) ys) =
    poly_chop (GF p) (weak_mult (GF p) xs ys)
Proof
  strip_tac >>
  `Weak (GF p) xs /\ Weak (GF p) ys` by fs[weak_def_alt, GF_eval] >>
  REWRITE_TAC[poly_mult_def] >> metis_tac[poly_chop_mult_chop]
QED

Theorem fp13_product_coefficients:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list a) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list b) /\ k < 13 ==>
  poly_coeff (GF bn254_p)
    (poly_mult (GF bn254_p)
      (poly_chop (GF bn254_p) (bn254$poly13_to_list a))
      (poly_chop (GF bn254_p) (bn254$poly13_to_list b))) k =
  SUM (GENLIST
    (\n. bn254$poly13_get a n * bn254$poly13_get b (k-n)) (k+1)) MOD bn254_p
Proof
  strip_tac >>
  `1 < bn254_p /\ Ring (GF bn254_p)` by simp[bn254_p_def, GF_ring] >>
  `Weak (GF bn254_p)
    (weak_mult (GF bn254_p)
      (bn254$poly13_to_list a) (bn254$poly13_to_list b))` by
   (REWRITE_TAC[weak_def_alt] >> simp_tac std_ss[GF_element] >>
    metis_tac[fp13_weak_mult_closed]) >>
  asm_simp_tac bool_ss[fp13_chop_mult] >>
  asm_simp_tac bool_ss[poly_coeff_chop] >>
  REWRITE_TAC[GSYM fp12_safe_el_coeff] >>
  asm_simp_tac bool_ss
    [fp13_convolution_coefficient, fp13_convolution_generators]
QED

Theorem fp13_mulsub_product_coefficients:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list out) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list a) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list b) /\ k < 13 ==>
  bn254$poly13_get (bn254$poly13_mulsub out a b) k =
    bn254$fsub (bn254$poly13_get out k)
      (poly_coeff (GF bn254_p)
        (poly_mult (GF bn254_p)
          (poly_chop (GF bn254_p) (bn254$poly13_to_list a))
          (poly_chop (GF bn254_p) (bn254$poly13_to_list b))) k)
Proof
  metis_tac[fp13_mulsub_convolution, fp13_product_coefficients]
QED

Theorem fp13_weak_neg_coefficient:
  !xs k. 0 < p ==>
  bls12381$safe_el k (weak_neg (GF p) xs) =
    (GF p).sum.inv (bls12381$safe_el k xs)
Proof
  Induct >> Cases_on `k` >>
  simp[weak_neg_def, bls12381Theory.safe_el_def,
       GF_sum_inv, groupTheory.add_mod_inv]
QED

Theorem fp13_sub_coefficients:
  1 < p /\ EVERY (\c. c < p) xs /\ EVERY (\c. c < p) ys ==>
  poly_coeff (GF p)
    (poly_sub (GF p) (poly_chop (GF p) xs) (poly_chop (GF p) ys)) k =
    (GF p).sum.op (bls12381$safe_el k xs)
      ((GF p).sum.inv (bls12381$safe_el k ys))
Proof
  strip_tac >> `0 < p` by decide_tac >>
  `Ring (GF p) /\ Weak (GF p) xs /\ Weak (GF p) ys` by
    fs[GF_ring, weak_def_alt, GF_eval] >>
  `Weak (GF p) (weak_neg (GF p) ys) /\
   Weak (GF p) (weak_add (GF p) xs (weak_neg (GF p) ys))` by
    metis_tac[weak_neg_weak, weak_add_weak] >>
  `EVERY (\c. c < p) (weak_neg (GF p) ys)` by
    fs[weak_def_alt, GF_eval] >>
  asm_simp_tac bool_ss[fp12_chop_sub] >>
  asm_simp_tac bool_ss[poly_coeff_chop] >>
  REWRITE_TAC[GSYM fp12_safe_el_coeff] >>
  asm_simp_tac bool_ss
    [fp13_weak_add_coefficient, fp13_weak_neg_coefficient, GF_eval]
QED

Theorem fp13_sub_polynomial_coefficients:
  1 < p /\ EVERY (\c. c < p) xs /\ Poly (GF p) q ==>
  poly_coeff (GF p) (poly_sub (GF p) (poly_chop (GF p) xs) q) k =
    (GF p).sum.op (bls12381$safe_el k xs)
      ((GF p).sum.inv (poly_coeff (GF p) q k))
Proof
  strip_tac >>
  `Weak (GF p) q` by metis_tac[poly_is_weak] >>
  `EVERY (\c. c < p) q` by fs[weak_def_alt, GF_eval] >>
  metis_tac[fp13_sub_coefficients, poly_chop_poly, fp12_safe_el_coeff]
QED

Theorem fp13_polynomial_canonical:
  EVERY (\c. c < p) (bn254$poly13_to_list t) ==>
  Poly (GF p) (poly_chop (GF p) (bn254$poly13_to_list t))
Proof
  strip_tac >>
  `Weak (GF p) (bn254$poly13_to_list t)` by
    fs[weak_def_alt, GF_eval] >>
  metis_tac[poly_chop_weak_poly]
QED

Theorem fp13_mulsub_polynomial_coefficients:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list out) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list a) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list b) /\ k < 13 ==>
  poly_coeff (GF bn254_p)
    (poly_chop (GF bn254_p)
      (bn254$poly13_to_list (bn254$poly13_mulsub out a b))) k =
  poly_coeff (GF bn254_p)
    (poly_sub (GF bn254_p)
      (poly_chop (GF bn254_p) (bn254$poly13_to_list out))
      (poly_mult (GF bn254_p)
        (poly_chop (GF bn254_p) (bn254$poly13_to_list a))
        (poly_chop (GF bn254_p) (bn254$poly13_to_list b)))) k
Proof
  strip_tac >>
  `1 < bn254_p /\ Ring (GF bn254_p)` by simp[bn254_p_def, GF_ring] >>
  `Poly (GF bn254_p)
    (poly_mult (GF bn254_p)
      (poly_chop (GF bn254_p) (bn254$poly13_to_list a))
      (poly_chop (GF bn254_p) (bn254$poly13_to_list b)))` by
    metis_tac[poly_mult_poly, fp13_polynomial_canonical] >>
  `poly_coeff (GF bn254_p)
    (poly_mult (GF bn254_p)
      (poly_chop (GF bn254_p) (bn254$poly13_to_list a))
      (poly_chop (GF bn254_p) (bn254$poly13_to_list b))) k < bn254_p` by
    metis_tac[poly_coeff_element, GF_element] >>
  `EVERY (\c. c < bn254_p)
    (bn254$poly13_to_list (bn254$poly13_mulsub out a b))` by
    metis_tac[bn254Theory.poly13_mulsub_def, fp13_mulsub_outer_closed] >>
  metis_tac[fp13_polynomial_coefficients, fp13_mulsub_product_coefficients,
            fp13_sub_polynomial_coefficients, fp13_safe_el_get,
            fp13_bn_sub_field, fp13_get_closed]
QED

Theorem fp13_coeff_above_degree[local]:
  poly_deg (GF p) q < k ==> poly_coeff (GF p) q k = 0
Proof
  metis_tac[poly_coeff_nonzero, poly_coeff_zero, poly_zero, GF_zero]
QED

Theorem fp13_mulsub_polynomial:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list out) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list a) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list b) /\
  bn254$poly13_deg a + bn254$poly13_deg b <= 12 ==>
  poly_chop (GF bn254_p)
    (bn254$poly13_to_list (bn254$poly13_mulsub out a b)) =
  poly_sub (GF bn254_p)
    (poly_chop (GF bn254_p) (bn254$poly13_to_list out))
    (poly_mult (GF bn254_p)
      (poly_chop (GF bn254_p) (bn254$poly13_to_list a))
      (poly_chop (GF bn254_p) (bn254$poly13_to_list b)))
Proof
  strip_tac >>
  `1 < bn254_p /\ Ring (GF bn254_p)` by simp[bn254_p_def, GF_ring] >>
  `EVERY (\c. c < bn254_p)
    (bn254$poly13_to_list (bn254$poly13_mulsub out a b))` by
    metis_tac[bn254Theory.poly13_mulsub_def, fp13_mulsub_outer_closed] >>
  qabbrev_tac `aa = poly_chop (GF bn254_p) (bn254$poly13_to_list a)` >>
  qabbrev_tac `bb = poly_chop (GF bn254_p) (bn254$poly13_to_list b)` >>
  qabbrev_tac `oo = poly_chop (GF bn254_p) (bn254$poly13_to_list out)` >>
  qabbrev_tac `rr = poly_chop (GF bn254_p)
    (bn254$poly13_to_list (bn254$poly13_mulsub out a b))` >>
  qabbrev_tac `pp = poly_mult (GF bn254_p) aa bb` >>
  qabbrev_tac `dd = poly_sub (GF bn254_p) oo pp` >>
  `Poly (GF bn254_p) aa /\ Poly (GF bn254_p) bb /\
   Poly (GF bn254_p) oo /\ Poly (GF bn254_p) rr` by
   (fs[Abbr`aa`, Abbr`bb`, Abbr`oo`, Abbr`rr`] >>
    metis_tac[fp13_polynomial_canonical]) >>
  `Poly (GF bn254_p) pp /\ Poly (GF bn254_p) dd` by
   (qunabbrev_tac `pp` >> qunabbrev_tac `dd` >>
    metis_tac[poly_mult_poly, poly_sub_poly]) >>
  `poly_deg (GF bn254_p) oo <= 12 /\
   poly_deg (GF bn254_p) rr <= 12 /\
   poly_deg (GF bn254_p) aa + poly_deg (GF bn254_p) bb <= 12` by
    simp[Abbr`oo`, Abbr`rr`, Abbr`aa`, Abbr`bb`,
         fp13_polynomial_degree, bn254Theory.poly13_deg_le_12] >>
  `poly_deg (GF bn254_p) pp <= 12` by
   (`poly_deg (GF bn254_p) pp <=
     poly_deg (GF bn254_p) aa + poly_deg (GF bn254_p) bb` by
     (qunabbrev_tac `pp` >> metis_tac[poly_deg_mult]) >>
    decide_tac) >>
  `poly_deg (GF bn254_p) dd <= 12` by
   (`poly_deg (GF bn254_p) dd <=
     MAX (poly_deg (GF bn254_p) oo) (poly_deg (GF bn254_p) pp)` by
     (qunabbrev_tac `dd` >> metis_tac[poly_deg_sub]) >>
    fs[MAX_DEF] >> decide_tac) >>
  `!k. k < 13 ==>
    poly_coeff (GF bn254_p) rr k = poly_coeff (GF bn254_p) dd k` by
   (rpt strip_tac >>
    fs[Abbr`rr`, Abbr`dd`, Abbr`oo`, Abbr`pp`, Abbr`aa`, Abbr`bb`] >>
    REWRITE_TAC[GSYM poly_sub_def] >>
    irule fp13_mulsub_polynomial_coefficients >> asm_rewrite_tac[]) >>
  `!k. poly_coeff (GF bn254_p) rr k =
       poly_coeff (GF bn254_p) dd k` by
   (gen_tac >> Cases_on `k < 13` >- metis_tac[] >>
    `poly_deg (GF bn254_p) rr < k /\
     poly_deg (GF bn254_p) dd < k` by decide_tac >>
    metis_tac[fp13_coeff_above_degree]) >>
  metis_tac[polyBinomialTheory.poly_coeff_eq_poly_eq]
QED

Theorem fp13_rounded_div_polynomial_degree:
  poly_deg (GF p)
    (poly_chop (GF p)
      (bn254$poly13_to_list (bn254$poly13_rounded_div a b))) <=
  poly_deg (GF p) (poly_chop (GF p) (bn254$poly13_to_list a)) -
  poly_deg (GF p) (poly_chop (GF p) (bn254$poly13_to_list b))
Proof
  REWRITE_TAC[fp13_polynomial_degree, fp13_rounded_div_degree]
QED

Theorem fp13_div_outer_closed:
  !temp o_acc b degb dega i.
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list o_acc) ==>
  EVERY (\c. c < bn254_p)
    (bn254$poly13_to_list
      (bn254$poly13_rounded_div_outer temp o_acc b degb dega i))
Proof
  ho_match_mp_tac bn254Theory.poly13_rounded_div_outer_ind >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  ONCE_REWRITE_TAC[bn254Theory.poly13_rounded_div_outer_def] >>
  simp_tac std_ss[LET_THM] >> IF_CASES_TAC >> fs[] >>
  metis_tac[fp13_set_closed, fp13_bn_add_field]
QED

Theorem fp13_rounded_div_closed:
  EVERY (\c. c < bn254_p)
    (bn254$poly13_to_list (bn254$poly13_rounded_div a b))
Proof
  REWRITE_TAC[bn254Theory.poly13_rounded_div_def] >>
  simp_tac std_ss[LET_THM] >> IF_CASES_TAC >>
  simp[fp13_div_outer_closed, bn254Theory.poly13_zero_def,
       bn254Theory.poly13_to_list_def, bn254_p_def]
QED

Theorem fp13_bn_div_cancel:
  x < bn254_p /\ 0 < y /\ y < bn254_p ==>
  (GF bn254_p).prod.op y (bn254$fdiv x y) = x
Proof
  strip_tac >>
  `bn254$finv y < bn254_p /\
   (y * bn254$finv y) MOD bn254_p = 1` by
   (mp_tac (Q.INST [`t` |-> `y`]
      bn254FieldCorrectnessTheory.bn254_finv_product) >>
    simp[bn254Theory.bn254p_def, GSYM bn254_p_def]) >>
  `Ring (GF bn254_p) /\
   x IN (GF bn254_p).carrier /\ y IN (GF bn254_p).carrier /\
   bn254$finv y IN (GF bn254_p).carrier` by
    simp[GF_ring, GF_eval, bn254_p_def] >>
  `bn254$fdiv x y = (GF bn254_p).prod.op (bn254$finv y) x` by
    simp[bn254Theory.fdiv_def, bn254Theory.fmul_def, GF_eval,
         bn254Theory.bn254p_def, bn254_p_def] >>
  `(GF bn254_p).prod.op y (bn254$finv y) = (GF bn254_p).prod.id` by
    simp[GF_eval] >>
  metis_tac[ring_mult_assoc, ring_mult_lone]
QED

Theorem fp13_bn_div_nonzero:
  0 < x /\ x < bn254_p /\ 0 < y /\ y < bn254_p ==>
  bn254$fdiv x y <> 0
Proof
  strip_tac >>
  `(GF bn254_p).prod.op y (bn254$fdiv x y) = x` by
    metis_tac[fp13_bn_div_cancel] >>
  `0 < bn254_p` by simp[bn254_p_def] >>
  CCONTR_TAC >> fs[GF_eval]
QED

Theorem fp13_rounded_div_leading_nonzero:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list a) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list b) /\
  0 < bn254$poly13_deg b /\
  bn254$poly13_deg b <= bn254$poly13_deg a ==>
  bn254$poly13_get (bn254$poly13_rounded_div a b)
    (bn254$poly13_deg a - bn254$poly13_deg b) <> 0
Proof
  strip_tac >>
  `bn254$poly13_deg a < 13 /\ bn254$poly13_deg b < 13` by
    metis_tac[bn254Theory.poly13_deg_le_12,
              DECIDE ``(n:num) <= 12 ==> n < 13``] >>
  `0 < bn254$poly13_deg a` by decide_tac >>
  `bn254$poly13_get a (bn254$poly13_deg a) <> 0 /\
   bn254$poly13_get b (bn254$poly13_deg b) <> 0` by
    metis_tac[fp13_leading_nonzero] >>
  `bn254$poly13_get a (bn254$poly13_deg a) < bn254_p /\
   bn254$poly13_get b (bn254$poly13_deg b) < bn254_p` by
    metis_tac[fp13_get_closed] >>
  `bn254$fdiv (bn254$poly13_get a (bn254$poly13_deg a))
    (bn254$poly13_get b (bn254$poly13_deg b)) <> 0` by
    metis_tac[fp13_bn_div_nonzero,
              DECIDE ``(0:num) < n <=> n <> 0``] >>
  metis_tac[fp13_rounded_div_leading]
QED

Theorem fp13_rounded_div_degree_exact:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list a) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list b) /\
  0 < bn254$poly13_deg b /\
  bn254$poly13_deg b <= bn254$poly13_deg a ==>
  bn254$poly13_deg (bn254$poly13_rounded_div a b) =
    bn254$poly13_deg a - bn254$poly13_deg b
Proof
  strip_tac >>
  `bn254$poly13_get (bn254$poly13_rounded_div a b)
    (bn254$poly13_deg a - bn254$poly13_deg b) <> 0` by
    metis_tac[fp13_rounded_div_leading_nonzero] >>
  `bn254$poly13_deg a - bn254$poly13_deg b < 13` by
    metis_tac[bn254Theory.poly13_deg_le_12,
              DECIDE ``(m:num) <= 12 ==> m-n < 13``] >>
  `bn254$poly13_deg (bn254$poly13_rounded_div a b) <=
   bn254$poly13_deg a - bn254$poly13_deg b` by
    metis_tac[fp13_rounded_div_degree] >>
  Cases_on `bn254$poly13_deg (bn254$poly13_rounded_div a b) <
    bn254$poly13_deg a - bn254$poly13_deg b`
  >- metis_tac[fp13_canonical_support, fp13_rounded_div_closed] >>
  decide_tac
QED

Theorem fp13_polynomial_leading:
  EVERY (\c. c < p) (bn254$poly13_to_list t) ==>
  poly_lead (GF p) (poly_chop (GF p) (bn254$poly13_to_list t)) =
    bn254$poly13_get t (bn254$poly13_deg t)
Proof
  strip_tac >>
  `bn254$poly13_deg t < 13` by
    metis_tac[bn254Theory.poly13_deg_le_12,
              DECIDE ``(n:num) <= 12 ==> n < 13``] >>
  metis_tac[fp13_polynomial_coefficients, poly_coeff_lead,
            fp13_polynomial_degree]
QED

Theorem fp13_polynomial_leading_cancel:
  Field r /\ Poly r h /\ Poly r l /\ Poly r q /\
  l <> poly_zero r /\ q <> poly_zero r /\ 0 < poly_deg r h /\
  poly_deg r l + poly_deg r q = poly_deg r h /\
  r.prod.op (poly_lead r l) (poly_lead r q) = poly_lead r h ==>
  poly_deg r (poly_sub r h (poly_mult r l q)) < poly_deg r h
Proof
  strip_tac >>
  `Ring r /\ Poly r (poly_mult r l q)` by
    metis_tac[field_is_ring, poly_mult_poly] >>
  `poly_deg r (poly_mult r l q) = poly_deg r h /\
   poly_lead r (poly_mult r l q) = poly_lead r h` by
    metis_tac[poly_deg_mult_nonzero, poly_lead_mult] >>
  metis_tac[poly_deg_eq_lead_sub]
QED

Theorem fp13_polynomial_nonzero:
  EVERY (\c. c < p) (bn254$poly13_to_list t) /\ k < 13 /\
  bn254$poly13_get t k <> 0 ==>
  poly_chop (GF p) (bn254$poly13_to_list t) <> poly_zero (GF p)
Proof
  metis_tac[fp13_polynomial_coefficients, poly_coeff_zero, GF_zero]
QED

Theorem fp13_inverse_remainder_degree:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list high) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list low) /\
  0 < bn254$poly13_deg low /\
  bn254$poly13_deg low <= bn254$poly13_deg high ==>
  bn254$poly13_deg
    (bn254$poly13_mulsub high low (bn254$poly13_rounded_div high low)) <
  bn254$poly13_deg high
Proof
  strip_tac >>
  `Field (GF bn254_p) /\ Ring (GF bn254_p)` by
    simp[GF_field, bn254_p_prime, GF_ring, bn254_p_def] >>
  qabbrev_tac `q = bn254$poly13_rounded_div high low` >>
  `EVERY (\c. c < bn254_p) (bn254$poly13_to_list q)` by
    simp[Abbr`q`, fp13_rounded_div_closed] >>
  `bn254$poly13_deg q =
   bn254$poly13_deg high - bn254$poly13_deg low` by
   (qunabbrev_tac `q` >> irule fp13_rounded_div_degree_exact >>
    asm_rewrite_tac[]) >>
  `0 < bn254$poly13_deg high` by decide_tac >>
  `bn254$poly13_deg low + bn254$poly13_deg q <= 12` by
   (`bn254$poly13_deg high <= 12` by
      metis_tac[bn254Theory.poly13_deg_le_12] >>
    decide_tac) >>
  `bn254$poly13_deg high < 13 /\ bn254$poly13_deg low < 13` by
    metis_tac[bn254Theory.poly13_deg_le_12,
              DECIDE ``(n:num) <= 12 ==> n < 13``] >>
  `bn254$poly13_deg high - bn254$poly13_deg low < 13` by decide_tac >>
  `bn254$poly13_get low (bn254$poly13_deg low) <> 0` by
    metis_tac[fp13_leading_nonzero] >>
  `bn254$poly13_get q
    (bn254$poly13_deg high - bn254$poly13_deg low) <> 0` by
   (qunabbrev_tac `q` >> irule fp13_rounded_div_leading_nonzero >>
    asm_rewrite_tac[]) >>
  qabbrev_tac `hp = poly_chop (GF bn254_p) (bn254$poly13_to_list high)` >>
  qabbrev_tac `lp = poly_chop (GF bn254_p) (bn254$poly13_to_list low)` >>
  qabbrev_tac `qp = poly_chop (GF bn254_p) (bn254$poly13_to_list q)` >>
  `Poly (GF bn254_p) hp /\ Poly (GF bn254_p) lp /\
   Poly (GF bn254_p) qp /\
   lp <> poly_zero (GF bn254_p) /\ qp <> poly_zero (GF bn254_p)` by
   (FULL_SIMP_TAC bool_ss[Abbr`hp`, Abbr`lp`, Abbr`qp`] >>
    metis_tac[fp13_polynomial_canonical, fp13_polynomial_nonzero]) >>
  `poly_deg (GF bn254_p) lp + poly_deg (GF bn254_p) qp =
   poly_deg (GF bn254_p) hp /\ 0 < poly_deg (GF bn254_p) hp` by
   (simp[Abbr`lp`, Abbr`qp`, Abbr`hp`, fp13_polynomial_degree] >>
    decide_tac) >>
  `poly_lead (GF bn254_p) qp =
   bn254$fdiv (poly_lead (GF bn254_p) hp) (poly_lead (GF bn254_p) lp)` by
   (simp_tac std_ss[Abbr`qp`, Abbr`hp`, Abbr`lp`] >>
    asm_simp_tac bool_ss[fp13_polynomial_leading] >>
    qunabbrev_tac `q` >> irule fp13_rounded_div_leading >>
    asm_rewrite_tac[]) >>
  `poly_lead (GF bn254_p) hp < bn254_p /\
   poly_lead (GF bn254_p) lp < bn254_p` by
    metis_tac[poly_lead_element, GF_element] >>
  `0 < poly_lead (GF bn254_p) lp` by
    metis_tac[poly_lead_nonzero, GF_zero,
              DECIDE ``(0:num) < n <=> n <> 0``] >>
  `(GF bn254_p).prod.op
    (poly_lead (GF bn254_p) lp) (poly_lead (GF bn254_p) qp) =
   poly_lead (GF bn254_p) hp` by metis_tac[fp13_bn_div_cancel] >>
  `poly_deg (GF bn254_p)
    (poly_sub (GF bn254_p) hp (poly_mult (GF bn254_p) lp qp)) <
   poly_deg (GF bn254_p) hp` by
   (irule fp13_polynomial_leading_cancel >> asm_rewrite_tac[]) >>
  `poly_chop (GF bn254_p)
    (bn254$poly13_to_list (bn254$poly13_mulsub high low q)) =
   poly_sub (GF bn254_p) hp (poly_mult (GF bn254_p) lp qp)` by
   (FULL_SIMP_TAC bool_ss[Abbr`hp`, Abbr`lp`, Abbr`qp`] >>
    irule fp13_mulsub_polynomial >> asm_rewrite_tac[]) >>
  FULL_SIMP_TAC bool_ss[Abbr`hp`] >>
  metis_tac[fp13_polynomial_degree]
QED

Theorem fp13_zero_polynomial:
  poly_chop (GF p) (bn254$poly13_to_list bn254$poly13_zero) =
    poly_zero (GF p)
Proof
  simp[bn254Theory.poly13_zero_def, bn254Theory.poly13_to_list_def,
       poly_chop_def, zero_poly_def, poly_zero, GF_eval]
QED

Theorem fp13_mulsub_zero:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list out) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list a) ==>
  bn254$poly13_mulsub out a bn254$poly13_zero = out
Proof
  strip_tac >>
  `Ring (GF bn254_p)` by simp[GF_ring, bn254_p_def] >>
  `Poly (GF bn254_p)
    (poly_chop (GF bn254_p) (bn254$poly13_to_list out)) /\
   Poly (GF bn254_p)
    (poly_chop (GF bn254_p) (bn254$poly13_to_list a))` by
    metis_tac[fp13_polynomial_canonical] >>
  `EVERY (\c. c < bn254_p) (bn254$poly13_to_list bn254$poly13_zero) /\
   bn254$poly13_deg a + bn254$poly13_deg bn254$poly13_zero <= 12` by
    simp[bn254Theory.poly13_zero_def, bn254Theory.poly13_to_list_def,
         bn254Theory.poly13_deg_def, bn254Theory.poly13_deg_le_12,
         bn254_p_def] >>
  `poly_chop (GF bn254_p)
    (bn254$poly13_to_list
      (bn254$poly13_mulsub out a bn254$poly13_zero)) =
   poly_chop (GF bn254_p) (bn254$poly13_to_list out)` by
   (mp_tac (Q.INST [`b` |-> `bn254$poly13_zero`] fp13_mulsub_polynomial) >>
    asm_simp_tac std_ss
      [fp13_zero_polynomial, poly_mult_rzero, poly_sub_rzero]) >>
  `bn254$poly13_to_list (bn254$poly13_mulsub out a bn254$poly13_zero) =
   bn254$poly13_to_list out` by
    metis_tac[poly_chop_eq_chop, bn254Theory.poly13_to_list_length] >>
  metis_tac[fp12_bn_conversion_roundtrip]
QED

(* With a non-Euclidean quotient the maximum degree need not fall on each
   iteration.  The orientation bit accounts for the intervening swap and
   for an equal-degree pair.  This rank starts at 24 for the actual initial
   degrees (12, at most 11), rather than requiring 30 Euclidean steps. *)
Theorem fp13_inverse_rank_step:
  0 < (lo:num) /\
  ((hi < lo /\ next = hi) \/ (lo <= hi /\ next < hi)) ==>
  2 * MAX lo next + (if lo <= next then 1 else 0) <
  2 * MAX hi lo + (if hi <= lo then 1 else 0)
Proof
  strip_tac >> rpt IF_CASES_TAC >> fs[MAX_DEF] >> decide_tac
QED

Theorem fp13_inverse_rank_initial:
  (lo:num) < 12 ==>
  2 * MAX 12 lo + (if 12 <= lo then 1 else 0) = 24
Proof
  simp[MAX_DEF]
QED

Theorem fp13_inverse_actual_rank_step[local]:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list high) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list low) /\
  0 < bn254$poly13_deg low ==>
  2 * MAX (bn254$poly13_deg low)
    (bn254$poly13_deg
      (bn254$poly13_mulsub high low (bn254$poly13_rounded_div high low))) +
    (if bn254$poly13_deg low <=
      bn254$poly13_deg
        (bn254$poly13_mulsub high low (bn254$poly13_rounded_div high low))
     then 1 else 0) <
  2 * MAX (bn254$poly13_deg high) (bn254$poly13_deg low) +
    (if bn254$poly13_deg high <= bn254$poly13_deg low then 1 else 0)
Proof
  strip_tac >> irule fp13_inverse_rank_step >> asm_rewrite_tac[] >>
  Cases_on `bn254$poly13_deg high < bn254$poly13_deg low`
  >- (`bn254$poly13_deg low > bn254$poly13_deg high` by decide_tac >>
      `bn254$poly13_rounded_div high low = bn254$poly13_zero` by
       (REWRITE_TAC[bn254Theory.poly13_rounded_div_def] >>
        asm_simp_tac bool_ss[LET_THM]) >>
      DISJ1_TAC >> asm_simp_tac bool_ss[fp13_mulsub_zero]) >>
  `bn254$poly13_deg low <= bn254$poly13_deg high` by decide_tac >>
  DISJ2_TAC >> asm_simp_tac bool_ss[fp13_inverse_remainder_degree]
QED

Definition fp13_inverse_rank_def:
  fp13_inverse_rank
    (low:num#num#num#num#num#num#num#num#num#num#num#num#num)
    (high:num#num#num#num#num#num#num#num#num#num#num#num#num) =
  2 * MAX (bn254$poly13_deg high) (bn254$poly13_deg low) +
    (if bn254$poly13_deg high <= bn254$poly13_deg low then 1 else 0)
End

Theorem fp13_inverse_rank_decreases:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list high) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list low) /\
  0 < bn254$poly13_deg low ==>
  fp13_inverse_rank
    (bn254$poly13_mulsub high low (bn254$poly13_rounded_div high low)) low <
  fp13_inverse_rank low high
Proof
  REWRITE_TAC[fp13_inverse_rank_def] >>
  metis_tac[fp13_inverse_actual_rank_step]
QED

Theorem fp13_inverse_loop_invariant:
  (!lm hm low high.
    pstate lm hm low high /\ 0 < bn254$poly13_deg low ==>
    pstate
      (bn254$poly13_mulsub hm lm (bn254$poly13_rounded_div high low)) lm
      (bn254$poly13_mulsub high low (bn254$poly13_rounded_div high low)) low)
  ==>
  !fuel lm hm low high.
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list lm) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list hm) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list low) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list high) /\
  pstate lm hm low high /\ fp13_inverse_rank low high < fuel ==>
  ?lm' hm' low' high'.
    EVERY (\c. c < bn254_p) (bn254$poly13_to_list lm') /\
    EVERY (\c. c < bn254_p) (bn254$poly13_to_list hm') /\
    EVERY (\c. c < bn254_p) (bn254$poly13_to_list low') /\
    EVERY (\c. c < bn254_p) (bn254$poly13_to_list high') /\
    pstate lm' hm' low' high' /\ bn254$poly13_deg low' = 0 /\
    bn254$poly13_inv_loop fuel lm hm low high =
      (lm', bn254$poly13_get low' 0)
Proof
  strip_tac >> Induct >- simp[] >>
  rpt gen_tac >> strip_tac >> Cases_on `bn254$poly13_deg low = 0`
  >- (qexists_tac `lm` >> qexists_tac `hm` >>
      qexists_tac `low` >> qexists_tac `high` >>
      asm_rewrite_tac[] >>
      ONCE_REWRITE_TAC[bn254Theory.poly13_inv_loop_def] >>
      asm_simp_tac (srw_ss()) []) >>
  `0 < bn254$poly13_deg low` by decide_tac >>
  `EVERY (\c. c < bn254_p)
    (bn254$poly13_to_list
      (bn254$poly13_mulsub hm lm (bn254$poly13_rounded_div high low))) /\
   EVERY (\c. c < bn254_p)
    (bn254$poly13_to_list
      (bn254$poly13_mulsub high low (bn254$poly13_rounded_div high low)))` by
    metis_tac[bn254Theory.poly13_mulsub_def, fp13_mulsub_outer_closed] >>
  `fp13_inverse_rank
    (bn254$poly13_mulsub high low (bn254$poly13_rounded_div high low)) low <
   fp13_inverse_rank low high` by
   (irule fp13_inverse_rank_decreases >> asm_rewrite_tac[]) >>
  `fp13_inverse_rank
    (bn254$poly13_mulsub high low (bn254$poly13_rounded_div high low)) low <
   fuel` by decide_tac >>
  `pstate
    (bn254$poly13_mulsub hm lm (bn254$poly13_rounded_div high low)) lm
    (bn254$poly13_mulsub high low (bn254$poly13_rounded_div high low)) low` by
   (qpat_x_assum `!lm hm low high. _ ==> pstate _ _ _ _`
      (qspecl_then [`lm`, `hm`, `low`, `high`] mp_tac) >>
    asm_rewrite_tac[]) >>
  ONCE_REWRITE_TAC[bn254Theory.poly13_inv_loop_def] >>
  asm_simp_tac (srw_ss()) [LET_THM] >>
  qpat_x_assum `!lm hm low high. _ ==> ?a b c d. _`
    (qspecl_then
      [`bn254$poly13_mulsub hm lm (bn254$poly13_rounded_div high low)`,
       `lm`,
       `bn254$poly13_mulsub high low (bn254$poly13_rounded_div high low)`,
       `low`] mp_tac) >>
  asm_simp_tac bool_ss[]
QED

Theorem fp13_inverse_initial_rank:
  fp12_rep bn254_p t a ==>
  fp13_inverse_rank (bn254$poly12_to_poly13 t) bn254$poly13_modulus = 24
Proof
  strip_tac >>
  `EVERY (\c. c < bn254_p) (fp12_coeffs t)` by fs[fp12_rep_def] >>
  `poly_deg (GF bn254_p) (fp12_of_tuple bn254_p t) < 12` by
    metis_tac[fp12_of_tuple_polynomial] >>
  `bn254$poly13_deg (bn254$poly12_to_poly13 t) < 12` by
    metis_tac[fp13_polynomial_degree, fp12_bn_padded_representation] >>
  `bn254$poly13_deg bn254$poly13_modulus = 12` by EVAL_TAC >>
  asm_simp_tac bool_ss[fp13_inverse_rank_def, fp13_inverse_rank_initial]
QED

(* This is a fuel-adequacy theorem for the actual executable loop.
   The separate arithmetic invariant must establish that its terminal
   degree-zero polynomial is nonzero before using its scalar inverse. *)
Theorem fp13_inverse_thirty_fuel:
  fp12_rep bn254_p t a ==>
  ?lm hm low high.
    EVERY (\c. c < bn254_p) (bn254$poly13_to_list lm) /\
    EVERY (\c. c < bn254_p) (bn254$poly13_to_list hm) /\
    EVERY (\c. c < bn254_p) (bn254$poly13_to_list low) /\
    EVERY (\c. c < bn254_p) (bn254$poly13_to_list high) /\
    bn254$poly13_deg low = 0 /\
    bn254$poly13_inv_loop 30 bn254$poly13_one bn254$poly13_zero
      (bn254$poly12_to_poly13 t) bn254$poly13_modulus =
      (lm, bn254$poly13_get low 0)
Proof
  strip_tac >>
  `EVERY (\c. c < bn254_p) (bn254$poly13_to_list bn254$poly13_one) /\
   EVERY (\c. c < bn254_p) (bn254$poly13_to_list bn254$poly13_zero) /\
   EVERY (\c. c < bn254_p) (bn254$poly13_to_list bn254$poly13_modulus)` by
    EVAL_TAC >>
  `EVERY (\c. c < bn254_p)
    (bn254$poly13_to_list (bn254$poly12_to_poly13 t))` by
   (`EVERY (\c. c < bn254_p) (fp12_coeffs t)` by fs[fp12_rep_def] >>
    `0 < bn254_p` by simp[bn254_p_def] >>
    asm_simp_tac bool_ss[fp12_bn_padded_list, EVERY_APPEND, EVERY_DEF]) >>
  `fp13_inverse_rank (bn254$poly12_to_poly13 t) bn254$poly13_modulus = 24` by
    metis_tac[fp13_inverse_initial_rank] >>
  mp_tac (Q.INST [`pstate` |-> `\lm hm low high. T`]
    fp13_inverse_loop_invariant) >>
  simp_tac std_ss[] >>
  disch_then (qspecl_then
    [`30`, `bn254$poly13_one`, `bn254$poly13_zero`,
     `bn254$poly12_to_poly13 t`, `bn254$poly13_modulus`] mp_tac) >>
  asm_simp_tac (srw_ss()) []
QED

Theorem fp13_inverse_coprime_step:
  !(r:'a ring) high low q.
  Field r /\ Poly r high /\ Poly r low /\ Poly r q ==>
  (pcoprime low high <=> pcoprime (poly_sub r high (poly_mult r low q)) low)
Proof
  metis_tac[bls_inverse_coprime_update]
QED

Overload bir[local] = ``GF bn254_p``
Overload bcp[local] = ``\t. poly_chop (GF bn254_p) (bn254$poly13_to_list t)``
Overload baz[local] = ``bn254_fp12_poly``

Definition bn_inverse_state_def:
  bn_inverse_state (a:num list) lm hm low high <=>
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list lm) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list hm) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list low) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list high) /\
  Poly bir a /\
  poly_gcd bir (bcp low) (bcp high)
    IN (Invertibles (PolyRing bir).prod).carrier /\
  0 < poly_deg bir (bcp high) /\
  poly_deg bir (bcp lm) + poly_deg bir (bcp high) <= 12 /\
  poly_deg bir (bcp hm) + poly_deg bir (bcp low) <= 12 /\
  poly_mod bir (poly_mult bir a (bcp lm)) baz = poly_mod bir (bcp low) baz /\
  poly_mod bir (poly_mult bir a (bcp hm)) baz = poly_mod bir (bcp high) baz
End

Theorem bn_inverse_field[local]:
  Field bir /\ Ring bir
Proof
  simp[GF_field, bn254_p_prime, GF_ring, bn254_p_def]
QED

Theorem bn_inverse_modulus[local]:
  IPoly bir baz /\ Poly bir baz /\ poly_monic bir baz /\
  poly_deg bir baz = 12 /\ Unit bir (poly_lead bir baz) /\ baz <> []
Proof
  metis_tac[bn254_fp12_irreducible, bn254_fp12_poly_monic,
    bn254_fp12_poly_degree, poly_irreducible_poly, poly_monic_ulead,
    bn_inverse_field, poly_deg_zero, poly_zero, DECIDE ``~((12:num) = 0)``]
QED

Theorem bn_inverse_state_nonzero:
  bn_inverse_state a lm hm low high ==> bcp low <> []
Proof
  strip_tac >>
  `Poly bir (bcp high)` by
    (irule fp13_polynomial_canonical >> fs[bn_inverse_state_def]) >>
  metis_tac[bn_inverse_state_def, bn_inverse_field, bls_inverse_zero_exclusion]
QED

Theorem bn_inverse_step:
  bn_inverse_state a lm hm low high /\ 0 < bn254$poly13_deg low ==>
  bn_inverse_state a
    (bn254$poly13_mulsub hm lm (bn254$poly13_rounded_div high low)) lm
    (bn254$poly13_mulsub high low (bn254$poly13_rounded_div high low)) low
Proof
  strip_tac >>
  qpat_x_assum `bn_inverse_state _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[bn_inverse_state_def]) >>
  qabbrev_tac `q = bn254$poly13_rounded_div high low` >>
  qabbrev_tac `nm = bn254$poly13_mulsub hm lm q` >>
  qabbrev_tac `new = bn254$poly13_mulsub high low q` >>
  `EVERY (\c. c < bn254_p) (bn254$poly13_to_list q)` by
    simp[Abbr`q`, fp13_rounded_div_closed] >>
  `EVERY (\c. c < bn254_p) (bn254$poly13_to_list nm) /\
   EVERY (\c. c < bn254_p) (bn254$poly13_to_list new)` by
    (FULL_SIMP_TAC bool_ss[Abbr`nm`, Abbr`new`] >>
     metis_tac[bn254Theory.poly13_mulsub_def, fp13_mulsub_outer_closed]) >>
  `Poly bir (bcp lm) /\ Poly bir (bcp hm) /\ Poly bir (bcp low) /\
   Poly bir (bcp high) /\ Poly bir (bcp q) /\ Poly bir (bcp nm) /\
   Poly bir (bcp new)` by metis_tac[fp13_polynomial_canonical] >>
  Cases_on `bn254$poly13_deg high < bn254$poly13_deg low`
  >- (
    `bn254$poly13_deg low > bn254$poly13_deg high` by decide_tac >>
    `q = bn254$poly13_zero` by
      (simp_tac std_ss
         [Abbr`q`, bn254Theory.poly13_rounded_div_def, LET_THM] >>
       asm_rewrite_tac[]) >>
    `nm = hm /\ new = high` by
      asm_simp_tac bool_ss[Abbr`nm`, Abbr`new`, fp13_mulsub_zero] >>
    `poly_gcd bir (bcp high) (bcp low)
       IN (Invertibles (PolyRing bir).prod).carrier` by
      metis_tac[poly_coprime_sym, bn_inverse_field] >>
    FULL_SIMP_TAC bool_ss[bn_inverse_state_def, fp13_polynomial_degree]) >>
  `bn254$poly13_deg low <= bn254$poly13_deg high` by decide_tac >>
  `poly_deg bir (bcp low) <= poly_deg bir (bcp high)` by
    simp[fp13_polynomial_degree] >>
  `bn254$poly13_deg q <=
     bn254$poly13_deg high - bn254$poly13_deg low` by
    simp[Abbr`q`, fp13_rounded_div_degree] >>
  `poly_deg bir (bcp q) <=
     poly_deg bir (bcp high) - poly_deg bir (bcp low)` by
    simp[fp13_polynomial_degree] >>
  `bn254$poly13_deg lm + bn254$poly13_deg q <= 12 /\
   bn254$poly13_deg low + bn254$poly13_deg q <= 12` by
    (`bn254$poly13_deg lm + bn254$poly13_deg high <= 12` by
       metis_tac[fp13_polynomial_degree] >>
     `bn254$poly13_deg high <= 12` by
       metis_tac[bn254Theory.poly13_deg_le_12] >>
     decide_tac) >>
  `bcp nm = poly_sub bir (bcp hm)
              (poly_mult bir (bcp lm) (bcp q))` by
    (FULL_SIMP_TAC bool_ss[Abbr`nm`] >>
     irule fp13_mulsub_polynomial >> asm_rewrite_tac[]) >>
  `bcp new = poly_sub bir (bcp high)
               (poly_mult bir (bcp low) (bcp q))` by
    (FULL_SIMP_TAC bool_ss[Abbr`new`] >>
     irule fp13_mulsub_polynomial >> asm_rewrite_tac[]) >>
  `poly_gcd bir (bcp new) (bcp low)
     IN (Invertibles (PolyRing bir).prod).carrier` by
    metis_tac[fp13_inverse_coprime_step, bn_inverse_field] >>
  `poly_deg bir (bcp nm) + poly_deg bir (bcp low) <= 12` by
    metis_tac[bls_inverse_degree_step, bn_inverse_field] >>
  `poly_deg bir (bcp new) < poly_deg bir (bcp high)` by
    (`bn254$poly13_deg new < bn254$poly13_deg high` by
       (FULL_SIMP_TAC bool_ss[Abbr`new`, Abbr`q`] >>
        irule fp13_inverse_remainder_degree >> asm_rewrite_tac[]) >>
     metis_tac[fp13_polynomial_degree]) >>
  `poly_deg bir (bcp lm) + poly_deg bir (bcp new) <= 12` by decide_tac >>
  `poly_mult bir (bcp q) (bcp low) =
   poly_mult bir (bcp low) (bcp q)` by
    metis_tac[poly_mult_comm, bn_inverse_field] >>
  `poly_mod bir
     (poly_mult bir a
       (poly_sub bir (bcp hm) (poly_mult bir (bcp lm) (bcp q)))) baz =
   poly_mod bir
     (poly_sub bir (bcp high) (poly_mult bir (bcp q) (bcp low))) baz` by
    (mp_tac (ISPECL
       [``bir``, ``a:num list``, ``bcp lm``, ``bcp hm``, ``bcp q``,
        ``bcp low``, ``bcp high``, ``baz``] bls_inverse_modular_update) >>
     asm_simp_tac std_ss[bn_inverse_field, bn_inverse_modulus]) >>
  `poly_mod bir (poly_mult bir a (bcp nm)) baz =
   poly_mod bir (bcp new) baz` by metis_tac[] >>
  `0 < poly_deg bir (bcp low)` by metis_tac[fp13_polynomial_degree] >>
  asm_simp_tac bool_ss[bn_inverse_state_def]
QED

Theorem bn_inverse_initial_models[local]:
  bcp bn254$poly13_one = [1] /\ bcp bn254$poly13_zero = [] /\
  bcp bn254$poly13_modulus = baz
Proof
  `bn254$poly13_one = bn254$poly12_to_poly13 bn254$poly12_one /\
   bn254$poly13_zero = bn254$poly12_to_poly13 bn254$poly12_zero` by
    EVAL_TAC >>
  asm_simp_tac bool_ss
    [fp12_bn_padded_representation, fp12_of_tuple_zero_one,
     fp12_bn254_modulus] >>
  metis_tac[poly_chop_poly, bn_inverse_modulus, bn_inverse_field]
QED

Theorem bn_inverse_one[local]:
  (PolyRing bir).prod.id = [1]
Proof
  simp[poly_one, GF_eval]
QED

Theorem bn_inverse_initial_canonical[local]:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list bn254$poly13_one) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list bn254$poly13_zero) /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list bn254$poly13_modulus)
Proof
  EVAL_TAC
QED

Theorem bn_inverse_initial:
  Poly bir a /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list low) /\
  bcp low = a /\ a <> [] /\ poly_deg bir a < 12 ==>
  bn_inverse_state a bn254$poly13_one bn254$poly13_zero
    low bn254$poly13_modulus
Proof
  strip_tac >>
  `poly_gcd bir a baz IN (Invertibles (PolyRing bir).prod).carrier` by
    metis_tac[bls_inverse_initial_coprime, bn_inverse_modulus,
              bn_inverse_field] >>
  `poly_mult bir a [1] = a` by
    metis_tac[poly_mult_rone, bn_inverse_field, bn_inverse_one] >>
  `poly_mod bir baz baz = []` by
    metis_tac[poly_div_mod_id, bn_inverse_modulus, bn_inverse_field,
              poly_zero] >>
  `poly_mod bir [] baz = []` by
    metis_tac[poly_zero_mod, bn_inverse_modulus, bn_inverse_field,
              poly_zero] >>
  `poly_deg bir [1] = 0 /\ poly_deg bir [] = 0` by simp[poly_deg_def] >>
  asm_simp_tac std_ss
    [bn_inverse_state_def, bn_inverse_initial_models,
     bn_inverse_initial_canonical, bn_inverse_modulus, poly_mult_of_zero] >>
  decide_tac
QED

Definition bn_inverse_result_def:
  bn_inverse_result (a:num list) (out,c) <=>
  EVERY (\x. x < bn254_p) (bn254$poly13_to_list out) /\
  0 < c /\ c < bn254_p /\ poly_deg bir (bcp out) < 12 /\
  poly_mod bir (poly_mult bir a (bcp out)) baz = [c]
End

Theorem bn_inverse_terminal:
  bn_inverse_state a lm hm low high /\ bcp low = [c] ==>
  bn_inverse_result a (lm, bn254$poly13_get low 0)
Proof
  strip_tac >>
  `Poly bir (bcp low)` by
    (irule fp13_polynomial_canonical >> fs[bn_inverse_state_def]) >>
  `c IN bir.carrier /\ c <> bir.sum.id` by
    metis_tac[poly_nonzero_element_poly] >>
  `poly_deg bir (bcp lm) < 12` by
    (fs[bn_inverse_state_def] >> decide_tac) >>
  `poly_mod bir (bcp low) baz = [c]` by
    (PURE_ONCE_REWRITE_TAC[ASSUME ``bcp low = [c]``] >>
     irule poly_mod_less >>
     fs[bn_inverse_modulus, bn_inverse_field, poly_deg_def]) >>
  `poly_coeff bir (bcp low) 0 = c` by simp[poly_coeff_0_cons] >>
  `poly_coeff bir (bcp low) 0 = bn254$poly13_get low 0` by
    (irule fp13_polynomial_coefficients >> fs[bn_inverse_state_def]) >>
  fs[bn_inverse_result_def, bn_inverse_state_def, GF_element, GF_zero]
QED

val bn_inverse_state_termination =
  MATCH_MP
    (Q.INST [`pstate` |-> `bn_inverse_state a`] fp13_inverse_loop_invariant)
    (Q.GENL [`lm`, `hm`, `low`, `high`] bn_inverse_step);

Theorem bn_inverse_loop_correct:
  bn_inverse_state a lm hm low high /\ fp13_inverse_rank low high < fuel ==>
  bn_inverse_result a (bn254$poly13_inv_loop fuel lm hm low high)
Proof
  strip_tac >>
  `EVERY (\c. c < bn254_p) (bn254$poly13_to_list lm) /\
   EVERY (\c. c < bn254_p) (bn254$poly13_to_list hm) /\
   EVERY (\c. c < bn254_p) (bn254$poly13_to_list low) /\
   EVERY (\c. c < bn254_p) (bn254$poly13_to_list high)` by
    fs[bn_inverse_state_def] >>
  mp_tac (Q.SPECL [`fuel`, `lm`, `hm`, `low`, `high`]
    bn_inverse_state_termination) >>
  asm_simp_tac bool_ss[] >> strip_tac >>
  `bcp low' <> []` by metis_tac[bn_inverse_state_nonzero] >>
  `Poly bir (bcp low') /\ poly_deg bir (bcp low') = 0` by
    metis_tac[fp13_polynomial_canonical, fp13_polynomial_degree] >>
  `?c. bcp low' = [c]` by metis_tac[poly_deg_eq_0, poly_zero] >>
  metis_tac[bn_inverse_terminal]
QED

Theorem bn_inverse_actual_loop:
  fp12_rep bn254_p t a /\ a <> bn254_fp12.sum.id ==>
  bn_inverse_result a
    (bn254$poly13_inv_loop 30 bn254$poly13_one bn254$poly13_zero
      (bn254$poly12_to_poly13 t) bn254$poly13_modulus)
Proof
  strip_tac >>
  `a IN bn254_fp12.carrier` by metis_tac[fp12_rep_bn254_iff] >>
  `Poly bir a /\ poly_deg bir a < 12` by fs[bn254_fp12_carrier] >>
  `bn254_fp12.sum.id = []` by simp[bn254_fp12_def, poly_mod_ring_ids] >>
  `a <> []` by metis_tac[] >>
  `bcp (bn254$poly12_to_poly13 t) = a` by
    fs[fp12_rep_def, fp12_bn_padded_representation] >>
  `EVERY (\c. c < bn254_p)
    (bn254$poly13_to_list (bn254$poly12_to_poly13 t))` by
    (`EVERY (\c. c < bn254_p) (fp12_coeffs t)` by fs[fp12_rep_def] >>
     `0 < bn254_p` by simp[bn254_p_def] >>
     asm_simp_tac bool_ss[fp12_bn_padded_list, EVERY_APPEND, EVERY_DEF]) >>
  `bn_inverse_state a bn254$poly13_one bn254$poly13_zero
     (bn254$poly12_to_poly13 t) bn254$poly13_modulus` by
    (irule bn_inverse_initial >> asm_rewrite_tac[]) >>
  `fp13_inverse_rank (bn254$poly12_to_poly13 t)
     bn254$poly13_modulus = 24` by metis_tac[fp13_inverse_initial_rank] >>
  irule bn_inverse_loop_correct >> asm_simp_tac (srw_ss()) []
QED

Theorem bn_inverse_scale_list:
  bn254$poly13_to_list (bn254$poly13_scale s t) =
  weak_cmult bir s (bn254$poly13_to_list t)
Proof
  PairCases_on `t` >>
  simp[bn254Theory.poly13_scale_def, bn254Theory.poly13_to_list_def,
       weak_cmult_def, bn254Theory.fmul_def, GF_eval,
       bn254Theory.bn254p_def, bn254_p_def]
QED

Theorem bn_inverse_scale:
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list t) /\ s < bn254_p ==>
  EVERY (\c. c < bn254_p)
    (bn254$poly13_to_list (bn254$poly13_scale s t)) /\
  bcp (bn254$poly13_scale s t) = poly_cmult bir s (bcp t)
Proof
  strip_tac >>
  `Weak bir (bn254$poly13_to_list t) /\ s IN bir.carrier` by
    fs[weak_def_alt, GF_element] >>
  `Weak bir (weak_cmult bir s (bn254$poly13_to_list t))` by
    metis_tac[weak_cmult_weak, bn_inverse_field] >>
  rewrite_tac[bn_inverse_scale_list] >> conj_tac
  >- fs[weak_def_alt, GF_element] >>
  rewrite_tac[poly_cmult_def] >>
  metis_tac[poly_chop_cmult, bn_inverse_field]
QED

Theorem bn_inverse_decode:
  bn254$poly13_to_poly12 u =
    bls12381$list_to_poly12 (bn254$poly13_to_list u)
Proof
  metis_tac[fp12_bn_list_decode, fp12_bn_conversion_roundtrip]
QED

Theorem bn_inverse_one_mod[local]:
  poly_mod bir [1] baz = [1]
Proof
  irule poly_mod_less >>
  metis_tac[bn_inverse_field, bn_inverse_modulus, poly_one_poly,
            bn_inverse_one, poly_deg_one, DECIDE ``(0:num) < 12``]
QED

Theorem bn_inverse_finish:
  a IN bn254_fp12.carrier /\ a <> bn254_fp12.sum.id /\
  EVERY (\x. x < bn254_p) (bn254$poly13_to_list out) /\
  poly_deg bir (bcp out) < 12 /\ 0 < c /\ c < bn254_p /\
  poly_mod bir (poly_mult bir a (bcp out)) baz = [c] ==>
  fp12_rep bn254_p
    (bn254$poly13_to_poly12
      (bn254$poly13_scale (bn254$finv c) out))
    ((Invertibles bn254_fp12.prod).inv a)
Proof
  strip_tac >>
  `1 < bn254_p /\ 0 < bn254_p` by simp[bn254_p_def] >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, FiniteField_def] >>
  `Poly bir a` by fs[bn254_fp12_carrier] >>
  qabbrev_tac `k = bn254$finv c` >>
  `k < bn254_p /\ (c*k) MOD bn254_p = 1` by
    (mp_tac (Q.INST [`t` |-> `c`]
       bn254FieldCorrectnessTheory.bn254_finv_product) >>
     simp[Abbr`k`, bn254Theory.bn254p_def, GSYM bn254_p_def]) >>
  `k IN bir.carrier /\ c IN bir.carrier` by simp[GF_element] >>
  `Poly bir (bcp out)` by metis_tac[fp13_polynomial_canonical] >>
  mp_tac (Q.INST [`t` |-> `out`, `s` |-> `k:num`] bn_inverse_scale) >>
  asm_simp_tac std_ss[] >> strip_tac >>
  `poly_deg bir (bcp (bn254$poly13_scale k out)) < 12` by
    metis_tac[poly_deg_cmult, bn_inverse_field, LESS_EQ_LESS_TRANS] >>
  `fp12_rep bn254_p (bn254$poly13_to_poly12 (bn254$poly13_scale k out))
     (bcp (bn254$poly13_scale k out))` by
    (rewrite_tac[bn_inverse_decode] >>
     irule bls_inverse_extract >> simp[]) >>
  `bcp (bn254$poly13_scale k out) IN bn254_fp12.carrier` by
    metis_tac[fp12_rep_bn254_iff] >>
  `bir.prod.op k c = 1` by fs[GF_mult, MULT_COMM] >>
  `poly_cmult bir k (bcp out) = (Invertibles bn254_fp12.prod).inv a` by
    (match_mp_tac (Q.ISPECL
       [`bir`, `baz`, `bn254_fp12`, `a:num list`, `bcp out`, `k:num`, `c:num`]
       bls_inverse_modular_scale) >>
     asm_simp_tac std_ss
       [bn_inverse_field, bn_inverse_modulus, GF_eval, GSYM bn254_fp12_def] >>
     metis_tac[MULT_COMM]) >>
  metis_tac[]
QED

Theorem bn254_poly12_inv_rep:
  fp12_rep bn254_p t a /\ a <> bn254_fp12.sum.id ==>
  fp12_rep bn254_p (bn254$poly12_inv t)
    ((Invertibles bn254_fp12.prod).inv a)
Proof
  strip_tac >>
  `bn_inverse_result a
     (bn254$poly13_inv_loop 30 bn254$poly13_one bn254$poly13_zero
       (bn254$poly12_to_poly13 t) bn254$poly13_modulus)` by
    metis_tac[bn_inverse_actual_loop] >>
  Cases_on
    `bn254$poly13_inv_loop 30 bn254$poly13_one bn254$poly13_zero
      (bn254$poly12_to_poly13 t) bn254$poly13_modulus` >>
  rename1
    `bn254$poly13_inv_loop 30 bn254$poly13_one bn254$poly13_zero
       (bn254$poly12_to_poly13 t) bn254$poly13_modulus = (out,c)` >>
  fs[bn_inverse_result_def] >>
  REWRITE_TAC
    [bn254Theory.poly12_inv_def, bn254Theory.poly12_inv_via_poly13_def,
     bn254Theory.poly13_inv_def] >>
  asm_simp_tac std_ss[LET_THM] >>
  irule bn_inverse_finish >> asm_simp_tac std_ss[] >>
  metis_tac[fp12_rep_bn254_iff]
QED

Theorem bn254_poly12_div_rep:
  fp12_rep bn254_p t a /\ fp12_rep bn254_p u b /\
  b <> bn254_fp12.sum.id ==>
  fp12_rep bn254_p (bn254$poly12_div t u)
    (bn254_fp12.prod.op a ((Invertibles bn254_fp12.prod).inv b))
Proof
  REWRITE_TAC[bn254Theory.poly12_div_def] >>
  metis_tac[fp12_rep_bn254_mul, bn254_poly12_inv_rep]
QED
