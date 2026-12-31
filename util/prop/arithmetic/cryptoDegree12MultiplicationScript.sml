(* Convolution and sparse-modulus reduction correctness for both Fp12 fields.
   fp12_rep_bn254_mul and fp12_rep_bls12381_mul refine multiplication of
   represented tuples; the squaring and exponent-loop theorems extend this.
   fp12_rep_bn254_final_exponentiation and
   fp12_rep_bls12381_final_exponentiation identify final exponentiation with
   field powering by the respective executable exponent, under fp12_rep. *)

Theory cryptoDegree12Multiplication
Ancestors
  cryptoDegree12Field cryptoField bn254 bls12381 pairingDegree12Fields
  bn254FieldCorrectness bls12381FieldCorrectness
  polyDivision polyModuloRing polyMonic polyRing polyWeak polynomial
  fieldInstances ringLib field ring number list arithmetic
  namedPrimes
Libs
  ringLib listLib

(* Descending sparse elimination, expressed in coefficient-ring operations.
   The quotient is an explicit division witness, not a replacement executable. *)

Definition fp23_coeffs_def:
  fp23_coeffs
    (c0:num,c1:num,c2:num,c3:num,c4:num,c5:num,c6:num,c7:num,
     c8:num,c9:num,c10:num,c11:num,c12:num,c13:num,c14:num,c15:num,
     c16:num,c17:num,c18:num,c19:num,c20:num,c21:num,c22:num) =
    [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15;
     c16;c17;c18;c19;c20;c21;c22]
End

Definition fp12_sparse_modulus_def:
  fp12_sparse_modulus (r:num Ring) a b =
    [b;ring_0 r;ring_0 r;ring_0 r;ring_0 r;ring_0 r;ring_neg r a;
     ring_0 r;ring_0 r;ring_0 r;ring_0 r;ring_0 r;ring_1 r]
End

Definition fp12_sparse_quotient_def:
  fp12_sparse_quotient (r:num Ring) a
    (c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,
     c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22) =
    [ring_add r c12 (ring_mul r a c18);
     ring_add r c13 (ring_mul r a c19);
     ring_add r c14 (ring_mul r a c20);
     ring_add r c15 (ring_mul r a c21);
     ring_add r c16 (ring_mul r a c22);
     c17;
     c18;
     c19;
     c20;
     c21;
     c22]
End

Definition fp12_sparse_remainder_def:
  fp12_sparse_remainder (r:num Ring) a b
    (c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,
     c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22) =
    (ring_sub r c0 (ring_mul r b (ring_add r c12 (ring_mul r a c18))),
     ring_sub r c1 (ring_mul r b (ring_add r c13 (ring_mul r a c19))),
     ring_sub r c2 (ring_mul r b (ring_add r c14 (ring_mul r a c20))),
     ring_sub r c3 (ring_mul r b (ring_add r c15 (ring_mul r a c21))),
     ring_sub r c4 (ring_mul r b (ring_add r c16 (ring_mul r a c22))),
     ring_sub r c5 (ring_mul r b c17),
     ring_add r (ring_sub r c6 (ring_mul r b c18))
       (ring_mul r a (ring_add r c12 (ring_mul r a c18))),
     ring_add r (ring_sub r c7 (ring_mul r b c19))
       (ring_mul r a (ring_add r c13 (ring_mul r a c19))),
     ring_add r (ring_sub r c8 (ring_mul r b c20))
       (ring_mul r a (ring_add r c14 (ring_mul r a c20))),
     ring_add r (ring_sub r c9 (ring_mul r b c21))
       (ring_mul r a (ring_add r c15 (ring_mul r a c21))),
     ring_add r (ring_sub r c10 (ring_mul r b c22))
       (ring_mul r a (ring_add r c16 (ring_mul r a c22))),
     ring_add r c11 (ring_mul r a c17))
End

Theorem fp12_sparse_division_identity:
  !r a b c.
    a IN ring_carrier r /\ b IN ring_carrier r /\
    EVERY (\x. x IN ring_carrier r) (fp23_coeffs c) ==>
    weak_add (fromRing r)
      (weak_mult (fromRing r) (fp12_sparse_quotient r a c)
                             (fp12_sparse_modulus r a b))
      (fp12_coeffs (fp12_sparse_remainder r a b c)) = fp23_coeffs c
Proof
  rpt gen_tac >> PairCases_on `c` >>
  simp_tac std_ss
    [fp23_coeffs_def, fp12_sparse_quotient_def, fp12_sparse_modulus_def,
     fp12_sparse_remainder_def, fp12_coeffs_def, EVERY_DEF,
     weak_mult_def, weak_cmult_def, weak_add_def, poly_shift_1_cons,
     poly_shift_of_zero, GSYM ring_add_def, GSYM ring_mul_def,
     GSYM ring_0_def, CONS_11] >>
  strip_tac >> rpt conj_tac >> ringLib.RING_TAC
QED

Theorem fp12_chop_mult_add:
  !r q m t. Ring r /\ Weak r q /\ Weak r m /\ Weak r t ==>
    (PolyRing r).sum.op
      ((PolyRing r).prod.op (poly_chop r q) (poly_chop r m))
      (poly_chop r t) =
    poly_chop r (weak_add r (weak_mult r q m) t)
Proof
  rpt strip_tac >> REWRITE_TAC[poly_add_def, poly_mult_def] >>
  metis_tac[poly_chop_add_chop, poly_chop_mult_chop,
            weak_mult_weak, poly_chop_weak]
QED

Theorem fp12_sparse_closed:
  !r a b c.
    a IN ring_carrier r /\ b IN ring_carrier r /\
    EVERY (\x. x IN ring_carrier r) (fp23_coeffs c) ==>
    Weak (fromRing r) (fp12_sparse_quotient r a c) /\
    Weak (fromRing r) (fp12_sparse_modulus r a b) /\
    Weak (fromRing r) (fp12_coeffs (fp12_sparse_remainder r a b c))
Proof
  rpt gen_tac >> PairCases_on `c` >>
  simp_tac std_ss
    [fp23_coeffs_def, fp12_sparse_quotient_def, fp12_sparse_modulus_def,
     fp12_sparse_remainder_def, fp12_coeffs_def, weak_def_alt,
     GSYM ring_carrier_def, EVERY_DEF] >>
  strip_tac >>
  ASM_SIMP_TAC std_ss [RING_ADD, RING_MUL, RING_SUB, RING_NEG, RING_0, RING_1]
QED

Theorem fp12_sparse_modulus_degree:
  poly_deg (fromRing r) (fp12_sparse_modulus r a b) = 12
Proof
  simp[fp12_sparse_modulus_def, poly_deg_def]
QED

Theorem fp12_chop_twelve_degree:
  !r t. poly_deg r (poly_chop r (fp12_coeffs t)) < 12
Proof
  rpt gen_tac >>
  `LENGTH (poly_chop r (fp12_coeffs t)) <= 12` by
    metis_tac[poly_chop_length, fp12_coeffs_length] >>
  rw[poly_deg_def] >> decide_tac
QED

Theorem fp12_sparse_mod:
  !r a b c.
    a IN ring_carrier r /\ b IN ring_carrier r /\
    EVERY (\x. x IN ring_carrier r) (fp23_coeffs c) /\
    poly_monic (fromRing r) (fp12_sparse_modulus r a b) ==>
    poly_mod (fromRing r) (poly_chop (fromRing r) (fp23_coeffs c))
      (fp12_sparse_modulus r a b) =
    poly_chop (fromRing r) (fp12_coeffs (fp12_sparse_remainder r a b c))
Proof
  rpt strip_tac >>
  `Weak (fromRing r) (fp23_coeffs c)` by
    fs[weak_def_alt, ring_carrier_def] >>
  `Weak (fromRing r) (fp12_sparse_quotient r a c) /\
   Weak (fromRing r) (fp12_sparse_modulus r a b) /\
   Weak (fromRing r) (fp12_coeffs (fp12_sparse_remainder r a b c))` by
    metis_tac[fp12_sparse_closed] >>
  `Poly (fromRing r) (fp12_sparse_modulus r a b)` by fs[poly_monic_def] >>
  `poly_chop (fromRing r) (fp12_sparse_modulus r a b) =
   fp12_sparse_modulus r a b` by metis_tac[poly_chop_poly] >>
  `(PolyRing (fromRing r)).sum.op
     ((PolyRing (fromRing r)).prod.op
       (poly_chop (fromRing r) (fp12_sparse_quotient r a c))
       (fp12_sparse_modulus r a b))
     (poly_chop (fromRing r) (fp12_coeffs (fp12_sparse_remainder r a b c))) =
   poly_chop (fromRing r) (fp23_coeffs c)` by
    metis_tac[fp12_chop_mult_add, fp12_sparse_division_identity, Ring_fromRing] >>
  metis_tac[poly_div_mod_eqn, Ring_fromRing, poly_chop_weak_poly,
            poly_monic_ulead, fp12_sparse_modulus_degree,
            fp12_chop_twelve_degree]
QED

Definition fp12_convolution_def:
  fp12_convolution (r:num Ring) t u =
    let cs = weak_mult (fromRing r) (fp12_coeffs t) (fp12_coeffs u) in
    (poly_coeff (fromRing r) cs 0, poly_coeff (fromRing r) cs 1,
     poly_coeff (fromRing r) cs 2, poly_coeff (fromRing r) cs 3,
     poly_coeff (fromRing r) cs 4, poly_coeff (fromRing r) cs 5,
     poly_coeff (fromRing r) cs 6, poly_coeff (fromRing r) cs 7,
     poly_coeff (fromRing r) cs 8, poly_coeff (fromRing r) cs 9,
     poly_coeff (fromRing r) cs 10, poly_coeff (fromRing r) cs 11,
     poly_coeff (fromRing r) cs 12, poly_coeff (fromRing r) cs 13,
     poly_coeff (fromRing r) cs 14, poly_coeff (fromRing r) cs 15,
     poly_coeff (fromRing r) cs 16, poly_coeff (fromRing r) cs 17,
     poly_coeff (fromRing r) cs 18, poly_coeff (fromRing r) cs 19,
     poly_coeff (fromRing r) cs 20, poly_coeff (fromRing r) cs 21,
     poly_coeff (fromRing r) cs 22)
End

Theorem fp12_convolution_length:
  LENGTH (weak_mult (fromRing r) (fp12_coeffs t) (fp12_coeffs u)) = 23
Proof
  PairCases_on `t` >> PairCases_on `u` >>
  simp_tac std_ss
    [fp12_coeffs_def, weak_mult_def, weak_cmult_def, weak_add_def,
     poly_shift_1_cons, poly_shift_of_zero, LENGTH]
QED

Theorem fp12_convolution_coeffs:
  fp23_coeffs (fp12_convolution r t u) =
    weak_mult (fromRing r) (fp12_coeffs t) (fp12_coeffs u)
Proof
  `LENGTH (weak_mult (fromRing r) (fp12_coeffs t) (fp12_coeffs u)) = 23` by
    ACCEPT_TAC fp12_convolution_length >>
  `weak_mult (fromRing r) (fp12_coeffs t) (fp12_coeffs u) <> []` by
    (strip_tac >> fs[]) >>
  irule EQ_TRANS >>
  qexists_tac `GENLIST
    (\k. poly_coeff (fromRing r)
      (weak_mult (fromRing r) (fp12_coeffs t) (fp12_coeffs u)) k) 23` >>
  conj_tac
  >- simp[fp23_coeffs_def, fp12_convolution_def, GENLIST, LET_THM] >>
  match_mp_tac GENLIST_EL >> conj_tac >- simp[] >>
  metis_tac[poly_coeff_as_element, poly_zero]
QED

Theorem fp12_GF_ring_ops:
  1 < p ==>
  fromRing (toRing (GF p)) = GF p /\
  ring_carrier (toRing (GF p)) = (GF p).carrier /\
  ring_add (toRing (GF p)) = (GF p).sum.op /\
  ring_mul (toRing (GF p)) = (GF p).prod.op /\
  ring_neg (toRing (GF p)) = (GF p).sum.inv /\
  ring_0 (toRing (GF p)) = 0 /\ ring_1 (toRing (GF p)) = 1
Proof
  simp[toRing_operations, ring_neg_def, from_toRing, GF_ring, GF_zero, GF_one]
QED

Theorem fp12_bn_prime[local]:
  bn254$bn254p = bn254_p /\ 1 < bn254_p /\ 0 < bn254_p
Proof
  metis_tac[bn254_modulus, bn254_moduli_positive]
QED

Theorem fp12_bls_prime[local]:
  bls12381$bls12381p = bls12381_p /\ 1 < bls12381_p /\ 0 < bls12381_p
Proof
  metis_tac[bls12381_moduli, bls12381_moduli_positive]
QED

Theorem fp12_bn_scalar[local]:
  bn254$fadd x y = ring_add (toRing (GF bn254_p)) x y /\
  bn254$fmul x y = ring_mul (toRing (GF bn254_p)) x y
Proof
  simp[bn254Theory.fadd_def, bn254Theory.fmul_def,
       fp12_bn_prime, fp12_GF_ring_ops, GF_eval]
QED

Theorem fp12_bls_scalar[local]:
  bls12381$fadd x y = ring_add (toRing (GF bls12381_p)) x y /\
  bls12381$fmul x y = ring_mul (toRing (GF bls12381_p)) x y
Proof
  simp[bls12381Theory.fadd_def, bls12381Theory.fmul_def,
       fp12_bls_prime, fp12_GF_ring_ops, GF_eval]
QED

Theorem fp12_bn_sub_scalar[local]:
  x < bn254_p /\ y < bn254_p ==>
  bn254$fsub x y = ring_sub (toRing (GF bn254_p)) x y
Proof
  rpt strip_tac >>
  ASM_SIMP_TAC std_ss
    [bn254Theory.fsub_def, fp12_bn_prime, ring_sub,
     fp12_GF_ring_ops, crypto_field_sub]
QED

Theorem fp12_bls_sub_scalar[local]:
  x < bls12381_p /\ y < bls12381_p ==>
  bls12381$fsub x y = ring_sub (toRing (GF bls12381_p)) x y
Proof
  rpt strip_tac >>
  ASM_SIMP_TAC std_ss
    [bls12381Theory.fsub_def, fp12_bls_prime, ring_sub,
     fp12_GF_ring_ops, crypto_field_sub]
QED

Theorem fp12_GF_closed:
  1 < p /\ x < p /\ y < p ==>
  ring_add (toRing (GF p)) x y < p /\
  ring_mul (toRing (GF p)) x y < p /\
  ring_sub (toRing (GF p)) x y < p
Proof
  strip_tac >>
  `x IN ring_carrier (toRing (GF p)) /\
   y IN ring_carrier (toRing (GF p))` by simp[fp12_GF_ring_ops, GF_eval] >>
  metis_tac[RING_ADD, RING_MUL, RING_SUB, fp12_GF_ring_ops, GF_element]
QED

Theorem fp12_GF_numeral:
  1 < p ==> ring_of_num (toRing (GF p)) n = n MOD p
Proof
  strip_tac >> `0 < p` by decide_tac >>
  simp[ring_of_num_def, fp12_GF_ring_ops, GF_property,
       groupTheory.add_mod_exp]
QED

Theorem fp12_bn_convolution:
  EVERY (\x. x < bn254_p) (fp12_coeffs t) /\
  EVERY (\x. x < bn254_p) (fp12_coeffs u) ==>
  bn254$poly12_mul t u =
    bn254$poly12_reduce (fp12_convolution (toRing (GF bn254_p)) t u)
Proof
  strip_tac >>
  `EVERY (\x. x IN ring_carrier (toRing (GF bn254_p))) (fp12_coeffs t) /\
   EVERY (\x. x IN ring_carrier (toRing (GF bn254_p))) (fp12_coeffs u)` by
    fs[fp12_GF_ring_ops, fp12_bn_prime, GF_eval] >>
  PairCases_on `t` >> PairCases_on `u` >>
  simp_tac std_ss [bn254Theory.poly12_mul_def, LET_THM] >>
  AP_TERM_TAC >>
  simp_tac std_ss [fp12_convolution_def] >>
  simp_tac std_ss [fp12_coeffs_def, weak_mult_def, weak_cmult_def, weak_add_def,
    poly_shift_1_cons, poly_shift_of_zero, GSYM ring_add_def,
    GSYM ring_mul_def, GSYM ring_0_def] >>
  simp_tac std_ss [LET_THM, poly_coeff_def, poly_deg_def, LENGTH, EL, HD, TL,
    NOT_CONS_NIL, pairTheory.PAIR_EQ, fp12_bn_scalar] >>
  FULL_SIMP_TAC std_ss [fp12_coeffs_def, EVERY_DEF] >>
  qabbrev_tac `r = toRing (GF bn254_p)` >>
  rpt conj_tac >> CONV_TAC (DEPTH_CONV listLib.EL_CONV) >> ringLib.RING_TAC
QED

Theorem fp12_bls_convolution:
  EVERY (\x. x < bls12381_p) (fp12_coeffs t) /\
  EVERY (\x. x < bls12381_p) (fp12_coeffs u) ==>
  bls12381$poly12_mul t u =
    bls12381$poly12_reduce (fp12_convolution (toRing (GF bls12381_p)) t u)
Proof
  strip_tac >>
  `EVERY (\x. x IN ring_carrier (toRing (GF bls12381_p))) (fp12_coeffs t) /\
   EVERY (\x. x IN ring_carrier (toRing (GF bls12381_p))) (fp12_coeffs u)` by
    fs[fp12_GF_ring_ops, fp12_bls_prime, GF_eval] >>
  PairCases_on `t` >> PairCases_on `u` >>
  simp_tac std_ss [bls12381Theory.poly12_mul_def, LET_THM] >>
  AP_TERM_TAC >>
  simp_tac std_ss [fp12_convolution_def] >>
  simp_tac std_ss [fp12_coeffs_def, weak_mult_def, weak_cmult_def, weak_add_def,
    poly_shift_1_cons, poly_shift_of_zero, GSYM ring_add_def,
    GSYM ring_mul_def, GSYM ring_0_def] >>
  simp_tac std_ss [LET_THM, poly_coeff_def, poly_deg_def, LENGTH, EL, HD, TL,
    NOT_CONS_NIL, pairTheory.PAIR_EQ, fp12_bls_scalar] >>
  FULL_SIMP_TAC std_ss [fp12_coeffs_def, EVERY_DEF] >>
  qabbrev_tac `r = toRing (GF bls12381_p)` >>
  rpt conj_tac >> CONV_TAC (DEPTH_CONV listLib.EL_CONV) >> ringLib.RING_TAC
QED

Theorem fp12_bn_reduce:
  EVERY (\x. x < bn254_p) (fp23_coeffs c) ==>
  bn254$poly12_reduce c =
    fp12_sparse_remainder (toRing (GF bn254_p)) 18 82 c
Proof
  `18 < bn254_p /\ 82 < bn254_p` by simp[bn254_p_def] >>
  PairCases_on `c` >>
  simp_tac std_ss [fp23_coeffs_def, EVERY_DEF] >> strip_tac >>
  simp_tac std_ss
    [bn254Theory.poly12_reduce_def, fp12_sparse_remainder_def, LET_THM] >>
  ASM_SIMP_TAC std_ss
    [fp12_bn_sub_scalar, fp12_bn_scalar, fp12_GF_closed, fp12_bn_prime]
QED

Theorem fp12_bls_two[local]:
  ring_of_num (toRing (GF bls12381_p)) 2 = 2
Proof
  `2 < bls12381_p` by simp[bls12381_p_def] >>
  simp[fp12_GF_numeral, fp12_bls_prime, LESS_MOD]
QED

Theorem fp12_bls_four[local]:
  ring_of_num (toRing (GF bls12381_p)) 4 = 4
Proof
  `4 < bls12381_p` by simp[bls12381_p_def] >>
  simp[fp12_GF_numeral, fp12_bls_prime, LESS_MOD]
QED

Theorem fp12_bls_reduce_low[local]:
  !r x y z.
    x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r ==>
    ring_sub r (ring_sub r x (ring_mul r (ring_of_num r 2) y))
      (ring_mul r (ring_of_num r 4) z) =
    ring_sub r x
      (ring_mul r (ring_of_num r 2)
        (ring_add r y (ring_mul r (ring_of_num r 2) z)))
Proof
  rpt strip_tac >> ringLib.RING_TAC
QED

Theorem fp12_bls_reduce_high[local]:
  !r x y z.
    x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r ==>
    ring_add r (ring_add r x (ring_mul r (ring_of_num r 2) y))
      (ring_mul r (ring_of_num r 2) z) =
    ring_add r (ring_sub r x (ring_mul r (ring_of_num r 2) z))
      (ring_mul r (ring_of_num r 2)
        (ring_add r y (ring_mul r (ring_of_num r 2) z)))
Proof
  rpt strip_tac >> ringLib.RING_TAC
QED

val fp12_bls_reduce_low_instance =
  SIMP_RULE std_ss [fp12_bls_two, fp12_bls_four]
    (Q.ISPEC `toRing (GF bls12381_p)` fp12_bls_reduce_low);

val fp12_bls_reduce_high_instance =
  SIMP_RULE std_ss [fp12_bls_two]
    (Q.ISPEC `toRing (GF bls12381_p)` fp12_bls_reduce_high);

Theorem fp12_bls_small[local]:
  2 < bls12381_p /\ 4 < bls12381_p
Proof
  simp[bls12381_p_def]
QED

Theorem fp12_bls_reduce:
  EVERY (\x. x < bls12381_p) (fp23_coeffs c) ==>
  bls12381$poly12_reduce c =
    fp12_sparse_remainder (toRing (GF bls12381_p)) 2 2 c
Proof
  strip_tac >>
  `EVERY (\x. x IN ring_carrier (toRing (GF bls12381_p)))
         (fp23_coeffs c)` by fs[fp12_GF_ring_ops, fp12_bls_prime, GF_eval] >>
  PairCases_on `c` >> fs[fp23_coeffs_def, EVERY_DEF] >>
  simp_tac std_ss
    [bls12381Theory.poly12_reduce_def, fp12_sparse_remainder_def,
     LET_THM, pairTheory.PAIR_EQ] >>
  ASM_SIMP_TAC std_ss
    [fp12_bls_sub_scalar, fp12_bls_scalar, fp12_GF_closed, fp12_bls_prime,
     fp12_bls_small, fp12_bls_reduce_low_instance, fp12_bls_reduce_high_instance]
QED

Theorem fp12_convolution_closed:
  !r t u.
    EVERY (\x. x IN ring_carrier r) (fp12_coeffs t) /\
    EVERY (\x. x IN ring_carrier r) (fp12_coeffs u) ==>
    EVERY (\x. x IN ring_carrier r) (fp23_coeffs (fp12_convolution r t u))
Proof
  rpt strip_tac >>
  `Weak (fromRing r) (fp12_coeffs t) /\
   Weak (fromRing r) (fp12_coeffs u)` by fs[weak_def_alt, ring_carrier_def] >>
  `Weak (fromRing r)
    (weak_mult (fromRing r) (fp12_coeffs t) (fp12_coeffs u))` by
    metis_tac[weak_mult_weak, Ring_fromRing] >>
  fs[fp12_convolution_coeffs, weak_def_alt, ring_carrier_def]
QED

Theorem fp12_convolution_product:
  !r t u.
    EVERY (\x. x IN ring_carrier r) (fp12_coeffs t) /\
    EVERY (\x. x IN ring_carrier r) (fp12_coeffs u) ==>
    (PolyRing (fromRing r)).prod.op
      (poly_chop (fromRing r) (fp12_coeffs t))
      (poly_chop (fromRing r) (fp12_coeffs u)) =
    poly_chop (fromRing r) (fp23_coeffs (fp12_convolution r t u))
Proof
  rpt strip_tac >>
  `Weak (fromRing r) (fp12_coeffs t) /\
   Weak (fromRing r) (fp12_coeffs u)` by fs[weak_def_alt, ring_carrier_def] >>
  REWRITE_TAC[fp12_convolution_coeffs, poly_mult_def] >>
  metis_tac[poly_chop_mult_chop, Ring_fromRing]
QED

Theorem fp12_sparse_multiplication:
  !r a b t u.
    a IN ring_carrier r /\ b IN ring_carrier r /\
    EVERY (\x. x IN ring_carrier r) (fp12_coeffs t) /\
    EVERY (\x. x IN ring_carrier r) (fp12_coeffs u) /\
    poly_monic (fromRing r) (fp12_sparse_modulus r a b) ==>
    (PolyModRing (fromRing r) (fp12_sparse_modulus r a b)).prod.op
      (poly_chop (fromRing r) (fp12_coeffs t))
      (poly_chop (fromRing r) (fp12_coeffs u)) =
    poly_chop (fromRing r)
      (fp12_coeffs (fp12_sparse_remainder r a b (fp12_convolution r t u)))
Proof
  rpt strip_tac >>
  `Weak (fromRing r) (fp12_coeffs t) /\
   Weak (fromRing r) (fp12_coeffs u)` by fs[weak_def_alt, ring_carrier_def] >>
  `EVERY (\x. x IN ring_carrier r) (fp23_coeffs (fp12_convolution r t u))` by
    metis_tac[fp12_convolution_closed] >>
  `poly_chop (fromRing r) (fp12_coeffs t) IN
     (PolyModRing (fromRing r) (fp12_sparse_modulus r a b)).carrier /\
   poly_chop (fromRing r) (fp12_coeffs u) IN
     (PolyModRing (fromRing r) (fp12_sparse_modulus r a b)).carrier` by
    ASM_SIMP_TAC std_ss
      [poly_mod_ring_element, fp12_sparse_modulus_degree,
       poly_chop_weak_poly, fp12_chop_twelve_degree] >>
  ASM_SIMP_TAC std_ss
    [poly_mod_ring_mult, fp12_convolution_product, fp12_sparse_mod]
QED

Theorem fp12_sparse_GF_multiplication:
  1 < p /\ a < p /\ b < p /\
  EVERY (\x. x < p) (fp12_coeffs t) /\
  EVERY (\x. x < p) (fp12_coeffs u) /\
  poly_monic (GF p) (fp12_sparse_modulus (toRing (GF p)) a b) ==>
  EVERY (\x. x < p) (fp12_coeffs
    (fp12_sparse_remainder (toRing (GF p)) a b
      (fp12_convolution (toRing (GF p)) t u))) /\
  fp12_of_tuple p
    (fp12_sparse_remainder (toRing (GF p)) a b
      (fp12_convolution (toRing (GF p)) t u)) =
  (PolyModRing (GF p) (fp12_sparse_modulus (toRing (GF p)) a b)).prod.op
    (fp12_of_tuple p t) (fp12_of_tuple p u)
Proof
  strip_tac >>
  `fromRing (toRing (GF p)) = GF p` by metis_tac[from_toRing, GF_ring] >>
  `a IN ring_carrier (toRing (GF p)) /\
   b IN ring_carrier (toRing (GF p)) /\
   EVERY (\x. x IN ring_carrier (toRing (GF p))) (fp12_coeffs t) /\
   EVERY (\x. x IN ring_carrier (toRing (GF p))) (fp12_coeffs u)` by
    fs[ring_carrier_def, GF_eval] >>
  `EVERY (\x. x IN ring_carrier (toRing (GF p)))
    (fp23_coeffs (fp12_convolution (toRing (GF p)) t u))` by
    metis_tac[fp12_convolution_closed] >>
  `Weak (GF p) (fp12_coeffs
    (fp12_sparse_remainder (toRing (GF p)) a b
      (fp12_convolution (toRing (GF p)) t u)))` by
    metis_tac[fp12_sparse_closed] >>
  conj_tac >- fs[weak_def_alt, GF_eval] >>
  sym_tac >>
  mp_tac (Q.SPECL [`toRing (GF p)`, `a`, `b`, `t`, `u`]
    fp12_sparse_multiplication) >>
  ASM_SIMP_TAC std_ss [fp12_of_tuple_def]
QED

Theorem fp12_bn_sparse_modulus:
  fp12_sparse_modulus (toRing (GF bn254_p)) 18 82 = bn254_fp12_poly
Proof
  simp[fp12_sparse_modulus_def, fp12_GF_ring_ops, fp12_bn_prime,
       ring_neg_def, from_toRing, GF_ring, GF_sum_inv, groupTheory.add_mod_inv,
       bn254Degree12CertificateTheory.bn254_fp12_poly_def, bn254_p_def]
QED

Theorem fp12_bls_sparse_modulus:
  fp12_sparse_modulus (toRing (GF bls12381_p)) 2 2 = bls12381_fp12_poly
Proof
  simp[fp12_sparse_modulus_def, fp12_GF_ring_ops, fp12_bls_prime,
       ring_neg_def, from_toRing, GF_ring, GF_sum_inv, groupTheory.add_mod_inv,
       bls12381Degree12CertificateTheory.bls12381_fp12_poly_def, bls12381_p_def]
QED

Theorem fp12_bn_mul_canonical:
  EVERY (\x. x < bn254_p) (fp12_coeffs t) /\
  EVERY (\x. x < bn254_p) (fp12_coeffs u) ==>
  EVERY (\x. x < bn254_p) (fp12_coeffs (bn254$poly12_mul t u)) /\
  fp12_of_tuple bn254_p (bn254$poly12_mul t u) =
    bn254_fp12.prod.op (fp12_of_tuple bn254_p t) (fp12_of_tuple bn254_p u)
Proof
  strip_tac >>
  `18 < bn254_p /\ 82 < bn254_p` by simp[bn254_p_def] >>
  `EVERY (\x. x < bn254_p)
    (fp23_coeffs (fp12_convolution (toRing (GF bn254_p)) t u))` by
    (mp_tac (Q.SPECL [`toRing (GF bn254_p)`, `t`, `u`]
      fp12_convolution_closed) >>
     ASM_SIMP_TAC std_ss [fp12_GF_ring_ops, fp12_bn_prime, GF_eval]) >>
  `bn254$poly12_mul t u =
   fp12_sparse_remainder (toRing (GF bn254_p)) 18 82
     (fp12_convolution (toRing (GF bn254_p)) t u)` by
    metis_tac[fp12_bn_convolution, fp12_bn_reduce] >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`p` |-> `bn254_p`, `a` |-> `18`, `b` |-> `82`]
    fp12_sparse_GF_multiplication) >>
  ASM_SIMP_TAC std_ss
    [fp12_bn_prime, fp12_bn_sparse_modulus,
     bn254Degree12CertificateTheory.bn254_fp12_poly_monic,
     GSYM pairingDegree12FieldsTheory.bn254_fp12_def]
QED

Theorem fp12_bls_mul_canonical:
  EVERY (\x. x < bls12381_p) (fp12_coeffs t) /\
  EVERY (\x. x < bls12381_p) (fp12_coeffs u) ==>
  EVERY (\x. x < bls12381_p) (fp12_coeffs (bls12381$poly12_mul t u)) /\
  fp12_of_tuple bls12381_p (bls12381$poly12_mul t u) =
    bls12381_fp12.prod.op
      (fp12_of_tuple bls12381_p t) (fp12_of_tuple bls12381_p u)
Proof
  strip_tac >>
  `EVERY (\x. x < bls12381_p)
    (fp23_coeffs (fp12_convolution (toRing (GF bls12381_p)) t u))` by
    (mp_tac (Q.SPECL [`toRing (GF bls12381_p)`, `t`, `u`]
      fp12_convolution_closed) >>
     ASM_SIMP_TAC std_ss [fp12_GF_ring_ops, fp12_bls_prime, GF_eval]) >>
  `bls12381$poly12_mul t u =
   fp12_sparse_remainder (toRing (GF bls12381_p)) 2 2
     (fp12_convolution (toRing (GF bls12381_p)) t u)` by
    metis_tac[fp12_bls_convolution, fp12_bls_reduce] >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`p` |-> `bls12381_p`, `a` |-> `2`, `b` |-> `2`]
    fp12_sparse_GF_multiplication) >>
  ASM_SIMP_TAC std_ss
    [fp12_bls_prime, fp12_bls_small, fp12_bls_sparse_modulus,
     bls12381Degree12CertificateTheory.bls12381_fp12_poly_monic,
     GSYM pairingDegree12FieldsTheory.bls12381_fp12_def]
QED

Theorem fp12_rep_bn254_mul:
  fp12_rep bn254_p t x /\ fp12_rep bn254_p u y ==>
  fp12_rep bn254_p (bn254$poly12_mul t u) (bn254_fp12.prod.op x y)
Proof
  metis_tac[fp12_rep_def, fp12_bn_mul_canonical]
QED

Theorem fp12_rep_bls12381_mul:
  fp12_rep bls12381_p t x /\ fp12_rep bls12381_p u y ==>
  fp12_rep bls12381_p (bls12381$poly12_mul t u) (bls12381_fp12.prod.op x y)
Proof
  metis_tac[fp12_rep_def, fp12_bls_mul_canonical]
QED

Theorem fp12_rep_bn254_sqr:
  fp12_rep bn254_p t x ==>
  fp12_rep bn254_p (bn254$poly12_sqr t) (bn254_fp12.prod.op x x)
Proof
  simp[bn254Theory.poly12_sqr_def, fp12_rep_bn254_mul]
QED

Theorem fp12_rep_bls12381_sqr:
  fp12_rep bls12381_p t x ==>
  fp12_rep bls12381_p (bls12381$poly12_sqr t) (bls12381_fp12.prod.op x x)
Proof
  simp[bls12381Theory.poly12_sqr_def, fp12_rep_bls12381_mul]
QED

Theorem fp12_odd_halve[local]:
  !n. ODD n ==> n = SUC (2 * (n DIV 2))
Proof
  rw[numberTheory.ODD_MOD2] >>
  mp_tac (Q.SPEC `n` (MATCH_MP DIVISION (DECIDE ``0 < (2:num)``))) >>
  decide_tac
QED

Theorem fp12_even_halve[local]:
  !n. ~ODD n ==> n = 2 * (n DIV 2)
Proof
  rw[numberTheory.ODD_MOD2] >>
  mp_tac (Q.SPEC `n` (MATCH_MP DIVISION (DECIDE ``0 < (2:num)``))) >>
  decide_tac
QED

Theorem fp12_binary_exp_step:
  !r a x n. Ring r /\ a IN r.carrier /\ x IN r.carrier ==>
    r.prod.op (if ODD n then r.prod.op a x else a)
      (r.prod.exp (r.prod.op x x) (n DIV 2)) =
    r.prod.op a (r.prod.exp x n)
Proof
  rpt strip_tac >>
  `r.prod.exp (r.prod.op x x) (n DIV 2) =
   r.prod.exp x (2 * (n DIV 2))` by
    metis_tac[ring_exp_mult, ring_exp_small] >>
  Cases_on `ODD n` >> ASM_REWRITE_TAC[]
  >- metis_tac[fp12_odd_halve, ring_exp_SUC, ring_mult_assoc, ring_exp_element] >>
  metis_tac[fp12_even_halve]
QED

Theorem fp12_named_rings[local]:
  Ring bn254_fp12 /\ Ring bls12381_fp12
Proof
  metis_tac[fieldTheory.field_is_ring, fieldTheory.finite_field_is_field,
            pairingDegree12FieldsTheory.bn254_fp12_finite_field,
            pairingDegree12FieldsTheory.bls12381_fp12_finite_field]
QED

(* The loop argument orders are different in the two executable theories. *)
Theorem fp12_rep_bn254_exp_loop:
  !n f acc x a.
    fp12_rep bn254_p f x /\ fp12_rep bn254_p acc a ==>
    fp12_rep bn254_p (bn254$poly12_exp_loop f acc n)
      (bn254_fp12.prod.op a (bn254_fp12.prod.exp x n))
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  `Ring bn254_fp12 /\ a IN bn254_fp12.carrier /\ x IN bn254_fp12.carrier` by
    metis_tac[fp12_named_rings, fp12_rep_bn254_iff] >>
  Cases_on `n = 0`
  >- fs[Once bn254Theory.poly12_exp_loop_def, ring_exp_0, ring_mult_rone] >>
  `n DIV 2 < n` by simp[DIV_LESS] >>
  qabbrev_tac `next = if ODD n then bn254$poly12_mul acc f else acc` >>
  qabbrev_tac `aa = if ODD n then bn254_fp12.prod.op a x else a` >>
  `fp12_rep bn254_p next aa` by
    (Cases_on `ODD n` >> fs[Abbr `next`, Abbr `aa`] >>
     metis_tac[fp12_rep_bn254_mul]) >>
  `fp12_rep bn254_p (bn254$poly12_sqr f) (bn254_fp12.prod.op x x)` by
    metis_tac[fp12_rep_bn254_sqr] >>
  `fp12_rep bn254_p
    (bn254$poly12_exp_loop (bn254$poly12_sqr f) next (n DIV 2))
    (bn254_fp12.prod.op aa
      (bn254_fp12.prod.exp (bn254_fp12.prod.op x x) (n DIV 2)))` by
    (qpat_x_assum `!m. m < n ==> _` (qspec_then `n DIV 2` mp_tac) >>
     ASM_SIMP_TAC std_ss [] >>
     disch_then (qspecl_then
       [`bn254$poly12_sqr f`, `next`, `bn254_fp12.prod.op x x`, `aa`] mp_tac) >>
     ASM_SIMP_TAC std_ss []) >>
  `bn254_fp12.prod.op aa
    (bn254_fp12.prod.exp (bn254_fp12.prod.op x x) (n DIV 2)) =
   bn254_fp12.prod.op a (bn254_fp12.prod.exp x n)` by
    (simp_tac std_ss [Abbr `aa`] >>
     match_mp_tac fp12_binary_exp_step >> ASM_REWRITE_TAC[]) >>
  ONCE_REWRITE_TAC[bn254Theory.poly12_exp_loop_def] >>
  ASM_SIMP_TAC std_ss [LET_THM] >>
  fs[Abbr `next`, Abbr `aa`]
QED

Theorem fp12_rep_bls12381_exp_loop:
  !n f acc x a.
    fp12_rep bls12381_p f x /\ fp12_rep bls12381_p acc a ==>
    fp12_rep bls12381_p (bls12381$poly12_exp_loop acc f n)
      (bls12381_fp12.prod.op a (bls12381_fp12.prod.exp x n))
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  `Ring bls12381_fp12 /\
   a IN bls12381_fp12.carrier /\ x IN bls12381_fp12.carrier` by
    metis_tac[fp12_named_rings, fp12_rep_bls12381_iff] >>
  Cases_on `n = 0`
  >- fs[Once bls12381Theory.poly12_exp_loop_def, ring_exp_0, ring_mult_rone] >>
  `n DIV 2 < n` by simp[DIV_LESS] >>
  qabbrev_tac `next = if ODD n then bls12381$poly12_mul acc f else acc` >>
  qabbrev_tac `aa = if ODD n then bls12381_fp12.prod.op a x else a` >>
  `fp12_rep bls12381_p next aa` by
    (Cases_on `ODD n` >> fs[Abbr `next`, Abbr `aa`] >>
     metis_tac[fp12_rep_bls12381_mul]) >>
  `fp12_rep bls12381_p (bls12381$poly12_sqr f)
     (bls12381_fp12.prod.op x x)` by
    metis_tac[fp12_rep_bls12381_sqr] >>
  `fp12_rep bls12381_p
    (bls12381$poly12_exp_loop next (bls12381$poly12_sqr f) (n DIV 2))
    (bls12381_fp12.prod.op aa
      (bls12381_fp12.prod.exp (bls12381_fp12.prod.op x x) (n DIV 2)))` by
    (qpat_x_assum `!m. m < n ==> _` (qspec_then `n DIV 2` mp_tac) >>
     ASM_SIMP_TAC std_ss [] >>
     disch_then (qspecl_then
       [`bls12381$poly12_sqr f`, `next`, `bls12381_fp12.prod.op x x`, `aa`]
       mp_tac) >>
     ASM_SIMP_TAC std_ss []) >>
  `bls12381_fp12.prod.op aa
    (bls12381_fp12.prod.exp (bls12381_fp12.prod.op x x) (n DIV 2)) =
   bls12381_fp12.prod.op a (bls12381_fp12.prod.exp x n)` by
    (simp_tac std_ss [Abbr `aa`] >>
     match_mp_tac fp12_binary_exp_step >> ASM_REWRITE_TAC[]) >>
  ONCE_REWRITE_TAC[bls12381Theory.poly12_exp_loop_def] >>
  ASM_SIMP_TAC std_ss [LET_THM] >>
  fs[Abbr `next`, Abbr `aa`]
QED

(* These wrappers preserve the actual executable exponent constants.  They
   assert exponentiation correctness, not correctness of an entire pairing. *)
Theorem fp12_rep_bn254_final_exponentiation:
  fp12_rep bn254_p f x ==>
  fp12_rep bn254_p (bn254$final_exponentiation f)
    (bn254_fp12.prod.exp x bn254$final_exp_exp)
Proof
  strip_tac >>
  `x IN bn254_fp12.carrier` by metis_tac[fp12_rep_bn254_iff] >>
  mp_tac (Q.SPECL
    [`bn254$final_exp_exp`, `f`, `bn254$poly12_one`, `x`, `bn254_fp12.prod.id`]
    fp12_rep_bn254_exp_loop) >>
  ASM_SIMP_TAC std_ss
    [bn254Theory.final_exponentiation_def, fp12_bn254_identities,
     fp12_named_rings, ring_mult_lone, ring_exp_element]
QED

Theorem fp12_rep_bls12381_exp:
  fp12_rep bls12381_p f x ==>
  fp12_rep bls12381_p (bls12381$poly12_exp f n) (bls12381_fp12.prod.exp x n)
Proof
  strip_tac >>
  `x IN bls12381_fp12.carrier` by metis_tac[fp12_rep_bls12381_iff] >>
  Cases_on `n = 0`
  >- fs[bls12381Theory.poly12_exp_def, ring_exp_0, fp12_bls12381_identities] >>
  mp_tac (Q.SPECL
    [`n`, `f`, `bls12381$poly12_one`, `x`, `bls12381_fp12.prod.id`]
    fp12_rep_bls12381_exp_loop) >>
  ASM_SIMP_TAC std_ss
    [bls12381Theory.poly12_exp_def, fp12_bls12381_identities,
     fp12_named_rings, ring_mult_lone, ring_exp_element]
QED

Theorem fp12_rep_bls12381_final_exponentiation:
  fp12_rep bls12381_p f x ==>
  fp12_rep bls12381_p (bls12381$final_exponentiation f)
    (bls12381_fp12.prod.exp x bls12381$final_exp)
Proof
  simp[bls12381Theory.final_exponentiation_def, fp12_rep_bls12381_exp]
QED
