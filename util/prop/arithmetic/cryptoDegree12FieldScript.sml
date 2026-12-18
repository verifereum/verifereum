(* Canonical tuple/polynomial representations for BN254 and BLS12-381 Fp12.
   fp12_rep_reconstruct and the conversion roundtrip theorems recover the
   twelve ascending coefficients. fp12_bn254_canonical_iff and
   fp12_bls12381_canonical_iff equate quotient-field membership of the tuple
   interpretation with all coefficients being below the base modulus.
   This file establishes representation, not multiplication or inversion. *)

Theory cryptoDegree12Field
Ancestors
  pairingDegree12Fields bn254 bls12381
  polyModuloRing polyBinomial polyRing polyWeak polynomial fieldInstances
  namedPrimes namedPrimeFields field list arithmetic


Theorem fp12_bn_coefficient_field:
  Field (GF bn254_p) /\ Ring (GF bn254_p)
Proof
  metis_tac[bn254_base_field_def, bn254_base_field_field, field_is_ring]
QED

Theorem fp12_bls_coefficient_field:
  Field (GF bls12381_p) /\ Ring (GF bls12381_p)
Proof
  metis_tac[bls12381_base_field_def, bls12381_base_field_field, field_is_ring]
QED

(* Both executables put coefficient 0 first.  The BN conversion comments
   say "descending", but the actual conversion does not reverse anything.
   These are representation results, not multiplication/inverse refinements. *)
Definition fp12_coeffs_def:
  fp12_coeffs (c0:num,c1:num,c2:num,c3:num,c4:num,c5:num,
               c6:num,c7:num,c8:num,c9:num,c10:num,c11:num) =
    [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11]
End

Definition fp12_of_tuple_def:
  fp12_of_tuple p t = poly_chop (GF p) (fp12_coeffs t)
End

Definition fp12_rep_def:
  fp12_rep p t q <=>
    EVERY (\c. c < p) (fp12_coeffs t) /\ q = fp12_of_tuple p t
End

Theorem fp12_safe_el_coeff:
  !xs n p. bls12381$safe_el n xs = poly_coeff (GF p) xs n
Proof
  Induct_on `xs` >> Cases_on `n` >>
  simp[bls12381Theory.safe_el_def, poly_coeff_SUC,
       poly_coeff_0_cons, GF_eval]
QED

Theorem fp12_safe_el_bound:
  !xs n. bls12381$safe_el n xs =
    if n < LENGTH xs then EL n xs else 0
Proof
  Induct_on `xs` >> Cases_on `n` >> simp[bls12381Theory.safe_el_def]
QED

Theorem fp12_chop_snoc_zero:
  !p xs. poly_chop (GF p) (SNOC 0 xs) = poly_chop (GF p) xs
Proof
  metis_tac[poly_chop_alt, GF_zero]
QED

Theorem fp12_chop_trailing_zeros:
  !zs xs p. EVERY (\x:num. x = 0) zs ==>
    poly_chop (GF p) (xs ++ zs) = poly_chop (GF p) xs
Proof
  Induct_on `zs` using SNOC_INDUCT >>
  simp[EVERY_SNOC, APPEND_SNOC, GSYM SNOC_APPEND, fp12_chop_snoc_zero]
QED

Theorem fp12_coeffs_length[simp]:
  LENGTH (fp12_coeffs t) = 12
Proof
  PairCases_on `t` >> simp[fp12_coeffs_def]
QED

Theorem fp12_coeffs_injective:
  fp12_coeffs t = fp12_coeffs u <=> t = u
Proof
  PairCases_on `t` >> PairCases_on `u` >> simp[fp12_coeffs_def]
QED

Theorem fp12_of_tuple_injective:
  fp12_of_tuple p t = fp12_of_tuple p u <=> t = u
Proof
  simp[fp12_of_tuple_def, poly_chop_eq_chop, fp12_coeffs_injective]
QED

Theorem fp12_rep_unique:
  fp12_rep p t q /\ fp12_rep p t r ==> q = r
Proof
  simp[fp12_rep_def]
QED

Theorem fp12_rep_tuple_unique:
  fp12_rep p t q /\ fp12_rep p u q ==> t = u
Proof
  metis_tac[fp12_rep_def, fp12_of_tuple_injective]
QED

Theorem fp12_safe_el_padding:
  !n xs. LENGTH xs <= n ==>
    GENLIST (\k. bls12381$safe_el k xs) n =
      xs ++ GENLIST (K 0) (n - LENGTH xs)
Proof
  Induct_on `n` >> Cases_on `xs` >>
  simp[GENLIST_CONS, bls12381Theory.safe_el_def,
       combinTheory.o_DEF, combinTheory.K_DEF] >> fs[ADD1]
QED

Theorem fp12_of_tuple_coefficients:
  EVERY (\c. c < p) (fp12_coeffs t) ==>
  !k. poly_coeff (GF p) (fp12_of_tuple p t) k =
      bls12381$safe_el k (fp12_coeffs t)
Proof
  rpt strip_tac >>
  REWRITE_TAC[fp12_of_tuple_def, fp12_safe_el_coeff] >>
  match_mp_tac poly_coeff_chop >> fs[weak_def_alt, GF_eval]
QED

Theorem fp12_of_tuple_polynomial:
  EVERY (\c. c < p) (fp12_coeffs t) ==>
  Poly (GF p) (fp12_of_tuple p t) /\
  poly_deg (GF p) (fp12_of_tuple p t) < 12
Proof
  strip_tac >>
  `Weak (GF p) (fp12_coeffs t)` by simp[weak_def_alt, GF_eval] >>
  REWRITE_TAC[fp12_of_tuple_def] >> conj_tac
  >- metis_tac[poly_chop_weak_poly] >>
  `LENGTH (poly_chop (GF p) (fp12_coeffs t)) <= 12` by
    metis_tac[poly_chop_length, fp12_coeffs_length] >>
  rw[poly_deg_def] >> decide_tac
QED

Theorem fp12_coeffs_list_to_poly12:
  fp12_coeffs (bls12381$list_to_poly12 xs) =
    GENLIST (\k. bls12381$safe_el k xs) 12
Proof
  simp[fp12_coeffs_def, bls12381Theory.list_to_poly12_def, GENLIST]
QED

Theorem fp12_of_list_to_poly12:
  LENGTH xs <= 12 ==>
  fp12_of_tuple p (bls12381$list_to_poly12 xs) = poly_chop (GF p) xs
Proof
  strip_tac >>
  simp[fp12_of_tuple_def, fp12_coeffs_list_to_poly12,
       fp12_safe_el_padding] >>
  irule fp12_chop_trailing_zeros >> simp[EVERY_GENLIST]
QED

Theorem fp12_safe_el_zeros:
  !zs n. EVERY (\x:num. x = 0) zs ==> bls12381$safe_el n zs = 0
Proof
  Induct_on `zs` >> Cases_on `n` >> simp[bls12381Theory.safe_el_def]
QED

Theorem fp12_safe_el_zero_suffix:
  !xs zs n. EVERY (\x:num. x = 0) zs ==>
    bls12381$safe_el n (xs ++ zs) = bls12381$safe_el n xs
Proof
  Induct_on `xs` >> Cases_on `n` >>
  simp[bls12381Theory.safe_el_def, fp12_safe_el_zeros]
QED

Theorem fp12_rep_reconstruct:
  1 < p /\ Poly (GF p) q /\ poly_deg (GF p) q < 12 ==>
  fp12_rep p (bls12381$list_to_poly12 q) q
Proof
  strip_tac >>
  `LENGTH q <= 12` by metis_tac[poly_deg_less] >>
  REWRITE_TAC[fp12_rep_def] >> conj_tac
  >- (REWRITE_TAC[fp12_coeffs_list_to_poly12, EVERY_GENLIST] >>
      rpt strip_tac >>
      metis_tac[fp12_safe_el_coeff, poly_coeff_element,
                GF_ring, GF_element]) >>
  simp[fp12_of_list_to_poly12, poly_chop_poly]
QED

Theorem fp12_decode_of_tuple:
  EVERY (\c. c < p) (fp12_coeffs t) ==>
  bls12381$list_to_poly12 (fp12_of_tuple p t) = t
Proof
  strip_tac >>
  `!k. bls12381$safe_el k (fp12_of_tuple p t) =
       bls12381$safe_el k (fp12_coeffs t)` by
    metis_tac[fp12_safe_el_coeff, fp12_of_tuple_coefficients] >>
  PairCases_on `t` >>
  fs[bls12381Theory.list_to_poly12_def, fp12_coeffs_def,
     fp12_safe_el_bound]
QED

Theorem fp12_rep_iff:
  1 < p ==>
  (fp12_rep p t q <=>
   Poly (GF p) q /\ poly_deg (GF p) q < 12 /\
   bls12381$list_to_poly12 q = t)
Proof
  strip_tac >> eq_tac
  >- (rw[fp12_rep_def] >>
      metis_tac[fp12_of_tuple_polynomial, fp12_decode_of_tuple]) >>
  metis_tac[fp12_rep_reconstruct]
QED

Theorem fp12_list_decode_roundtrip:
  bls12381$list_to_poly12 (fp12_coeffs t) = t
Proof
  PairCases_on `t` >>
  simp[bls12381Theory.list_to_poly12_def, fp12_coeffs_def,
       fp12_safe_el_bound]
QED

Theorem fp12_bls_padded_list:
  bls12381$poly12_to_list t = fp12_coeffs t ++ [0]
Proof
  PairCases_on `t` >>
  simp[bls12381Theory.poly12_to_list_def, fp12_coeffs_def]
QED

Theorem fp12_bn_padded_list:
  bn254$poly13_to_list (bn254$poly12_to_poly13 t) =
    fp12_coeffs t ++ [0]
Proof
  PairCases_on `t` >>
  simp[bn254Theory.poly13_to_list_def, bn254Theory.poly12_to_poly13_def,
       fp12_coeffs_def]
QED

Theorem fp12_bn_list_decode:
  bn254$poly13_to_poly12 (bn254$list_to_poly13 xs) =
    bls12381$list_to_poly12 xs
Proof
  simp[bn254Theory.poly13_to_poly12_def, bn254Theory.list_to_poly13_def,
       bls12381Theory.list_to_poly12_def, fp12_safe_el_bound]
QED

Theorem fp12_bls_padded_representation:
  poly_chop (GF p) (bls12381$poly12_to_list t) = fp12_of_tuple p t
Proof
  simp[fp12_bls_padded_list, fp12_of_tuple_def, fp12_chop_trailing_zeros]
QED

Theorem fp12_bn_padded_representation:
  poly_chop (GF p)
    (bn254$poly13_to_list (bn254$poly12_to_poly13 t)) = fp12_of_tuple p t
Proof
  simp[fp12_bn_padded_list, fp12_of_tuple_def, fp12_chop_trailing_zeros]
QED

Theorem fp12_decode_zero_suffix:
  EVERY (\x:num. x = 0) zs ==>
  bls12381$list_to_poly12 (xs ++ zs) = bls12381$list_to_poly12 xs
Proof
  simp[bls12381Theory.list_to_poly12_def, fp12_safe_el_zero_suffix]
QED

Theorem fp12_bls_conversion_roundtrip:
  bls12381$list_to_poly12 (bls12381$poly12_to_list t) = t
Proof
  simp[fp12_bls_padded_list, fp12_decode_zero_suffix,
       fp12_list_decode_roundtrip]
QED

Theorem fp12_bn_conversion_roundtrip:
  bn254$list_to_poly13 (bn254$poly13_to_list u) = u
Proof
  PairCases_on `u` >>
  simp[bn254Theory.list_to_poly13_def, bn254Theory.poly13_to_list_def]
QED

Theorem fp12_bn_list_coefficients:
  bn254$poly13_to_list (bn254$list_to_poly13 xs) =
    GENLIST (\k. bls12381$safe_el k xs) 13
Proof
  simp[bn254Theory.poly13_to_list_def, bn254Theory.list_to_poly13_def,
       fp12_safe_el_bound, GENLIST]
QED

(* A 13-tuple truncates longer lists.  Only the bounded-list roundtrip
   below identifies the represented polynomial with the input polynomial. *)
Theorem fp12_bn_list_roundtrip:
  LENGTH xs <= 13 ==>
  poly_chop (GF p) (bn254$poly13_to_list (bn254$list_to_poly13 xs)) =
    poly_chop (GF p) xs
Proof
  strip_tac >>
  simp[fp12_bn_list_coefficients, fp12_safe_el_padding] >>
  irule fp12_chop_trailing_zeros >> simp[EVERY_GENLIST]
QED

Theorem fp12_of_tuple_zero_one:
  fp12_of_tuple p bn254$poly12_zero = [] /\
  fp12_of_tuple p bn254$poly12_one = [1] /\
  fp12_of_tuple p bls12381$poly12_zero = [] /\
  fp12_of_tuple p bls12381$poly12_one = [1]
Proof
  simp[fp12_of_tuple_def, fp12_coeffs_def,
       bn254Theory.poly12_zero_def, bn254Theory.poly12_one_def,
       bls12381Theory.poly12_zero_def, bls12381Theory.poly12_one_def,
       poly_chop_def, zero_poly_def, GF_eval]
QED

Theorem fp12_decode_coeff_iff:
  bls12381$list_to_poly12 q = t <=>
  !k. k < 12 ==>
    bls12381$safe_el k q = bls12381$safe_el k (fp12_coeffs t)
Proof
  ONCE_REWRITE_TAC[GSYM fp12_coeffs_injective] >>
  PURE_REWRITE_TAC[fp12_coeffs_list_to_poly12, LIST_EQ_REWRITE] >>
  SIMP_TAC std_ss [LENGTH_GENLIST, fp12_coeffs_length,
                  EL_GENLIST, fp12_safe_el_bound]
QED

Theorem fp12_rep_coeff_iff:
  1 < p ==>
  (fp12_rep p t q <=>
   Poly (GF p) q /\ poly_deg (GF p) q < 12 /\
   !k. k < 12 ==>
     poly_coeff (GF p) q k = bls12381$safe_el k (fp12_coeffs t))
Proof
  strip_tac >>
  REWRITE_TAC[fp12_rep_iff |> UNDISCH, fp12_decode_coeff_iff] >>
  metis_tac[fp12_safe_el_coeff]
QED

Theorem fp12_bn_decode_zero_suffix:
  EVERY (\x:num. x = 0) zs ==>
  bn254$list_to_poly13 (xs ++ zs) = bn254$list_to_poly13 xs
Proof
  strip_tac >>
  `bn254$poly13_to_list (bn254$list_to_poly13 (xs ++ zs)) =
   bn254$poly13_to_list (bn254$list_to_poly13 xs)` by
    simp[fp12_bn_list_coefficients, fp12_safe_el_zero_suffix] >>
  metis_tac[fp12_bn_conversion_roundtrip]
QED

Theorem fp12_of_zero_extended_list:
  LENGTH xs <= 12 /\ EVERY (\x:num. x = 0) zs ==>
  fp12_of_tuple p (bls12381$list_to_poly12 (xs ++ zs)) =
    poly_chop (GF p) xs
Proof
  simp[fp12_decode_zero_suffix, fp12_of_list_to_poly12]
QED

Theorem fp12_rep_coefficients:
  fp12_rep p t q ==>
  !k. poly_coeff (GF p) q k = bls12381$safe_el k (fp12_coeffs t)
Proof
  metis_tac[fp12_rep_def, fp12_of_tuple_coefficients]
QED

Theorem fp12_rep_exists_unique:
  1 < p ==>
  ((?!t. fp12_rep p t q) <=>
   Poly (GF p) q /\ poly_deg (GF p) q < 12)
Proof
  strip_tac >> REWRITE_TAC[EXISTS_UNIQUE_THM] >>
  metis_tac[fp12_rep_reconstruct, fp12_rep_iff, fp12_rep_tuple_unique]
QED

(* The executable literals really are the named certificate polynomials,
   including the negative sixth coefficients reduced modulo the base prime. *)
Theorem fp12_bn254_modulus:
  bn254$poly13_to_list bn254$poly13_modulus = bn254_fp12_poly
Proof
  simp[bn254Theory.poly13_to_list_def, bn254Theory.poly13_modulus_def,
       bn254Degree12CertificateTheory.bn254_fp12_poly_def, bn254_p_def]
QED

Theorem fp12_bls12381_modulus:
  bls12381$poly12_modulus_list = bls12381_fp12_poly
Proof
  simp[bls12381Theory.poly12_modulus_list_def,
       bls12381Degree12CertificateTheory.bls12381_fp12_poly_def,
       bls12381_p_def]
QED

Theorem fp12_rep_bn254_iff:
  fp12_rep bn254_p t q <=>
  q IN bn254_fp12.carrier /\ bls12381$list_to_poly12 q = t
Proof
  `1 < bn254_p` by simp[bn254_p_def] >>
  simp[fp12_rep_iff, bn254_fp12_carrier, CONJ_ASSOC]
QED

Theorem fp12_rep_bls12381_iff:
  fp12_rep bls12381_p t q <=>
  q IN bls12381_fp12.carrier /\ bls12381$list_to_poly12 q = t
Proof
  `1 < bls12381_p` by simp[bls12381_p_def] >>
  simp[fp12_rep_iff, bls12381_fp12_carrier, CONJ_ASSOC]
QED

Theorem fp12_rep_bn254_coeff_iff:
  fp12_rep bn254_p t q <=>
  q IN bn254_fp12.carrier /\
  !k. k < 12 ==>
    poly_coeff (GF bn254_p) q k = bls12381$safe_el k (fp12_coeffs t)
Proof
  `1 < bn254_p` by simp[bn254_p_def] >>
  simp[fp12_rep_coeff_iff, bn254_fp12_carrier, CONJ_ASSOC]
QED

Theorem fp12_rep_bls12381_coeff_iff:
  fp12_rep bls12381_p t q <=>
  q IN bls12381_fp12.carrier /\
  !k. k < 12 ==>
    poly_coeff (GF bls12381_p) q k = bls12381$safe_el k (fp12_coeffs t)
Proof
  `1 < bls12381_p` by simp[bls12381_p_def] >>
  simp[fp12_rep_coeff_iff, bls12381_fp12_carrier, CONJ_ASSOC]
QED

Theorem fp12_bn254_carrier_iff:
  q IN bn254_fp12.carrier <=> ?!t. fp12_rep bn254_p t q
Proof
  `1 < bn254_p` by simp[bn254_p_def] >>
  simp[fp12_rep_exists_unique, bn254_fp12_carrier]
QED

Theorem fp12_bls12381_carrier_iff:
  q IN bls12381_fp12.carrier <=> ?!t. fp12_rep bls12381_p t q
Proof
  `1 < bls12381_p` by simp[bls12381_p_def] >>
  simp[fp12_rep_exists_unique, bls12381_fp12_carrier]
QED

Theorem fp12_bn254_identities:
  fp12_rep bn254_p bn254$poly12_zero bn254_fp12.sum.id /\
  fp12_rep bn254_p bn254$poly12_one bn254_fp12.prod.id
Proof
  REWRITE_TAC[fp12_rep_def, fp12_of_tuple_zero_one] >>
  simp[fp12_coeffs_def,
       bn254Theory.poly12_zero_def, bn254Theory.poly12_one_def,
       bn254_fp12_def, poly_mod_ring_ids,
       bn254Degree12CertificateTheory.bn254_fp12_poly_def,
       poly_deg_def, poly_zero, poly_one, GF_eval, bn254_p_def]
QED

Theorem fp12_bls12381_identities:
  fp12_rep bls12381_p bls12381$poly12_zero bls12381_fp12.sum.id /\
  fp12_rep bls12381_p bls12381$poly12_one bls12381_fp12.prod.id
Proof
  REWRITE_TAC[fp12_rep_def, fp12_of_tuple_zero_one] >>
  simp[fp12_coeffs_def,
       bls12381Theory.poly12_zero_def, bls12381Theory.poly12_one_def,
       bls12381_fp12_def, poly_mod_ring_ids,
       bls12381Degree12CertificateTheory.bls12381_fp12_poly_def,
       poly_deg_def, poly_zero, poly_one, GF_eval, bls12381_p_def]
QED

Theorem fp12_bn254_auxiliary_reconstruct:
  q IN bn254_fp12.carrier ==>
  fp12_rep bn254_p
    (bn254$poly13_to_poly12 (bn254$list_to_poly13 q)) q
Proof
  simp[fp12_bn_list_decode, fp12_rep_bn254_iff]
QED

Theorem fp12_bls12381_auxiliary_reconstruct:
  q IN bls12381_fp12.carrier ==>
  fp12_rep bls12381_p (bls12381$list_to_poly12 q) q
Proof
  simp[fp12_rep_bls12381_iff]
QED

Theorem fp12_rep_ordered_coefficients:
  fp12_rep p (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11) q ==>
  [poly_coeff (GF p) q 0; poly_coeff (GF p) q 1;
   poly_coeff (GF p) q 2; poly_coeff (GF p) q 3;
   poly_coeff (GF p) q 4; poly_coeff (GF p) q 5;
   poly_coeff (GF p) q 6; poly_coeff (GF p) q 7;
   poly_coeff (GF p) q 8; poly_coeff (GF p) q 9;
   poly_coeff (GF p) q 10; poly_coeff (GF p) q 11] =
  [a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11]
Proof
  strip_tac >> drule fp12_rep_coefficients >>
  simp[fp12_coeffs_def, fp12_safe_el_bound]
QED

Theorem fp12_of_tuple_canonical_iff:
  1 < p ==>
  ((Poly (GF p) (fp12_of_tuple p t) /\
    poly_deg (GF p) (fp12_of_tuple p t) < 12) <=>
   EVERY (\c. c < p) (fp12_coeffs t))
Proof
  strip_tac >> eq_tac
  >- (strip_tac >>
      `fp12_rep p (bls12381$list_to_poly12 (fp12_of_tuple p t))
                  (fp12_of_tuple p t)` by
        metis_tac[fp12_rep_reconstruct] >>
      metis_tac[fp12_rep_def, fp12_of_tuple_injective]) >>
  metis_tac[fp12_of_tuple_polynomial]
QED

Theorem fp12_bn254_canonical_iff:
  fp12_of_tuple bn254_p t IN bn254_fp12.carrier <=>
  EVERY (\c. c < bn254_p) (fp12_coeffs t)
Proof
  `1 < bn254_p` by simp[bn254_p_def] >>
  simp[bn254_fp12_carrier, fp12_of_tuple_canonical_iff]
QED

Theorem fp12_bls12381_canonical_iff:
  fp12_of_tuple bls12381_p t IN bls12381_fp12.carrier <=>
  EVERY (\c. c < bls12381_p) (fp12_coeffs t)
Proof
  `1 < bls12381_p` by simp[bls12381_p_def] >>
  simp[bls12381_fp12_carrier, fp12_of_tuple_canonical_iff]
QED
