(* BN254 executable Frobenius-table and conjugation refinement in the named
   quotient field. fp12_rep_bn254_conj identifies conjugation with the
   p^6 power on represented field elements; fp12_rep_bn254_conj_point
   transports this coordinatewise to affine points. Numeric basis
   certificates refer to the actual executable coefficient tables. *)

Theory cryptoFrobeniusCorrectness
Ancestors
  cryptoExtensionEmbedding cryptoDegree12Arithmetic cryptoDegree12Field
  cryptoQuadraticField cryptoField bn254 bn254Degree12Certificate
  pairingDegree12Fields pairingFieldEmbeddings namedPrimes
  polynomial polyWeak polyRing polyDivision polyMonic polyModuloRing polyEval
  fieldInstances fieldMap field ring group monoid list arithmetic
Libs polynomialCertificateLib pairingFieldCertificateLib ringLib listLib

(* These twelve certificates check the executable table, in coefficient order,
   against the actual named quotient field. Only small powers of the already
   certified W^p are computed in the degree-twelve field. *)
val frobenius_bn_numeric_prime = REWRITE_RULE [bn254_p_def] bn254_p_prime;
val frobenius_bn_modulus = rhs (concl (EVAL ``bn254_fp12_poly``));
val frobenius_bn_quotient = pairingFieldCertificateLib.QUOTIENT_CONV
  frobenius_bn_numeric_prime frobenius_bn_modulus;
val frobenius_bn_basis_certificates = List.tabulate (12, fn j =>
  let val k = numSyntax.term_of_int j in
    prove (``bn254_fp12.prod.exp
        (bn254_fp12.prod.exp bn254_fp12_w bn254_p) ^k =
      poly_chop (GF bn254_p)
        (GENLIST (\i. if i = ^k then bn254$frob1_a ^k
           else if i = (^k + 6) MOD 12 then bn254$frob1_b ^k else 0) 12)``,
      REWRITE_TAC
        [extension_bn_w_frobenius, pairingDegree12FieldsTheory.bn254_fp12_def,
         bn254Degree12CertificateTheory.bn254_fp12_poly_def, bn254_p_def,
         bn254Theory.frob1_a_def, bn254Theory.frob1_b_def] >>
      CONV_TAC (RAND_CONV EVAL) >> CONV_TAC frobenius_bn_quotient)
  end);

Theorem fp12_bn_frobenius_basis:
  !j:num. j < 12 ==>
    bn254_fp12.prod.exp (bn254_fp12.prod.exp bn254_fp12_w bn254_p) j =
    poly_chop (GF bn254_p)
      (GENLIST (\i. if i = j then bn254$frob1_a j
         else if i = (j + 6) MOD 12 then bn254$frob1_b j else 0) 12)
Proof
  rpt strip_tac >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/
   j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/ j = 10 \/ j = 11` by decide_tac >>
  pop_assum strip_assume_tac >> ASM_REWRITE_TAC frobenius_bn_basis_certificates
QED

(* The accumulator theorem uses the existing proofs of the real tuple
   addition and scaling operations; it is also used for conjugation. *)
Theorem fp12_rep_bn254_sum_scales:
  !is:num list. !t x.
    fp12_rep bn254_p t x /\
    (!i. MEM i is ==> c i < bn254_p /\ fp12_rep bn254_p (b i) (v i)) ==>
    fp12_rep bn254_p
      (FOLDL (\acc i.
        bn254$poly12_add acc (bn254$poly12_scale (c i) (b i))) t is)
      (FOLDL (\acc i. bn254_fp12.sum.op acc
        (bn254_fp12.prod.op
          (bn254_fp12.sum.exp bn254_fp12.prod.id (c i)) (v i))) x is)
Proof
  Induct_on `is` >- simp[FOLDL] >> rpt strip_tac >>
  `c h < bn254_p /\ fp12_rep bn254_p (b h) (v h)` by metis_tac[MEM] >>
  `fp12_rep bn254_p
    (bn254$poly12_add t (bn254$poly12_scale (c h) (b h)))
    (bn254_fp12.sum.op x (bn254_fp12.prod.op
      (bn254_fp12.sum.exp bn254_fp12.prod.id (c h)) (v h)))` by
    metis_tac[fp12_bn_add, fp12_rep_bn254_scale] >>
  REWRITE_TAC[FOLDL] >> first_x_assum match_mp_tac >>
  ASM_REWRITE_TAC[] >> metis_tac[MEM]
QED

Theorem frobenius_power_homo:
  !r n. Ring r /\ prime (char r) ==>
    RingHomo (\x. r.prod.exp x ((char r) ** n)) r r
Proof
  rw[RingHomo_def, groupTheory.GroupHomo_def, monoidTheory.MonoidHomo_def,
     ring_carriers, ring_exp_element, ring_one_exp,
     ring_mult_exp, ring_freshman_all]
QED

(* This decoder only constructs twelve-slot tuples; it has no field modulus.
   The transformation being refined below remains the executable BN operation. *)
Definition bn254_frobenius_basis_def:
  bn254_frobenius_basis j =
    bls12381$list_to_poly12
      (GENLIST (\i. if i = j then bn254$frob1_a j
         else if i = (j + 6) MOD 12 then bn254$frob1_b j else 0) 12)
End

Theorem fp12_bn_frobenius_table_bounds:
  !j:num. j < 12 ==>
    bn254$frob1_a j < bn254_p /\ bn254$frob1_b j < bn254_p
Proof
  rpt strip_tac >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/
   j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/ j = 10 \/ j = 11` by decide_tac >>
  pop_assum strip_assume_tac >> ASM_REWRITE_TAC[] >>
  REWRITE_TAC[bn254Theory.frob1_a_def, bn254Theory.frob1_b_def, bn254_p_def] >>
  EVAL_TAC
QED

Theorem fp12_rep_bn254_frobenius_basis:
  !j:num. j < 12 ==>
    fp12_rep bn254_p (bn254_frobenius_basis j)
      (bn254_fp12.prod.exp (bn254_fp12.prod.exp bn254_fp12_w bn254_p) j)
Proof
  rpt strip_tac >>
  `1 < bn254_p /\ 0 < bn254_p` by simp[bn254_p_def] >>
  `bn254$frob1_a j < bn254_p /\ bn254$frob1_b j < bn254_p` by
    metis_tac[fp12_bn_frobenius_table_bounds] >>
  `Weak (GF bn254_p)
    (GENLIST (\i. if i = j then bn254$frob1_a j
       else if i = (j+6) MOD 12 then bn254$frob1_b j else 0) 12)` by
    (REWRITE_TAC[weak_def_alt, EVERY_GENLIST, GF_eval] >> BETA_TAC >>
     qx_gen_tac `i` >> strip_tac >> Cases_on `i = j` >- fs[] >>
     Cases_on `i = (j+6) MOD 12` >> fs[]) >>
  `fp12_rep bn254_p
    (bls12381$list_to_poly12
      (GENLIST (\i. if i = j then bn254$frob1_a j
         else if i = (j+6) MOD 12 then bn254$frob1_b j else 0) 12))
    (poly_chop (GF bn254_p)
      (GENLIST (\i. if i = j then bn254$frob1_a j
         else if i = (j+6) MOD 12 then bn254$frob1_b j else 0) 12))` by
    (match_mp_tac extension_bounded_decode_rep >>
     ASM_SIMP_TAC std_ss [LENGTH_GENLIST]) >>
  REWRITE_TAC[bn254_frobenius_basis_def] >>
  metis_tac[fp12_bn_frobenius_basis]
QED

Theorem fp12_bn_numeral:
  !c. c < bn254_p ==>
    bn254_fp12.sum.exp bn254_fp12.prod.id c = poly_chop (GF bn254_p) [c]
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`a` |-> `c:num`] fp12_rep_bn254_embed_fq) >>
  ASM_SIMP_TAC std_ss
    [bn254Theory.poly12_embed_fq_def, fp12_rep_def, extension_base_tuple] >>
  metis_tac[]
QED

val frobenius_bn_basis_tuples = List.tabulate (12, fn j =>
  let val k = numSyntax.term_of_int j in
    (REWRITE_CONV [bn254_frobenius_basis_def,
       bn254Theory.frob1_a_def, bn254Theory.frob1_b_def] THENC EVAL)
      ``bn254_frobenius_basis ^k``
  end);

Theorem frobenius_bn_modulus_positive[local]:
  0 < bn254$bn254p
Proof
  simp[bn254Theory.bn254p_def]
QED

Theorem frobenius_bn_scalar_zero[local]:
  (!x. bn254$fmul x 0 = 0) /\ bn254$fadd 0 0 = 0
Proof
  simp[bn254Theory.fmul_def, bn254Theory.fadd_def,
       frobenius_bn_modulus_positive]
QED

Theorem frobenius_bn_scalar_add_zero[local]:
  (!x y. bn254$fadd 0 (bn254$fmul x y) = bn254$fmul x y /\
         bn254$fadd (bn254$fmul x y) 0 = bn254$fmul x y) /\
  (!x y. bn254$fadd 0 (bn254$fadd x y) = bn254$fadd x y /\
         bn254$fadd (bn254$fadd x y) 0 = bn254$fadd x y)
Proof
  simp[bn254Theory.fmul_def, bn254Theory.fadd_def,
       frobenius_bn_modulus_positive, MOD_MOD]
QED

Theorem frobenius_bn_scalar_add_comm[local]:
  !x y. bn254$fadd x y = bn254$fadd y x
Proof
  simp[bn254Theory.fadd_def, ADD_COMM]
QED

Theorem fp12_bn_frobenius_sum:
  !t. bn254$poly12_frobenius_p1 t =
    FOLDL (\acc j. bn254$poly12_add acc
      (bn254$poly12_scale (EL j (fp12_coeffs t)) (bn254_frobenius_basis j)))
      bn254$poly12_zero [0;1;2;3;4;5;6;7;8;9;10;11]
Proof
  gen_tac >> PairCases_on `t` >>
  REWRITE_TAC[FOLDL, fp12_coeffs_def] >> BETA_TAC >>
  simp frobenius_bn_basis_tuples >>
  simp[bn254Theory.poly12_frobenius_p1_def, bn254Theory.poly12_add_def,
       bn254Theory.poly12_scale_def, bn254Theory.poly12_zero_def,
       bn254Theory.frob1_a_def, bn254Theory.frob1_b_def, LET_THM] >>
  simp[frobenius_bn_scalar_zero, frobenius_bn_scalar_add_zero,
       frobenius_bn_scalar_add_comm]
QED

Theorem fp12_bn_constant_member:
  !c. c < bn254_p ==> poly_chop (GF bn254_p) [c] IN bn254_fp12.carrier
Proof
  rpt strip_tac >>
  `Ring (GF bn254_p)` by simp[GF_ring, bn254_p_def] >>
  REWRITE_TAC[pairingDegree12FieldsTheory.bn254_fp12_def] >>
  match_mp_tac extension_const_carrier >>
  ASM_SIMP_TAC (srw_ss())
    [bn254Degree12CertificateTheory.bn254_fp12_poly_monic,
     bn254Degree12CertificateTheory.bn254_fp12_poly_degree, GF_eval]
QED

Theorem fp12_rep_bn254_zero:
  fp12_rep bn254_p bn254$poly12_zero bn254_fp12.sum.id
Proof
  REWRITE_TAC[fp12_rep_def, fp12_of_tuple_zero_one] >>
  simp[bn254Theory.poly12_zero_def, fp12_coeffs_def, bn254_p_def,
       pairingDegree12FieldsTheory.bn254_fp12_def, poly_mod_ring_ids, poly_zero]
QED

Theorem fp12_bn_frobenius_eval:
  !t. EVERY (\c. c < bn254_p) (fp12_coeffs t) ==>
    bn254_fp12.prod.exp (fp12_of_tuple bn254_p t) bn254_p =
    poly_eval bn254_fp12
      (MAP (\c. poly_chop (GF bn254_p) [c]) (fp12_coeffs t))
      (bn254_fp12.prod.exp bn254_fp12_w bn254_p)
Proof
  rpt strip_tac >>
  REWRITE_TAC[pairingDegree12FieldsTheory.bn254_fp12_def, bn254_fp12_w_def] >>
  match_mp_tac extension_fp12_frobenius_horner >>
  ASM_SIMP_TAC std_ss
    [bn254_p_prime, bn254Degree12CertificateTheory.bn254_fp12_poly_monic,
     bn254Degree12CertificateTheory.bn254_fp12_poly_degree,
     GSYM pairingDegree12FieldsTheory.bn254_fp12_def, bn254_fp12_char,
     GSYM bn254_fp12_w_def, bn254_fp12_w_member]
QED

Theorem fp12_bn_eval_scales:
  !t w. EVERY (\c. c < bn254_p) (fp12_coeffs t) /\
    w IN bn254_fp12.carrier ==>
    poly_eval bn254_fp12
      (MAP (\c. poly_chop (GF bn254_p) [c]) (fp12_coeffs t)) w =
    FOLDL (\acc i. bn254_fp12.sum.op acc
      (bn254_fp12.prod.op
        (bn254_fp12.sum.exp bn254_fp12.prod.id (EL i (fp12_coeffs t)))
        (bn254_fp12.prod.exp w i)))
      bn254_fp12.sum.id [0;1;2;3;4;5;6;7;8;9;10;11]
Proof
  rpt strip_tac >>
  `Ring bn254_fp12` by
    metis_tac[FiniteField_def, field_is_ring, bn254_fp12_finite_field] >>
  PairCases_on `t` >>
  FULL_SIMP_TAC std_ss [fp12_coeffs_def, EVERY_DEF] >>
  REWRITE_TAC[MAP, FOLDL] >> BETA_TAC >>
  CONV_TAC (DEPTH_CONV listLib.EL_CONV) >>
  ASM_SIMP_TAC std_ss [fp12_bn_numeral] >>
  mp_tac (Q.ISPECL
    [`bn254_fp12`,
     `poly_chop (GF bn254_p) [t0]`, `poly_chop (GF bn254_p) [t1]`,
     `poly_chop (GF bn254_p) [t2]`, `poly_chop (GF bn254_p) [t3]`,
     `poly_chop (GF bn254_p) [t4]`, `poly_chop (GF bn254_p) [t5]`,
     `poly_chop (GF bn254_p) [t6]`, `poly_chop (GF bn254_p) [t7]`,
     `poly_chop (GF bn254_p) [t8]`, `poly_chop (GF bn254_p) [t9]`,
     `poly_chop (GF bn254_p) [t10]`, `poly_chop (GF bn254_p) [t11]`,
     `w:num list`] extension_eval_twelve) >>
  ASM_SIMP_TAC std_ss
    [EVERY_DEF, fp12_bn_constant_member, FOLDL, ring_exp_0, ring_exp_1,
     ring_mult_rone, ring_add_lzero]
QED

Theorem frobenius_twelve_indices:
  !i:num. MEM i [0;1;2;3;4;5;6;7;8;9;10;11] <=> i < 12
Proof
  simp[MEM] >> decide_tac
QED

Theorem fp12_rep_bn254_frobenius_p1:
  !t x. fp12_rep bn254_p t x ==>
    fp12_rep bn254_p (bn254$poly12_frobenius_p1 t)
      (bn254_fp12.prod.exp x bn254_p)
Proof
  rpt strip_tac >>
  `EVERY (\c. c < bn254_p) (fp12_coeffs t)` by metis_tac[fp12_rep_def] >>
  `x = fp12_of_tuple bn254_p t` by metis_tac[fp12_rep_def] >>
  `!i. i < 12 ==> EL i (fp12_coeffs t) < bn254_p` by
    (qpat_x_assum `EVERY _ _`
       (mp_tac o REWRITE_RULE [EVERY_EL, fp12_coeffs_length]) >>
     SIMP_TAC std_ss []) >>
  `!i. MEM i [0;1;2;3;4;5;6;7;8;9;10;11] ==>
    EL i (fp12_coeffs t) < bn254_p /\
    fp12_rep bn254_p (bn254_frobenius_basis i)
      (bn254_fp12.prod.exp (bn254_fp12.prod.exp bn254_fp12_w bn254_p) i)` by
    (REWRITE_TAC[frobenius_twelve_indices] >>
     gen_tac >> strip_tac >> conj_tac >- metis_tac[] >>
     metis_tac[fp12_rep_bn254_frobenius_basis]) >>
  `Field bn254_fp12` by metis_tac[FiniteField_def, bn254_fp12_finite_field] >>
  `bn254_fp12.prod.exp bn254_fp12_w bn254_p IN bn254_fp12.carrier` by
    metis_tac[field_exp_element, bn254_fp12_w_member] >>
  `bn254_fp12.prod.exp x bn254_p =
    FOLDL (\acc i. bn254_fp12.sum.op acc
      (bn254_fp12.prod.op
        (bn254_fp12.sum.exp bn254_fp12.prod.id (EL i (fp12_coeffs t)))
        (bn254_fp12.prod.exp
          (bn254_fp12.prod.exp bn254_fp12_w bn254_p) i)))
      bn254_fp12.sum.id [0;1;2;3;4;5;6;7;8;9;10;11]` by
    metis_tac[fp12_bn_frobenius_eval, fp12_bn_eval_scales] >>
  mp_tac (Q.ISPECL
    [`[0n;1;2;3;4;5;6;7;8;9;10;11]`, `bn254$poly12_zero`, `bn254_fp12.sum.id`]
    (Q.INST
      [`c` |-> `\i. EL i (fp12_coeffs t)`, `b` |-> `bn254_frobenius_basis`,
       `v` |-> `\i. bn254_fp12.prod.exp
         (bn254_fp12.prod.exp bn254_fp12_w bn254_p) i`]
      fp12_rep_bn254_sum_scales)) >>
  ASM_SIMP_TAC std_ss [fp12_rep_bn254_zero, fp12_bn_frobenius_sum]
QED

Theorem fp12_rep_bn254_frobenius_p2:
  !t x. fp12_rep bn254_p t x ==>
    fp12_rep bn254_p (bn254$poly12_frobenius_p2 t)
      (bn254_fp12.prod.exp x (bn254_p ** 2))
Proof
  rpt strip_tac >>
  `Ring bn254_fp12 /\ x IN bn254_fp12.carrier` by
    metis_tac[FiniteField_def, field_is_ring, bn254_fp12_finite_field,
              fp12_rep_bn254_iff] >>
  `fp12_rep bn254_p
    (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 t))
    (bn254_fp12.prod.exp (bn254_fp12.prod.exp x bn254_p) bn254_p)` by
    metis_tac[fp12_rep_bn254_frobenius_p1] >>
  `bn254_fp12.prod.exp (bn254_fp12.prod.exp x bn254_p) bn254_p =
   bn254_fp12.prod.exp x (bn254_p ** 2)` by metis_tac[ring_exp_mult, EXP_2] >>
  REWRITE_TAC[bn254Theory.poly12_frobenius_p2_def] >>
  metis_tac[]
QED

Theorem fp12_rep_bn254_frobenius_p3:
  !t x. fp12_rep bn254_p t x ==>
    fp12_rep bn254_p (bn254$poly12_frobenius_p3 t)
      (bn254_fp12.prod.exp x (bn254_p ** 3))
Proof
  rpt strip_tac >>
  `Ring bn254_fp12 /\ x IN bn254_fp12.carrier` by
    metis_tac[FiniteField_def, field_is_ring, bn254_fp12_finite_field,
              fp12_rep_bn254_iff] >>
  `fp12_rep bn254_p
    (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p2 t))
    (bn254_fp12.prod.exp (bn254_fp12.prod.exp x (bn254_p ** 2)) bn254_p)` by
    metis_tac[fp12_rep_bn254_frobenius_p1, fp12_rep_bn254_frobenius_p2] >>
  `bn254_p ** 3 = bn254_p ** 2 * bn254_p` by
    (CONV_TAC (LAND_CONV (RAND_CONV numLib.num_CONV)) >>
     REWRITE_TAC[EXP] >>
     MATCH_ACCEPT_TAC (Q.SPECL [`bn254_p`, `bn254_p ** 2`] MULT_COMM)) >>
  `bn254_fp12.prod.exp (bn254_fp12.prod.exp x (bn254_p ** 2)) bn254_p =
   bn254_fp12.prod.exp x (bn254_p ** 3)` by metis_tac[ring_exp_mult] >>
  REWRITE_TAC[bn254Theory.poly12_frobenius_p3_def] >>
  metis_tac[]
QED

(* These bridges preserve native affine coordinates. They do not identify
   an affine zero pair with ECInfinity. *)
Theorem fp12_rep_bn254_frobenius_p1_point:
  !tx ty x y.
    fp12_rep bn254_p tx x /\ fp12_rep bn254_p ty y ==>
    sw_map_point (fp12_of_tuple bn254_p)
      (ECAffine (bn254$poly12_frobenius_p1 tx) (bn254$poly12_frobenius_p1 ty)) =
    sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) (ECAffine x y)
Proof
  rpt strip_tac >>
  `fp12_rep bn254_p (bn254$poly12_frobenius_p1 tx)
      (bn254_fp12.prod.exp x bn254_p) /\
   fp12_rep bn254_p (bn254$poly12_frobenius_p1 ty)
      (bn254_fp12.prod.exp y bn254_p)` by
    metis_tac[fp12_rep_bn254_frobenius_p1] >>
  REWRITE_TAC[ellipticMorphismsTheory.sw_map_point_def] >> BETA_TAC >>
  metis_tac[fp12_rep_def]
QED

Theorem fp12_rep_bn254_frobenius_p2_point:
  !tx ty x y.
    fp12_rep bn254_p tx x /\ fp12_rep bn254_p ty y ==>
    sw_map_point (fp12_of_tuple bn254_p)
      (ECAffine (bn254$poly12_frobenius_p2 tx) (bn254$poly12_frobenius_p2 ty)) =
    sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2)) (ECAffine x y)
Proof
  rpt strip_tac >>
  `fp12_rep bn254_p (bn254$poly12_frobenius_p2 tx)
      (bn254_fp12.prod.exp x (bn254_p ** 2)) /\
   fp12_rep bn254_p (bn254$poly12_frobenius_p2 ty)
      (bn254_fp12.prod.exp y (bn254_p ** 2))` by
    metis_tac[fp12_rep_bn254_frobenius_p2] >>
  REWRITE_TAC[ellipticMorphismsTheory.sw_map_point_def] >> BETA_TAC >>
  metis_tac[fp12_rep_def]
QED

Theorem fp12_rep_bn254_frobenius_p3_point:
  !tx ty x y.
    fp12_rep bn254_p tx x /\ fp12_rep bn254_p ty y ==>
    sw_map_point (fp12_of_tuple bn254_p)
      (ECAffine (bn254$poly12_frobenius_p3 tx) (bn254$poly12_frobenius_p3 ty)) =
    sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 3)) (ECAffine x y)
Proof
  rpt strip_tac >>
  `fp12_rep bn254_p (bn254$poly12_frobenius_p3 tx)
      (bn254_fp12.prod.exp x (bn254_p ** 3)) /\
   fp12_rep bn254_p (bn254$poly12_frobenius_p3 ty)
      (bn254_fp12.prod.exp y (bn254_p ** 3))` by
    metis_tac[fp12_rep_bn254_frobenius_p3] >>
  REWRITE_TAC[ellipticMorphismsTheory.sw_map_point_def] >> BETA_TAC >>
  metis_tac[fp12_rep_def]
QED

Theorem fp12_rep_bn254_miller_q2_point:
  !tx ty x y.
    fp12_rep bn254_p tx x /\ fp12_rep bn254_p ty y ==>
    sw_map_point (fp12_of_tuple bn254_p)
      (ECAffine
        (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 tx))
        (bn254$poly12_sub bn254$poly12_zero
          (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 ty)))) =
    sw_neg bn254_fp12
      (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2)) (ECAffine x y))
Proof
  rpt strip_tac >>
  `fp12_rep bn254_p
    (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 tx))
    (bn254_fp12.prod.exp x (bn254_p ** 2))` by
    metis_tac[fp12_rep_bn254_frobenius_p2,
              bn254Theory.poly12_frobenius_p2_def] >>
  `fp12_rep bn254_p
    (bn254$poly12_sub bn254$poly12_zero
      (bn254$poly12_frobenius_p1 (bn254$poly12_frobenius_p1 ty)))
    (bn254_fp12.sum.inv (bn254_fp12.prod.exp y (bn254_p ** 2)))` by
    metis_tac[fp12_rep_bn254_frobenius_p2,
              bn254Theory.poly12_frobenius_p2_def, fp12_bn_neg] >>
  REWRITE_TAC[ellipticMorphismsTheory.sw_map_point_def,
              shortWeierstrassGroupTheory.sw_neg_def] >>
  BETA_TAC >> metis_tac[fp12_rep_def]
QED

Theorem fp12_bn_frobenius_zero:
  bn254$poly12_frobenius_p1 bn254$poly12_zero = bn254$poly12_zero /\
  bn254$poly12_frobenius_p2 bn254$poly12_zero = bn254$poly12_zero /\
  bn254$poly12_frobenius_p3 bn254$poly12_zero = bn254$poly12_zero /\
  bn254$poly12_conj bn254$poly12_zero = bn254$poly12_zero
Proof
  EVAL_TAC
QED

Theorem fp12_bn_neg_one:
  bn254_fp12.sum.inv bn254_fp12.prod.id = [bn254_p-1]
Proof
  `1 < bn254_p` by simp[bn254_p_def] >>
  `poly_chop (GF bn254_p) [bn254_p-1] = [bn254_p-1]` by EVAL_TAC >>
  `bn254_fp12.sum.inv bn254_fp12.prod.id =
   poly_chop (GF bn254_p) [bn254_p-1]` by
    (REWRITE_TAC[pairingDegree12FieldsTheory.bn254_fp12_def] >>
     match_mp_tac extension_neg_one >>
     ASM_SIMP_TAC std_ss
       [bn254Degree12CertificateTheory.bn254_fp12_poly_monic,
        bn254Degree12CertificateTheory.bn254_fp12_poly_degree]) >>
  metis_tac[]
QED

(* Transport additive negation algebraically. The numerical quotient
   conversion below evaluates multiplication, not an abstract inverse. *)
Theorem fp12_bn_neg_w:
  bn254_fp12.sum.inv bn254_fp12_w = [0;bn254_p-1]
Proof
  `Ring bn254_fp12` by
    metis_tac[FiniteField_def, field_is_ring, bn254_fp12_finite_field] >>
  `bn254_fp12.prod.op (bn254_fp12.sum.inv bn254_fp12.prod.id) bn254_fp12_w =
   bn254_fp12.sum.inv bn254_fp12_w` by
    metis_tac[ring_mult_lneg, ring_mult_lone, ring_one_element,
              bn254_fp12_w_member] >>
  `bn254_fp12.prod.op [bn254_p-1] bn254_fp12_w = [0;bn254_p-1]` by
    (REWRITE_TAC[pairingDegree12FieldsTheory.bn254_fp12_def,
                 bn254_fp12_w_def,
                 bn254Degree12CertificateTheory.bn254_fp12_poly_def,
                 bn254_p_def] >>
     CONV_TAC (LAND_CONV (RATOR_CONV (RAND_CONV EVAL))) >>
     CONV_TAC (RAND_CONV EVAL) >> CONV_TAC frobenius_bn_quotient) >>
  metis_tac[fp12_bn_neg_one]
QED

Definition bn254_conjugation_basis_def:
  bn254_conjugation_basis j =
    bls12381$list_to_poly12
      (GENLIST (\i. if i = j then (if EVEN j then 1 else bn254_p-1) else 0) 12)
End

val frobenius_bn_conjugation_certificates = List.tabulate (12, fn j =>
  let val k = numSyntax.term_of_int j in
    prove (``bn254_fp12.prod.exp (bn254_fp12.sum.inv bn254_fp12_w) ^k =
      poly_chop (GF bn254_p)
        (GENLIST (\i. if i = ^k then (if EVEN ^k then 1 else bn254_p-1)
           else 0) 12)``,
      REWRITE_TAC[fp12_bn_neg_w] >>
      REWRITE_TAC[pairingDegree12FieldsTheory.bn254_fp12_def,
                  bn254Degree12CertificateTheory.bn254_fp12_poly_def,
                  bn254_p_def] >>
      CONV_TAC (LAND_CONV (RATOR_CONV (RAND_CONV EVAL))) >>
      CONV_TAC (RAND_CONV EVAL) >> CONV_TAC frobenius_bn_quotient)
  end);

Theorem fp12_bn_conjugation_basis:
  !j:num. j < 12 ==>
    bn254_fp12.prod.exp (bn254_fp12.sum.inv bn254_fp12_w) j =
    poly_chop (GF bn254_p)
      (GENLIST (\i. if i = j then (if EVEN j then 1 else bn254_p-1) else 0) 12)
Proof
  rpt strip_tac >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/
   j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/ j = 10 \/ j = 11` by decide_tac >>
  pop_assum strip_assume_tac >>
  ASM_REWRITE_TAC frobenius_bn_conjugation_certificates
QED

Theorem fp12_rep_bn254_conjugation_basis:
  !j:num. j < 12 ==>
    fp12_rep bn254_p (bn254_conjugation_basis j)
      (bn254_fp12.prod.exp (bn254_fp12.sum.inv bn254_fp12_w) j)
Proof
  rpt strip_tac >>
  `1 < bn254_p /\ 0 < bn254_p /\ bn254_p-1 < bn254_p` by simp[bn254_p_def] >>
  `Weak (GF bn254_p)
    (GENLIST (\i. if i = j then (if EVEN j then 1 else bn254_p-1) else 0) 12)` by
    (REWRITE_TAC[weak_def_alt, EVERY_GENLIST, GF_eval] >> BETA_TAC >>
     qx_gen_tac `i` >> strip_tac >> Cases_on `i = j`
     >- (Cases_on `EVEN j` >> ASM_SIMP_TAC std_ss []) >>
     ASM_SIMP_TAC std_ss []) >>
  `fp12_rep bn254_p
    (bls12381$list_to_poly12
      (GENLIST (\i. if i = j then (if EVEN j then 1 else bn254_p-1) else 0) 12))
    (poly_chop (GF bn254_p)
      (GENLIST (\i. if i = j then (if EVEN j then 1 else bn254_p-1) else 0) 12))` by
    (match_mp_tac extension_bounded_decode_rep >>
     ASM_SIMP_TAC std_ss [LENGTH_GENLIST]) >>
  REWRITE_TAC[bn254_conjugation_basis_def] >>
  metis_tac[fp12_bn_conjugation_basis]
QED

Theorem fp12_bn_constant_frobenius_sixth:
  !c. c < bn254_p ==>
    bn254_fp12.prod.exp (poly_chop (GF bn254_p) [c]) (bn254_p ** 6) =
    poly_chop (GF bn254_p) [c]
Proof
  metis_tac[fp12_bn_numeral, bn254_base_frobenius_sixth]
QED

Theorem fp12_bn_map_constants_sixth:
  !xs. EVERY (\c. c < bn254_p) xs ==>
    MAP (\x. bn254_fp12.prod.exp x (bn254_p ** 6))
      (MAP (\c. poly_chop (GF bn254_p) [c]) xs) =
    MAP (\c. poly_chop (GF bn254_p) [c]) xs
Proof
  Induct_on `xs` >- REWRITE_TAC[MAP] >> rpt strip_tac >>
  FULL_SIMP_TAC std_ss [EVERY_DEF, MAP, fp12_bn_constant_frobenius_sixth]
QED

Theorem fp12_bn_horner:
  !t. EVERY (\c. c < bn254_p) (fp12_coeffs t) ==>
    poly_eval bn254_fp12
      (MAP (\c. poly_chop (GF bn254_p) [c]) (fp12_coeffs t)) bn254_fp12_w =
    fp12_of_tuple bn254_p t
Proof
  rpt strip_tac >>
  `1 < bn254_p` by simp[bn254_p_def] >>
  REWRITE_TAC[pairingDegree12FieldsTheory.bn254_fp12_def, bn254_fp12_w_def] >>
  match_mp_tac extension_fp12_horner >>
  ASM_SIMP_TAC std_ss
    [bn254Degree12CertificateTheory.bn254_fp12_poly_monic,
     bn254Degree12CertificateTheory.bn254_fp12_poly_degree]
QED

Theorem fp12_bn_frobenius_sixth_eval:
  !t. EVERY (\c. c < bn254_p) (fp12_coeffs t) ==>
    bn254_fp12.prod.exp (fp12_of_tuple bn254_p t) (bn254_p ** 6) =
    poly_eval bn254_fp12
      (MAP (\c. poly_chop (GF bn254_p) [c]) (fp12_coeffs t))
      (bn254_fp12.sum.inv bn254_fp12_w)
Proof
  rpt strip_tac >>
  `1 < bn254_p` by simp[bn254_p_def] >>
  `Ring bn254_fp12` by
    metis_tac[FiniteField_def, field_is_ring, bn254_fp12_finite_field] >>
  `RingHomo (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
    bn254_fp12 bn254_fp12` by
    (mp_tac (Q.ISPECL [`bn254_fp12`, `6n`] frobenius_power_homo) >>
     ASM_SIMP_TAC std_ss [bn254_fp12_char, bn254_p_prime]) >>
  `Weak bn254_fp12
    (MAP (\c. poly_chop (GF bn254_p) [c]) (fp12_coeffs t))` by
    (REWRITE_TAC[pairingDegree12FieldsTheory.bn254_fp12_def] >>
     match_mp_tac extension_constant_list_weak >>
     ASM_SIMP_TAC std_ss
       [bn254Degree12CertificateTheory.bn254_fp12_poly_monic,
        bn254Degree12CertificateTheory.bn254_fp12_poly_degree]) >>
  mp_tac (Q.ISPECL
    [`bn254_fp12`, `bn254_fp12`,
     `\z. bn254_fp12.prod.exp z (bn254_p ** 6)`,
     `MAP (\c. poly_chop (GF bn254_p) [c]) (fp12_coeffs t)`, `bn254_fp12_w`]
    extension_weak_eval_homo) >>
  ASM_SIMP_TAC std_ss
    [fp12_bn_horner, fp12_bn_map_constants_sixth,
     bn254_fp12_w_frobenius_sixth, bn254_fp12_w_member]
QED

Theorem frobenius_bn_modulus_eq[local]:
  bn254$bn254p = bn254_p
Proof
  REWRITE_TAC[bn254Theory.bn254p_def, bn254_p_def]
QED

Theorem frobenius_bn_scalar_one[local]:
  !c. c < bn254_p ==> bn254$fmul c 1 = c
Proof
  rpt strip_tac >>
  ASM_SIMP_TAC std_ss
    [bn254Theory.fmul_def, frobenius_bn_modulus_eq, MULT_CLAUSES, LESS_MOD]
QED

Theorem frobenius_bn_scalar_neg_one[local]:
  !c. c < bn254_p ==> bn254$fmul c (bn254_p-1) = bn254$fneg c
Proof
  rpt strip_tac >>
  `0 < bn254_p /\ 1 < bn254_p /\ bn254_p-1 < bn254_p` by simp[bn254_p_def] >>
  `Field (GF bn254_p)` by metis_tac[GF_field, bn254_p_prime] >>
  `c IN (GF bn254_p).carrier` by ASM_SIMP_TAC std_ss [GF_eval] >>
  `(GF bn254_p).sum.inv 1 = bn254_p-1` by
    metis_tac[crypto_field_neg_reduce, LESS_MOD] >>
  `(GF bn254_p).prod.op c ((GF bn254_p).sum.inv (GF bn254_p).prod.id) =
   (GF bn254_p).sum.inv c` by
    metis_tac[field_mult_rneg, field_mult_rone, field_one_element] >>
  `bn254$fneg c = (GF bn254_p).sum.inv c` by
    (ASM_REWRITE_TAC[bn254Theory.fneg_def, frobenius_bn_modulus_eq] >>
     match_mp_tac crypto_field_neg >> ASM_REWRITE_TAC[]) >>
  qpat_x_assum `(GF bn254_p).prod.op c _ = _` mp_tac >>
  ASM_SIMP_TAC std_ss [bn254Theory.fmul_def, frobenius_bn_modulus_eq, GF_eval]
QED

val frobenius_bn_negative_coefficient = GSYM (EVAL ``bn254_p-1``);
val frobenius_bn_conjugation_tuples = List.tabulate (12, fn j =>
  let val k = numSyntax.term_of_int j in
    REWRITE_RULE [frobenius_bn_negative_coefficient]
      ((REWRITE_CONV [bn254_conjugation_basis_def] THENC EVAL)
        ``bn254_conjugation_basis ^k``)
  end);

Theorem fp12_bn_conjugation_sum:
  !t. EVERY (\c. c < bn254_p) (fp12_coeffs t) ==>
    bn254$poly12_conj t =
    FOLDL (\acc j. bn254$poly12_add acc
      (bn254$poly12_scale (EL j (fp12_coeffs t)) (bn254_conjugation_basis j)))
      bn254$poly12_zero [0;1;2;3;4;5;6;7;8;9;10;11]
Proof
  gen_tac >> strip_tac >> PairCases_on `t` >>
  FULL_SIMP_TAC std_ss [fp12_coeffs_def, EVERY_DEF] >>
  REWRITE_TAC[FOLDL] >> BETA_TAC >>
  CONV_TAC (DEPTH_CONV listLib.EL_CONV) >>
  REWRITE_TAC
    (frobenius_bn_conjugation_tuples @
      [bn254Theory.poly12_conj_def, bn254Theory.poly12_add_def,
       bn254Theory.poly12_scale_def, bn254Theory.poly12_zero_def,
       frobenius_bn_scalar_zero, frobenius_bn_scalar_add_zero]) >>
  ASM_SIMP_TAC std_ss [frobenius_bn_scalar_one, frobenius_bn_scalar_neg_one]
QED

Theorem fp12_rep_bn254_conj:
  !t x. fp12_rep bn254_p t x ==>
    fp12_rep bn254_p (bn254$poly12_conj t)
      (bn254_fp12.prod.exp x (bn254_p ** 6))
Proof
  rpt strip_tac >>
  `EVERY (\c. c < bn254_p) (fp12_coeffs t)` by metis_tac[fp12_rep_def] >>
  `x = fp12_of_tuple bn254_p t` by metis_tac[fp12_rep_def] >>
  `!i. i < 12 ==> EL i (fp12_coeffs t) < bn254_p` by
    (qpat_x_assum `EVERY _ _`
       (mp_tac o REWRITE_RULE [EVERY_EL, fp12_coeffs_length]) >>
     SIMP_TAC std_ss []) >>
  `!i. MEM i [0;1;2;3;4;5;6;7;8;9;10;11] ==>
    EL i (fp12_coeffs t) < bn254_p /\
    fp12_rep bn254_p (bn254_conjugation_basis i)
      (bn254_fp12.prod.exp (bn254_fp12.sum.inv bn254_fp12_w) i)` by
    (REWRITE_TAC[frobenius_twelve_indices] >>
     gen_tac >> strip_tac >> conj_tac >- metis_tac[] >>
     metis_tac[fp12_rep_bn254_conjugation_basis]) >>
  `Field bn254_fp12` by metis_tac[FiniteField_def, bn254_fp12_finite_field] >>
  `bn254_fp12.sum.inv bn254_fp12_w IN bn254_fp12.carrier` by
    metis_tac[field_neg_element, bn254_fp12_w_member] >>
  `bn254_fp12.prod.exp x (bn254_p ** 6) =
    FOLDL (\acc i. bn254_fp12.sum.op acc
      (bn254_fp12.prod.op
        (bn254_fp12.sum.exp bn254_fp12.prod.id (EL i (fp12_coeffs t)))
        (bn254_fp12.prod.exp (bn254_fp12.sum.inv bn254_fp12_w) i)))
      bn254_fp12.sum.id [0;1;2;3;4;5;6;7;8;9;10;11]` by
    metis_tac[fp12_bn_frobenius_sixth_eval, fp12_bn_eval_scales] >>
  mp_tac (Q.ISPECL
    [`[0n;1;2;3;4;5;6;7;8;9;10;11]`, `bn254$poly12_zero`, `bn254_fp12.sum.id`]
    (Q.INST
      [`c` |-> `\i. EL i (fp12_coeffs t)`, `b` |-> `bn254_conjugation_basis`,
       `v` |-> `\i. bn254_fp12.prod.exp (bn254_fp12.sum.inv bn254_fp12_w) i`]
      fp12_rep_bn254_sum_scales)) >>
  ASM_SIMP_TAC std_ss [fp12_rep_bn254_zero, fp12_bn_conjugation_sum]
QED

Theorem fp12_rep_bn254_conj_point:
  !tx ty x y.
    fp12_rep bn254_p tx x /\ fp12_rep bn254_p ty y ==>
    sw_map_point (fp12_of_tuple bn254_p)
      (ECAffine (bn254$poly12_conj tx) (bn254$poly12_conj ty)) =
    sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) (ECAffine x y)
Proof
  rpt strip_tac >>
  `fp12_rep bn254_p (bn254$poly12_conj tx)
      (bn254_fp12.prod.exp x (bn254_p ** 6)) /\
   fp12_rep bn254_p (bn254$poly12_conj ty)
      (bn254_fp12.prod.exp y (bn254_p ** 6))` by
    metis_tac[fp12_rep_bn254_conj] >>
  REWRITE_TAC[ellipticMorphismsTheory.sw_map_point_def] >> BETA_TAC >>
  metis_tac[fp12_rep_def]
QED
