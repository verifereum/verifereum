(* Parameter, field and homogeneous-representation bridges for secp256k1.
   k1_generator_order identifies the generator order; k1_rep_unique and
   k1_reps_equivalent identify mathematical points independently of scale.
   k1_point_bytes_correct encodes a represented finite point as two padded
   32-byte coordinates. k1_fneg_canonical_iff records that raw negation is
   canonical only for nonzero canonical inputs; k1_fneg_reduce handles zero. *)

Theory secp256k1Correctness
Ancestors
  secp256k1 secp256k1FieldCorrectness cryptoField cryptoBytes
  secp256k1Instance secp256k1Endomorphism namedPrimes namedPrimeFields
  field fieldInstances shortWeierstrass shortWeierstrassGroup
  shortWeierstrassProjective cofactorOneInstances group

(* Resolve names also exported by the BN254 ancestors of cryptoBytes. *)
open secp256k1Theory;
Overload fadd = ``secp256k1$fadd``
Overload fmul = ``secp256k1$fmul``
Overload fsub = ``secp256k1$fsub``
Overload nmul = ``secp256k1$nmul``
Overload nsub = ``secp256k1$nsub``
Overload base = ``secp256k1$base``
Overload zero = ``secp256k1$zero``

(* Strict ordinary homogeneous coordinates, not Jacobian coordinates. *)
Definition k1_rep_def:
  k1_rep p P <=>
    sw_projective_rep secp256k1_base_field secp256k1_a secp256k1_b p P
End

Theorem k1_parameters:
  secp256k1P = secp256k1_p /\ secp256k1N = secp256k1_n /\
  secp256k1b = secp256k1_b /\
  ECAffine secp256k1Gx secp256k1Gy = secp256k1_generator
Proof
  simp[secp256k1P_def, secp256k1N_def, secp256k1b_def,
       secp256k1Gx_def, secp256k1Gy_def, secp256k1_p_def,
       secp256k1_n_def, secp256k1_b_def, secp256k1_generator_def]
QED

Theorem k1_moduli_positive:
  1 < secp256k1P /\ 1 < secp256k1N
Proof
  EVAL_TAC
QED

Theorem k1_moduli_prime:
  prime secp256k1P /\ prime secp256k1N
Proof
  simp[k1_parameters, secp256k1_p_prime, secp256k1_n_prime]
QED

Theorem k1_curve:
  ShortWeierstrassCurve secp256k1_base_field secp256k1_a secp256k1b
Proof
  simp[k1_parameters, secp256k1_curve]
QED

Theorem k1_group:
  AbelianGroup secp256k1_group /\ Group secp256k1_group
Proof
  metis_tac[secp256k1_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem k1_group_id:
  secp256k1_group.id = ECInfinity
Proof
  simp[secp256k1_group_def, sw_group_id]
QED

Theorem k1_generator_order:
  order secp256k1_group (ECAffine secp256k1Gx secp256k1Gy) = secp256k1N
Proof
  simp[k1_parameters, secp256k1_generator_order]
QED

Theorem k1_field_carrier:
  x IN secp256k1_base_field.carrier <=> x < secp256k1P
Proof
  simp[secp256k1_base_field_def, GF_eval, k1_parameters]
QED

Theorem k1_scalar_carrier:
  x IN secp256k1_scalar_field.carrier <=> x < secp256k1N
Proof
  simp[secp256k1_scalar_field_def, GF_eval, k1_parameters]
QED

Theorem k1_field_identities:
  secp256k1_base_field.sum.id = 0 /\ secp256k1_base_field.prod.id = 1
Proof
  simp[secp256k1_base_field_def, GF_eval]
QED

Theorem k1_fadd_field:
  fadd x y = secp256k1_base_field.sum.op x y
Proof
  simp[fadd_def, secp256k1_base_field_def, GF_eval, k1_parameters]
QED

Theorem k1_fmul_field:
  fmul x y = secp256k1_base_field.prod.op x y
Proof
  simp[fmul_def, secp256k1_base_field_def, GF_eval, k1_parameters]
QED

Theorem k1_fsub_field:
  x < secp256k1P /\ y < secp256k1P ==>
  fsub x y =
    secp256k1_base_field.sum.op x (secp256k1_base_field.sum.inv y)
Proof
  strip_tac >>
  PURE_REWRITE_TAC [fsub_def, secp256k1_base_field_def,
       GSYM (CONJUNCT1 k1_parameters)] >>
  irule crypto_field_sub >>
  metis_tac[k1_moduli_positive, arithmeticTheory.LESS_TRANS,
            DECIDE ``0 < 1:num``]
QED

Theorem k1_nmul_field:
  nmul x y = secp256k1_scalar_field.prod.op x y
Proof
  simp[nmul_def, secp256k1_scalar_field_def, GF_eval, k1_parameters]
QED

Theorem k1_nsub_field:
  x < secp256k1N /\ y < secp256k1N ==>
  nsub x y =
    secp256k1_scalar_field.sum.op x (secp256k1_scalar_field.sum.inv y)
Proof
  strip_tac >>
  PURE_REWRITE_TAC [nsub_def, secp256k1_scalar_field_def,
       GSYM (CONJUNCT1 (CONJUNCT2 k1_parameters))] >>
  irule crypto_field_sub >>
  metis_tac[k1_moduli_positive, arithmeticTheory.LESS_TRANS,
            DECIDE ``0 < 1:num``]
QED

Theorem k1_fadd_canonical:
  fadd x y < secp256k1P
Proof
  rw[fadd_def] >>
  irule arithmeticTheory.MOD_LESS >>
  metis_tac[k1_moduli_positive, arithmeticTheory.LESS_TRANS,
            DECIDE ``0 < 1:num``]
QED

Theorem k1_fmul_canonical:
  fmul x y < secp256k1P
Proof
  rw[fmul_def] >>
  irule arithmeticTheory.MOD_LESS >>
  metis_tac[k1_moduli_positive, arithmeticTheory.LESS_TRANS,
            DECIDE ``0 < 1:num``]
QED

Theorem k1_fsub_canonical:
  x < secp256k1P /\ y < secp256k1P ==>
  fsub x y < secp256k1P
Proof
  strip_tac >>
  rw[k1_fsub_field, GSYM k1_field_carrier] >>
  metis_tac[secp256k1_base_field_field, field_add_element,
            field_neg_element, k1_field_carrier]
QED

Theorem k1_nmul_canonical:
  nmul x y < secp256k1N
Proof
  rw[nmul_def] >>
  irule arithmeticTheory.MOD_LESS >>
  metis_tac[k1_moduli_positive, arithmeticTheory.LESS_TRANS,
            DECIDE ``0 < 1:num``]
QED

Theorem k1_base_projective:
  base = sw_point_to_projective secp256k1_base_field secp256k1_generator
Proof
  simp[base_def, secp256k1_generator_def, secp256k1Gx_def,
       secp256k1Gy_def, sw_point_to_projective_def, k1_field_identities]
QED

Theorem k1_zero_projective:
  zero = sw_point_to_projective secp256k1_base_field ECInfinity
Proof
  simp[zero_def, sw_point_to_projective_def, k1_field_identities]
QED

Theorem k1_rep_base:
  k1_rep base secp256k1_generator
Proof
  simp[k1_rep_def, k1_base_projective] >>
  metis_tac[sw_point_to_projective_rep, secp256k1_base_field_field,
            secp256k1_generator_member]
QED

Theorem k1_rep_zero:
  k1_rep zero ECInfinity
Proof
  simp[k1_rep_def, k1_zero_projective] >>
  metis_tac[sw_point_to_projective_rep, secp256k1_base_field_field,
            sw_points_member, sw_on_curve_ECInfinity]
QED

Theorem k1_rep_infinity:
  k1_rep (x,y,z) ECInfinity <=>
  x = 0 /\ z = 0 /\ y < secp256k1P /\ y <> 0
Proof
  simp[k1_rep_def, sw_projective_rep_infinity,
       secp256k1_base_field_field, k1_field_identities, k1_field_carrier]
QED

Theorem k1_rep_member:
  k1_rep p P ==> P IN secp256k1_group.carrier
Proof
  PURE_REWRITE_TAC [k1_rep_def, secp256k1_group_def, sw_group_carrier] >>
  metis_tac[sw_projective_rep_member]
QED

Theorem k1_rep_unique:
  k1_rep p P /\ k1_rep p Q ==> P = Q
Proof
  metis_tac[k1_rep_def, sw_projective_rep_unique]
QED

Theorem k1_rep_scale:
  k1_rep p P /\ k < secp256k1P /\ k <> 0 ==>
  k1_rep (sw_projective_scale secp256k1_base_field k p) P
Proof
  simp[k1_rep_def, GSYM k1_field_carrier] >>
  metis_tac[sw_projective_rep_scale, secp256k1_base_field_field,
            k1_field_identities]
QED

Theorem k1_affine_rep:
  ECAffine x y IN secp256k1_group.carrier ==>
  k1_rep (x,y,1) (ECAffine x y)
Proof
  strip_tac >>
  `ECAffine x y IN sw_points secp256k1_base_field secp256k1_a secp256k1_b`
    by fs[secp256k1_group_def, sw_group_carrier] >>
  `sw_point_to_projective secp256k1_base_field (ECAffine x y) = (x,y,1)`
    by simp[sw_point_to_projective_def, k1_field_identities] >>
  metis_tac[k1_rep_def, sw_point_to_projective_rep,
            secp256k1_base_field_field]
QED

Theorem k1_reps_equivalent:
  k1_rep p P /\ k1_rep q Q ==>
  (sw_projective_equiv secp256k1_base_field p q <=> P = Q)
Proof
  simp[k1_rep_def] >>
  metis_tac[sw_projective_reps_equiv, secp256k1_base_field_field]
QED

Theorem k1_rep_canonical:
  k1_rep (x,y,z) P ==>
  x < secp256k1P /\ y < secp256k1P /\ z < secp256k1P
Proof
  simp[k1_rep_def, sw_projective_rep_def,
       sw_projective_valid_def, k1_field_carrier]
QED

Theorem k1_rep_affine:
  k1_rep (x,y,z) (ECAffine u v) <=>
  x < secp256k1P /\ y < secp256k1P /\ z < secp256k1P /\ z <> 0 /\
  ECAffine u v IN secp256k1_group.carrier /\
  u = secp256k1_base_field.prod.op x
    ((Invertibles secp256k1_base_field.prod).inv z) /\
  v = secp256k1_base_field.prod.op y
    ((Invertibles secp256k1_base_field.prod).inv z)
Proof
  simp_tac std_ss
    [k1_rep_def, sw_projective_rep_affine, k1_field_carrier,
     secp256k1_group_def, sw_group_carrier, sw_points_member] >>
  simp[secp256k1_base_field_def, GF_eval]
QED

Theorem k1_affine_ordinate_nonzero:
  ECAffine x y IN secp256k1_group.carrier ==> y <> 0
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `Group secp256k1_group` by
    metis_tac[secp256k1_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def] >>
  `secp256k1_group.exp (ECAffine x 0) 2 =
   secp256k1_group.op (ECAffine x 0) (ECAffine x 0)` by
    metis_tac[group_exp_add, group_exp_1, DECIDE ``2 = 1 + 1:num``] >>
  `secp256k1_base_field.sum.inv 0 = 0` by
    metis_tac[field_neg_zero, secp256k1_base_field_field,
              k1_field_identities] >>
  `secp256k1_group.exp (ECAffine x 0) 2 = ECInfinity` by
   (asm_simp_tac std_ss [] >>
    simp[secp256k1_group_def, sw_group_def, sw_add_def]) >>
  metis_tac[secp256k1_no_two_torsion, secp256k1_group_def,
            sw_group_carrier, sw_point_distinct]
QED

(* This is a consequence of full-curve membership, not a new exclusion
   of caller-reachable points.  It includes strict infinity triples. *)
Theorem k1_rep_ordinate_nonzero:
  k1_rep (x,y,z) P ==> y <> 0
Proof
  Cases_on `P` >- simp[k1_rep_infinity] >>
  rename1 `k1_rep (x,y,z) (ECAffine u v)` >>
  strip_tac >> CCONTR_TAC >> fs[k1_rep_affine] >>
  `v = 0` by fs[GSYM k1_fmul_field, secp256k1Theory.fmul_def] >>
  metis_tac[k1_affine_ordinate_nonzero]
QED

Theorem k1_fneg_zero:
  secp256k1$fneg 0 = secp256k1P
Proof
  simp[secp256k1Theory.fneg_def]
QED

Theorem k1_fneg_field:
  0 < x /\ x < secp256k1P ==>
  secp256k1$fneg x = secp256k1_base_field.sum.inv x /\
  secp256k1$fneg x < secp256k1P /\ secp256k1$fneg x <> 0
Proof
  strip_tac >>
  `0 < secp256k1P` by simp[secp256k1P_def] >>
  `secp256k1P - x < secp256k1P /\ secp256k1P - x <> 0`
    by decide_tac >>
  simp[secp256k1Theory.fneg_def, secp256k1_base_field_def,
       GSYM (CONJUNCT1 k1_parameters), GF_sum_inv, add_mod_inv,
       arithmeticTheory.LESS_MOD]
QED

Theorem k1_projective_neg_decode[local]:
  x < secp256k1P /\ 0 < y /\ y < secp256k1P /\
  z < secp256k1P ==>
  sw_projective_to_point secp256k1_base_field
    (x,secp256k1$fneg y,z) =
  sw_neg secp256k1_base_field
    (sw_projective_to_point secp256k1_base_field (x,y,z))
Proof
  strip_tac >>
  Cases_on `z = 0`
  >- simp[sw_projective_to_point_def, k1_field_identities] >>
  `(Invertibles secp256k1_base_field.prod).inv z IN
     secp256k1_base_field.carrier` by
    metis_tac[field_inv_element, field_nonzero_eq,
              secp256k1_base_field_field, k1_field_carrier,
              k1_field_identities] >>
  simp[sw_projective_to_point_def, k1_field_identities,
       k1_fneg_field, sw_neg_def] >>
  metis_tac[field_mult_lneg, secp256k1_base_field_field, k1_field_carrier]
QED

Theorem k1_rep_neg:
  k1_rep p P ==>
  k1_rep (secp256k1$neg p) (sw_neg secp256k1_base_field P)
Proof
  PairCases_on `p` >> strip_tac >>
  `p0 < secp256k1P /\ p1 < secp256k1P /\ p2 < secp256k1P`
    by metis_tac[k1_rep_canonical] >>
  `p1 <> 0` by metis_tac[k1_rep_ordinate_nonzero] >>
  `0 < p1` by decide_tac >>
  `sw_projective_to_point secp256k1_base_field
     (p0,secp256k1$fneg p1,p2) = sw_neg secp256k1_base_field P` by
    metis_tac[k1_projective_neg_decode, k1_rep_def,
              sw_projective_rep_def] >>
  `sw_on_curve secp256k1_base_field secp256k1_a secp256k1_b
     (sw_neg secp256k1_base_field P)` by
    metis_tac[sw_neg_on_curve, secp256k1_curve, k1_rep_def,
              sw_projective_rep_def] >>
  fs[k1_rep_def, secp256k1Theory.neg_def, sw_projective_rep_def,
     sw_projective_valid_def, k1_field_carrier, k1_field_identities] >>
  metis_tac[k1_fneg_field]
QED

Theorem k1_neg_group:
  k1_rep p P ==>
  k1_rep (secp256k1$neg p) (secp256k1_group.inv P)
Proof
  strip_tac >>
  `secp256k1_group.inv P = sw_neg secp256k1_base_field P` by
    metis_tac[sw_group_inv, secp256k1_curve, secp256k1_group_def,
              sw_group_carrier, k1_rep_member] >>
  metis_tac[k1_rep_neg]
QED

Theorem k1_point_bytes_nonzero:
  x < secp256k1P /\ y < secp256k1P /\
  0 < z /\ z < secp256k1P ==>
  pointToUncompressedBytes (x,y,z) =
    PAD_LEFT 0w 32 (num_to_be_bytes
      (secp256k1_base_field.prod.op x
        ((Invertibles secp256k1_base_field.prod).inv z))) ++
    PAD_LEFT 0w 32 (num_to_be_bytes
      (secp256k1_base_field.prod.op y
        ((Invertibles secp256k1_base_field.prod).inv z)))
Proof
  strip_tac >>
  Cases_on `z = 1`
  >- (simp[pointToUncompressedBytes_def, LET_THM] >>
      metis_tac[field_inv_one, field_mult_rone,
                secp256k1_base_field_field,
                k1_field_identities, k1_field_carrier]) >>
  simp[pointToUncompressedBytes_def, LET_THM,
       k1_finv_correct, k1_fmul_field]
QED

(* The public encoding has no 0x04 format-prefix byte. *)
Theorem k1_point_bytes_correct:
  k1_rep p (ECAffine x y) ==>
  pointToUncompressedBytes p =
    PAD_LEFT 0w 32 (num_to_be_bytes x) ++
    PAD_LEFT 0w 32 (num_to_be_bytes y)
Proof
  PairCases_on `p` >>
  simp_tac std_ss [k1_rep_affine] >> strip_tac >>
  `0 < p2` by decide_tac >>
  simp[k1_point_bytes_nonzero]
QED

Theorem k1_point_bytes_equivalent:
  k1_rep p (ECAffine x y) /\ k1_rep q (ECAffine x y) ==>
  pointToUncompressedBytes p = pointToUncompressedBytes q
Proof
  metis_tac[k1_point_bytes_correct]
QED

Theorem k1_point_bytes_coordinates:
  k1_rep p (ECAffine x y) ==>
  LENGTH (pointToUncompressedBytes p) = 64 /\
  num_of_be_bytes (TAKE 32 (pointToUncompressedBytes p)) = x /\
  num_of_be_bytes (DROP 32 (pointToUncompressedBytes p)) = y
Proof
  strip_tac >> imp_res_tac k1_point_bytes_correct >>
  `x < secp256k1P /\ y < secp256k1P` by
    (imp_res_tac k1_rep_member >>
     fs[secp256k1_group_def, sw_group_carrier, sw_points_member,
        sw_on_curve_def, k1_field_carrier]) >>
  `secp256k1P < 256 ** 32` by EVAL_TAC >>
  `x < 256 ** 32 /\ y < 256 ** 32` by decide_tac >>
  simp[padded_be_bytes_length,
       rich_listTheory.TAKE_APPEND, listTheory.DROP_APPEND,
       listTheory.TAKE_LENGTH_TOO_LONG, listTheory.DROP_LENGTH_TOO_LONG]
QED

Theorem k1_point_bytes_infinity:
  k1_rep p ECInfinity ==>
  pointToUncompressedBytes p =
    PAD_LEFT 0w 32 (num_to_be_bytes 0) ++
    PAD_LEFT 0w 32 (num_to_be_bytes 0)
Proof
  PairCases_on `p` >>
  simp[k1_rep_infinity, pointToUncompressedBytes_def, LET_THM,
       k1_finv_zero, secp256k1Theory.fmul_def]
QED

Theorem k1_endomorphism_parameters:
  endobeta = secp256k1_beta /\
  (endoa1 + secp256k1N -
    (endonegb1 * secp256k1_lambda) MOD secp256k1N) MOD secp256k1N = 0 /\
  (endoa2 + endob2 * secp256k1_lambda) MOD secp256k1N = 0 /\
  endoa1 * endob2 + endoa2 * endonegb1 = secp256k1N
Proof
  simp[endobeta_def, secp256k1_beta_def, endoa1_def, endoa2_def,
       endob2_def, endonegb1_def, secp256k1_lambda_def, secp256k1N_def] >>
  EVAL_TAC
QED

Theorem k1_fneg_reduce:
  x < secp256k1P ==>
  secp256k1$fneg x MOD secp256k1P =
    secp256k1_base_field.sum.inv x
Proof
  strip_tac >>
  simp[secp256k1Theory.fneg_def, secp256k1_base_field_def,
       GSYM (CONJUNCT1 k1_parameters), crypto_field_neg_reduce,
       secp256k1P_def]
QED

Theorem k1_fneg_canonical_iff:
  x < secp256k1P ==>
  (secp256k1$fneg x < secp256k1P <=> x <> 0)
Proof
  simp[secp256k1Theory.fneg_def] >> decide_tac
QED
