(* Connect executable P-256 parameters and homogeneous points to p256_group.
   r1_generator_order fixes the generator order; r1_public_key_valid equates
   canonical on-curve affine inputs with group membership.
   r1_to_affine_correct and r1_to_affine_normalize preserve represented
   points, including infinity handling. r1_verify_input_conditions proves
   that acceptance entails nonzero in-range r,s and a valid affine key;
   the full ECDSA equivalence is in secp256r1GroupCorrectness. *)

Theory secp256r1Correctness
Ancestors
  secp256r1 secp256r1FieldCorrectness cryptoField p256Instance
  namedPrimes namedPrimeFields
  field fieldInstances shortWeierstrass shortWeierstrassGroup
  shortWeierstrassProjective

(* Ordinary homogeneous coordinates: affine coordinates are X/Z,Y/Z,
   not X/Z^2,Y/Z^3.  This relation retains the upstream nonzero-triple
   and infinity guards; the total projective decoder alone is not a
   representation invariant. *)
Definition r1_rep_def:
  r1_rep p P <=>
    sw_projective_rep p256_base_field p256_a p256_b p P
End

Theorem r1_parameters:
  secp256r1P = p256_p /\ secp256r1N = p256_n /\
  secp256r1a = p256_a /\
  secp256r1b = p256_b /\
  ECAffine secp256r1Gx secp256r1Gy = p256_generator
Proof
  rw[secp256r1P_def, secp256r1N_def, secp256r1a_def,
     secp256r1b_def, secp256r1Gx_def, secp256r1Gy_def,
     p256_p_def, p256_n_def, p256_a_def, p256_b_def,
     p256_generator_def] >> EVAL_TAC
QED

Theorem r1_a_minus_three:
  secp256r1a = secp256r1P - 3
Proof
  simp[r1_parameters, p256_a_def]
QED

Theorem r1_moduli_positive:
  1 < secp256r1P /\ 1 < secp256r1N
Proof
  EVAL_TAC
QED

Theorem r1_moduli_prime:
  prime secp256r1P /\ prime secp256r1N
Proof
  simp[r1_parameters, p256_p_prime, p256_n_prime]
QED

Theorem r1_curve:
  ShortWeierstrassCurve p256_base_field secp256r1a secp256r1b
Proof
  simp[r1_parameters, p256_curve]
QED

Theorem r1_generator_order:
  order p256_group (ECAffine secp256r1Gx secp256r1Gy) = secp256r1N
Proof
  simp[r1_parameters, p256_generator_order]
QED

Theorem r1_field_carrier:
  x IN p256_base_field.carrier <=> x < secp256r1P
Proof
  simp[p256_base_field_def, GF_eval, r1_parameters]
QED

Theorem r1_scalar_carrier:
  x IN p256_scalar_field.carrier <=> x < secp256r1N
Proof
  simp[p256_scalar_field_def, GF_eval, r1_parameters]
QED

Theorem r1_field_identities:
  p256_base_field.sum.id = 0 /\ p256_base_field.prod.id = 1
Proof
  simp[p256_base_field_def, GF_eval]
QED

(* Add/multiply agree even as total operations on naturals.  In contrast,
   the conditional subtraction and negation require canonical operands. *)
Theorem r1_fadd_field:
  r1_fadd x y = p256_base_field.sum.op x y
Proof
  simp[r1_fadd_def, p256_base_field_def, GF_eval, r1_parameters]
QED

Theorem r1_fmul_field:
  r1_fmul x y = p256_base_field.prod.op x y
Proof
  simp[r1_fmul_def, p256_base_field_def, GF_eval, r1_parameters]
QED

Theorem r1_fsub_field:
  x < secp256r1P /\ y < secp256r1P ==>
  r1_fsub x y =
    p256_base_field.sum.op x (p256_base_field.sum.inv y)
Proof
  strip_tac >>
  PURE_REWRITE_TAC [r1_fsub_def, p256_base_field_def,
       GSYM (CONJUNCT1 r1_parameters)] >>
  irule crypto_field_sub >>
  metis_tac[r1_moduli_positive, arithmeticTheory.LESS_TRANS,
            DECIDE ``0 < 1:num``]
QED

Theorem r1_fneg_field:
  x < secp256r1P ==>
  r1_fneg x = p256_base_field.sum.inv x
Proof
  strip_tac >>
  PURE_REWRITE_TAC [r1_fneg_def, p256_base_field_def,
       GSYM (CONJUNCT1 r1_parameters)] >>
  irule crypto_field_neg >>
  metis_tac[r1_moduli_positive, arithmeticTheory.LESS_TRANS,
            DECIDE ``0 < 1:num``]
QED

Theorem r1_nmul_field:
  r1_nmul x y = p256_scalar_field.prod.op x y
Proof
  simp[r1_nmul_def, p256_scalar_field_def, GF_eval, r1_parameters]
QED

Theorem r1_nsub_field:
  x < secp256r1N /\ y < secp256r1N ==>
  r1_nsub x y =
    p256_scalar_field.sum.op x (p256_scalar_field.sum.inv y)
Proof
  strip_tac >>
  PURE_REWRITE_TAC [r1_nsub_def, p256_scalar_field_def,
       GSYM (CONJUNCT1 (CONJUNCT2 r1_parameters))] >>
  irule crypto_field_sub >>
  metis_tac[r1_moduli_positive, arithmeticTheory.LESS_TRANS,
            DECIDE ``0 < 1:num``]
QED

Theorem r1_fadd_canonical:
  r1_fadd x y < secp256r1P
Proof
  rw[r1_fadd_def] >>
  irule arithmeticTheory.MOD_LESS >>
  metis_tac[r1_moduli_positive, arithmeticTheory.LESS_TRANS,
            DECIDE ``0 < 1:num``]
QED

Theorem r1_fmul_canonical:
  r1_fmul x y < secp256r1P
Proof
  rw[r1_fmul_def] >>
  irule arithmeticTheory.MOD_LESS >>
  metis_tac[r1_moduli_positive, arithmeticTheory.LESS_TRANS,
            DECIDE ``0 < 1:num``]
QED

Theorem r1_fsub_canonical:
  x < secp256r1P /\ y < secp256r1P ==>
  r1_fsub x y < secp256r1P
Proof
  strip_tac >>
  rw[r1_fsub_field, GSYM r1_field_carrier] >>
  metis_tac[p256_base_field_field, field_add_element,
            field_neg_element, r1_field_carrier]
QED

Theorem r1_fneg_canonical:
  x < secp256r1P ==> r1_fneg x < secp256r1P
Proof
  strip_tac >>
  rw[r1_fneg_field, GSYM r1_field_carrier] >>
  metis_tac[p256_base_field_field, field_neg_element,
            r1_field_carrier]
QED

Theorem r1_nmul_canonical:
  r1_nmul x y < secp256r1N
Proof
  rw[r1_nmul_def] >>
  irule arithmeticTheory.MOD_LESS >>
  metis_tac[r1_moduli_positive, arithmeticTheory.LESS_TRANS,
            DECIDE ``0 < 1:num``]
QED

Theorem r1_field_small_powers[local]:
  x < secp256r1P ==>
  p256_base_field.prod.exp x 2 = r1_fmul x x /\
  p256_base_field.prod.exp x 3 = r1_fmul (r1_fmul x x) x
Proof
  simp_tac bool_ss [r1_fmul_field, GSYM r1_field_carrier] >>
  metis_tac[p256_base_field_field, field_exp_suc, field_exp_1,
            DECIDE ``SUC 1 = 2``, DECIDE ``SUC 2 = 3``]
QED

(* The range tests in p256verify are essential: r1_on_curve by itself
   is a modular equation, not a canonical public-key test. *)
Theorem r1_on_curve_correct:
  x < secp256r1P /\ y < secp256r1P ==>
  (r1_on_curve x y <=>
   sw_on_curve p256_base_field p256_a p256_b (ECAffine x y))
Proof
  strip_tac >>
  simp[sw_on_curve_def, sw_curve_rhs_def, r1_field_carrier,
       r1_field_small_powers, r1_on_curve_def, LET_THM,
       r1_fadd_field, r1_fmul_field, r1_parameters]
QED

Theorem r1_public_key_valid:
  (x < secp256r1P /\ y < secp256r1P /\ r1_on_curve x y) <=>
  ECAffine x y IN p256_group.carrier
Proof
  PURE_REWRITE_TAC [p256_group_def, sw_group_carrier, sw_points_member] >>
  eq_tac
  >- metis_tac[r1_on_curve_correct, sw_points_member] >>
  strip_tac >>
  `x < secp256r1P /\ y < secp256r1P` by
    fs[sw_on_curve_def, r1_field_carrier] >>
  metis_tac[r1_on_curve_correct, sw_points_member]
QED

Theorem r1_base_projective:
  r1_base = sw_point_to_projective p256_base_field p256_generator
Proof
  simp[r1_base_def, p256_generator_def, secp256r1Gx_def,
       secp256r1Gy_def, sw_point_to_projective_def, r1_field_identities]
QED

Theorem r1_zero_projective:
  r1_zero = sw_point_to_projective p256_base_field ECInfinity
Proof
  simp[r1_zero_def, sw_point_to_projective_def, r1_field_identities]
QED

Theorem r1_rep_base:
  r1_rep r1_base p256_generator
Proof
  simp[r1_rep_def, r1_base_projective] >>
  metis_tac[sw_point_to_projective_rep, p256_base_field_field,
            p256_generator_member]
QED

Theorem r1_rep_zero:
  r1_rep r1_zero ECInfinity
Proof
  simp[r1_rep_def, r1_zero_projective] >>
  metis_tac[sw_point_to_projective_rep, p256_base_field_field,
            sw_points_member, sw_on_curve_ECInfinity]
QED

Theorem r1_rep_infinity:
  r1_rep (x,y,z) ECInfinity <=>
  x = 0 /\ z = 0 /\ y < secp256r1P /\ y <> 0
Proof
  simp[r1_rep_def, sw_projective_rep_infinity,
       p256_base_field_field, r1_field_identities, r1_field_carrier]
QED

Theorem r1_rep_member:
  r1_rep p P ==> P IN p256_group.carrier
Proof
  PURE_REWRITE_TAC [r1_rep_def, p256_group_def, sw_group_carrier] >>
  metis_tac[sw_projective_rep_member]
QED

Theorem r1_rep_unique:
  r1_rep p P /\ r1_rep p Q ==> P = Q
Proof
  metis_tac[r1_rep_def, sw_projective_rep_unique]
QED

Theorem r1_rep_affine:
  r1_rep (x,y,1) (ECAffine x y) <=>
  x < secp256r1P /\ y < secp256r1P /\ r1_on_curve x y
Proof
  eq_tac
  >- (strip_tac >>
      `sw_on_curve p256_base_field p256_a p256_b (ECAffine x y)` by
        metis_tac[r1_rep_member, p256_group_def, sw_group_carrier,
                  sw_points_member] >>
      `x < secp256r1P /\ y < secp256r1P` by
        fs[sw_on_curve_def, r1_field_carrier] >>
      metis_tac[r1_on_curve_correct]) >>
  strip_tac >>
  `ECAffine x y IN sw_points p256_base_field p256_a p256_b` by
    metis_tac[r1_on_curve_correct, sw_points_member] >>
  `sw_point_to_projective p256_base_field (ECAffine x y) = (x,y,1)` by
    simp[sw_point_to_projective_def, r1_field_identities] >>
  metis_tac[r1_rep_def, sw_point_to_projective_rep,
            p256_base_field_field]
QED

Theorem r1_rep_is_zero:
  r1_rep p P ==> (r1_is_zero p <=> P = ECInfinity)
Proof
  PairCases_on `p` >>
  rw[r1_rep_def, sw_projective_rep_def, r1_is_zero_def,
     sw_projective_to_point_def, r1_field_identities] >>
  metis_tac[shortWeierstrassTheory.sw_point_distinct]
QED

Theorem r1_rep_scale:
  r1_rep p P /\ k < secp256r1P /\ k <> 0 ==>
  r1_rep (sw_projective_scale p256_base_field k p) P
Proof
  simp[r1_rep_def, GSYM r1_field_carrier] >>
  metis_tac[sw_projective_rep_scale, p256_base_field_field,
            r1_field_identities]
QED

Theorem r1_reps_equivalent:
  r1_rep p P /\ r1_rep q Q ==>
  (sw_projective_equiv p256_base_field p q <=> P = Q)
Proof
  simp[r1_rep_def] >>
  metis_tac[sw_projective_reps_equiv, p256_base_field_field]
QED

(* Executable conversion's infinity and unit-denominator branches. *)
Theorem r1_to_affine_zero:
  r1_to_affine (x,y,0) = (0,0)
Proof
  simp[r1_to_affine_def]
QED

Theorem r1_to_affine_one:
  r1_to_affine (x,y,1) = (x,y)
Proof
  simp[r1_to_affine_def]
QED

(* Independent ECDSA mathematics: the inverse belongs to the named scalar
   field, and addition/exponentiation belong to the upstream curve group.
   No r1 inverse, multiplication, addition or verification code occurs here.
   Existence of an affine result explicitly excludes an infinity sum. *)
Definition p256_ecdsa_verify_def:
  p256_ecdsa_verify h r s Q <=>
    0 < r /\ r < p256_n /\ 0 < s /\ s < p256_n /\
    Q IN p256_group.carrier /\ Q <> ECInfinity /\
    let w = (Invertibles p256_scalar_field.prod).inv s in
    ?x y.
      p256_group.op
        (p256_group.exp p256_generator
          (p256_scalar_field.prod.op (h MOD p256_n) w))
        (p256_group.exp Q (p256_scalar_field.prod.op r w)) =
        ECAffine x y /\
      x MOD p256_n = r
End

Theorem r1_fneg_zero:
  x < secp256r1P ==> (r1_fneg x = 0 <=> x = 0)
Proof
  rw[r1_fneg_def] >> decide_tac
QED

Theorem r1_projective_neg_decode[local]:
  x < secp256r1P /\ y < secp256r1P /\ z < secp256r1P ==>
  sw_projective_to_point p256_base_field (x,r1_fneg y,z) =
  sw_neg p256_base_field
    (sw_projective_to_point p256_base_field (x,y,z))
Proof
  strip_tac >>
  Cases_on `z = 0`
  >- simp[sw_projective_to_point_def, r1_field_identities] >>
  `(Invertibles p256_base_field.prod).inv z IN
     p256_base_field.carrier` by
    metis_tac[field_inv_element, field_nonzero_eq,
              p256_base_field_field, r1_field_carrier,
              r1_field_identities] >>
  simp[sw_projective_to_point_def, r1_field_identities,
       r1_fneg_field, sw_neg_def] >>
  metis_tac[field_mult_lneg, p256_base_field_field, r1_field_carrier]
QED

Theorem r1_rep_neg:
  r1_rep p P ==> r1_rep (r1_neg p) (sw_neg p256_base_field P)
Proof
  PairCases_on `p` >> strip_tac >>
  `p0 < secp256r1P /\ p1 < secp256r1P /\ p2 < secp256r1P` by
    fs[r1_rep_def, sw_projective_rep_def, sw_projective_valid_def,
       r1_field_carrier] >>
  `sw_projective_to_point p256_base_field (p0,r1_fneg p1,p2) =
   sw_neg p256_base_field P` by
    metis_tac[r1_projective_neg_decode, r1_rep_def,
              sw_projective_rep_def] >>
  `sw_on_curve p256_base_field p256_a p256_b
     (sw_neg p256_base_field P)` by
    metis_tac[sw_neg_on_curve, p256_curve, r1_rep_def,
              sw_projective_rep_def] >>
  fs[r1_rep_def, r1_neg_def, sw_projective_rep_def,
     sw_projective_valid_def, r1_field_carrier, r1_field_identities] >>
  metis_tac[r1_fneg_canonical, r1_fneg_zero]
QED

Theorem r1_neg_group:
  r1_rep p P ==> r1_rep (r1_neg p) (p256_group.inv P)
Proof
  strip_tac >>
  `p256_group.inv P = sw_neg p256_base_field P` by
    metis_tac[sw_group_inv, p256_curve, p256_group_def,
              sw_group_carrier, r1_rep_member] >>
  metis_tac[r1_rep_neg]
QED

Theorem r1_to_affine_infinity:
  r1_rep p ECInfinity ==> r1_to_affine p = (0,0)
Proof
  PairCases_on `p` >>
  simp[r1_rep_infinity, r1_to_affine_def]
QED

Theorem r1_to_affine_unit_rep:
  r1_rep (x,y,1) P ==>
  P = ECAffine x y /\ r1_to_affine (x,y,1) = (x,y)
Proof
  strip_tac >>
  `x IN p256_base_field.carrier /\
   y IN p256_base_field.carrier` by
    fs[r1_rep_def, sw_projective_rep_def, sw_projective_valid_def] >>
  `(Invertibles p256_base_field.prod).inv 1 = 1` by
    metis_tac[field_inv_one, p256_base_field_field, r1_field_identities] >>
  `p256_base_field.prod.op x 1 = x /\
   p256_base_field.prod.op y 1 = y` by
    metis_tac[field_mult_rone, p256_base_field_field, r1_field_identities] >>
  fs[r1_rep_def, sw_projective_rep_def, sw_projective_to_point_def,
     r1_field_identities, r1_to_affine_one]
QED

Theorem r1_to_affine_nonzero:
  x < secp256r1P /\ y < secp256r1P /\
  0 < z /\ z < secp256r1P ==>
  r1_to_affine (x,y,z) =
    (p256_base_field.prod.op x ((Invertibles p256_base_field.prod).inv z),
     p256_base_field.prod.op y ((Invertibles p256_base_field.prod).inv z))
Proof
  strip_tac >>
  Cases_on `z = 1`
  >- (simp[r1_to_affine_one] >>
      metis_tac[field_inv_one, field_mult_rone, p256_base_field_field,
                r1_field_identities, r1_field_carrier]) >>
  simp[r1_to_affine_def, LET_THM, r1_finv_correct, r1_fmul_field]
QED

Theorem r1_to_affine_correct:
  r1_rep p (ECAffine x y) ==> r1_to_affine p = (x,y)
Proof
  PairCases_on `p` >> strip_tac >>
  `p0 < secp256r1P /\ p1 < secp256r1P /\ p2 < secp256r1P` by
    fs[r1_rep_def, sw_projective_rep_def, sw_projective_valid_def,
       r1_field_carrier] >>
  `sw_projective_to_point p256_base_field (p0,p1,p2) = ECAffine x y` by
    fs[r1_rep_def, sw_projective_rep_def] >>
  `p2 <> 0` by
    (spose_not_then assume_tac >>
     fs[sw_projective_to_point_def, r1_field_identities]) >>
  `0 < p2` by decide_tac >>
  fs[sw_projective_to_point_def, r1_field_identities,
     r1_to_affine_nonzero]
QED

(* Zero detection is kept separate: the pair (0,0) is not an affine
   encoding of the group identity. *)
Theorem r1_to_affine_decode:
  r1_rep p P ==>
  (if r1_is_zero p then ECInfinity
   else ECAffine (FST (r1_to_affine p)) (SND (r1_to_affine p))) = P
Proof
  strip_tac >> imp_res_tac r1_rep_is_zero >> Cases_on `P` >>
  imp_res_tac r1_to_affine_correct >> gvs[]
QED

Theorem r1_to_affine_roundtrip:
  r1_rep p (ECAffine x y) ==>
  r1_rep (x,y,1) (ECAffine x y) /\
  r1_to_affine (x,y,1) = r1_to_affine p
Proof
  strip_tac >>
  `x < secp256r1P /\ y < secp256r1P /\ r1_on_curve x y` by
    metis_tac[r1_rep_member, r1_public_key_valid] >>
  simp[r1_rep_affine, r1_to_affine_one, r1_to_affine_correct]
QED

Theorem r1_to_affine_normalize:
  r1_rep p P ==>
  r1_rep
    (if r1_is_zero p then r1_zero
     else (FST (r1_to_affine p), SND (r1_to_affine p), 1)) P
Proof
  strip_tac >> imp_res_tac r1_rep_is_zero >> Cases_on `P` >>
  imp_res_tac r1_to_affine_correct >>
  imp_res_tac r1_to_affine_roundtrip >> gvs[r1_rep_zero]
QED

(* A necessary-input contract, not ECDSA soundness: point-arithmetic and
   verifier refinements are separate obligations. *)
Theorem r1_verify_input_conditions:
  p256verify h r s qx qy ==>
  0 < r /\ r < secp256r1N /\ 0 < s /\ s < secp256r1N /\
  ECAffine qx qy IN p256_group.carrier
Proof
  strip_tac >>
  `~(r = 0 \/ r >= secp256r1N)` by
    (spose_not_then assume_tac >> fs[p256verify_def, LET_THM]) >>
  `~(s = 0 \/ s >= secp256r1N)` by
    (spose_not_then assume_tac >> fs[p256verify_def, LET_THM]) >>
  `~(qx >= secp256r1P \/ qy >= secp256r1P)` by
    (spose_not_then assume_tac >> fs[p256verify_def, LET_THM]) >>
  `r1_on_curve qx qy` by
    (spose_not_then assume_tac >> fs[p256verify_def, LET_THM]) >>
  `qx < secp256r1P /\ qy < secp256r1P` by decide_tac >>
  `ECAffine qx qy IN p256_group.carrier` by
    metis_tac[r1_public_key_valid] >>
  fs[]
QED
