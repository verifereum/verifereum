(* Relate BN254 coefficient pairs and homogeneous G2 triples to the full
   rational twist, not just its prime-order subgroup. bn254_g2_rep_unique and
   bn254_g2_rep_infinity characterize canonical representatives and infinity;
   bn254_g2_valid_affine bridges wire validation to the twist.
   bn254_g2_cofactor_boundary_member and bn254_g2_cofactor_boundary_scalar
   certify a concrete full-curve point and its scalar action. *)

Theory bn254G2Correctness
Ancestors
  bn254 bn254Correctness bn254FieldCorrectness cryptoQuadraticField cryptoQuadraticCorrectness
  pairingTwistInstances pairingQuadraticFields
  shortWeierstrass shortWeierstrassGroup shortWeierstrassProjective
  namedPrimes namedPrimeFields fieldInstances field group arithmetic
  polynomial polyModuloRing
Libs
  pairingCurveCertificateLib

(* Executable pairs are ascending real/imaginary coefficients.  The target
   is the independently defined full rational twist, not its prime subgroup. *)
Definition bn254_g2_canonical_def:
  bn254_g2_canonical (a:num,b:num) <=> a < bn254_p /\ b < bn254_p
End

Definition bn254_g2_wire_point_def:
  bn254_g2_wire_point (x,y) =
    if (x,y) = (bn254$f2zero,bn254$f2zero) then ECInfinity
    else ECAffine (fp2_of_pair bn254_p x) (fp2_of_pair bn254_p y)
End

(* z=0 is an executable infinity sentinel, including the all-zero result of
   an opposite-point mixed addition.  Nonzero-z triples are genuine ordinary
   homogeneous projective representatives; they are not Jacobian triples. *)
Definition bn254_g2_rep_def:
  bn254_g2_rep (x,y,z) P <=>
    bn254_g2_canonical x /\ bn254_g2_canonical y /\
    bn254_g2_canonical z /\
    if z = bn254$f2zero then P = ECInfinity
    else ?X Y Z.
      fp2_rep bn254_p x X /\ fp2_rep bn254_p y Y /\
      fp2_rep bn254_p z Z /\
      sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b (X,Y,Z) P
End

(* add6's second input is an affine pair, not a projective triple and not
   the wire infinity sentinel. *)
Definition bn254_g2_mixed_rep_def:
  bn254_g2_mixed_rep (x,y) P <=>
    ?X Y. fp2_rep bn254_p x X /\ fp2_rep bn254_p y Y /\
      P = ECAffine X Y /\ P IN bn254_g2_group.carrier
End

Definition bn254_g2_projective_coordinates_def:
  bn254_g2_projective_coordinates (x,y,z) =
    (fp2_of_pair bn254_p x, fp2_of_pair bn254_p y, fp2_of_pair bn254_p z)
End

Theorem bn254_g2_group_is_group:
  Group bn254_g2_group
Proof
  metis_tac[bn254_g2_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem bn254_g2_group_identity:
  bn254_g2_group.id = ECInfinity
Proof
  simp[bn254_g2_group_def, sw_group_id]
QED

Theorem bn254_g2_field:
  Field bn254_fp2
Proof
  metis_tac[bn254_fp2_finite_field, FiniteField_def]
QED

Theorem bn254_g2_canonical_rep:
  fp2_rep bn254_p ab (fp2_of_pair bn254_p ab) <=>
  bn254_g2_canonical ab
Proof
  PairCases_on `ab` >>
  simp[fp2_rep_def, bn254_g2_canonical_def]
QED

Theorem bn254_g2_decode_carrier:
  bn254_g2_canonical x ==> fp2_of_pair bn254_p x IN bn254_fp2.carrier
Proof
  metis_tac[bn254_g2_canonical_rep, fp2_rep_bn254_carrier]
QED

Theorem bn254_g2_fp2_equality:
  fp2_rep bn254_p ab u /\ fp2_rep bn254_p cd v ==>
  (ab = cd <=> u = v)
Proof
  metis_tac[fp2_rep_unique, fp2_rep_pair_unique]
QED

Theorem bn254_g2_fp2_zero:
  fp2_of_pair bn254_p ab = bn254_fp2.sum.id <=>
  ab = bn254$f2zero
Proof
  PairCases_on `ab` >>
  rw[fp2_of_pair_cases, bn254_fp2_def, bn254_fp2_poly_def,
       poly_mod_ring_ids, bn254Theory.f2zero_def]
QED

Theorem bn254_g2_fp2_one:
  fp2_of_pair bn254_p bn254$f2one = bn254_fp2.prod.id
Proof
  simp[bn254Theory.f2one_def, bn254_fp2_def, bn254_fp2_poly_def,
       fp2_of_pair_identities]
QED

Theorem bn254_g2_coefficient_rep:
  fp2_rep bn254_p bn254$bn254bF2 bn254_g2_b
Proof
  simp[fp2_rep_def, bn254Theory.bn254bF2_def, bn254_g2_b_def,
       fp2_of_pair_cases, bn254_p_def]
QED

Theorem bn254_g2_equation_transport[local]:
  fp2_rep bn254_p x u /\ fp2_rep bn254_p bn254$bn254bF2 bval ==>
  fp2_rep bn254_p (bn254$weierstrassEquationF2 x)
    (bn254_fp2.sum.op (bn254_fp2.prod.op (bn254_fp2.prod.op u u) u) bval)
Proof
  simp_tac std_ss [bn254Theory.weierstrassEquationF2_def, LET_THM] >>
  metis_tac[bn254_f2mul_rep, bn254_f2add_rep]
QED

Theorem bn254_g2_equation_equality[local]:
  fp2_rep bn254_p x u /\ fp2_rep bn254_p y v /\
  fp2_rep bn254_p bn254$bn254bF2 bval ==>
  (bn254$f2mul y y = bn254$weierstrassEquationF2 x <=>
   bn254_fp2.prod.op v v =
     bn254_fp2.sum.op (bn254_fp2.prod.op (bn254_fp2.prod.op u u) u) bval)
Proof
  strip_tac >>
  `fp2_rep bn254_p (bn254$f2mul y y) (bn254_fp2.prod.op v v)` by
    metis_tac[bn254_f2mul_rep] >>
  metis_tac[bn254_g2_equation_transport, bn254_g2_fp2_equality]
QED

Theorem bn254_g2_rhs_polynomial[local]:
  u IN bn254_fp2.carrier /\ bval IN bn254_fp2.carrier ==>
  sw_curve_rhs bn254_fp2 bn254_fp2.sum.id bval u =
    bn254_fp2.sum.op (bn254_fp2.prod.op (bn254_fp2.prod.op u u) u) bval
Proof
  strip_tac >>
  simp[sw_curve_rhs_def, field_exp_small, field_mult_lzero,
       field_add_rzero, bn254_g2_field, field_mult_assoc]
QED

Theorem bn254_g2_a_identity:
  bn254_g2_a = bn254_fp2.sum.id
Proof
  simp[bn254_g2_a_def, bn254_fp2_def, bn254_fp2_poly_def,
       poly_mod_ring_ids]
QED

Theorem bn254_g2_weierstrass_rep:
  fp2_rep bn254_p x u ==>
  fp2_rep bn254_p (bn254$weierstrassEquationF2 x)
    (sw_curve_rhs bn254_fp2 bn254_g2_a bn254_g2_b u)
Proof
  strip_tac >>
  `u IN bn254_fp2.carrier /\ bn254_g2_b IN bn254_fp2.carrier` by
    metis_tac[fp2_rep_bn254_carrier, bn254_g2_coefficient_rep] >>
  simp[bn254_g2_a_identity, bn254_g2_rhs_polynomial] >>
  metis_tac[bn254_g2_equation_transport, bn254_g2_coefficient_rep]
QED

Theorem bn254_g2_valid_generic[local]:
  fp2_rep bn254_p bn254$bn254bF2 bval ==>
  (bn254$validAffineF2 (x,y) <=>
   bn254_g2_canonical x /\ bn254_g2_canonical y /\
   bn254_g2_wire_point (x,y) IN
     sw_points bn254_fp2 bn254_fp2.sum.id bval)
Proof
  strip_tac >>
  Cases_on `bn254_g2_canonical x /\ bn254_g2_canonical y`
  >- (`fp2_rep bn254_p x (fp2_of_pair bn254_p x) /\
       fp2_rep bn254_p y (fp2_of_pair bn254_p y)` by
        metis_tac[bn254_g2_canonical_rep] >>
      `fp2_of_pair bn254_p x IN bn254_fp2.carrier /\
       fp2_of_pair bn254_p y IN bn254_fp2.carrier /\
       bval IN bn254_fp2.carrier` by
        metis_tac[fp2_rep_bn254_carrier] >>
      `bn254$f2mul y y = bn254$weierstrassEquationF2 x <=>
       bn254_fp2.prod.op (fp2_of_pair bn254_p y)
         (fp2_of_pair bn254_p y) =
       sw_curve_rhs bn254_fp2 bn254_fp2.sum.id bval
         (fp2_of_pair bn254_p x)` by
        metis_tac[bn254_g2_equation_equality, bn254_g2_rhs_polynomial] >>
      `bn254_fp2.prod.exp (fp2_of_pair bn254_p y) 2 =
       bn254_fp2.prod.op (fp2_of_pair bn254_p y)
         (fp2_of_pair bn254_p y)` by
        simp[field_exp_small, bn254_g2_field] >>
      Cases_on `(x,y) = (bn254$f2zero,bn254$f2zero)` >>
      PairCases_on `x` >> PairCases_on `y` >>
      fs[bn254Theory.validAffineF2_def, bn254_g2_canonical_def,
         bn254_params, bn254_g2_wire_point_def, sw_points_member,
         sw_on_curve_def] >>
      rw[] >> fs[sw_on_curve_def]) >>
  PairCases_on `x` >> PairCases_on `y` >>
  fs[bn254_g2_canonical_def, bn254Theory.validAffineF2_def, bn254_params]
QED

Theorem bn254_g2_valid_affine:
  bn254$validAffineF2 (x,y) <=>
  bn254_g2_canonical x /\ bn254_g2_canonical y /\
  bn254_g2_wire_point (x,y) IN bn254_g2_group.carrier
Proof
  mp_tac (MATCH_MP bn254_g2_valid_generic bn254_g2_coefficient_rep) >>
  simp[bn254_g2_group_def, sw_group_carrier, bn254_g2_a_identity]
QED

Theorem bn254_g2_coefficient_order:
  poly_coeff (GF bn254_p) bn254_g2_b 0 = FST bn254$bn254bF2 /\
  poly_coeff (GF bn254_p) bn254_g2_b 1 = SND bn254$bn254bF2
Proof
  mp_tac (MATCH_MP fp2_rep_coefficients
    (REWRITE_RULE [bn254Theory.bn254bF2_def] bn254_g2_coefficient_rep)) >>
  simp[bn254Theory.bn254bF2_def]
QED

Theorem bn254_g2_coefficient_normalization:
  bn254_fp2.prod.op (fp2_of_pair bn254_p bn254$bn254bF2)
    (fp2_of_pair bn254_p (9,1)) = fp2_of_pair bn254_p (3,0)
Proof
  `fp2_of_pair bn254_p bn254$bn254bF2 = bn254_g2_b` by
    (mp_tac bn254_g2_coefficient_rep >>
     simp[fp2_rep_def, bn254Theory.bn254bF2_def]) >>
  simp[fp2_of_pair_cases, bn254_g2_twist_coefficient]
QED

Theorem bn254_g2_coefficient_division:
  bn254_g2_b =
    bn254_fp2.prod.op (fp2_of_pair bn254_p (3,0))
      ((Invertibles bn254_fp2.prod).inv
        (fp2_of_pair bn254_p (9,1)))
Proof
  simp[fp2_of_pair_cases] >>
  `fp2_rep bn254_p (9,1) [9;1] /\ fp2_rep bn254_p (3,0) [3]` by
    simp[fp2_rep_def, fp2_of_pair_cases, bn254_p_def] >>
  `[9;1] IN bn254_fp2.carrier /\ [3] IN bn254_fp2.carrier /\
   bn254_g2_b IN bn254_fp2.carrier` by
    metis_tac[fp2_rep_bn254_carrier, bn254_g2_coefficient_rep] >>
  `[9;1] <> bn254_fp2.sum.id` by
    simp[bn254_fp2_def, bn254_fp2_poly_def, poly_mod_ring_ids] >>
  metis_tac[field_mult_rinv_eqn, field_nonzero_eq,
            bn254_g2_twist_coefficient, bn254_g2_field]
QED

Theorem bn254_g2_origin_not_member:
  ~(ECAffine [] [] IN bn254_g2_group.carrier)
Proof
  let
    val defs = [bn254_g2_group_def, bn254_fp2_def, bn254_fp2_poly_def,
                bn254_p_def, bn254_g2_a_def, bn254_g2_b_def]
    val prime = REWRITE_RULE defs bn254_p_prime
    val field = REWRITE_RULE defs bn254_g2_field
  in
    CONV_TAC (REWRITE_CONV
      (defs @ [sw_group_carrier, sw_points_member, sw_on_curve_def,
               sw_curve_rhs_def]) THENC
      pairingCurveCertificateLib.FIELD_CONV prime field)
  end
QED


Theorem bn254_g2_rep_member:
  bn254_g2_rep p P ==> P IN bn254_g2_group.carrier
Proof
  PairCases_on `p` >>
  rw[bn254_g2_rep_def, bn254_g2_group_def, sw_group_carrier] >>
  metis_tac[sw_projective_rep_member, sw_points_member, sw_on_curve_def]
QED

Theorem bn254_g2_rep_unique:
  bn254_g2_rep p P /\ bn254_g2_rep p Q ==> P = Q
Proof
  PairCases_on `p` >> rw[bn254_g2_rep_def] >>
  metis_tac[fp2_rep_unique, sw_projective_rep_unique]
QED

Theorem bn254_g2_rep_canonical:
  bn254_g2_rep (x,y,z) P ==>
  bn254_g2_canonical x /\ bn254_g2_canonical y /\
  bn254_g2_canonical z
Proof
  simp[bn254_g2_rep_def]
QED

Theorem bn254_g2_rep_decode:
  bn254_g2_rep (x,y,z) P <=>
  bn254_g2_canonical x /\ bn254_g2_canonical y /\
  bn254_g2_canonical z /\
  if z = bn254$f2zero then P = ECInfinity
  else sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (bn254_g2_projective_coordinates (x,y,z)) P
Proof
  Cases_on `z = bn254$f2zero` >>
  PairCases_on `x` >> PairCases_on `y` >> PairCases_on `z` >>
  simp[bn254_g2_rep_def, fp2_rep_def, bn254_g2_canonical_def,
       bn254_g2_projective_coordinates_def] >>
  metis_tac[]
QED

Theorem bn254_g2_rep_infinity:
  bn254_g2_rep (x,y,z) ECInfinity <=>
  z = bn254$f2zero /\
  bn254_g2_canonical x /\ bn254_g2_canonical y
Proof
  Cases_on `z = bn254$f2zero` >>
  asm_simp_tac std_ss
    [bn254_g2_rep_decode, bn254_g2_projective_coordinates_def,
     sw_projective_rep_infinity, bn254_g2_field, bn254_g2_fp2_zero] >>
  simp[bn254_g2_canonical_def, bn254Theory.f2zero_def, bn254_p_def]
QED

Theorem bn254_g2_rep_affine:
  bn254_g2_rep (x,y,z) (ECAffine u v) <=>
  bn254_g2_canonical x /\ bn254_g2_canonical y /\
  bn254_g2_canonical z /\ z <> bn254$f2zero /\
  ECAffine u v IN bn254_g2_group.carrier /\
  u = bn254_fp2.prod.op (fp2_of_pair bn254_p x)
    ((Invertibles bn254_fp2.prod).inv (fp2_of_pair bn254_p z)) /\
  v = bn254_fp2.prod.op (fp2_of_pair bn254_p y)
    ((Invertibles bn254_fp2.prod).inv (fp2_of_pair bn254_p z))
Proof
  Cases_on `z = bn254$f2zero` >>
  simp[bn254_g2_rep_decode, bn254_g2_projective_coordinates_def,
       sw_projective_rep_affine, bn254_g2_fp2_zero,
       bn254_g2_group_def, sw_group_carrier, sw_points_member] >>
  metis_tac[bn254_g2_decode_carrier]
QED

Theorem bn254_g2_zero_rep:
  bn254_g2_rep bn254$zeroF2 ECInfinity
Proof
  simp[bn254Theory.zeroF2_def, bn254_g2_rep_infinity,
       bn254_g2_canonical_def, bn254Theory.f2one_def,
       bn254Theory.f2zero_def, bn254_p_def]
QED

Theorem bn254_g2_geometric_rep:
  bn254_g2_canonical x /\ bn254_g2_canonical y /\
  bn254_g2_canonical z /\
  sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (bn254_g2_projective_coordinates (x,y,z)) P ==>
  bn254_g2_rep (x,y,z) P
Proof
  rw[bn254_g2_rep_decode, bn254_g2_projective_coordinates_def] >>
  fs[sw_projective_rep_def, sw_projective_to_point_def, bn254_g2_fp2_zero]
QED

Theorem bn254_g2_from_affine_encode:
  bn254_g2_projective_coordinates (bn254$fromAffineF2 (x,y)) =
    sw_point_to_projective bn254_fp2 (bn254_g2_wire_point (x,y))
Proof
  rw[bn254Theory.fromAffineF2_def, bn254_g2_wire_point_def,
     bn254_g2_projective_coordinates_def, bn254Theory.zeroF2_def,
     sw_point_to_projective_def] >>
  simp[bn254_g2_fp2_zero, bn254_g2_fp2_one]
QED

Theorem bn254_g2_geometric_rep_tuple[local]:
  bn254_g2_canonical (FST p) /\
  bn254_g2_canonical (FST (SND p)) /\
  bn254_g2_canonical (SND (SND p)) /\
  sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (bn254_g2_projective_coordinates p) P ==>
  bn254_g2_rep p P
Proof
  PairCases_on `p` >> simp[] >> metis_tac[bn254_g2_geometric_rep]
QED

Theorem bn254_g2_from_affine_canonical:
  bn254_g2_canonical x /\ bn254_g2_canonical y ==>
  bn254_g2_canonical (FST (bn254$fromAffineF2 (x,y))) /\
  bn254_g2_canonical (FST (SND (bn254$fromAffineF2 (x,y)))) /\
  bn254_g2_canonical (SND (SND (bn254$fromAffineF2 (x,y))))
Proof
  rw[bn254Theory.fromAffineF2_def, bn254Theory.zeroF2_def] >>
  simp[bn254_g2_canonical_def, bn254Theory.f2zero_def,
       bn254Theory.f2one_def, bn254_p_def]
QED

Theorem bn254_g2_from_affine_rep:
  bn254$validAffineF2 (x,y) ==>
  bn254_g2_rep (bn254$fromAffineF2 (x,y)) (bn254_g2_wire_point (x,y))
Proof
  strip_tac >>
  `bn254_g2_canonical x /\ bn254_g2_canonical y /\
   bn254_g2_wire_point (x,y) IN bn254_g2_group.carrier` by
    fs[bn254_g2_valid_affine] >>
  `bn254_g2_wire_point (x,y) IN
   sw_points bn254_fp2 bn254_g2_a bn254_g2_b` by
    fs[bn254_g2_group_def, sw_group_carrier] >>
  `sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (sw_point_to_projective bn254_fp2 (bn254_g2_wire_point (x,y)))
    (bn254_g2_wire_point (x,y))` by
    metis_tac[sw_point_to_projective_rep, bn254_g2_field] >>
  `sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (bn254_g2_projective_coordinates (bn254$fromAffineF2 (x,y)))
    (bn254_g2_wire_point (x,y))` by
    simp[bn254_g2_from_affine_encode] >>
  metis_tac[bn254_g2_geometric_rep_tuple, bn254_g2_from_affine_canonical]
QED

Theorem bn254_g2_wire_affine_rep:
  fp2_rep bn254_p x u /\ fp2_rep bn254_p y v /\
  ECAffine u v IN bn254_g2_group.carrier ==>
  bn254_g2_canonical x /\ bn254_g2_canonical y /\
  bn254_g2_wire_point (x,y) = ECAffine u v
Proof
  PairCases_on `x` >> PairCases_on `y` >>
  rw[fp2_rep_def, bn254_g2_wire_point_def, bn254_g2_canonical_def] >>
  fs[bn254Theory.f2zero_def, fp2_of_pair_cases, bn254_g2_origin_not_member]
QED

Theorem bn254_g2_to_affine_reps:
  bn254_g2_rep (x,y,z) (ECAffine u v) ==>
  fp2_rep bn254_p (FST (bn254$toAffineF2 (x,y,z))) u /\
  fp2_rep bn254_p (SND (bn254$toAffineF2 (x,y,z))) v
Proof
  Cases_on `z = bn254$f2one`
  >- (rw[bn254_g2_rep_affine, bn254Theory.toAffineF2_def] >>
      fs[bn254_g2_fp2_one, field_inv_one, field_mult_rone,
         bn254_g2_field, bn254_g2_decode_carrier] >>
      metis_tac[bn254_g2_canonical_rep]) >>
  rw[bn254_g2_rep_affine, bn254Theory.toAffineF2_def] >>
  metis_tac[bn254_g2_canonical_rep, bn254_g2_fp2_zero,
            bn254_f2inv_rep, bn254_f2mul_rep]
QED

Theorem bn254_g2_valid_affine_pair[local]:
  bn254$validAffineF2 p <=>
  bn254_g2_canonical (FST p) /\ bn254_g2_canonical (SND p) /\
  bn254_g2_wire_point p IN bn254_g2_group.carrier
Proof
  PairCases_on `p` >> simp[bn254_g2_valid_affine]
QED

Theorem bn254_g2_fp2_total:
  u IN bn254_fp2.carrier ==> ?x. fp2_rep bn254_p x u
Proof
  strip_tac >>
  qexists_tac
    `(poly_coeff (GF bn254_p) u 0, poly_coeff (GF bn254_p) u 1)` >>
  fs[fp2_rep_bn254_iff]
QED

Theorem bn254_g2_wire_infinity:
  bn254_g2_wire_point p = ECInfinity <=>
  p = (bn254$f2zero,bn254$f2zero)
Proof
  PairCases_on `p` >> rw[bn254_g2_wire_point_def]
QED

Theorem bn254_g2_to_affine_rep:
  bn254_g2_rep p P ==>
  bn254$validAffineF2 (bn254$toAffineF2 p) /\
  bn254_g2_wire_point (bn254$toAffineF2 p) = P
Proof
  Cases_on `P`
  >- (PairCases_on `p` >>
      fs[bn254_g2_rep_infinity, bn254Theory.toAffineF2_def,
         bn254Theory.f2zero_def, bn254Theory.f2one_def,
         bn254_g2_wire_point_def, bn254Theory.validAffineF2_def,
         bn254Theory.bn254p_def]) >>
  rename1 `bn254_g2_rep p (ECAffine u v)` >>
  PairCases_on `p` >>
  rename1 `bn254_g2_rep (x,y,z) (ECAffine u v)` >> strip_tac >>
  `bn254_g2_canonical (FST (bn254$toAffineF2 (x,y,z))) /\
   bn254_g2_canonical (SND (bn254$toAffineF2 (x,y,z))) /\
   bn254_g2_wire_point (bn254$toAffineF2 (x,y,z)) = ECAffine u v` by
    metis_tac[bn254_g2_wire_affine_rep, bn254_g2_to_affine_reps,
              bn254_g2_rep_member, pairTheory.PAIR] >>
  fs[bn254_g2_valid_affine_pair] >> metis_tac[bn254_g2_rep_member]
QED

Theorem bn254_g2_wire_onto:
  P IN bn254_g2_group.carrier <=>
  ?p. bn254$validAffineF2 p /\ bn254_g2_wire_point p = P
Proof
  eq_tac
  >- (strip_tac >> Cases_on `P`
      >- (qexists_tac `(bn254$f2zero,bn254$f2zero)` >>
          simp[bn254Theory.validAffineF2_def, bn254_g2_wire_point_def,
               bn254Theory.f2zero_def, bn254Theory.bn254p_def]) >>
      rename1 `ECAffine u v IN bn254_g2_group.carrier` >>
      `u IN bn254_fp2.carrier /\ v IN bn254_fp2.carrier` by
        fs[bn254_g2_group_def, sw_group_carrier, sw_points_member,
           sw_on_curve_def] >>
      mp_tac (Q.INST [`u` |-> `u`] bn254_g2_fp2_total) >>
      mp_tac (Q.INST [`u` |-> `v`] bn254_g2_fp2_total) >>
      asm_rewrite_tac[] >>
      disch_then (qx_choose_then `y` assume_tac) >>
      disch_then (qx_choose_then `x` assume_tac) >>
      `bn254_g2_canonical x /\ bn254_g2_canonical y /\
       bn254_g2_wire_point (x,y) = ECAffine u v` by
        metis_tac[bn254_g2_wire_affine_rep] >>
      qexists_tac `(x,y)` >> fs[bn254_g2_valid_affine]) >>
  strip_tac >> fs[bn254_g2_valid_affine_pair] >> metis_tac[]
QED

Theorem bn254_g2_rep_total:
  P IN bn254_g2_group.carrier ==> ?p. bn254_g2_rep p P
Proof
  strip_tac >>
  `?q. bn254$validAffineF2 q /\ bn254_g2_wire_point q = P` by
    metis_tac[bn254_g2_wire_onto] >>
  metis_tac[bn254_g2_from_affine_rep, pairTheory.PAIR]
QED

Theorem bn254_g2_to_affine_infinity:
  bn254_g2_rep p P ==>
  (bn254$toAffineF2 p = (bn254$f2zero,bn254$f2zero) <=> P = ECInfinity)
Proof
  metis_tac[bn254_g2_to_affine_rep, bn254_g2_wire_infinity]
QED

Theorem bn254_g2_from_to_affine:
  bn254$toAffineF2 (bn254$fromAffineF2 p) = p
Proof
  PairCases_on `p` >>
  rw[bn254Theory.fromAffineF2_def, bn254Theory.toAffineF2_def,
     bn254Theory.zeroF2_def, bn254Theory.f2zero_def,
     bn254Theory.f2one_def]
QED

Theorem bn254_g2_mixed_noninfinity:
  bn254_g2_mixed_rep q P ==> P <> ECInfinity
Proof
  PairCases_on `q` >> rw[bn254_g2_mixed_rep_def]
QED

(* This public wrapper does not reduce a nonzero multiple of the subgroup
   order.  In particular the subgroup-check scalar is passed unreduced. *)
Theorem bn254_g2_subgroup_scalar_unreduced:
  bn254$mulF2 p bn254n = bn254$mulF2_loop bn254$zeroF2 p bn254n
Proof
  simp[bn254Theory.mulF2_def, LET_THM, bn254_moduli_positive]
QED

Theorem bn254_g2_mul_scalar_selection:
  bn254$mulF2 p k =
    if k = 0 then bn254$zeroF2
    else bn254$mulF2_loop bn254$zeroF2 p
      (if k MOD bn254n = 0 then k else k MOD bn254n)
Proof
  rw[bn254Theory.mulF2_def, LET_THM]
QED

(* A full-twist regression input.  FIELD_CONV and SCALAR_CONV prove the
   mathematical result in the upstream field and curve independently of
   add6, dbl6, mulF2_loop and mulAffineF2. *)
Theorem bn254_g2_cofactor_boundary_member:
  ECAffine
    [10371487702459791114668785335354722759972793056177555003659676550332462209103n;
     2911970461883801210442691944077719453627134895762362106261389878149000555279n]
    [6654565178047030640135374961329848623368792574506893177929498410197026242068n;
     19211522848111701363392840424572383733555831992457920315507501782336180521618n]
  IN bn254_g2_group.carrier
Proof
  let
    val defs = [bn254_g2_group_def, bn254_fp2_def, bn254_fp2_poly_def,
                bn254_p_def, bn254_g2_a_def, bn254_g2_b_def]
    val prime = REWRITE_RULE defs bn254_p_prime
    val field = REWRITE_RULE defs bn254_g2_field
  in
    CONV_TAC (REWRITE_CONV
      (defs @ [sw_group_carrier, sw_points_member, sw_on_curve_def,
               sw_curve_rhs_def]) THENC
      pairingCurveCertificateLib.FIELD_CONV prime field)
  end
QED

local
  val defs = [bn254_g2_group_def, bn254_fp2_def, bn254_fp2_poly_def,
              bn254_p_def, bn254_g2_a_def, bn254_g2_b_def]
  val prime = REWRITE_RULE defs bn254_p_prime
  val field = REWRITE_RULE defs bn254_g2_field
  val curve = REWRITE_RULE defs bn254_g2_curve
  val member = REWRITE_RULE
    (defs @ [sw_group_carrier]) bn254_g2_cofactor_boundary_member
in
  val bn254_boundary_certificate_tac =
    REWRITE_TAC defs >>
    pairingCurveCertificateLib.SCALAR_CERTIFICATE_TAC prime field curve member
  val bn254_boundary_step_tac =
    pairingCurveCertificateLib.SCALAR_STEP_TAC prime field curve member
end

Theorem bn254_g2_cofactor_boundary_scalar:
  bn254_g2_group.exp
    (ECAffine
      [10371487702459791114668785335354722759972793056177555003659676550332462209103n;
       2911970461883801210442691944077719453627134895762362106261389878149000555279n]
      [6654565178047030640135374961329848623368792574506893177929498410197026242068n;
       19211522848111701363392840424572383733555831992457920315507501782336180521618n])
    22699 =
  ECAffine
    [9665990880751045743683018063005609611385403517412353789393286465546213317883n;
     20500159648700087159893993824145755864840271925971649795442817440290935869567n]
    [6799412670547982157917616551031804632836506825440665956766040217416023422615n;
     4384070147967509610368189890919461950965847371918789071676164551743004918384n]
Proof
  bn254_boundary_certificate_tac >| [
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac,
    bn254_boundary_step_tac
  ]
QED
