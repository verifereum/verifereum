(* Representation and polynomial-form bridges for the full BLS12-381 twist.
   bls12381_g2_rep_unique, bls12381_g2_to_affine_correct and
   bls12381_g2_wire_roundtrip establish unambiguous homogeneous decoding.
   bls12381_g2_double_polynomial requires nonzero ordinate and denominator;
   bls12381_g2_add_polynomial requires nonzero denominators and unequal affine
   abscissae. These chart results do not themselves assert subgroup membership. *)

Theory bls12381G2Correctness
Ancestors
  bls12381 bls12381FieldCorrectness bls12381G1Correctness
  cryptoQuadraticCorrectness cryptoQuadraticArithmetic
  cryptoQuadraticField
  pairingTwistInstances pairingQuadraticFields
  shortWeierstrass shortWeierstrassGroup shortWeierstrassProjective
  namedPrimes namedPrimeFields polynomial fieldInstances
  field group arithmetic pred_set

(* Executable pairs are ascending coefficients: (a,b) denotes a+b*i.
   All actual zero-denominator sentinels denote infinity. The finite chart
   ranges over the entire rational twist, not its prime-order subgroup. *)
Definition bls12381_g2_rep_def:
  bls12381_g2_rep (x,y,z) P <=>
    if z = bls12381$f2zero then P = ECInfinity
    else ?X Y Z.
      fp2_rep bls12381_p x X /\ fp2_rep bls12381_p y Y /\
      fp2_rep bls12381_p z Z /\
      sw_projective_rep bls12381_fp2 bls12381_g2_a bls12381_g2_b
        (X,Y,Z) P
End

Definition bls12381_g2_wire_point_def:
  bls12381_g2_wire_point (x,y) =
    if x = bls12381$f2zero /\ y = bls12381$f2zero then ECInfinity
    else ECAffine (fp2_of_pair bls12381_p x) (fp2_of_pair bls12381_p y)
End

Definition bls12381_g2_pair_def:
  bls12381_g2_pair u =
    (poly_coeff (GF bls12381_p) u 0, poly_coeff (GF bls12381_p) u 1)
End

Definition bls12381_g2_point_wire_def:
  (bls12381_g2_point_wire ECInfinity =
    (bls12381$f2zero,bls12381$f2zero)) /\
  (bls12381_g2_point_wire (ECAffine x y) =
    (bls12381_g2_pair x,bls12381_g2_pair y))
End

Theorem bls12381_g2_field[local]:
  Field bls12381_fp2
Proof
  metis_tac[bls12381_fp2_finite_field, FiniteField_def]
QED

Theorem bls12381_g2_group_is_group[local]:
  Group bls12381_g2_group
Proof
  metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem bls12381_g2_identity[local]:
  bls12381_g2_group.id = ECInfinity
Proof
  simp[bls12381_g2_group_def, sw_group_id]
QED

Theorem bls12381_g2_pair_rep:
  u IN bls12381_fp2.carrier ==>
  fp2_rep bls12381_p (bls12381_g2_pair u) u
Proof
  simp[bls12381_g2_pair_def, fp2_rep_bls12381_iff]
QED

Theorem bls12381_g2_pair_inverse:
  fp2_rep bls12381_p ab u ==> bls12381_g2_pair u = ab
Proof
  PairCases_on `ab` >>
  simp[bls12381_g2_pair_def, fp2_rep_bls12381_iff]
QED

Theorem bls12381_g2_coordinate_value:
  fp2_rep bls12381_p ab u ==> u = fp2_of_pair bls12381_p ab
Proof
  Cases_on `ab` >> simp[fp2_rep_def]
QED

Theorem bls12381_g2_coordinate_zero:
  fp2_rep bls12381_p ab u ==>
  (ab = bls12381$f2zero <=> u = bls12381_fp2.sum.id)
Proof
  metis_tac[fp2_rep_unique, fp2_rep_pair_unique, bls12381_f2zero_rep]
QED

Theorem bls12381_g2_coordinate_one:
  fp2_rep bls12381_p ab u ==>
  (ab = bls12381$f2one <=> u = bls12381_fp2.prod.id)
Proof
  metis_tac[fp2_rep_unique, fp2_rep_pair_unique, bls12381_f2one_rep]
QED

Theorem bls12381_g2_field_identities[local]:
  bls12381_fp2.sum.id = [] /\ bls12381_fp2.prod.id = [1]
Proof
  mp_tac bls12381_f2zero_rep >> mp_tac bls12381_f2one_rep >>
  simp[fp2_rep_def, bls12381Theory.f2zero_def,
       bls12381Theory.f2one_def]
QED

Theorem bls12381_g2_small_numerals[local]:
  bls12381_fp2.sum.exp bls12381_fp2.prod.id 2 =
    fp2_of_pair bls12381_p (2,0) /\
  bls12381_fp2.sum.exp bls12381_fp2.prod.id 3 =
    fp2_of_pair bls12381_p (3,0) /\
  bls12381_fp2.sum.exp bls12381_fp2.prod.id 4 =
    fp2_of_pair bls12381_p (4,0) /\
  bls12381_fp2.sum.exp bls12381_fp2.prod.id 8 =
    fp2_of_pair bls12381_p (8,0)
Proof
  rpt conj_tac >>
  rewrite_tac[monoidTheory.monoid_exp_def,
              bls12381_g2_field_identities] >>
  PURE_REWRITE_TAC
    [GSYM (Q.INST [`p` |-> `bls12381_p`] fp2_of_pair_zero),
     GSYM (Q.INST [`p` |-> `bls12381_p`] fp2_of_pair_one)] >>
  simp_tac arith_ss
    [numeralTheory.numeral_funpow, bls12381_fp2_def,
     bls12381_fp2_poly_def, fp2_of_pair_add,
     REWRITE_RULE [bls12381_p_def] bls12381_p_prime,
     GF_eval, bls12381_p_def]
QED

Theorem bls12381_g2_parameters:
  fp2_rep bls12381_p g2_b bls12381_g2_b /\
  fp2_of_pair bls12381_p (0,1) = [0;1]
Proof
  simp[g2_b_def, bls12381_g2_b_def, fp2_rep_def,
       fp2_of_pair_cases, bls12381_p_def]
QED

Theorem bls12381_g2_rep_member:
  bls12381_g2_rep p P ==> P IN bls12381_g2_group.carrier
Proof
  PairCases_on `p` >> rw[bls12381_g2_rep_def]
  >- simp[bls12381_g2_group_def, sw_group_carrier, sw_points_member,
          sw_on_curve_def] >>
  metis_tac[sw_projective_rep_member, bls12381_g2_group_def,
            sw_group_carrier]
QED

Theorem bls12381_g2_rep_unique:
  bls12381_g2_rep p P /\ bls12381_g2_rep p Q ==> P = Q
Proof
  PairCases_on `p` >> rw[bls12381_g2_rep_def] >>
  metis_tac[fp2_rep_unique, sw_projective_rep_unique]
QED

Theorem bls12381_g2_rep_infinity:
  bls12381_g2_rep (x,y,z) ECInfinity <=> z = bls12381$f2zero
Proof
  Cases_on `z = bls12381$f2zero` >> simp[bls12381_g2_rep_def] >>
  metis_tac[sw_projective_rep_infinity, bls12381_g2_field,
            fp2_rep_pair_unique, bls12381_f2zero_rep]
QED

Theorem bls12381_g2_zero_rep:
  bls12381_g2_rep g2_zero ECInfinity
Proof
  simp[g2_zero_def, bls12381_g2_rep_infinity]
QED

Theorem bls12381_g2_is_inf_correct:
  bls12381_g2_rep p P ==> (g2_is_inf p <=> P = ECInfinity)
Proof
  PairCases_on `p` >>
  metis_tac[g2_is_inf_def, bls12381_g2_rep_infinity,
            bls12381_g2_rep_unique]
QED

Theorem bls12381_g2_rep_finite_coordinates:
  bls12381_g2_rep (x,y,z) P /\ z <> bls12381$f2zero ==>
  fp2_rep bls12381_p x (fp2_of_pair bls12381_p x) /\
  fp2_rep bls12381_p y (fp2_of_pair bls12381_p y) /\
  fp2_rep bls12381_p z (fp2_of_pair bls12381_p z)
Proof
  PairCases_on `x` >> PairCases_on `y` >> PairCases_on `z` >>
  simp[bls12381_g2_rep_def, fp2_rep_def] >> metis_tac[]
QED

Theorem bls12381_g2_rep_affine:
  bls12381_g2_rep (x,y,z) (ECAffine u v) <=>
  ?X Y Z.
    fp2_rep bls12381_p x X /\ fp2_rep bls12381_p y Y /\
    fp2_rep bls12381_p z Z /\ Z <> bls12381_fp2.sum.id /\
    ECAffine u v IN bls12381_g2_group.carrier /\
    u = bls12381_fp2.prod.op X
      ((Invertibles bls12381_fp2.prod).inv Z) /\
    v = bls12381_fp2.prod.op Y
      ((Invertibles bls12381_fp2.prod).inv Z)
Proof
  Cases_on `z = bls12381$f2zero` >>
  simp[bls12381_g2_rep_def, sw_projective_rep_affine,
       bls12381_g2_group_def, sw_group_carrier, sw_points_member] >>
  metis_tac[bls12381_g2_coordinate_zero, fp2_rep_bls12381_carrier]
QED

Theorem bls12381_g2_from_to_affine:
  g2_to_affine (g2_from_affine (x,y)) = (x,y)
Proof
  rw[g2_from_affine_def, g2_zero_def, g2_to_affine_def,
     bls12381Theory.f2zero_def, bls12381Theory.f2one_def]
QED

Theorem bls12381_g2_projective_neg_rep[local]:
  !(r:'a field) a b x y z P.
  ShortWeierstrassCurve r a b /\ sw_projective_rep r a b (x,y,z) P ==>
  sw_projective_rep r a b (x,r.sum.inv y,z) (sw_neg r P)
Proof
  rpt gen_tac >> strip_tac >>
  `Field r` by fs[ShortWeierstrassCurve_def] >>
  `sw_on_curve r a b (sw_neg r P)` by
    metis_tac[sw_neg_on_curve, sw_projective_rep_def] >>
  Cases_on `P`
  >- (fs[sw_projective_rep_infinity] >>
      simp[sw_projective_rep_infinity, field_neg_element,
           field_neg_eq_zero]) >>
  fs[sw_projective_rep_affine, sw_neg_def] >>
  `(Invertibles r.prod).inv z IN r.carrier` by
    metis_tac[field_inv_element, field_nonzero_eq] >>
  metis_tac[field_mult_lneg, field_neg_element]
QED

Theorem bls12381_g2_neg_rep:
  bls12381_g2_rep p P ==>
  bls12381_g2_rep (g2_neg p) (bls12381_g2_group.inv P)
Proof
  Cases_on `p` >> rename1 `bls12381_g2_rep (x,yz) P` >>
  Cases_on `yz` >>
  rename1 `bls12381_g2_rep (x,y,z) P` >> strip_tac >>
  `P IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_rep_member] >>
  `bls12381_g2_group.inv P = sw_neg bls12381_fp2 P` by
    metis_tac[sw_group_inv, bls12381_g2_curve,
              bls12381_g2_group_def, sw_group_carrier] >>
  Cases_on `z = bls12381$f2zero`
  >- (fs[bls12381_g2_rep_def] >>
      simp[g2_neg_def, bls12381_g2_rep_def]) >>
  fs[bls12381_g2_rep_def, g2_neg_def] >>
  metis_tac[bls12381_f2neg_rep, bls12381_g2_projective_neg_rep,
            bls12381_g2_curve]
QED

Theorem bls12381_g2_affine_rep:
  fp2_rep bls12381_p x fx /\ fp2_rep bls12381_p y fy /\
  ECAffine fx fy IN bls12381_g2_group.carrier ==>
  bls12381_g2_rep (x,y,bls12381$f2one) (ECAffine fx fy)
Proof
  strip_tac >>
  `bls12381$f2one <> bls12381$f2zero` by
    simp[bls12381Theory.f2one_def, bls12381Theory.f2zero_def] >>
  `sw_projective_rep bls12381_fp2 bls12381_g2_a bls12381_g2_b
     (fx,fy,bls12381_fp2.prod.id) (ECAffine fx fy)` by
    metis_tac[sw_point_to_projective_rep, sw_point_to_projective_def,
              bls12381_g2_field, bls12381_g2_group_def,
              sw_group_carrier] >>
  simp[bls12381_g2_rep_def] >>
  metis_tac[bls12381_f2one_rep]
QED

Theorem bls12381_g2_generator_rep:
  bls12381_g2_rep g2_gen bls12381_g2_generator
Proof
  `bls12381_g2_generator IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_generator_member, bls12381_g2_group_def,
              sw_group_carrier] >>
  simp_tac std_ss [g2_gen_def, bls12381_g2_generator_def] >>
  irule bls12381_g2_affine_rep >>
  simp[fp2_rep_def, fp2_of_pair_cases, bls12381_p_def] >>
  metis_tac[bls12381_g2_generator_def]
QED

Theorem bls12381_g2_from_affine_rep:
  fp2_rep bls12381_p x fx /\ fp2_rep bls12381_p y fy /\
  bls12381_g2_wire_point (x,y) IN bls12381_g2_group.carrier ==>
  bls12381_g2_rep (g2_from_affine (x,y))
    (bls12381_g2_wire_point (x,y))
Proof
  strip_tac >>
  Cases_on `x = bls12381$f2zero /\ y = bls12381$f2zero`
  >- fs[g2_from_affine_def, bls12381_g2_wire_point_def,
        bls12381_g2_zero_rep] >>
  `bls12381_g2_wire_point (x,y) = ECAffine fx fy` by
    (fs[bls12381_g2_wire_point_def] >>
     metis_tac[bls12381_g2_coordinate_value]) >>
  asm_simp_tac std_ss [g2_from_affine_def] >>
  metis_tac[bls12381_g2_affine_rep]
QED

Theorem bls12381_g2_to_affine_correct:
  bls12381_g2_rep p P ==>
  g2_to_affine p = bls12381_g2_point_wire P
Proof
  Cases_on `p` >> rename1 `bls12381_g2_rep (x,yz) P` >>
  Cases_on `yz` >>
  rename1 `bls12381_g2_rep (x,y,z) P` >>
  strip_tac >> Cases_on `P`
  >- fs[bls12381_g2_rep_infinity, g2_to_affine_def,
        bls12381_g2_point_wire_def] >>
  rename1 `bls12381_g2_rep (x,y,z) (ECAffine u v)` >>
  `z <> bls12381$f2zero` by
    (strip_tac >> fs[bls12381_g2_rep_def]) >>
  qpat_x_assum `bls12381_g2_rep _ _` mp_tac >>
  rewrite_tac[bls12381_g2_rep_affine] >>
  disch_then (qx_choose_then `fx` (qx_choose_then `fy`
    (qx_choose_then `fz` strip_assume_tac))) >>
  `fx IN bls12381_fp2.carrier /\ fy IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  Cases_on `z = bls12381$f2one`
  >- (`fz = bls12381_fp2.prod.id` by
        metis_tac[bls12381_g2_coordinate_one] >>
      fs[field_inv_one, field_mult_rone, bls12381_g2_field,
         g2_to_affine_def, bls12381_g2_point_wire_def] >>
      metis_tac[bls12381_g2_pair_inverse]) >>
  `fp2_rep bls12381_p (bls12381$f2inv z)
     ((Invertibles bls12381_fp2.prod).inv fz)` by
    metis_tac[bls12381_f2inv_rep] >>
  `fp2_rep bls12381_p
     (bls12381$f2mul x (bls12381$f2inv z)) u /\
   fp2_rep bls12381_p
     (bls12381$f2mul y (bls12381$f2inv z)) v` by
    metis_tac[bls12381_f2mul_rep] >>
  simp[g2_to_affine_def, bls12381_g2_point_wire_def] >>
  metis_tac[bls12381_g2_pair_inverse]
QED

Theorem bls12381_g2_zero_affine_excluded[local]:
  !(r:'a field) a b.
  Field r /\ a IN r.carrier /\ b IN r.carrier /\ b <> r.sum.id ==>
  ~sw_on_curve r a b (ECAffine r.sum.id r.sum.id)
Proof
  rpt gen_tac >> strip_tac >>
  simp[sw_on_curve_def, sw_curve_rhs_def, field_zero_exp,
       field_mult_rzero, field_add_lzero, field_zero_element]
QED

Theorem bls12381_g2_affine_zero_not_member[local]:
  ~(ECAffine bls12381_fp2.sum.id bls12381_fp2.sum.id IN
    bls12381_g2_group.carrier)
Proof
  simp_tac std_ss [bls12381_g2_group_def, sw_group_carrier,
                   sw_points_member] >>
  irule bls12381_g2_zero_affine_excluded >>
  mp_tac bls12381_g2_curve >>
  simp[ShortWeierstrassCurve_def, bls12381_g2_b_def,
       bls12381_g2_field_identities]
QED

Theorem bls12381_g2_wire_roundtrip:
  P IN bls12381_g2_group.carrier ==>
  bls12381_g2_wire_point (bls12381_g2_point_wire P) = P
Proof
  Cases_on `P`
  >- simp[bls12381_g2_point_wire_def, bls12381_g2_wire_point_def] >>
  rename1 `ECAffine u v` >> strip_tac >>
  `u IN bls12381_fp2.carrier /\ v IN bls12381_fp2.carrier` by
    fs[bls12381_g2_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def] >>
  `fp2_rep bls12381_p (bls12381_g2_pair u) u /\
   fp2_rep bls12381_p (bls12381_g2_pair v) v` by
    metis_tac[bls12381_g2_pair_rep] >>
  `~(bls12381_g2_pair u = bls12381$f2zero /\
     bls12381_g2_pair v = bls12381$f2zero)` by
    metis_tac[bls12381_g2_coordinate_zero,
              bls12381_g2_affine_zero_not_member] >>
  fs[bls12381_g2_point_wire_def, bls12381_g2_wire_point_def] >>
  metis_tac[bls12381_g2_coordinate_value]
QED

Theorem bls12381_g2_normalize_rep:
  bls12381_g2_rep p P ==>
  bls12381_g2_rep (g2_from_affine (g2_to_affine p)) P
Proof
  strip_tac >>
  `P IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_rep_member] >>
  `g2_to_affine p = bls12381_g2_point_wire P` by
    metis_tac[bls12381_g2_to_affine_correct] >>
  `bls12381_g2_wire_point (g2_to_affine p) = P` by
    metis_tac[bls12381_g2_wire_roundtrip] >>
  Cases_on `P`
  >- fs[bls12381_g2_point_wire_def, g2_from_affine_def,
        bls12381_g2_zero_rep] >>
  rename1 `ECAffine u v` >>
  `u IN bls12381_fp2.carrier /\ v IN bls12381_fp2.carrier` by
    fs[bls12381_g2_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def] >>
  fs[bls12381_g2_point_wire_def] >>
  metis_tac[bls12381_g2_from_affine_rep, bls12381_g2_pair_rep]
QED

Overload "+"[local] = ``bls12381_fp2.sum.op``
Overload "-"[local] = ``\x y. bls12381_fp2.sum.op x (bls12381_fp2.sum.inv y)``
Overload "*"[local] = ``bls12381_fp2.prod.op``
Overload "**"[local] = ``bls12381_fp2.prod.exp``

Definition bls12381_g2_lower_def:
  bls12381_g2_lower (x,y,z) =
    (bls12381_g2_pair x,bls12381_g2_pair y,bls12381_g2_pair z)
End

Theorem bls12381_g2_pair_identities[local]:
  bls12381_g2_pair bls12381_fp2.sum.id = bls12381$f2zero /\
  bls12381_g2_pair bls12381_fp2.prod.id = bls12381$f2one
Proof
  metis_tac[bls12381_g2_pair_inverse, bls12381_f2zero_rep,
            bls12381_f2one_rep]
QED

Theorem bls12381_g2_pair_add[local]:
  x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier ==>
  bls12381$f2add (bls12381_g2_pair x) (bls12381_g2_pair y) =
    bls12381_g2_pair (x+y)
Proof
  metis_tac[bls12381_g2_pair_rep, bls12381_f2add_rep,
            bls12381_g2_pair_inverse]
QED

Theorem bls12381_g2_pair_sub[local]:
  x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier ==>
  bls12381$f2sub (bls12381_g2_pair x) (bls12381_g2_pair y) =
    bls12381_g2_pair (x-y)
Proof
  metis_tac[bls12381_g2_pair_rep, bls12381_f2sub_rep,
            bls12381_g2_pair_inverse]
QED

Theorem bls12381_g2_pair_mul[local]:
  x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier ==>
  bls12381$f2mul (bls12381_g2_pair x) (bls12381_g2_pair y) =
    bls12381_g2_pair (x*y)
Proof
  metis_tac[bls12381_g2_pair_rep, bls12381_f2mul_rep,
            bls12381_g2_pair_inverse]
QED

Theorem bls12381_g2_pair_sqr[local]:
  x IN bls12381_fp2.carrier ==>
  bls12381$f2sqr (bls12381_g2_pair x) = bls12381_g2_pair (x*x)
Proof
  metis_tac[bls12381_g2_pair_rep, bls12381_f2sqr_rep,
            bls12381_g2_pair_inverse]
QED

Theorem bls12381_g2_pair_muls[local]:
  x IN bls12381_fp2.carrier /\ s < bls12381_p ==>
  bls12381$f2muls (bls12381_g2_pair x) s =
    bls12381_g2_pair (fp2_of_pair bls12381_p (s,0) * x)
Proof
  strip_tac >>
  `fp2_rep bls12381_p (s,0) (fp2_of_pair bls12381_p (s,0))` by
    simp[fp2_rep_def, bls12381_p_def] >>
  `fp2_of_pair bls12381_p (s,0) IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier] >>
  metis_tac[bls12381_g2_pair_rep, bls12381_f2muls_rep,
            bls12381_g2_pair_inverse, field_mult_comm,
            bls12381_g2_field]
QED

Theorem bls12381_g2_lower_rep:
  sw_projective_rep bls12381_fp2 bls12381_g2_a bls12381_g2_b
    (x,y,z) P ==> bls12381_g2_rep (bls12381_g2_lower (x,y,z)) P
Proof
  strip_tac >>
  `x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier /\
   z IN bls12381_fp2.carrier` by
    fs[sw_projective_rep_def, sw_projective_valid_def] >>
  `fp2_rep bls12381_p (bls12381_g2_pair x) x /\
   fp2_rep bls12381_p (bls12381_g2_pair y) y /\
   fp2_rep bls12381_p (bls12381_g2_pair z) z` by
    metis_tac[bls12381_g2_pair_rep] >>
  Cases_on `z = bls12381_fp2.sum.id`
  >- (fs[sw_projective_rep_def, sw_projective_to_point_def] >>
      simp[bls12381_g2_lower_def, bls12381_g2_rep_def,
           bls12381_g2_pair_identities]) >>
  `bls12381_g2_pair z <> bls12381$f2zero` by
    metis_tac[bls12381_g2_coordinate_zero] >>
  simp[bls12381_g2_lower_def, bls12381_g2_rep_def] >>
  metis_tac[]
QED

Theorem bls12381_g2_lower_encode_rep:
  P IN bls12381_g2_group.carrier ==>
  bls12381_g2_rep
    (bls12381_g2_lower (sw_point_to_projective bls12381_fp2 P)) P
Proof
  strip_tac >>
  `sw_projective_rep bls12381_fp2 bls12381_g2_a bls12381_g2_b
     (sw_point_to_projective bls12381_fp2 P) P` by
    metis_tac[sw_point_to_projective_rep, bls12381_g2_field,
              bls12381_g2_group_def, sw_group_carrier] >>
  qabbrev_tac `xyz = sw_point_to_projective bls12381_fp2 P` >>
  PairCases_on `xyz` >> fs[markerTheory.Abbrev_def] >>
  metis_tac[bls12381_g2_lower_rep]
QED

Theorem bls12381_g2_lower_scale_rep:
  k IN bls12381_fp2.carrier /\ k <> bls12381_fp2.sum.id /\
  sw_projective_rep bls12381_fp2 bls12381_g2_a bls12381_g2_b q P ==>
  bls12381_g2_rep
    (bls12381_g2_lower (sw_projective_scale bls12381_fp2 k q)) P
Proof
  strip_tac >>
  `sw_projective_rep bls12381_fp2 bls12381_g2_a bls12381_g2_b
     (sw_projective_scale bls12381_fp2 k q) P` by
    metis_tac[sw_projective_rep_scale, bls12381_g2_field] >>
  qabbrev_tac `xyz = sw_projective_scale bls12381_fp2 k q` >>
  PairCases_on `xyz` >> fs[markerTheory.Abbrev_def] >>
  metis_tac[bls12381_g2_lower_rep]
QED

Theorem bls12381_g2_finite_scaled:
  bls12381_g2_rep p (ECAffine u v) ==>
  ?k. k IN bls12381_fp2.carrier /\ k <> bls12381_fp2.sum.id /\
      p = bls12381_g2_lower
        (sw_projective_scale bls12381_fp2 k (u,v,bls12381_fp2.prod.id))
Proof
  Cases_on `p` >>
  rename1 `bls12381_g2_rep (x,yz) (ECAffine u v)` >>
  Cases_on `yz` >>
  rename1 `bls12381_g2_rep (x,y,z) (ECAffine u v)` >>
  strip_tac >>
  `ECAffine u v IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_rep_member] >>
  `z <> bls12381$f2zero` by
    (strip_tac >> fs[bls12381_g2_rep_def]) >>
  qpat_x_assum `bls12381_g2_rep _ _` mp_tac >>
  asm_simp_tac std_ss [bls12381_g2_rep_def] >>
  disch_then (qx_choose_then `fx` (qx_choose_then `fy`
    (qx_choose_then `fz` strip_assume_tac))) >>
  `(x,y,z) = bls12381_g2_lower (fx,fy,fz)` by
    (simp[bls12381_g2_lower_def] >>
     metis_tac[bls12381_g2_pair_inverse]) >>
  `sw_projective_rep bls12381_fp2 bls12381_g2_a bls12381_g2_b
     (u,v,bls12381_fp2.prod.id) (ECAffine u v)` by
    metis_tac[sw_point_to_projective_rep, sw_point_to_projective_def,
              bls12381_g2_field, bls12381_g2_group_def,
              sw_group_carrier] >>
  `sw_projective_equiv bls12381_fp2
     (u,v,bls12381_fp2.prod.id) (fx,fy,fz)` by
    metis_tac[sw_projective_reps_equiv, bls12381_g2_field] >>
  metis_tac[sw_projective_equiv_def]
QED

Theorem bls12381_g2_pair_zero[local]:
  x IN bls12381_fp2.carrier ==>
  (bls12381_g2_pair x = bls12381$f2zero <=> x = bls12381_fp2.sum.id)
Proof
  metis_tac[bls12381_g2_pair_rep, bls12381_g2_coordinate_zero]
QED

Theorem bls12381_g2_pair_injective[local]:
  x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier ==>
  (bls12381_g2_pair x = bls12381_g2_pair y <=> x = y)
Proof
  metis_tac[bls12381_g2_pair_rep, fp2_rep_unique]
QED

Theorem bls12381_g2_scalar_carrier[local]:
  s < bls12381_p ==>
  fp2_of_pair bls12381_p (s,0) IN bls12381_fp2.carrier
Proof
  strip_tac >>
  `fp2_rep bls12381_p (s,0) (fp2_of_pair bls12381_p (s,0))` by
    simp[fp2_rep_def, bls12381_p_def] >>
  metis_tac[fp2_rep_bls12381_carrier]
QED

Theorem bls12381_g2_small_bounds[local]:
  2 < bls12381_p /\ 3 < bls12381_p /\
  4 < bls12381_p /\ 8 < bls12381_p
Proof
  simp[bls12381_p_def]
QED

val bls12381_g2_ring_ops =
  MATCH_MP sw_ring_ops bls12381_g2_field;

(* Closure obligations descend through nested field expressions. Scope the
   larger conditional-rewrite stack around the fully applied tactic. *)
fun bls12381_g2_field_simp rules goal ctxt =
  Lib.with_flag (Cond_rewr.stack_limit, 128)
    (fn () => asm_simp_tac std_ss rules goal ctxt) ();


Theorem bls12381_g2_double_polynomial:
  x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier /\
  z IN bls12381_fp2.carrier /\
  y <> bls12381_fp2.sum.id /\ z <> bls12381_fp2.sum.id ==>
  g2_double (bls12381_g2_lower (x,y,z)) =
    bls12381_g2_lower
      (bls12381_g1_double_polynomial (toRing bls12381_fp2) (x,y,z))
Proof
  strip_tac >>
  bls12381_g2_field_simp
    [bls12381_g2_lower_def, g2_double_def,
     bls12381_g1_double_polynomial_def, bls12381_g2_ring_ops,
     bls12381_g2_small_numerals, LET_THM,
     bls12381_g2_pair_zero, bls12381_g2_pair_sqr,
     bls12381_g2_pair_mul, bls12381_g2_pair_sub, bls12381_g2_pair_muls,
     bls12381_g2_scalar_carrier, bls12381_g2_small_bounds,
     field_mult_element, field_add_element, field_neg_element,
     bls12381_g2_field]
QED

Theorem bls12381_g2_add_polynomial:
  x1 IN bls12381_fp2.carrier /\ y1 IN bls12381_fp2.carrier /\
  z1 IN bls12381_fp2.carrier /\
  x2 IN bls12381_fp2.carrier /\ y2 IN bls12381_fp2.carrier /\
  z2 IN bls12381_fp2.carrier /\
  z1 <> bls12381_fp2.sum.id /\ z2 <> bls12381_fp2.sum.id /\
  x2 * z1 <> x1 * z2 ==>
  g2_add (bls12381_g2_lower (x1,y1,z1))
         (bls12381_g2_lower (x2,y2,z2)) =
    bls12381_g2_lower
      (bls12381_g1_add_polynomial (toRing bls12381_fp2)
        (x1,y1,z1) (x2,y2,z2))
Proof
  strip_tac >>
  bls12381_g2_field_simp
    [bls12381_g2_lower_def, g2_add_def,
     bls12381_g1_add_polynomial_def, bls12381_g2_ring_ops,
     bls12381_g2_small_numerals, LET_THM,
     bls12381_g2_pair_zero, bls12381_g2_pair_injective,
     bls12381_g2_pair_sqr, bls12381_g2_pair_mul,
     bls12381_g2_pair_sub, bls12381_g2_pair_muls,
     bls12381_g2_scalar_carrier, bls12381_g2_small_bounds,
     field_mult_element, field_add_element, field_neg_element,
     bls12381_g2_field]
QED
