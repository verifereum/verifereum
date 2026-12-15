(* Complete secp256k1 homogeneous group-operation and GLV refinement.
   k1_dbl_rep and k1_add_rep realize doubling and addition on represented
   points. k1_beta_scalar_rep identifies the coordinate endomorphism with
   multiplication by secp256k1_lambda; k1_endo_natural_reconstruct connects
   signed scalar splitting to modular reconstruction. k1_mul_rep proves
   executable multiplication by any natural scalar under k1_rep. *)

Theory secp256k1GroupCorrectness
Ancestors
  secp256k1 secp256k1Correctness secp256k1ScalarCorrectness
  secp256k1Endomorphism secp256k1Instance cofactorOneInstances
  namedPrimes namedPrimeFields fieldInstances ellipticCMMap ellipticTorsion
  shortWeierstrass shortWeierstrassGroup shortWeierstrassProjective
  field ring ringLib group arithmetic integer
Libs
  ringLib intLib

(* Representation and closure: full-group facts, valid triples and bounds. *)

Theorem k1_group_moduli_positive[local]:
  0 < secp256k1P /\ 1 < secp256k1P /\ 2 < secp256k1P /\
  3 < secp256k1P /\ 7 < secp256k1P /\
  0 < secp256k1N /\ 1 < secp256k1N
Proof
  EVAL_TAC
QED

Theorem k1_g1_is_group[local]:
  Group secp256k1_group
Proof
  metis_tac[secp256k1_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem k1_g1_identity[local]:
  secp256k1_group.id = ECInfinity
Proof
  simp[secp256k1_group_def, sw_group_id]
QED

Theorem k1_g1_no_two_torsion[local]:
  P IN secp256k1_group.carrier /\
  secp256k1_group.exp P 2 = ECInfinity ==> P = ECInfinity
Proof
  rewrite_tac[secp256k1_group_def, sw_group_carrier] >>
  metis_tac[secp256k1_no_two_torsion, secp256k1_group_def]
QED

Theorem k1_g1_exp_two[local]:
  P IN secp256k1_group.carrier ==>
  secp256k1_group.exp P 2 = secp256k1_group.op P P
Proof
  strip_tac >> `(2:num) = 1 + 1` by decide_tac >>
  metis_tac[group_exp_add, group_exp_1, k1_g1_is_group]
QED

Theorem k1_rep_curve[local]:
  k1_rep p P <=>
  sw_projective_on_curve secp256k1_base_field secp256k1_a secp256k1_b p /\
  sw_projective_to_point secp256k1_base_field p = P
Proof
  rewrite_tac[k1_rep_def] >> irule sw_projective_rep_iff_curve >>
  simp[secp256k1_base_field_field, secp256k1_base_field_def, GF_eval,
       secp256k1_a_def, secp256k1_b_def, secp256k1_p_def]
QED

Theorem k1_rep_nonzero_triple[local]:
  ~k1_rep (0,0,0) P
Proof
  simp[k1_rep_def, sw_projective_rep_def, sw_projective_valid_def,
       secp256k1_base_field_def, GF_eval]
QED

Theorem k1_dbl_canonical:
  FST (secp256k1$dbl p) < secp256k1P /\
  FST (SND (secp256k1$dbl p)) < secp256k1P /\
  SND (SND (secp256k1$dbl p)) < secp256k1P
Proof
  PairCases_on `p` >>
  simp[secp256k1Theory.dbl_def, LET_THM, k1_fsub_canonical,
       k1_fadd_canonical, k1_fmul_canonical]
QED

Theorem k1_add_canonical:
  FST (secp256k1$add p q) < secp256k1P /\
  FST (SND (secp256k1$add p q)) < secp256k1P /\
  SND (SND (secp256k1$add p q)) < secp256k1P
Proof
  PairCases_on `p` >> PairCases_on `q` >>
  simp[secp256k1Theory.add_def, LET_THM, k1_fsub_canonical,
       k1_fadd_canonical, k1_fmul_canonical]
QED

val k1_ring_ops = MATCH_MP sw_ring_ops secp256k1_base_field_field;

Theorem k1_ring_numeral[local]:
  ring_of_num (toRing secp256k1_base_field) n = n MOD secp256k1P
Proof
  simp_tac std_ss
    [k1_ring_ops, secp256k1_base_field_def, GF_one] >>
  simp[GF_property, add_mod_exp, GSYM (CONJUNCT1 k1_parameters),
       k1_group_moduli_positive]
QED

Theorem k1_ring_carrier[local]:
  x IN ring_carrier (toRing secp256k1_base_field) <=> x < secp256k1P
Proof
  simp[k1_ring_ops, k1_field_carrier]
QED

Theorem k1_field_add_closed[local]:
  secp256k1_base_field.sum.op x y < secp256k1P
Proof
  simp[GSYM k1_fadd_field, k1_fadd_canonical]
QED

Theorem k1_field_mul_closed[local]:
  secp256k1_base_field.prod.op x y < secp256k1P
Proof
  simp[GSYM k1_fmul_field, k1_fmul_canonical]
QED

Theorem k1_field_neg_closed[local]:
  x < secp256k1P ==> secp256k1_base_field.sum.inv x < secp256k1P
Proof
  metis_tac[secp256k1_base_field_field, field_neg_element, k1_field_carrier]
QED

val k1_ring_three = SIMP_RULE (srw_ss()) [secp256k1Theory.secp256k1P_def]
  (Q.INST [`n` |-> `3`] k1_ring_numeral);

val k1_ring_seven = SIMP_RULE (srw_ss()) [secp256k1Theory.secp256k1P_def]
  (Q.INST [`n` |-> `7`] k1_ring_numeral);

Theorem k1_b3_ring[local]:
  ring_mul (toRing secp256k1_base_field) 7 3 =
  ring_mul (toRing secp256k1_base_field)
    (ring_of_num (toRing secp256k1_base_field) 7)
    (ring_of_num (toRing secp256k1_base_field) 3)
Proof
  metis_tac[k1_ring_three, k1_ring_seven]
QED

(* Polynomial normal forms for the implementation formulas.  The ring
   argument is explicit: ordinary natural subtraction is not field subtraction. *)
Overload "+"[local] = ``ring_add (r:'a Ring)``
Overload "-"[local] =
  ``\x y. ring_add (r:'a Ring) x (ring_neg r y)``
Overload "*"[local] = ``ring_mul (r:'a Ring)``
Overload "**"[local] = ``ring_pow (r:'a Ring)``

Definition k1_rcb_double_def:
  k1_rcb_double (r:'a Ring) (x,y,z) =
    (ring_of_num r 2 * x * y * (y ** 2 - ring_of_num r 63 * z ** 2),
     y ** 4 - ring_of_num r 441 * z ** 4 + ring_of_num r 126 * x ** 3 * z,
     ring_of_num r 8 * y ** 3 * z)
End

Theorem k1_dbl_polynomial:
  !x y z. x < secp256k1P /\ y < secp256k1P /\ z < secp256k1P ==>
  secp256k1$dbl (x,y,z) =
    k1_rcb_double (toRing secp256k1_base_field) (x,y,z)
Proof
  rpt strip_tac >>
  simp_tac std_ss
    [k1_rcb_double_def, secp256k1Theory.dbl_def, LET_THM] >>
  asm_simp_tac std_ss
    [k1_fsub_field, k1_fadd_canonical, k1_fmul_canonical,
     k1_field_add_closed, k1_field_mul_closed,
     k1_field_neg_closed] >>
  rewrite_tac[k1_fadd_field, k1_fmul_field, secp256k1Theory.secp256k1b_def] >>
  rewrite_tac (map GSYM (CONJUNCTS k1_ring_ops)) >>
  rewrite_tac[k1_b3_ring] >>
  fs[GSYM k1_ring_carrier] >>
  qabbrev_tac `r = toRing secp256k1_base_field` >>
  ringLib.RING_TAC
QED

Theorem k1_dbl_denominator:
  x < secp256k1P /\ y < secp256k1P /\ z < secp256k1P ==>
  SND (SND (secp256k1$dbl (x,y,z))) =
  secp256k1_base_field.prod.op
    (secp256k1_base_field.prod.op 8 (secp256k1_base_field.prod.exp y 3)) z
Proof
  strip_tac >>
  asm_simp_tac std_ss [k1_dbl_polynomial, k1_rcb_double_def] >>
  simp_tac std_ss [k1_ring_numeral] >>
  rewrite_tac (CONJUNCTS k1_ring_ops) >>
  `8 MOD secp256k1P = 8` by EVAL_TAC >> asm_rewrite_tac[]
QED

Theorem k1_dbl_denominator_nonzero:
  x < secp256k1P /\ y < secp256k1P /\ z < secp256k1P /\ y <> 0 /\ z <> 0 ==>
  SND (SND (secp256k1$dbl (x,y,z))) <> 0
Proof
  strip_tac >> asm_simp_tac std_ss [k1_dbl_denominator] >>
  `8 IN secp256k1_base_field.carrier /\
   y IN secp256k1_base_field.carrier /\ z IN secp256k1_base_field.carrier /\
   8 <> secp256k1_base_field.sum.id /\ y <> secp256k1_base_field.sum.id /\
   z <> secp256k1_base_field.sum.id /\ secp256k1_base_field.sum.id = 0` by
    simp[k1_field_carrier, secp256k1_base_field_def, GF_eval,
         secp256k1Theory.secp256k1P_def] >>
  `secp256k1_base_field.prod.exp y 3 IN secp256k1_base_field.carrier /\
   secp256k1_base_field.prod.exp y 3 <> secp256k1_base_field.sum.id` by
    metis_tac[secp256k1_base_field_field, field_exp_element, field_exp_eq_zero,
              DECIDE ``(3:num) <> 0``] >>
  metis_tac[secp256k1_base_field_field, field_mult_element, field_mult_eq_zero]
QED

Theorem k1_rcb_double_infinity[local]:
  !(r:'a Ring) y.
  y IN ring_carrier r ==>
  k1_rcb_double r (ring_0 r,y,ring_0 r) =
    (ring_0 r,y ** 4,ring_0 r)
Proof
  simp[k1_rcb_double_def] >> ringLib.RING_TAC
QED

Theorem k1_dbl_infinity:
  y < secp256k1P ==>
  secp256k1$dbl (0,y,0) = (0,secp256k1_base_field.prod.exp y 4,0)
Proof
  strip_tac >> `0 < secp256k1P` by simp[k1_group_moduli_positive] >>
  asm_simp_tac std_ss [k1_dbl_polynomial] >>
  mp_tac (Q.SPECL [`toRing secp256k1_base_field`, `y`]
    (INST_TYPE [alpha |-> ``:num``] k1_rcb_double_infinity)) >>
  simp[k1_ring_ops, k1_field_carrier, secp256k1_base_field_def,
       GF_eval, GSYM (CONJUNCT1 k1_parameters)]
QED

Theorem k1_field_power_closed[local]:
  y < secp256k1P ==> secp256k1_base_field.prod.exp y n < secp256k1P
Proof
  metis_tac[secp256k1_base_field_field, field_exp_element, k1_field_carrier]
QED

Theorem k1_field_power_nonzero[local]:
  y < secp256k1P /\ y <> 0 /\ n <> 0 ==>
  secp256k1_base_field.prod.exp y n <> 0
Proof
  metis_tac[secp256k1_base_field_field, field_exp_eq_zero,
            k1_field_carrier, k1_field_identities]
QED

Theorem k1_dbl_infinity_rep:
  k1_rep p ECInfinity ==> k1_rep (secp256k1$dbl p) ECInfinity
Proof
  PairCases_on `p` >> simp_tac std_ss [k1_rep_infinity] >>
  strip_tac >> gvs[] >>
  asm_simp_tac std_ss [k1_dbl_infinity, k1_rep_infinity] >>
  metis_tac[k1_field_power_closed, k1_field_power_nonzero,
            DECIDE ``(4:num) <> 0``]
QED

Theorem k1_rep_zero_denominator[local]:
  k1_rep (x,y,0) P ==> P = ECInfinity
Proof
  simp_tac std_ss
    [k1_rep_def, sw_projective_rep_def, sw_projective_to_point_def,
     k1_field_identities] >>
  metis_tac[]
QED

Theorem k1_dbl_nonzero_triple:
  k1_rep p P ==> secp256k1$dbl p <> (0,0,0)
Proof
  PairCases_on `p` >> strip_tac >>
  `p1 <> 0` by metis_tac[k1_rep_ordinate_nonzero] >>
  `p0 < secp256k1P /\ p1 < secp256k1P /\ p2 < secp256k1P` by
    metis_tac[k1_rep_canonical] >>
  Cases_on `p2 = 0`
  >- (gvs[] >>
      `P = ECInfinity` by metis_tac[k1_rep_zero_denominator] >>
      `k1_rep (secp256k1$dbl (p0,p1,0)) ECInfinity` by
        metis_tac[k1_dbl_infinity_rep] >>
      metis_tac[k1_rep_nonzero_triple]) >>
  `SND (SND (secp256k1$dbl (p0,p1,p2))) <> 0` by
    metis_tac[k1_dbl_denominator_nonzero] >>
  CCONTR_TAC >> fs[]
QED

Definition k1_rcb_add_def:
  k1_rcb_add (r:'a Ring) (x1,y1,z1) (x2,y2,z2) =
    let A = x1 * y2 + y1 * x2;
        B = x1 * z2 + z1 * x2;
        C = y1 * z2 + z1 * y2;
        T = x1 * x2;
        U = y1 * y2;
        V = z1 * z2
    in
      (A * (U - ring_of_num r 21 * V) - ring_of_num r 21 * B * C,
       U ** 2 - ring_of_num r 441 * V ** 2 + ring_of_num r 63 * T * B,
       C * (U + ring_of_num r 21 * V) + ring_of_num r 3 * A * T)
End

Theorem k1_add_polynomial:
  !x1 y1 z1 x2 y2 z2.
  x1 < secp256k1P /\ y1 < secp256k1P /\ z1 < secp256k1P /\
  x2 < secp256k1P /\ y2 < secp256k1P /\ z2 < secp256k1P ==>
  secp256k1$add (x1,y1,z1) (x2,y2,z2) =
    k1_rcb_add (toRing secp256k1_base_field) (x1,y1,z1) (x2,y2,z2)
Proof
  rpt strip_tac >>
  simp_tac std_ss [k1_rcb_add_def, secp256k1Theory.add_def, LET_THM] >>
  asm_simp_tac std_ss
    [k1_fsub_field, k1_fadd_canonical, k1_fmul_canonical,
     k1_field_add_closed, k1_field_mul_closed,
     k1_field_neg_closed] >>
  rewrite_tac[k1_fadd_field, k1_fmul_field, secp256k1Theory.secp256k1b_def] >>
  rewrite_tac (map GSYM (CONJUNCTS k1_ring_ops)) >>
  rewrite_tac[k1_b3_ring] >>
  fs[GSYM k1_ring_carrier] >>
  qabbrev_tac `r = toRing secp256k1_base_field` >>
  ringLib.RING_TAC
QED

Theorem k1_rcb_add_self:
  !(r:'a Ring) x y z.
  x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
  y ** 2 * z = x ** 3 + ring_of_num r 7 * z ** 3 ==>
  k1_rcb_add r (x,y,z) (x,y,z) = k1_rcb_double r (x,y,z)
Proof
  simp[k1_rcb_add_def, k1_rcb_double_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >| [
    ringLib.RING_USING_TAC [],
    ringLib.RING_USING_TAC [],
    ringLib.RING_TAC
  ]
QED

Theorem k1_rep_equation[local]:
  k1_rep (x,y,z) P ==>
  secp256k1_base_field.prod.op (secp256k1_base_field.prod.exp y 2) z =
  secp256k1_base_field.sum.op (secp256k1_base_field.prod.exp x 3)
    (secp256k1_base_field.prod.op 7 (secp256k1_base_field.prod.exp z 3))
Proof
  strip_tac >>
  `x < secp256k1P` by metis_tac[k1_rep_canonical] >>
  `secp256k1_base_field.prod.exp x 3 < secp256k1P` by
    metis_tac[k1_field_power_closed] >>
  fs[k1_rep_curve, sw_projective_on_curve_def,
     secp256k1_a_def, secp256k1_b_def, secp256k1_base_field_def, GF_eval,
     GSYM (CONJUNCT1 k1_parameters)]
QED

Theorem k1_rcb_double_tangent[local]:
  !(r:'a Ring) u v di.
  u IN ring_carrier r /\ v IN ring_carrier r /\ di IN ring_carrier r /\
  v ** 2 = u ** 3 + ring_of_num r 7 /\
  (ring_of_num r 2 * v) * di = ring_1 r ==>
  let m = ring_of_num r 3 * u ** 2 * di;
      xx = m ** 2 - u - u;
      yy = m * (u - xx) - v;
      d = ring_of_num r 8 * v ** 3
  in k1_rcb_double r (u,v,ring_1 r) = (d * xx,d * yy,d)
Proof
  simp[k1_rcb_double_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >| [
    ringLib.RING_TAC,
    ringLib.RING_TAC,
    ringLib.RING_USING_TAC []
  ]
QED

Theorem k1_rcb_double_scale[local]:
  !(r:'a Ring) k x y z.
  k IN ring_carrier r /\ x IN ring_carrier r /\
  y IN ring_carrier r /\ z IN ring_carrier r ==>
  k1_rcb_double r (k * x,k * y,k * z) =
    (k ** 4 * FST (k1_rcb_double r (x,y,z)),
     k ** 4 * FST (SND (k1_rcb_double r (x,y,z))),
     k ** 4 * SND (SND (k1_rcb_double r (x,y,z))))
Proof
  simp[k1_rcb_double_def] >> ringLib.RING_TAC
QED

(* Doubling chart: specialize the polynomial identities to the base field,
   prove the affine operation, then lift it through homogeneous scaling. *)

val k1_rcb_double_tangent_field =
  SIMP_RULE std_ss [k1_field_identities, k1_field_carrier]
    (SIMP_RULE std_ss (CONJUNCTS k1_ring_ops)
      (SIMP_RULE (srw_ss()) [k1_ring_numeral, secp256k1Theory.secp256k1P_def]
        (Q.SPEC `toRing secp256k1_base_field`
          (INST_TYPE [alpha |-> ``:num``] k1_rcb_double_tangent))));

Theorem k1_encode_rep[local]:
  P IN secp256k1_group.carrier ==>
  k1_rep (sw_point_to_projective secp256k1_base_field P) P
Proof
  rewrite_tac[k1_rep_def, secp256k1_group_def, sw_group_carrier] >>
  metis_tac[sw_point_to_projective_rep, secp256k1_base_field_field]
QED

Theorem k1_affine_rep[local]:
  ECAffine u v IN secp256k1_group.carrier ==>
  k1_rep (u,v,1) (ECAffine u v)
Proof
  mp_tac (Q.INST [`P` |-> `ECAffine u v`] k1_encode_rep) >>
  simp[sw_point_to_projective_def, k1_field_identities]
QED

Theorem k1_field_one_power[local]:
  secp256k1_base_field.prod.exp 1 n = 1
Proof
  metis_tac[secp256k1_base_field_field, field_one_exp, k1_field_identities]
QED

Theorem k1_affine_curve[local]:
  ECAffine u v IN secp256k1_group.carrier ==>
  u < secp256k1P /\ v < secp256k1P /\
  secp256k1_base_field.prod.exp v 2 =
    secp256k1_base_field.sum.op (secp256k1_base_field.prod.exp u 3) 7
Proof
  strip_tac >>
  `k1_rep (u,v,1) (ECAffine u v)` by metis_tac[k1_affine_rep] >>
  `u < secp256k1P /\ v < secp256k1P` by metis_tac[k1_rep_canonical] >>
  `secp256k1_base_field.prod.op (secp256k1_base_field.prod.exp v 2) 1 =
   secp256k1_base_field.sum.op (secp256k1_base_field.prod.exp u 3)
     (secp256k1_base_field.prod.op 7 (secp256k1_base_field.prod.exp 1 3))` by
    metis_tac[k1_rep_equation] >>
  `secp256k1_base_field.prod.exp v 2 < secp256k1P` by
    metis_tac[k1_field_power_closed] >>
  fs[k1_field_one_power, secp256k1_base_field_def, GF_eval,
     GSYM (CONJUNCT1 k1_parameters)]
QED

Theorem k1_field_product_nonzero[local]:
  x < secp256k1P /\ y < secp256k1P /\ x <> 0 /\ y <> 0 ==>
  secp256k1_base_field.prod.op x y <> 0
Proof
  metis_tac[secp256k1_base_field_field, field_mult_eq_zero,
            k1_field_carrier, k1_field_identities]
QED

Theorem k1_affine_not_vertical[local]:
  ECAffine u v IN secp256k1_group.carrier ==>
  v <> secp256k1_base_field.sum.inv v
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `secp256k1_group.exp (ECAffine u v) 2 = ECInfinity` by
   (asm_simp_tac std_ss [k1_g1_exp_two] >>
    simp[secp256k1_group_def, sw_group_def, sw_add_def]) >>
  metis_tac[k1_g1_no_two_torsion, sw_point_distinct]
QED

val k1_field_num_two = SIMP_RULE std_ss [k1_ring_ops]
  (SIMP_RULE (srw_ss()) [secp256k1Theory.secp256k1P_def]
    (Q.INST [`n` |-> `2`] k1_ring_numeral));
val k1_field_num_three =
  SIMP_RULE std_ss [k1_ring_ops] k1_ring_three;

Theorem k1_slope_self[local]:
  sw_slope secp256k1_base_field secp256k1_a u v u v =
  secp256k1_base_field.prod.op
    (secp256k1_base_field.prod.op 3 (secp256k1_base_field.prod.exp u 2))
    (secp256k1_base_field.prod.inv (secp256k1_base_field.prod.op 2 v))
Proof
  simp[sw_slope_def, secp256k1_a_def,
       k1_field_num_two, k1_field_num_three,
       secp256k1_base_field_def, GF_eval]
QED

Theorem k1_field_mul_one[local]:
  x < secp256k1P ==> secp256k1_base_field.prod.op x 1 = x
Proof
  simp[secp256k1_base_field_def, GF_eval, GSYM (CONJUNCT1 k1_parameters)]
QED

Theorem k1_dbl_affine_scale[local]:
  ECAffine u v IN secp256k1_group.carrier ==>
  secp256k1$dbl (u,v,1) =
  sw_projective_scale secp256k1_base_field
    (secp256k1_base_field.prod.op 8 (secp256k1_base_field.prod.exp v 3))
    (sw_point_to_projective secp256k1_base_field
      (secp256k1_group.op (ECAffine u v) (ECAffine u v)))
Proof
  strip_tac >>
  `u < secp256k1P /\ v < secp256k1P /\
   secp256k1_base_field.prod.exp v 2 =
     secp256k1_base_field.sum.op (secp256k1_base_field.prod.exp u 3) 7` by
    metis_tac[k1_affine_curve] >>
  `v <> 0` by metis_tac[k1_affine_ordinate_nonzero] >>
  `v <> secp256k1_base_field.sum.inv v` by
    metis_tac[k1_affine_not_vertical] >>
  `secp256k1_base_field.prod.op 2 v IN secp256k1_base_field.carrier /\
   secp256k1_base_field.prod.op 2 v <> secp256k1_base_field.sum.id` by
   (simp_tac std_ss [k1_field_carrier, k1_field_identities,
                    k1_field_mul_closed] >>
    irule k1_field_product_nonzero >> simp[k1_group_moduli_positive]) >>
  `secp256k1_base_field.prod.inv (secp256k1_base_field.prod.op 2 v) < secp256k1P /\
   secp256k1_base_field.prod.op (secp256k1_base_field.prod.op 2 v)
     (secp256k1_base_field.prod.inv (secp256k1_base_field.prod.op 2 v)) = 1` by
    metis_tac[sw_field_prod_inv, secp256k1_base_field_field,
              k1_field_carrier, k1_field_identities] >>
  mp_tac (Q.SPECL
    [`u`, `v`, `secp256k1_base_field.prod.inv (secp256k1_base_field.prod.op 2 v)`]
    k1_rcb_double_tangent_field) >>
  asm_simp_tac std_ss
    [LET_THM, k1_dbl_polynomial, k1_group_moduli_positive,
     secp256k1_group_def, sw_group_op, sw_add_def, k1_slope_self,
     sw_add_x_def, sw_add_y_def, sw_point_to_projective_def,
     sw_projective_scale_def, k1_field_identities,
     k1_field_mul_one, k1_field_mul_closed]
QED

Theorem k1_scale_projections[local]:
  sw_projective_scale (r:'a field) k p =
    (r.prod.op k (FST p), r.prod.op k (FST (SND p)),
     r.prod.op k (SND (SND p)))
Proof
  PairCases_on `p` >> simp[sw_projective_scale_def]
QED

val k1_rcb_double_scale_field =
  SIMP_RULE std_ss [k1_field_carrier]
    (SIMP_RULE std_ss (CONJUNCTS k1_ring_ops)
      (Q.SPEC `toRing secp256k1_base_field`
        (INST_TYPE [alpha |-> ``:num``] k1_rcb_double_scale)));

Theorem k1_dbl_scale:
  k < secp256k1P /\ x < secp256k1P /\ y < secp256k1P /\ z < secp256k1P ==>
  secp256k1$dbl (sw_projective_scale secp256k1_base_field k (x,y,z)) =
  sw_projective_scale secp256k1_base_field (secp256k1_base_field.prod.exp k 4)
    (secp256k1$dbl (x,y,z))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`k`, `x`, `y`, `z`] k1_rcb_double_scale_field) >>
  asm_simp_tac std_ss
    [k1_scale_projections, k1_dbl_polynomial,
     k1_field_mul_closed]
QED

Theorem k1_projective_scale_rep[local]:
  k < secp256k1P /\ k <> 0 /\ k1_rep p P ==>
  k1_rep (sw_projective_scale secp256k1_base_field k p) P
Proof
  metis_tac[k1_rep_scale]
QED

Theorem k1_dbl_affine_rep[local]:
  ECAffine u v IN secp256k1_group.carrier ==>
  k1_rep (secp256k1$dbl (u,v,1))
    (secp256k1_group.op (ECAffine u v) (ECAffine u v))
Proof
  strip_tac >>
  `u < secp256k1P /\ v < secp256k1P` by metis_tac[k1_affine_curve] >>
  `v <> 0` by metis_tac[k1_affine_ordinate_nonzero] >>
  `secp256k1_base_field.prod.exp v 3 < secp256k1P /\
   secp256k1_base_field.prod.exp v 3 <> 0` by
    metis_tac[k1_field_power_closed, k1_field_power_nonzero,
              DECIDE ``(3:num) <> 0``] >>
  `8 < secp256k1P /\ (8:num) <> 0` by simp[secp256k1Theory.secp256k1P_def] >>
  `secp256k1_base_field.prod.op 8 (secp256k1_base_field.prod.exp v 3) < secp256k1P /\
   secp256k1_base_field.prod.op 8 (secp256k1_base_field.prod.exp v 3) <> 0` by
    metis_tac[k1_field_product_nonzero, k1_field_mul_closed] >>
  `secp256k1_group.op (ECAffine u v) (ECAffine u v)
     IN secp256k1_group.carrier` by
    metis_tac[k1_g1_is_group, group_op_element] >>
  asm_simp_tac std_ss [k1_dbl_affine_scale] >>
  irule k1_projective_scale_rep >> asm_rewrite_tac[] >>
  irule k1_encode_rep >> asm_rewrite_tac[]
QED

Theorem k1_dbl_rep:
  k1_rep p P ==>
  k1_rep (secp256k1$dbl p) (secp256k1_group.op P P)
Proof
  Cases_on `P`
  >- (simp_tac std_ss [secp256k1_group_def, sw_group_op, sw_add_def] >>
      metis_tac[k1_dbl_infinity_rep]) >>
  rename1 `k1_rep p (ECAffine u v)` >> strip_tac >>
  `ECAffine u v IN secp256k1_group.carrier` by
    metis_tac[k1_rep_member] >>
  `k1_rep (u,v,1) (ECAffine u v)` by metis_tac[k1_affine_rep] >>
  `sw_projective_equiv secp256k1_base_field (u,v,1) p` by
    metis_tac[k1_reps_equivalent] >>
  fs[sw_projective_equiv_def, k1_field_carrier, k1_field_identities] >>
  rename1 `p = sw_projective_scale secp256k1_base_field k (u,v,1)` >>
  `u < secp256k1P /\ v < secp256k1P` by metis_tac[k1_affine_curve] >>
  `secp256k1$dbl (sw_projective_scale secp256k1_base_field k (u,v,1)) =
   sw_projective_scale secp256k1_base_field (secp256k1_base_field.prod.exp k 4)
     (secp256k1$dbl (u,v,1))` by
   (irule k1_dbl_scale >> simp[k1_group_moduli_positive]) >>
  asm_rewrite_tac[] >> irule k1_projective_scale_rep >>
  asm_simp_tac std_ss
    [k1_field_power_closed, k1_field_power_nonzero,
     k1_dbl_affine_rep]
QED

(* In the secant chart the last identity is the completeness witness:
   Z/(x2-x1)^3 is the ordinate of P-Q.  A rational affine point with zero
   ordinate would be nontrivial two-torsion, excluded above using the
   upstream full-curve two-torsion theorem. *)
Theorem k1_rcb_add_secant[local]:
  !(r:'a Ring) x1 y1 x2 y2 di.
  x1 IN ring_carrier r /\ y1 IN ring_carrier r /\
  x2 IN ring_carrier r /\ y2 IN ring_carrier r /\ di IN ring_carrier r /\
  y1 ** 2 = x1 ** 3 + ring_of_num r 7 /\
  y2 ** 2 = x2 ** 3 + ring_of_num r 7 /\
  (x2 - x1) * di = ring_1 r ==>
  let m = (y2 - y1) * di;
      xx = m ** 2 - x1 - x2;
      yy = m * (x1 - xx) - y1;
      mn = (ring_neg r y2 - y1) * di;
      rx = mn ** 2 - x1 - x2;
      ry = mn * (x1 - rx) - y1;
      rr = k1_rcb_add r (x1,y1,ring_1 r) (x2,y2,ring_1 r)
  in
    FST rr = SND (SND rr) * xx /\
    FST (SND rr) = SND (SND rr) * yy /\
    SND (SND rr) * di ** 3 = ry
Proof
  simp[k1_rcb_add_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >> ringLib.RING_TAC
QED

Theorem k1_rcb_add_scale[local]:
  !(r:'a Ring) k l x1 y1 z1 x2 y2 z2.
  k IN ring_carrier r /\ l IN ring_carrier r /\
  x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ z1 IN ring_carrier r /\
  x2 IN ring_carrier r /\ y2 IN ring_carrier r /\ z2 IN ring_carrier r ==>
  let rr = k1_rcb_add r (x1,y1,z1) (x2,y2,z2);
      d = k ** 2 * l ** 2
  in
    k1_rcb_add r (k * x1,k * y1,k * z1) (l * x2,l * y2,l * z2) =
      (d * FST rr,d * FST (SND rr),d * SND (SND rr))
Proof
  simp[k1_rcb_add_def, LET_THM] >> ringLib.RING_TAC
QED

Theorem k1_rcb_add_comm[local]:
  !(r:'a Ring) x1 y1 z1 x2 y2 z2.
  x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ z1 IN ring_carrier r /\
  x2 IN ring_carrier r /\ y2 IN ring_carrier r /\ z2 IN ring_carrier r ==>
  k1_rcb_add r (x1,y1,z1) (x2,y2,z2) =
    k1_rcb_add r (x2,y2,z2) (x1,y1,z1)
Proof
  simp[k1_rcb_add_def, LET_THM] >> ringLib.RING_TAC
QED

Theorem k1_rcb_add_infinity[local]:
  !(r:'a Ring) a x y z.
  a IN ring_carrier r /\ x IN ring_carrier r /\
  y IN ring_carrier r /\ z IN ring_carrier r ==>
  let d = a ** 2 * y
  in k1_rcb_add r (ring_0 r,a,ring_0 r) (x,y,z) =
       (d * x,d * y,d * z)
Proof
  simp[k1_rcb_add_def, LET_THM] >> ringLib.RING_TAC
QED

Theorem k1_rcb_add_opposite[local]:
  !(r:'a Ring) x y.
  x IN ring_carrier r /\ y IN ring_carrier r ==>
  k1_rcb_add r (x,y,ring_1 r) (x,ring_neg r y,ring_1 r) =
    (ring_0 r,FST (SND (k1_rcb_double r (x,y,ring_1 r))),ring_0 r)
Proof
  simp[k1_rcb_add_def, k1_rcb_double_def, LET_THM] >>
  ringLib.RING_TAC
QED

Theorem k1_neg_member[local]:
  P IN secp256k1_group.carrier ==>
  sw_neg secp256k1_base_field P IN secp256k1_group.carrier
Proof
  rewrite_tac[secp256k1_group_def, sw_group_carrier] >>
  metis_tac[sw_neg_mem, secp256k1_curve]
QED

Theorem k1_field_difference_nonzero[local]:
  x < secp256k1P /\ y < secp256k1P /\ x <> y ==>
  secp256k1_base_field.sum.op x (secp256k1_base_field.sum.inv y) <> 0
Proof
  strip_tac >>
  `x IN secp256k1_base_field.carrier /\ y IN secp256k1_base_field.carrier` by
    simp[k1_field_carrier] >>
  CCONTR_TAC >>
  `secp256k1_base_field.sum.inv y = secp256k1_base_field.sum.inv x` by
    metis_tac[secp256k1_base_field_field, field_add_eq_zero,
              field_neg_element, k1_field_identities] >>
  metis_tac[secp256k1_base_field_field, field_neg_eq]
QED

val k1_rcb_add_secant_field =
  SIMP_RULE std_ss [k1_field_identities, k1_field_carrier]
    (SIMP_RULE std_ss (CONJUNCTS k1_ring_ops)
      (SIMP_RULE (srw_ss()) [k1_ring_numeral, secp256k1Theory.secp256k1P_def]
        (Q.SPEC `toRing secp256k1_base_field`
          (INST_TYPE [alpha |-> ``:num``] k1_rcb_add_secant))));

Theorem k1_field_mul_zero[local]:
  secp256k1_base_field.prod.op 0 x = 0 /\
  secp256k1_base_field.prod.op x 0 = 0
Proof
  simp[secp256k1_base_field_def, GF_eval]
QED

Theorem k1_triple_projections[local]:
  (p:'a # 'b # 'c) = q <=>
  FST p = FST q /\
  FST (SND p) = FST (SND q) /\ SND (SND p) = SND (SND q)
Proof
  PairCases_on `p` >> PairCases_on `q` >> simp[]
QED

Theorem k1_add_distinct_rep[local]:
  ECAffine x1 y1 IN secp256k1_group.carrier /\
  ECAffine x2 y2 IN secp256k1_group.carrier /\ x1 <> x2 ==>
  k1_rep (secp256k1$add (x1,y1,1) (x2,y2,1))
    (secp256k1_group.op (ECAffine x1 y1) (ECAffine x2 y2))
Proof
  strip_tac >>
  `x1 < secp256k1P /\ y1 < secp256k1P /\
   secp256k1_base_field.prod.exp y1 2 =
     secp256k1_base_field.sum.op (secp256k1_base_field.prod.exp x1 3) 7` by
    metis_tac[k1_affine_curve] >>
  `x2 < secp256k1P /\ y2 < secp256k1P /\
   secp256k1_base_field.prod.exp y2 2 =
     secp256k1_base_field.sum.op (secp256k1_base_field.prod.exp x2 3) 7` by
    metis_tac[k1_affine_curve] >>
  qabbrev_tac
    `di = secp256k1_base_field.prod.inv
      (secp256k1_base_field.sum.op x2 (secp256k1_base_field.sum.inv x1))` >>
  qabbrev_tac `m = sw_slope secp256k1_base_field secp256k1_a x1 y1 x2 y2` >>
  qabbrev_tac `xp = sw_add_x secp256k1_base_field m x1 x2` >>
  qabbrev_tac `yp = sw_add_y secp256k1_base_field m x1 y1 xp` >>
  qabbrev_tac
    `mn = sw_slope secp256k1_base_field secp256k1_a x1 y1 x2
      (secp256k1_base_field.sum.inv y2)` >>
  qabbrev_tac `xm = sw_add_x secp256k1_base_field mn x1 x2` >>
  qabbrev_tac `ym = sw_add_y secp256k1_base_field mn x1 y1 xm` >>
  qabbrev_tac `rr = secp256k1$add (x1,y1,1) (x2,y2,1)` >>
  `secp256k1_group.op (ECAffine x1 y1) (ECAffine x2 y2) = ECAffine xp yp /\
   secp256k1_group.op (ECAffine x1 y1)
     (sw_neg secp256k1_base_field (ECAffine x2 y2)) = ECAffine xm ym` by
    simp[secp256k1_group_def, sw_group_op, sw_add_def, sw_neg_def,
         Abbr `m`, Abbr `xp`, Abbr `yp`, Abbr `mn`, Abbr `xm`, Abbr `ym`] >>
  `secp256k1_base_field.sum.op x2 (secp256k1_base_field.sum.inv x1)
     IN secp256k1_base_field.carrier /\
   secp256k1_base_field.sum.op x2 (secp256k1_base_field.sum.inv x1) <>
     secp256k1_base_field.sum.id` by
   (simp_tac std_ss
      [k1_field_carrier, k1_field_identities, k1_field_add_closed] >>
    irule k1_field_difference_nonzero >>
    asm_rewrite_tac[] >> metis_tac[]) >>
  `di < secp256k1P /\
   secp256k1_base_field.prod.op
     (secp256k1_base_field.sum.op x2 (secp256k1_base_field.sum.inv x1)) di = 1` by
   (qunabbrev_tac `di` >>
    metis_tac[sw_field_prod_inv, secp256k1_base_field_field,
              k1_field_carrier, k1_field_identities]) >>
  `FST rr = secp256k1_base_field.prod.op (SND (SND rr)) xp /\
   FST (SND rr) = secp256k1_base_field.prod.op (SND (SND rr)) yp /\
   secp256k1_base_field.prod.op (SND (SND rr))
     (secp256k1_base_field.prod.exp di 3) = ym` by
   (mp_tac (Q.SPECL [`x1`, `y1`, `x2`, `y2`, `di`]
      k1_rcb_add_secant_field) >>
    asm_simp_tac std_ss
      [LET_THM, Abbr `rr`, Abbr `m`, Abbr `xp`, Abbr `yp`,
       Abbr `mn`, Abbr `xm`, Abbr `ym`, Abbr `di`,
       sw_slope_def, sw_add_x_def, sw_add_y_def,
       k1_add_polynomial, k1_group_moduli_positive]) >>
  `sw_neg secp256k1_base_field (ECAffine x2 y2)
     IN secp256k1_group.carrier` by metis_tac[k1_neg_member] >>
  `ECAffine xm ym IN secp256k1_group.carrier` by
    metis_tac[k1_g1_is_group, group_op_element] >>
  `ym <> 0` by metis_tac[k1_affine_ordinate_nonzero] >>
  `SND (SND rr) <> 0` by (CCONTR_TAC >> fs[k1_field_mul_zero]) >>
  `SND (SND rr) < secp256k1P` by
   (qunabbrev_tac `rr` >> simp_tac std_ss [k1_add_canonical]) >>
  `ECAffine xp yp IN secp256k1_group.carrier` by
    metis_tac[k1_g1_is_group, group_op_element] >>
  `k1_rep (xp,yp,1) (ECAffine xp yp)` by metis_tac[k1_affine_rep] >>
  `k1_rep
     (sw_projective_scale secp256k1_base_field (SND (SND rr)) (xp,yp,1))
     (ECAffine xp yp)` by
   (irule k1_projective_scale_rep >> asm_rewrite_tac[]) >>
  `rr = sw_projective_scale secp256k1_base_field (SND (SND rr)) (xp,yp,1)` by
    asm_simp_tac std_ss
      [k1_triple_projections, k1_scale_projections,
       k1_field_mul_one] >>
  metis_tac[]
QED

val k1_rcb_add_self_field =
  SIMP_RULE std_ss [k1_field_carrier]
    (SIMP_RULE std_ss (CONJUNCTS k1_ring_ops)
      (SIMP_RULE (srw_ss()) [k1_ring_numeral, secp256k1Theory.secp256k1P_def]
        (Q.SPEC `toRing secp256k1_base_field`
          (INST_TYPE [alpha |-> ``:num``] k1_rcb_add_self))));

Theorem k1_add_self:
  k1_rep p P ==> secp256k1$add p p = secp256k1$dbl p
Proof
  PairCases_on `p` >> rename1 `k1_rep (x,y,z) P` >> strip_tac >>
  imp_res_tac k1_rep_canonical >>
  imp_res_tac k1_rep_equation >>
  mp_tac (Q.SPECL [`x`, `y`, `z`] k1_rcb_add_self_field) >>
  asm_simp_tac std_ss [k1_add_polynomial, k1_dbl_polynomial]
QED

val k1_rcb_add_opposite_field =
  SIMP_RULE std_ss [k1_field_identities, k1_field_carrier]
    (SIMP_RULE std_ss (CONJUNCTS k1_ring_ops)
      (Q.SPEC `toRing secp256k1_base_field`
        (INST_TYPE [alpha |-> ``:num``] k1_rcb_add_opposite)));

Theorem k1_add_opposite[local]:
  x < secp256k1P /\ y < secp256k1P ==>
  secp256k1$add (x,y,1) (x,secp256k1_base_field.sum.inv y,1) =
    (0,FST (SND (secp256k1$dbl (x,y,1))),0)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`x`, `y`] k1_rcb_add_opposite_field) >>
  asm_simp_tac std_ss
    [k1_add_polynomial, k1_dbl_polynomial,
     k1_field_neg_closed, k1_group_moduli_positive]
QED

Theorem k1_rep_middle_nonzero[local]:
  k1_rep p P ==> FST (SND p) <> 0
Proof
  PairCases_on `p` >> simp_tac std_ss [] >>
  metis_tac[k1_rep_ordinate_nonzero]
QED

(* The opposite-input formula has exactly the ordinate of the actual double.
   Doubling refinement and the full-curve two-torsion exclusion make this
   ordinate nonzero. *)
Theorem k1_add_opposite_rep[local]:
  ECAffine x y IN secp256k1_group.carrier ==>
  k1_rep
    (secp256k1$add (x,y,1) (x,secp256k1_base_field.sum.inv y,1)) ECInfinity
Proof
  strip_tac >>
  `x < secp256k1P /\ y < secp256k1P` by metis_tac[k1_affine_curve] >>
  `k1_rep (secp256k1$dbl (x,y,1))
     (secp256k1_group.op (ECAffine x y) (ECAffine x y))` by
    metis_tac[k1_affine_rep, k1_dbl_rep] >>
  `FST (SND (secp256k1$dbl (x,y,1))) <> 0` by
    metis_tac[k1_rep_middle_nonzero] >>
  asm_simp_tac std_ss
    [k1_add_opposite, k1_rep_infinity, k1_dbl_canonical]
QED

Theorem k1_same_x[local]:
  ECAffine x y1 IN secp256k1_group.carrier /\
  ECAffine x y2 IN secp256k1_group.carrier ==>
  y2 = y1 \/ y2 = secp256k1_base_field.sum.inv y1
Proof
  rewrite_tac[secp256k1_group_def, sw_group_carrier, sw_points_member] >>
  metis_tac[sw_same_x_on_curve, secp256k1_curve]
QED

Theorem k1_field_neg_neg[local]:
  y < secp256k1P ==>
  secp256k1_base_field.sum.inv (secp256k1_base_field.sum.inv y) = y
Proof
  metis_tac[secp256k1_base_field_field, field_neg_neg, k1_field_carrier]
QED

Theorem k1_add_affine_rep[local]:
  ECAffine x1 y1 IN secp256k1_group.carrier /\
  ECAffine x2 y2 IN secp256k1_group.carrier ==>
  k1_rep (secp256k1$add (x1,y1,1) (x2,y2,1))
    (secp256k1_group.op (ECAffine x1 y1) (ECAffine x2 y2))
Proof
  strip_tac >> Cases_on `x1 = x2`
  >- (gvs[] >>
      `y2 = y1 \/ y2 = secp256k1_base_field.sum.inv y1` by
        metis_tac[k1_same_x]
      >- metis_tac[k1_add_self, k1_affine_rep, k1_dbl_rep] >>
      gvs[] >>
      `y1 < secp256k1P` by metis_tac[k1_affine_curve] >>
      asm_simp_tac std_ss
        [secp256k1_group_def, sw_group_op, sw_add_def,
         k1_field_neg_neg] >>
      metis_tac[k1_add_opposite_rep]) >>
  metis_tac[k1_add_distinct_rep]
QED

val k1_rcb_add_comm_field =
  SIMP_RULE std_ss [k1_field_carrier]
    (SIMP_RULE std_ss (CONJUNCTS k1_ring_ops)
      (Q.SPEC `toRing secp256k1_base_field`
        (INST_TYPE [alpha |-> ``:num``] k1_rcb_add_comm)));

Theorem k1_add_comm:
  k1_rep p P /\ k1_rep q Q ==> secp256k1$add p q = secp256k1$add q p
Proof
  PairCases_on `p` >> PairCases_on `q` >> strip_tac >>
  `p0 < secp256k1P /\ p1 < secp256k1P /\ p2 < secp256k1P /\
   q0 < secp256k1P /\ q1 < secp256k1P /\ q2 < secp256k1P` by
    metis_tac[k1_rep_canonical] >>
  mp_tac (Q.SPECL [`p0`, `p1`, `p2`, `q0`, `q1`, `q2`]
    k1_rcb_add_comm_field) >>
  asm_simp_tac std_ss [k1_add_polynomial]
QED

val k1_rcb_add_scale_field =
  SIMP_RULE std_ss [k1_field_carrier]
    (SIMP_RULE std_ss (CONJUNCTS k1_ring_ops)
      (Q.SPEC `toRing secp256k1_base_field`
        (INST_TYPE [alpha |-> ``:num``] k1_rcb_add_scale)));

Theorem k1_add_scale:
  k < secp256k1P /\ l < secp256k1P /\
  x1 < secp256k1P /\ y1 < secp256k1P /\ z1 < secp256k1P /\
  x2 < secp256k1P /\ y2 < secp256k1P /\ z2 < secp256k1P ==>
  secp256k1$add
    (sw_projective_scale secp256k1_base_field k (x1,y1,z1))
    (sw_projective_scale secp256k1_base_field l (x2,y2,z2)) =
  sw_projective_scale secp256k1_base_field
    (secp256k1_base_field.prod.op
      (secp256k1_base_field.prod.exp k 2) (secp256k1_base_field.prod.exp l 2))
    (secp256k1$add (x1,y1,z1) (x2,y2,z2))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`k`, `l`, `x1`, `y1`, `z1`, `x2`, `y2`, `z2`]
    k1_rcb_add_scale_field) >>
  asm_simp_tac std_ss
    [LET_THM, k1_scale_projections, k1_add_polynomial,
     k1_field_mul_closed]
QED

Theorem k1_field_one_mul[local]:
  x < secp256k1P ==> secp256k1_base_field.prod.op 1 x = x
Proof
  simp[secp256k1_base_field_def, GF_eval, GSYM (CONJUNCT1 k1_parameters)]
QED

val k1_rcb_add_infinity_field =
  SIMP_RULE std_ss [k1_field_identities, k1_field_carrier]
    (SIMP_RULE std_ss (CONJUNCTS k1_ring_ops)
      (Q.SPEC `toRing secp256k1_base_field`
        (INST_TYPE [alpha |-> ``:num``] k1_rcb_add_infinity)));

Theorem k1_add_zero_scale[local]:
  x < secp256k1P /\ y < secp256k1P /\ z < secp256k1P ==>
  secp256k1$add secp256k1$zero (x,y,z) =
    sw_projective_scale secp256k1_base_field y (x,y,z)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`1`, `x`, `y`, `z`] k1_rcb_add_infinity_field) >>
  asm_simp_tac std_ss
    [LET_THM, secp256k1Theory.zero_def, k1_add_polynomial,
     k1_scale_projections, k1_field_one_power,
     k1_field_one_mul, k1_group_moduli_positive]
QED

Theorem k1_add_zero_rep[local]:
  k1_rep p P ==> k1_rep (secp256k1$add secp256k1$zero p) P
Proof
  PairCases_on `p` >> strip_tac >>
  `p0 < secp256k1P /\ p1 < secp256k1P /\ p2 < secp256k1P /\ p1 <> 0` by
    metis_tac[k1_rep_canonical, k1_rep_ordinate_nonzero] >>
  asm_simp_tac std_ss [k1_add_zero_scale] >>
  irule k1_projective_scale_rep >> asm_rewrite_tac[]
QED

(* Complete addition: assemble affine/equal/opposite/infinity charts on
   canonical encodings, then lift both inputs by nonzero rescaling. *)

Theorem k1_add_encode_rep[local]:
  P IN secp256k1_group.carrier /\ Q IN secp256k1_group.carrier ==>
  k1_rep
    (secp256k1$add (sw_point_to_projective secp256k1_base_field P)
      (sw_point_to_projective secp256k1_base_field Q))
    (secp256k1_group.op P Q)
Proof
  strip_tac >> Cases_on `P`
  >- (simp_tac std_ss
        [sw_point_to_projective_def, k1_field_identities,
         GSYM secp256k1Theory.zero_def, secp256k1_group_def,
         sw_group_op, sw_add_def] >>
      metis_tac[k1_add_zero_rep, k1_encode_rep]) >>
  rename1 `ECAffine u v IN secp256k1_group.carrier` >>
  Cases_on `Q`
  >- (simp_tac std_ss
        [sw_point_to_projective_def, k1_field_identities,
         GSYM secp256k1Theory.zero_def, secp256k1_group_def,
         sw_group_op, sw_add_def] >>
      `k1_rep (u,v,1) (ECAffine u v)` by metis_tac[k1_affine_rep] >>
      `secp256k1$add (u,v,1) secp256k1$zero = secp256k1$add secp256k1$zero (u,v,1)` by
        metis_tac[k1_add_comm, k1_rep_zero] >>
      metis_tac[k1_add_zero_rep]) >>
  rename1 `ECAffine x y IN secp256k1_group.carrier` >>
  simp_tac std_ss [sw_point_to_projective_def, k1_field_identities] >>
  metis_tac[k1_add_affine_rep]
QED

Theorem k1_reps_scaled[local]:
  k1_rep p P /\ k1_rep q P ==>
  ?k. k < secp256k1P /\ k <> 0 /\
      q = sw_projective_scale secp256k1_base_field k p
Proof
  strip_tac >>
  `sw_projective_equiv secp256k1_base_field p q` by
    metis_tac[k1_reps_equivalent] >>
  fs[sw_projective_equiv_def, k1_field_carrier, k1_field_identities] >>
  metis_tac[]
QED

Theorem k1_add_rep:
  k1_rep p P /\ k1_rep q Q ==>
  k1_rep (secp256k1$add p q) (secp256k1_group.op P Q)
Proof
  strip_tac >>
  `P IN secp256k1_group.carrier /\ Q IN secp256k1_group.carrier` by
    metis_tac[k1_rep_member] >>
  qabbrev_tac `ep = sw_point_to_projective secp256k1_base_field P` >>
  qabbrev_tac `eq = sw_point_to_projective secp256k1_base_field Q` >>
  `k1_rep ep P /\ k1_rep eq Q` by
   (simp_tac std_ss [Abbr `ep`, Abbr `eq`] >>
    metis_tac[k1_encode_rep]) >>
  `?k. k < secp256k1P /\ k <> 0 /\
       p = sw_projective_scale secp256k1_base_field k ep` by
    metis_tac[k1_reps_scaled] >>
  `?l. l < secp256k1P /\ l <> 0 /\
       q = sw_projective_scale secp256k1_base_field l eq` by
    metis_tac[k1_reps_scaled] >>
  `k1_rep (secp256k1$add ep eq) (secp256k1_group.op P Q)` by
   (simp_tac std_ss [Abbr `ep`, Abbr `eq`] >>
    irule k1_add_encode_rep >> asm_rewrite_tac[]) >>
  `secp256k1_base_field.prod.exp k 2 < secp256k1P /\
   secp256k1_base_field.prod.exp k 2 <> 0 /\
   secp256k1_base_field.prod.exp l 2 < secp256k1P /\
   secp256k1_base_field.prod.exp l 2 <> 0` by
    metis_tac[k1_field_power_closed, k1_field_power_nonzero,
              DECIDE ``(2:num) <> 0``] >>
  `secp256k1_base_field.prod.op
     (secp256k1_base_field.prod.exp k 2) (secp256k1_base_field.prod.exp l 2) < secp256k1P /\
   secp256k1_base_field.prod.op
     (secp256k1_base_field.prod.exp k 2) (secp256k1_base_field.prod.exp l 2) <> 0` by
    metis_tac[k1_field_mul_closed, k1_field_product_nonzero] >>
  `k1_rep
     (sw_projective_scale secp256k1_base_field
       (secp256k1_base_field.prod.op
         (secp256k1_base_field.prod.exp k 2) (secp256k1_base_field.prod.exp l 2))
       (secp256k1$add ep eq))
     (secp256k1_group.op P Q)` by
   (irule k1_projective_scale_rep >> asm_rewrite_tac[]) >>
  PairCases_on `ep` >> PairCases_on `eq` >>
  `ep0 < secp256k1P /\ ep1 < secp256k1P /\ ep2 < secp256k1P /\
   eq0 < secp256k1P /\ eq1 < secp256k1P /\ eq2 < secp256k1P` by
    metis_tac[k1_rep_canonical] >>
  asm_simp_tac std_ss [k1_add_scale]
QED

Theorem k1_add_nonzero_triple:
  k1_rep p P /\ k1_rep q Q ==> secp256k1$add p q <> (0,0,0)
Proof
  metis_tac[k1_add_rep, k1_rep_nonzero_triple]
QED

(* Scalar loop: binary group algebra followed by the two-accumulator
   invariant. Both scalar streams use the same represented doubled base. *)

Theorem k1_binary_scalar[local]:
  (n:num) = (if ODD n then 1 else 0) + 2 * (n DIV 2)
Proof
  `n = n DIV 2 * 2 + n MOD 2` by
    metis_tac[DIVISION, DECIDE ``(0:num) < 2``] >>
  Cases_on `ODD n` >> fs[MOD_2, EVEN_ODD]
QED

Theorem k1_binary_exp[local]:
  P IN secp256k1_group.carrier ==>
  secp256k1_group.exp P n =
    if ODD n then
      secp256k1_group.op P
        (secp256k1_group.exp (secp256k1_group.op P P) (n DIV 2))
    else secp256k1_group.exp (secp256k1_group.op P P) (n DIV 2)
Proof
  strip_tac >>
  `secp256k1_group.exp (secp256k1_group.op P P) (n DIV 2) =
   secp256k1_group.exp P (2 * (n DIV 2))` by
    metis_tac[k1_g1_is_group, k1_g1_exp_two, group_exp_mult] >>
  mp_tac k1_binary_scalar >>
  Cases_on `ODD n` >> asm_simp_tac std_ss [] >> strip_tac >>
  metis_tac[k1_g1_is_group, group_exp_add, group_exp_1]
QED

Theorem k1_accumulator_step[local]:
  A IN secp256k1_group.carrier /\ P IN secp256k1_group.carrier ==>
  secp256k1_group.op
    (if ODD n then secp256k1_group.op A P else A)
    (secp256k1_group.exp (secp256k1_group.op P P) (n DIV 2)) =
  secp256k1_group.op A (secp256k1_group.exp P n)
Proof
  strip_tac >>
  `secp256k1_group.op P P IN secp256k1_group.carrier` by
    metis_tac[k1_g1_is_group, group_op_element] >>
  `secp256k1_group.exp (secp256k1_group.op P P) (n DIV 2)
     IN secp256k1_group.carrier` by
    metis_tac[k1_g1_is_group, group_exp_element] >>
  mp_tac k1_binary_exp >> asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >>
  Cases_on `ODD n` >> fs[] >>
  metis_tac[k1_g1_is_group, group_assoc]
QED

Theorem k1_mul_loop_zero[local]:
  secp256k1$mul_loop a1 a2 0 0 d = (a1,a2)
Proof
  ONCE_REWRITE_TAC [secp256k1Theory.mul_loop_def] >>
  simp_tac std_ss[]
QED

(* The two accumulators are independent, but share the same successive
   doubles of the represented base. Neither scalar is assumed reduced. *)
Theorem k1_mul_loop_rep:
  !a1 a2 k1 k2 d. !A1 A2 P.
  k1_rep a1 A1 /\ k1_rep a2 A2 /\ k1_rep d P ==>
  k1_rep (FST (secp256k1$mul_loop a1 a2 k1 k2 d))
    (secp256k1_group.op A1 (secp256k1_group.exp P k1)) /\
  k1_rep (SND (secp256k1$mul_loop a1 a2 k1 k2 d))
    (secp256k1_group.op A2 (secp256k1_group.exp P k2))
Proof
  ho_match_mp_tac secp256k1Theory.mul_loop_ind >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  `A1 IN secp256k1_group.carrier /\ A2 IN secp256k1_group.carrier /\
   P IN secp256k1_group.carrier` by metis_tac[k1_rep_member] >>
  Cases_on `k1 = 0 /\ k2 = 0`
  >- (fs[] >>
      asm_simp_tac std_ss[k1_mul_loop_zero,
        group_exp_0, GSYM k1_g1_identity, k1_g1_is_group, group_rid]) >>
  `k1_rep (if ODD k1 then secp256k1$add a1 d else a1)
     (if ODD k1 then secp256k1_group.op A1 P else A1)` by
    (Cases_on `ODD k1` >> asm_simp_tac std_ss[] >>
     metis_tac[k1_add_rep]) >>
  `k1_rep (if ODD k2 then secp256k1$add a2 d else a2)
     (if ODD k2 then secp256k1_group.op A2 P else A2)` by
    (Cases_on `ODD k2` >> asm_simp_tac std_ss[] >>
     metis_tac[k1_add_rep]) >>
  `k1_rep (secp256k1$dbl d) (secp256k1_group.op P P)` by
    metis_tac[k1_dbl_rep] >>
  `k1_rep
     (FST (secp256k1$mul_loop
       (if ODD k1 then secp256k1$add a1 d else a1)
       (if ODD k2 then secp256k1$add a2 d else a2)
       (k1 DIV 2) (k2 DIV 2) (secp256k1$dbl d)))
     (secp256k1_group.op
       (if ODD k1 then secp256k1_group.op A1 P else A1)
       (secp256k1_group.exp (secp256k1_group.op P P) (k1 DIV 2))) /\
   k1_rep
     (SND (secp256k1$mul_loop
       (if ODD k1 then secp256k1$add a1 d else a1)
       (if ODD k2 then secp256k1$add a2 d else a2)
       (k1 DIV 2) (k2 DIV 2) (secp256k1$dbl d)))
     (secp256k1_group.op
       (if ODD k2 then secp256k1_group.op A2 P else A2)
       (secp256k1_group.exp (secp256k1_group.op P P) (k2 DIV 2)))` by
    (qpat_x_assum `!a1' a2' d' k1' k2'. _` (qspecl_then
       [`if ODD k1 then secp256k1$add a1 d else a1`,
        `if ODD k2 then secp256k1$add a2 d else a2`,
        `secp256k1$dbl d`, `k1 DIV 2`, `k2 DIV 2`] mp_tac) >>
     asm_rewrite_tac[] >>
     disch_then (qspecl_then
       [`if ODD k1 then secp256k1_group.op A1 P else A1`,
        `if ODD k2 then secp256k1_group.op A2 P else A2`,
        `secp256k1_group.op P P`] mp_tac) >>
     asm_rewrite_tac[]) >>
  `secp256k1$mul_loop a1 a2 k1 k2 d =
   secp256k1$mul_loop
     (if ODD k1 then secp256k1$add a1 d else a1)
     (if ODD k2 then secp256k1$add a2 d else a2)
     (k1 DIV 2) (k2 DIV 2) (secp256k1$dbl d)` by
    (CONV_TAC (LAND_CONV (REWR_CONV secp256k1Theory.mul_loop_def)) >>
     asm_simp_tac std_ss[LET_THM]) >>
  `secp256k1_group.op
     (if ODD k1 then secp256k1_group.op A1 P else A1)
     (secp256k1_group.exp (secp256k1_group.op P P) (k1 DIV 2)) =
   secp256k1_group.op A1 (secp256k1_group.exp P k1)` by
    (irule k1_accumulator_step >> asm_rewrite_tac[]) >>
  `secp256k1_group.op
     (if ODD k2 then secp256k1_group.op A2 P else A2)
     (secp256k1_group.exp (secp256k1_group.op P P) (k2 DIV 2)) =
   secp256k1_group.op A2 (secp256k1_group.exp P k2)` by
    (irule k1_accumulator_step >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >> fs[]
QED

Theorem k1_mul_loop_zero_rep:
  k1_rep p P ==>
  k1_rep (FST (secp256k1$mul_loop secp256k1$zero secp256k1$zero k1 k2 p))
    (secp256k1_group.exp P k1) /\
  k1_rep (SND (secp256k1$mul_loop secp256k1$zero secp256k1$zero k1 k2 p))
    (secp256k1_group.exp P k2)
Proof
  strip_tac >>
  `P IN secp256k1_group.carrier` by metis_tac[k1_rep_member] >>
  `secp256k1_group.exp P k1 IN secp256k1_group.carrier /\
   secp256k1_group.exp P k2 IN secp256k1_group.carrier` by
    metis_tac[k1_g1_is_group, group_exp_element] >>
  mp_tac (Q.SPECL
    [`secp256k1$zero`, `secp256k1$zero`, `k1`, `k2`, `p`,
     `ECInfinity`, `ECInfinity`, `P`] k1_mul_loop_rep) >>
  asm_simp_tac std_ss
    [k1_rep_zero, GSYM k1_g1_identity, k1_g1_is_group, group_lid]
QED

(* Endomorphism and public multiplication: full-group order reduction,
   beta/lambda action, signed GLV reconstruction and the final cutover. *)

Theorem k1_group_annihilated:
  P IN secp256k1_group.carrier ==>
  secp256k1_group.exp P secp256k1N = ECInfinity
Proof
  strip_tac >>
  `CARD secp256k1_group.carrier = secp256k1N` by
    simp[secp256k1_group_def, sw_group_carrier, secp256k1_card,
         k1_parameters] >>
  metis_tac[k1_g1_identity, secp256k1_finite_group, finite_abelian_Fermat]
QED

Theorem k1_group_reduce:
  P IN secp256k1_group.carrier ==>
  secp256k1_group.exp P (k MOD secp256k1N) = secp256k1_group.exp P k
Proof
  strip_tac >>
  `secp256k1_group.exp P secp256k1N = secp256k1_group.id` by
    metis_tac[k1_group_annihilated, k1_g1_identity] >>
  `k = (k DIV secp256k1N) * secp256k1N + k MOD secp256k1N` by
    metis_tac[DIVISION, k1_group_moduli_positive] >>
  metis_tac[k1_g1_is_group, group_exp_add, group_exp_mult, group_id_exp,
            group_exp_element, group_lid, MULT_COMM]
QED

Theorem k1_cm_scalar[local]:
  P IN secp256k1_group.carrier ==>
  secp256k1_endo P = secp256k1_group.exp P secp256k1_lambda
Proof
  strip_tac >> irule secp256k1_endo_is_lambda_scalar >>
  fs[secp256k1_group_def, sw_group_carrier]
QED

Theorem k1_cm_member[local]:
  P IN secp256k1_group.carrier ==>
  secp256k1_endo P IN secp256k1_group.carrier
Proof
  metis_tac[k1_cm_scalar, k1_g1_is_group, group_exp_element]
QED

(* This is ordinary homogeneous decoding. In particular the infinity case
   is proved separately, rather than demanding equal raw representatives. *)
Theorem k1_beta_rep:
  k1_rep (x,y,z) P ==>
  k1_rep (secp256k1$fmul x endobeta,y,z) (secp256k1_endo P)
Proof
  Cases_on `P`
  >- simp[k1_rep_infinity, secp256k1_endo_def, sw_cm_map_def,
          secp256k1Theory.fmul_def] >>
  rename1 `k1_rep (x,y,z) (ECAffine u v)` >> strip_tac >>
  `x < secp256k1P /\ y < secp256k1P /\ z < secp256k1P /\ z <> 0 /\
   ECAffine u v IN secp256k1_group.carrier /\
   u = secp256k1_base_field.prod.op x
     ((Invertibles secp256k1_base_field.prod).inv z) /\
   v = secp256k1_base_field.prod.op y
     ((Invertibles secp256k1_base_field.prod).inv z)` by
    fs[k1_rep_affine] >>
  `(Invertibles secp256k1_base_field.prod).inv z IN
     secp256k1_base_field.carrier` by
    metis_tac[field_inv_element, field_nonzero_eq,
      secp256k1_base_field_field, k1_field_carrier, k1_field_identities] >>
  `secp256k1_beta IN secp256k1_base_field.carrier` by
    metis_tac[secp256k1_beta_certificate] >>
  `ECAffine (secp256k1_base_field.prod.op secp256k1_beta u) v IN
     secp256k1_group.carrier` by
    (mp_tac (Q.INST [`P` |-> `ECAffine u v`] k1_cm_member) >>
     asm_simp_tac std_ss[secp256k1_endo_def, sw_cm_map_def]) >>
  `secp256k1_base_field.prod.op secp256k1_beta
     (secp256k1_base_field.prod.op x
       ((Invertibles secp256k1_base_field.prod).inv z)) =
   secp256k1_base_field.prod.op
     (secp256k1_base_field.prod.op secp256k1_beta x)
     ((Invertibles secp256k1_base_field.prod).inv z)` by
    (sym_tac >> irule field_mult_assoc >>
     asm_simp_tac std_ss[secp256k1_base_field_field, k1_field_carrier]) >>
  `secp256k1_base_field.prod.op secp256k1_beta x =
   secp256k1_base_field.prod.op x secp256k1_beta` by
    (irule field_mult_comm >>
     asm_simp_tac std_ss[secp256k1_base_field_field, k1_field_carrier]) >>
  simp_tac std_ss[k1_rep_affine, secp256k1_endo_def, sw_cm_map_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (MATCH_ACCEPT_TAC k1_fmul_canonical) >>
  asm_simp_tac std_ss[k1_fmul_field, k1_lattice_constants,
    k1_field_mul_closed]
QED

Theorem k1_beta_scalar_rep:
  k1_rep p P ==>
  k1_rep
    (secp256k1$fmul (FST p) endobeta, FST (SND p), SND (SND p))
    (secp256k1_group.exp P secp256k1_lambda)
Proof
  PairCases_on `p` >> simp_tac std_ss[] >> strip_tac >>
  `P IN secp256k1_group.carrier` by metis_tac[k1_rep_member] >>
  metis_tac[k1_beta_rep, k1_cm_scalar]
QED

Theorem k1_inverse_exp[local]:
  P IN secp256k1_group.carrier /\ j <= secp256k1N ==>
  secp256k1_group.inv (secp256k1_group.exp P j) =
    secp256k1_group.exp P (secp256k1N - j)
Proof
  strip_tac >>
  `secp256k1_group.exp P j IN secp256k1_group.carrier /\
   secp256k1_group.exp P (secp256k1N - j) IN secp256k1_group.carrier` by
    metis_tac[k1_g1_is_group, group_exp_element] >>
  `(secp256k1N - j) + j = secp256k1N` by decide_tac >>
  `secp256k1_group.op (secp256k1_group.exp P (secp256k1N - j))
     (secp256k1_group.exp P j) = secp256k1_group.id` by
    metis_tac[k1_g1_is_group, group_exp_add, k1_group_annihilated,
              k1_g1_identity] >>
  metis_tac[k1_g1_is_group, group_linv_unique]
QED

(* Moving a negative component into [0,n] adds an explicit multiple of n.
   The coercion of natural subtraction is justified before it is expanded. *)
Theorem k1_endo_natural_reconstruct:
  endo k = (k1,b1,k2,b2) ==>
  ((if b1 then secp256k1N - k1 else k1) +
   secp256k1_lambda * (if b2 then secp256k1N - k2 else k2)) MOD
    secp256k1N = k MOD secp256k1N
Proof
  strip_tac >>
  `k1 < 2 ** 128 /\ k2 < 2 ** 128` by
    metis_tac[k1_endo_component_bounds] >>
  `2 ** 128 < secp256k1N` by EVAL_TAC >>
  `k1 <= secp256k1N /\ k2 <= secp256k1N` by decide_tac >>
  `(&((if b1 then secp256k1N - k1 else k1) +
       secp256k1_lambda * (if b2 then secp256k1N - k2 else k2)):int) =
   (&((if b1 then 1 else 0) +
       secp256k1_lambda * (if b2 then 1 else 0)):int) * &secp256k1N +
   ((if b1 then - (&k1:int) else &k1) +
    &secp256k1_lambda * (if b2 then - (&k2:int) else &k2))` by
    (Cases_on `b1` >> Cases_on `b2` >>
     asm_simp_tac std_ss[GSYM INT_ADD, GSYM INT_MUL, GSYM INT_SUB] >>
     rpt (pop_assum kall_tac) >>
     simp[secp256k1N_def, secp256k1_lambda_def] >> intLib.ARITH_TAC) >>
  `(&secp256k1N:int) <> 0 /\ secp256k1N <> 0` by EVAL_TAC >>
  qpat_x_assum `(_ :int) = _ + _`
    (mp_tac o AP_TERM ``\i:int. i % &secp256k1N``) >>
  asm_simp_tac std_ss[INT_MOD_ADD_MULTIPLES] >> strip_tac >>
  drule k1_endo_reconstruct >> disch_tac >>
  qpat_x_assum `(&(_):int) % &secp256k1N = _` mp_tac >>
  asm_simp_tac std_ss[INT_MOD, INT_INJ]
QED

Theorem k1_glv_group_action[local]:
  P IN secp256k1_group.carrier /\ endo k = (k1,b1,k2,b2) ==>
  secp256k1_group.op
    (if b1 then secp256k1_group.inv (secp256k1_group.exp P k1)
     else secp256k1_group.exp P k1)
    (secp256k1_group.exp
      (if b2 then secp256k1_group.inv (secp256k1_group.exp P k2)
       else secp256k1_group.exp P k2) secp256k1_lambda) =
  secp256k1_group.exp P k
Proof
  strip_tac >>
  `k1 < 2 ** 128 /\ k2 < 2 ** 128` by
    metis_tac[k1_endo_component_bounds] >>
  `2 ** 128 < secp256k1N` by EVAL_TAC >>
  `k1 <= secp256k1N /\ k2 <= secp256k1N` by decide_tac >>
  qabbrev_tac `j1 = if b1 then secp256k1N - k1 else k1` >>
  qabbrev_tac `j2 = if b2 then secp256k1N - k2 else k2` >>
  `(if b1 then secp256k1_group.inv (secp256k1_group.exp P k1)
    else secp256k1_group.exp P k1) = secp256k1_group.exp P j1` by
    (Cases_on `b1` >>
     asm_simp_tac std_ss[Abbr `j1`, k1_inverse_exp]) >>
  `(if b2 then secp256k1_group.inv (secp256k1_group.exp P k2)
    else secp256k1_group.exp P k2) = secp256k1_group.exp P j2` by
    (Cases_on `b2` >>
     asm_simp_tac std_ss[Abbr `j2`, k1_inverse_exp]) >>
  `(j1 + secp256k1_lambda * j2) MOD secp256k1N = k MOD secp256k1N` by
    (simp_tac std_ss[Abbr `j1`, Abbr `j2`] >>
     irule k1_endo_natural_reconstruct >> asm_rewrite_tac[]) >>
  `secp256k1_group.op (secp256k1_group.exp P j1)
     (secp256k1_group.exp (secp256k1_group.exp P j2) secp256k1_lambda) =
   secp256k1_group.exp P (j1 + secp256k1_lambda * j2)` by
    metis_tac[k1_g1_is_group, group_exp_add, group_exp_mult, MULT_COMM] >>
  metis_tac[k1_group_reduce]
QED

Theorem k1_mul_rep:
  k1_rep p P ==>
  k1_rep (secp256k1$mul p k) (secp256k1_group.exp P k)
Proof
  PairCases_on `p` >> strip_tac >>
  `P IN secp256k1_group.carrier` by metis_tac[k1_rep_member] >>
  Cases_on `k = 0`
  >- asm_simp_tac std_ss
       [secp256k1Theory.mul_def, group_exp_0, k1_g1_identity,
        k1_rep_zero] >>
  Cases_on `p2 = 0`
  >- (`P = ECInfinity` by
        (gvs[] >> metis_tac[k1_rep_zero_denominator]) >>
      `secp256k1_group.exp P k = ECInfinity` by
        metis_tac[k1_g1_is_group, k1_g1_identity, group_id_exp] >>
      asm_simp_tac std_ss[secp256k1Theory.mul_def] >> metis_tac[]) >>
  Cases_on `k = 1`
  >- asm_simp_tac std_ss
       [secp256k1Theory.mul_def, k1_g1_is_group, group_exp_1] >>
  `?k1 b1 k2 b2. endo k = (k1,b1,k2,b2)` by
    (qexists_tac `FST (endo k)` >>
     qexists_tac `FST (SND (endo k))` >>
     qexists_tac `FST (SND (SND (endo k)))` >>
     qexists_tac `SND (SND (SND (endo k)))` >>
     simp_tac std_ss[pairTheory.PAIR]) >>
  `?a1 a2.
     secp256k1$mul_loop secp256k1$zero secp256k1$zero k1 k2 (p0,p1,p2) =
       (a1,a2)` by metis_tac[pairTheory.pair_CASES] >>
  `k1_rep a1 (secp256k1_group.exp P k1) /\
   k1_rep a2 (secp256k1_group.exp P k2)` by
    (mp_tac (Q.INST [`p` |-> `(p0,p1,p2)`, `P` |-> `P`,
                    `k1` |-> `k1`, `k2` |-> `k2`] k1_mul_loop_zero_rep) >>
     asm_simp_tac std_ss[]) >>
  `k1_rep (if b1 then secp256k1$neg a1 else a1)
     (if b1 then secp256k1_group.inv (secp256k1_group.exp P k1)
      else secp256k1_group.exp P k1)` by
    (Cases_on `b1` >> asm_simp_tac std_ss[] >>
     metis_tac[k1_neg_group]) >>
  `k1_rep (if b2 then secp256k1$neg a2 else a2)
     (if b2 then secp256k1_group.inv (secp256k1_group.exp P k2)
      else secp256k1_group.exp P k2)` by
    (Cases_on `b2` >> asm_simp_tac std_ss[] >>
     metis_tac[k1_neg_group]) >>
  `k1_rep
     (secp256k1$fmul (FST (if b2 then secp256k1$neg a2 else a2)) endobeta,
      FST (SND (if b2 then secp256k1$neg a2 else a2)),
      SND (SND (if b2 then secp256k1$neg a2 else a2)))
     (secp256k1_group.exp
       (if b2 then secp256k1_group.inv (secp256k1_group.exp P k2)
        else secp256k1_group.exp P k2) secp256k1_lambda)` by
    metis_tac[k1_beta_scalar_rep] >>
  asm_simp_tac std_ss[secp256k1Theory.mul_def, LET_THM] >>
  `secp256k1_group.op
     (if b1 then secp256k1_group.inv (secp256k1_group.exp P k1)
      else secp256k1_group.exp P k1)
     (secp256k1_group.exp
       (if b2 then secp256k1_group.inv (secp256k1_group.exp P k2)
        else secp256k1_group.exp P k2) secp256k1_lambda) =
   secp256k1_group.exp P k` by
    (irule k1_glv_group_action >> asm_rewrite_tac[]) >>
  RULE_ASSUM_TAC (SIMP_RULE std_ss[pairTheory.PAIR]) >>
  metis_tac[k1_add_rep]
QED

Theorem k1_mul_nonzero_triple:
  k1_rep p P ==> secp256k1$mul p k <> (0,0,0)
Proof
  metis_tac[k1_mul_rep, k1_rep_nonzero_triple]
QED
