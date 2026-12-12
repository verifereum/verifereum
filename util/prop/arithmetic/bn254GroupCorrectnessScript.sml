(* Full BN254 G1 group refinement for represented homogeneous points.
   bn254_g1_no_two_torsion excludes nonidentity two-torsion on the full
   curve. bn254_dbl_rep and bn254_add_rep prove doubling and addition;
   bn254_mul_rep proves multiplication by any natural scalar.
   bn254_mul_nonzero_triple ensures multiplication preserves a nonzero triple,
   rather than treating the all-zero triple as a valid representative. *)

Theory bn254GroupCorrectness
Ancestors
  bn254 bn254Correctness bn254FieldCorrectness bn254G1Instance
  cofactorOneInstances namedPrimeFields fieldInstances
  shortWeierstrass shortWeierstrassGroup
  shortWeierstrassProjective field ring ringLib group arithmetic
Libs
  ringLib

(* Representation and closure: the full curve excludes degenerate ordinates;
   canonical field operations supply the polynomial chart side conditions. *)

Theorem bn254_g1_is_group[local]:
  Group bn254_g1_group
Proof
  metis_tac[bn254_g1_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem bn254_g1_identity[local]:
  bn254_g1_group.id = ECInfinity
Proof
  simp[bn254_g1_group_def, sw_group_id]
QED

(* The upstream exclusion covers the entire rational curve group, not only
   multiples of the generator. *)
Theorem bn254_g1_no_two_torsion:
  P IN bn254_g1_group.carrier /\
  bn254_g1_group.exp P 2 = ECInfinity ==> P = ECInfinity
Proof
  simp[bn254_g1_group_def, sw_group_carrier,
       cofactorOneInstancesTheory.bn254_g1_no_two_torsion]
QED

Theorem bn254_g1_exp_two[local]:
  P IN bn254_g1_group.carrier ==>
  bn254_g1_group.exp P 2 = bn254_g1_group.op P P
Proof
  strip_tac >> `(2:num) = 1 + 1` by decide_tac >>
  metis_tac[group_exp_add, group_exp_1, bn254_g1_is_group]
QED

Theorem bn254_field_neg_zero[local]:
  bn254_base_field.sum.inv 0 = 0
Proof
  mp_tac (Q.INST [`x` |-> `0`] bn254_fneg_field) >>
  simp[bn254_moduli_positive, bn254Theory.fneg_def]
QED

Theorem bn254_affine_ordinate_nonzero:
  ECAffine x y IN bn254_g1_group.carrier ==> y <> 0
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `bn254_g1_group.exp (ECAffine x 0) 2 = ECInfinity` by
   (asm_simp_tac std_ss [bn254_g1_exp_two] >>
    simp[bn254_g1_group_def, sw_group_def, sw_add_def,
         bn254_field_neg_zero]) >>
  metis_tac[bn254_g1_no_two_torsion, sw_point_distinct]
QED

Theorem bn254_rep_ordinate_nonzero:
  bn254_rep (x,y,z) P ==> y <> 0
Proof
  Cases_on `P` >- simp[bn254_rep_infinity] >>
  rename1 `bn254_rep (x,y,z) (ECAffine u v)` >>
  strip_tac >> CCONTR_TAC >> fs[bn254_rep_affine] >>
  `v = 0` by fs[GSYM bn254_fmul_field, bn254Theory.fmul_def] >>
  mp_tac (Q.INST [`x` |-> `u`, `y` |-> `v`]
    bn254_affine_ordinate_nonzero) >>
  asm_rewrite_tac[]
QED

Theorem bn254_fadd_closed[local]:
  bn254$fadd x y < bn254p
Proof
  simp[bn254Theory.fadd_def, bn254_moduli_positive]
QED

Theorem bn254_fmul_closed[local]:
  bn254$fmul x y < bn254p
Proof
  simp[bn254Theory.fmul_def, bn254_moduli_positive]
QED

Theorem bn254_dbl_canonical:
  FST (bn254$dbl p) < bn254p /\
  FST (SND (bn254$dbl p)) < bn254p /\
  SND (SND (bn254$dbl p)) < bn254p
Proof
  PairCases_on `p` >>
  simp[bn254Theory.dbl_def, LET_THM, bn254_fsub_closed,
       bn254_fadd_closed, bn254_fmul_closed]
QED

Theorem bn254_add_canonical:
  FST (bn254$add p q) < bn254p /\
  FST (SND (bn254$add p q)) < bn254p /\
  SND (SND (bn254$add p q)) < bn254p
Proof
  PairCases_on `p` >> PairCases_on `q` >>
  simp[bn254Theory.add_def, LET_THM, bn254_fsub_closed,
       bn254_fadd_closed, bn254_fmul_closed]
QED

val bn254_ring_ops = MATCH_MP sw_ring_ops bn254_base_field_field;

Theorem bn254_ring_numeral[local]:
  ring_of_num (toRing bn254_base_field) n = n MOD bn254p
Proof
  simp_tac std_ss
    [bn254_ring_ops, bn254_base_field_def, GF_one] >>
  simp[GF_property, add_mod_exp, GSYM (CONJUNCT1 bn254_params),
       bn254_moduli_positive]
QED

Theorem bn254_ring_carrier[local]:
  x IN ring_carrier (toRing bn254_base_field) <=> x < bn254p
Proof
  simp[bn254_ring_ops, bn254_base_carrier]
QED

Theorem bn254_field_add_closed[local]:
  bn254_base_field.sum.op x y < bn254p
Proof
  simp[GSYM bn254_fadd_field, bn254_fadd_closed]
QED

Theorem bn254_field_mul_closed[local]:
  bn254_base_field.prod.op x y < bn254p
Proof
  simp[GSYM bn254_fmul_field, bn254_fmul_closed]
QED

Theorem bn254_field_neg_closed[local]:
  x < bn254p ==> bn254_base_field.sum.inv x < bn254p
Proof
  metis_tac[bn254_fneg_field, bn254_fneg_closed]
QED

val bn254_ring_three = SIMP_RULE (srw_ss()) [bn254Theory.bn254p_def]
  (Q.INST [`n` |-> `3`] bn254_ring_numeral);

Theorem bn254_b3_ring[local]:
  ring_mul (toRing bn254_base_field) 3 3 =
  ring_mul (toRing bn254_base_field)
    (ring_of_num (toRing bn254_base_field) 3)
    (ring_of_num (toRing bn254_base_field) 3)
Proof
  metis_tac[bn254_ring_three]
QED

(* Polynomial normal forms for the implementation formulas.  The ring
   argument is explicit: ordinary natural subtraction is not field subtraction. *)
Overload "+"[local] = ``ring_add (r:'a Ring)``
Overload "-"[local] =
  ``\x y. ring_add (r:'a Ring) x (ring_neg r y)``
Overload "*"[local] = ``ring_mul (r:'a Ring)``
Overload "**"[local] = ``ring_pow (r:'a Ring)``

Definition bn254_rcb_double_def:
  bn254_rcb_double (r:'a Ring) (x,y,z) =
    (ring_of_num r 2 * x * y * (y ** 2 - ring_of_num r 27 * z ** 2),
     y ** 4 - ring_of_num r 81 * z ** 4 + ring_of_num r 54 * x ** 3 * z,
     ring_of_num r 8 * y ** 3 * z)
End

Theorem bn254_dbl_polynomial:
  !x y z. x < bn254p /\ y < bn254p /\ z < bn254p ==>
  bn254$dbl (x,y,z) =
    bn254_rcb_double (toRing bn254_base_field) (x,y,z)
Proof
  rpt strip_tac >>
  simp_tac std_ss
    [bn254_rcb_double_def, bn254Theory.dbl_def, LET_THM] >>
  asm_simp_tac std_ss
    [bn254_fsub_field, bn254_fadd_closed, bn254_fmul_closed,
     bn254_field_add_closed, bn254_field_mul_closed,
     bn254_field_neg_closed] >>
  rewrite_tac[bn254_fadd_field, bn254_fmul_field, bn254Theory.bn254b_def] >>
  rewrite_tac (map GSYM (CONJUNCTS bn254_ring_ops)) >>
  rewrite_tac[bn254_b3_ring] >>
  fs[GSYM bn254_ring_carrier] >>
  qabbrev_tac `r = toRing bn254_base_field` >>
  ringLib.RING_TAC
QED

Theorem bn254_dbl_denominator:
  x < bn254p /\ y < bn254p /\ z < bn254p ==>
  SND (SND (bn254$dbl (x,y,z))) =
  bn254_base_field.prod.op
    (bn254_base_field.prod.op 8 (bn254_base_field.prod.exp y 3)) z
Proof
  strip_tac >>
  asm_simp_tac std_ss [bn254_dbl_polynomial, bn254_rcb_double_def] >>
  simp_tac std_ss [bn254_ring_numeral] >>
  rewrite_tac (CONJUNCTS bn254_ring_ops) >>
  `8 MOD bn254p = 8` by EVAL_TAC >> asm_rewrite_tac[]
QED

Theorem bn254_dbl_denominator_nonzero:
  x < bn254p /\ y < bn254p /\ z < bn254p /\ y <> 0 /\ z <> 0 ==>
  SND (SND (bn254$dbl (x,y,z))) <> 0
Proof
  strip_tac >> asm_simp_tac std_ss [bn254_dbl_denominator] >>
  `8 IN bn254_base_field.carrier /\
   y IN bn254_base_field.carrier /\ z IN bn254_base_field.carrier /\
   8 <> bn254_base_field.sum.id /\ y <> bn254_base_field.sum.id /\
   z <> bn254_base_field.sum.id /\ bn254_base_field.sum.id = 0` by
    simp[bn254_base_carrier, bn254_base_field_def, GF_eval,
         bn254Theory.bn254p_def] >>
  `bn254_base_field.prod.exp y 3 IN bn254_base_field.carrier /\
   bn254_base_field.prod.exp y 3 <> bn254_base_field.sum.id` by
    metis_tac[bn254_base_field_field, field_exp_element, field_exp_eq_zero,
              DECIDE ``(3:num) <> 0``] >>
  metis_tac[bn254_base_field_field, field_mult_element, field_mult_eq_zero]
QED

Theorem bn254_rcb_double_infinity[local]:
  !(r:'a Ring) y.
  y IN ring_carrier r ==>
  bn254_rcb_double r (ring_0 r,y,ring_0 r) =
    (ring_0 r,y ** 4,ring_0 r)
Proof
  simp[bn254_rcb_double_def] >> ringLib.RING_TAC
QED

Theorem bn254_dbl_infinity:
  y < bn254p ==>
  bn254$dbl (0,y,0) = (0,bn254_base_field.prod.exp y 4,0)
Proof
  strip_tac >> `0 < bn254p` by simp[bn254_moduli_positive] >>
  asm_simp_tac std_ss [bn254_dbl_polynomial] >>
  mp_tac (Q.SPECL [`toRing bn254_base_field`, `y`]
    (INST_TYPE [alpha |-> ``:num``] bn254_rcb_double_infinity)) >>
  simp[bn254_ring_ops, bn254_base_carrier, bn254_base_field_def,
       GF_eval, GSYM (CONJUNCT1 bn254_params)]
QED

Theorem bn254_field_identities[local]:
  bn254_base_field.sum.id = 0 /\ bn254_base_field.prod.id = 1
Proof
  simp[bn254_base_field_def, GF_eval]
QED

Theorem bn254_field_power_closed[local]:
  y < bn254p ==> bn254_base_field.prod.exp y n < bn254p
Proof
  metis_tac[bn254_base_field_field, field_exp_element, bn254_base_carrier]
QED

Theorem bn254_field_power_nonzero[local]:
  y < bn254p /\ y <> 0 /\ n <> 0 ==>
  bn254_base_field.prod.exp y n <> 0
Proof
  metis_tac[bn254_base_field_field, field_exp_eq_zero,
            bn254_base_carrier, bn254_field_identities]
QED

Theorem bn254_dbl_infinity_rep:
  bn254_rep p ECInfinity ==> bn254_rep (bn254$dbl p) ECInfinity
Proof
  PairCases_on `p` >> simp_tac std_ss [bn254_rep_infinity] >>
  strip_tac >> gvs[] >>
  asm_simp_tac std_ss [bn254_dbl_infinity, bn254_rep_infinity] >>
  metis_tac[bn254_field_power_closed, bn254_field_power_nonzero,
            DECIDE ``(4:num) <> 0``]
QED

Theorem bn254_rep_zero_denominator[local]:
  bn254_rep (x,y,0) P ==> P = ECInfinity
Proof
  simp_tac std_ss
    [bn254_rep_def, sw_projective_rep_def, sw_projective_to_point_def,
     bn254_field_identities] >>
  metis_tac[]
QED

Theorem bn254_dbl_nonzero_triple:
  bn254_rep p P ==> bn254$dbl p <> (0,0,0)
Proof
  PairCases_on `p` >> strip_tac >>
  `p1 <> 0` by metis_tac[bn254_rep_ordinate_nonzero] >>
  `p0 < bn254p /\ p1 < bn254p /\ p2 < bn254p` by
    metis_tac[bn254_rep_canonical] >>
  Cases_on `p2 = 0`
  >- (gvs[] >>
      `P = ECInfinity` by metis_tac[bn254_rep_zero_denominator] >>
      `bn254_rep (bn254$dbl (p0,p1,0)) ECInfinity` by
        metis_tac[bn254_dbl_infinity_rep] >>
      metis_tac[bn254_rep_nonzero_triple]) >>
  `SND (SND (bn254$dbl (p0,p1,p2))) <> 0` by
    metis_tac[bn254_dbl_denominator_nonzero] >>
  CCONTR_TAC >> fs[]
QED

Definition bn254_rcb_add_def:
  bn254_rcb_add (r:'a Ring) (x1,y1,z1) (x2,y2,z2) =
    let A = x1 * y2 + y1 * x2;
        B = x1 * z2 + z1 * x2;
        C = y1 * z2 + z1 * y2;
        T = x1 * x2;
        U = y1 * y2;
        V = z1 * z2
    in
      (A * (U - ring_of_num r 9 * V) - ring_of_num r 9 * B * C,
       U ** 2 - ring_of_num r 81 * V ** 2 + ring_of_num r 27 * T * B,
       C * (U + ring_of_num r 9 * V) + ring_of_num r 3 * A * T)
End

Theorem bn254_add_polynomial:
  !x1 y1 z1 x2 y2 z2.
  x1 < bn254p /\ y1 < bn254p /\ z1 < bn254p /\
  x2 < bn254p /\ y2 < bn254p /\ z2 < bn254p ==>
  bn254$add (x1,y1,z1) (x2,y2,z2) =
    bn254_rcb_add (toRing bn254_base_field) (x1,y1,z1) (x2,y2,z2)
Proof
  rpt strip_tac >>
  simp_tac std_ss [bn254_rcb_add_def, bn254Theory.add_def, LET_THM] >>
  asm_simp_tac std_ss
    [bn254_fsub_field, bn254_fadd_closed, bn254_fmul_closed,
     bn254_field_add_closed, bn254_field_mul_closed,
     bn254_field_neg_closed] >>
  rewrite_tac[bn254_fadd_field, bn254_fmul_field, bn254Theory.bn254b_def] >>
  rewrite_tac (map GSYM (CONJUNCTS bn254_ring_ops)) >>
  rewrite_tac[bn254_b3_ring] >>
  fs[GSYM bn254_ring_carrier] >>
  qabbrev_tac `r = toRing bn254_base_field` >>
  ringLib.RING_TAC
QED

Theorem bn254_rcb_add_self:
  !(r:'a Ring) x y z.
  x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
  y ** 2 * z = x ** 3 + ring_of_num r 3 * z ** 3 ==>
  bn254_rcb_add r (x,y,z) (x,y,z) = bn254_rcb_double r (x,y,z)
Proof
  simp[bn254_rcb_add_def, bn254_rcb_double_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >| [
    ringLib.RING_USING_TAC [],
    ringLib.RING_USING_TAC [],
    ringLib.RING_TAC
  ]
QED

Theorem bn254_rep_equation[local]:
  bn254_rep (x,y,z) P ==>
  bn254_base_field.prod.op (bn254_base_field.prod.exp y 2) z =
  bn254_base_field.sum.op (bn254_base_field.prod.exp x 3)
    (bn254_base_field.prod.op 3 (bn254_base_field.prod.exp z 3))
Proof
  strip_tac >>
  `x < bn254p` by metis_tac[bn254_rep_canonical] >>
  `bn254_base_field.prod.exp x 3 < bn254p` by
    metis_tac[bn254_field_power_closed] >>
  fs[bn254_rep_curve, sw_projective_on_curve_def,
     bn254_g1_a_def, bn254_g1_b_def, bn254_base_field_def, GF_eval,
     GSYM (CONJUNCT1 bn254_params)]
QED

Theorem bn254_rcb_double_tangent[local]:
  !(r:'a Ring) u v di.
  u IN ring_carrier r /\ v IN ring_carrier r /\ di IN ring_carrier r /\
  v ** 2 = u ** 3 + ring_of_num r 3 /\
  (ring_of_num r 2 * v) * di = ring_1 r ==>
  let m = ring_of_num r 3 * u ** 2 * di;
      xx = m ** 2 - u - u;
      yy = m * (u - xx) - v;
      d = ring_of_num r 8 * v ** 3
  in bn254_rcb_double r (u,v,ring_1 r) = (d * xx,d * yy,d)
Proof
  simp[bn254_rcb_double_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >| [
    ringLib.RING_TAC,
    ringLib.RING_TAC,
    ringLib.RING_USING_TAC []
  ]
QED

Theorem bn254_rcb_double_scale[local]:
  !(r:'a Ring) k x y z.
  k IN ring_carrier r /\ x IN ring_carrier r /\
  y IN ring_carrier r /\ z IN ring_carrier r ==>
  bn254_rcb_double r (k * x,k * y,k * z) =
    (k ** 4 * FST (bn254_rcb_double r (x,y,z)),
     k ** 4 * FST (SND (bn254_rcb_double r (x,y,z))),
     k ** 4 * SND (SND (bn254_rcb_double r (x,y,z))))
Proof
  simp[bn254_rcb_double_def] >> ringLib.RING_TAC
QED

(* Doubling chart: tangent algebra, its affine scale, and the lift from
   affine points to arbitrary strict homogeneous representatives. *)

val bn254_rcb_double_tangent_field =
  SIMP_RULE std_ss [bn254_field_identities, bn254_base_carrier]
    (SIMP_RULE std_ss (CONJUNCTS bn254_ring_ops)
      (SIMP_RULE (srw_ss()) [bn254_ring_numeral, bn254Theory.bn254p_def]
        (Q.SPEC `toRing bn254_base_field`
          (INST_TYPE [alpha |-> ``:num``] bn254_rcb_double_tangent))));

Theorem bn254_encode_rep[local]:
  P IN bn254_g1_group.carrier ==>
  bn254_rep (sw_point_to_projective bn254_base_field P) P
Proof
  rewrite_tac[bn254_rep_def, bn254_g1_group_def, sw_group_carrier] >>
  metis_tac[sw_point_to_projective_rep, bn254_base_field_field]
QED

Theorem bn254_affine_rep[local]:
  ECAffine u v IN bn254_g1_group.carrier ==>
  bn254_rep (u,v,1) (ECAffine u v)
Proof
  mp_tac (Q.INST [`P` |-> `ECAffine u v`] bn254_encode_rep) >>
  simp[sw_point_to_projective_def, bn254_field_identities]
QED

Theorem bn254_field_one_power[local]:
  bn254_base_field.prod.exp 1 n = 1
Proof
  metis_tac[bn254_base_field_field, field_one_exp, bn254_field_identities]
QED

Theorem bn254_affine_curve[local]:
  ECAffine u v IN bn254_g1_group.carrier ==>
  u < bn254p /\ v < bn254p /\
  bn254_base_field.prod.exp v 2 =
    bn254_base_field.sum.op (bn254_base_field.prod.exp u 3) 3
Proof
  strip_tac >>
  `bn254_rep (u,v,1) (ECAffine u v)` by metis_tac[bn254_affine_rep] >>
  `u < bn254p /\ v < bn254p` by metis_tac[bn254_rep_canonical] >>
  `bn254_base_field.prod.op (bn254_base_field.prod.exp v 2) 1 =
   bn254_base_field.sum.op (bn254_base_field.prod.exp u 3)
     (bn254_base_field.prod.op 3 (bn254_base_field.prod.exp 1 3))` by
    metis_tac[bn254_rep_equation] >>
  `bn254_base_field.prod.exp v 2 < bn254p` by
    metis_tac[bn254_field_power_closed] >>
  fs[bn254_field_one_power, bn254_base_field_def, GF_eval,
     GSYM (CONJUNCT1 bn254_params)]
QED

Theorem bn254_field_product_nonzero[local]:
  x < bn254p /\ y < bn254p /\ x <> 0 /\ y <> 0 ==>
  bn254_base_field.prod.op x y <> 0
Proof
  metis_tac[bn254_base_field_field, field_mult_eq_zero,
            bn254_base_carrier, bn254_field_identities]
QED

Theorem bn254_affine_not_vertical[local]:
  ECAffine u v IN bn254_g1_group.carrier ==>
  v <> bn254_base_field.sum.inv v
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `bn254_g1_group.exp (ECAffine u v) 2 = ECInfinity` by
   (asm_simp_tac std_ss [bn254_g1_exp_two] >>
    simp[bn254_g1_group_def, sw_group_def, sw_add_def]) >>
  metis_tac[bn254_g1_no_two_torsion, sw_point_distinct]
QED

val bn254_field_num_two = SIMP_RULE std_ss [bn254_ring_ops]
  (SIMP_RULE (srw_ss()) [bn254Theory.bn254p_def]
    (Q.INST [`n` |-> `2`] bn254_ring_numeral));
val bn254_field_num_three =
  SIMP_RULE std_ss [bn254_ring_ops] bn254_ring_three;

Theorem bn254_slope_self[local]:
  sw_slope bn254_base_field bn254_g1_a u v u v =
  bn254_base_field.prod.op
    (bn254_base_field.prod.op 3 (bn254_base_field.prod.exp u 2))
    (bn254_base_field.prod.inv (bn254_base_field.prod.op 2 v))
Proof
  simp[sw_slope_def, bn254_g1_a_def,
       bn254_field_num_two, bn254_field_num_three,
       bn254_base_field_def, GF_eval]
QED

Theorem bn254_field_mul_one[local]:
  x < bn254p ==> bn254_base_field.prod.op x 1 = x
Proof
  simp[bn254_base_field_def, GF_eval, GSYM (CONJUNCT1 bn254_params)]
QED

Theorem bn254_dbl_affine_scale[local]:
  ECAffine u v IN bn254_g1_group.carrier ==>
  bn254$dbl (u,v,1) =
  sw_projective_scale bn254_base_field
    (bn254_base_field.prod.op 8 (bn254_base_field.prod.exp v 3))
    (sw_point_to_projective bn254_base_field
      (bn254_g1_group.op (ECAffine u v) (ECAffine u v)))
Proof
  strip_tac >>
  `u < bn254p /\ v < bn254p /\
   bn254_base_field.prod.exp v 2 =
     bn254_base_field.sum.op (bn254_base_field.prod.exp u 3) 3` by
    metis_tac[bn254_affine_curve] >>
  `v <> 0` by metis_tac[bn254_affine_ordinate_nonzero] >>
  `v <> bn254_base_field.sum.inv v` by
    metis_tac[bn254_affine_not_vertical] >>
  `bn254_base_field.prod.op 2 v IN bn254_base_field.carrier /\
   bn254_base_field.prod.op 2 v <> bn254_base_field.sum.id` by
   (simp_tac std_ss [bn254_base_carrier, bn254_field_identities,
                    bn254_field_mul_closed] >>
    irule bn254_field_product_nonzero >> simp[bn254_moduli_positive]) >>
  `bn254_base_field.prod.inv (bn254_base_field.prod.op 2 v) < bn254p /\
   bn254_base_field.prod.op (bn254_base_field.prod.op 2 v)
     (bn254_base_field.prod.inv (bn254_base_field.prod.op 2 v)) = 1` by
    metis_tac[sw_field_prod_inv, bn254_base_field_field,
              bn254_base_carrier, bn254_field_identities] >>
  mp_tac (Q.SPECL
    [`u`, `v`, `bn254_base_field.prod.inv (bn254_base_field.prod.op 2 v)`]
    bn254_rcb_double_tangent_field) >>
  asm_simp_tac std_ss
    [LET_THM, bn254_dbl_polynomial, bn254_moduli_positive,
     bn254_g1_group_def, sw_group_op, sw_add_def, bn254_slope_self,
     sw_add_x_def, sw_add_y_def, sw_point_to_projective_def,
     sw_projective_scale_def, bn254_field_identities,
     bn254_field_mul_one, bn254_field_mul_closed]
QED

Theorem bn254_scale_projections[local]:
  sw_projective_scale (r:'a field) k p =
    (r.prod.op k (FST p), r.prod.op k (FST (SND p)),
     r.prod.op k (SND (SND p)))
Proof
  PairCases_on `p` >> simp[sw_projective_scale_def]
QED

val bn254_rcb_double_scale_field =
  SIMP_RULE std_ss [bn254_base_carrier]
    (SIMP_RULE std_ss (CONJUNCTS bn254_ring_ops)
      (Q.SPEC `toRing bn254_base_field`
        (INST_TYPE [alpha |-> ``:num``] bn254_rcb_double_scale)));

Theorem bn254_dbl_scale:
  k < bn254p /\ x < bn254p /\ y < bn254p /\ z < bn254p ==>
  bn254$dbl (sw_projective_scale bn254_base_field k (x,y,z)) =
  sw_projective_scale bn254_base_field (bn254_base_field.prod.exp k 4)
    (bn254$dbl (x,y,z))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`k`, `x`, `y`, `z`] bn254_rcb_double_scale_field) >>
  asm_simp_tac std_ss
    [bn254_scale_projections, bn254_dbl_polynomial,
     bn254_field_mul_closed]
QED

Theorem bn254_projective_scale_rep[local]:
  k < bn254p /\ k <> 0 /\ bn254_rep p P ==>
  bn254_rep (sw_projective_scale bn254_base_field k p) P
Proof
  PairCases_on `p` >>
  simp_tac std_ss [sw_projective_scale_def, GSYM bn254_fmul_field] >>
  metis_tac[bn254_rep_scale]
QED

Theorem bn254_dbl_affine_rep[local]:
  ECAffine u v IN bn254_g1_group.carrier ==>
  bn254_rep (bn254$dbl (u,v,1))
    (bn254_g1_group.op (ECAffine u v) (ECAffine u v))
Proof
  strip_tac >>
  `u < bn254p /\ v < bn254p` by metis_tac[bn254_affine_curve] >>
  `v <> 0` by metis_tac[bn254_affine_ordinate_nonzero] >>
  `bn254_base_field.prod.exp v 3 < bn254p /\
   bn254_base_field.prod.exp v 3 <> 0` by
    metis_tac[bn254_field_power_closed, bn254_field_power_nonzero,
              DECIDE ``(3:num) <> 0``] >>
  `8 < bn254p /\ (8:num) <> 0` by simp[bn254Theory.bn254p_def] >>
  `bn254_base_field.prod.op 8 (bn254_base_field.prod.exp v 3) < bn254p /\
   bn254_base_field.prod.op 8 (bn254_base_field.prod.exp v 3) <> 0` by
    metis_tac[bn254_field_product_nonzero, bn254_field_mul_closed] >>
  `bn254_g1_group.op (ECAffine u v) (ECAffine u v)
     IN bn254_g1_group.carrier` by
    metis_tac[bn254_g1_is_group, group_op_element] >>
  asm_simp_tac std_ss [bn254_dbl_affine_scale] >>
  irule bn254_projective_scale_rep >> asm_rewrite_tac[] >>
  irule bn254_encode_rep >> asm_rewrite_tac[]
QED

Theorem bn254_dbl_rep:
  bn254_rep p P ==>
  bn254_rep (bn254$dbl p) (bn254_g1_group.op P P)
Proof
  Cases_on `P`
  >- (simp_tac std_ss [bn254_g1_group_def, sw_group_op, sw_add_def] >>
      metis_tac[bn254_dbl_infinity_rep]) >>
  rename1 `bn254_rep p (ECAffine u v)` >> strip_tac >>
  `ECAffine u v IN bn254_g1_group.carrier` by
    metis_tac[bn254_rep_member] >>
  `bn254_rep (u,v,1) (ECAffine u v)` by metis_tac[bn254_affine_rep] >>
  `sw_projective_equiv bn254_base_field (u,v,1) p` by
    metis_tac[bn254_reps_equivalent] >>
  fs[sw_projective_equiv_def, bn254_base_carrier, bn254_field_identities] >>
  `u < bn254p /\ v < bn254p` by metis_tac[bn254_affine_curve] >>
  `bn254$dbl (sw_projective_scale bn254_base_field k (u,v,1)) =
   sw_projective_scale bn254_base_field (bn254_base_field.prod.exp k 4)
     (bn254$dbl (u,v,1))` by
   (irule bn254_dbl_scale >> simp[bn254_moduli_positive]) >>
  asm_rewrite_tac[] >> irule bn254_projective_scale_rep >>
  asm_simp_tac std_ss
    [bn254_field_power_closed, bn254_field_power_nonzero,
     bn254_dbl_affine_rep]
QED

(* In the secant chart the last identity is the completeness witness:
   Z/(x2-x1)^3 is the ordinate of P-Q.  A rational affine point with zero
   ordinate would be nontrivial two-torsion, excluded above using the full
   curve cardinality. *)
Theorem bn254_rcb_add_secant[local]:
  !(r:'a Ring) x1 y1 x2 y2 di.
  x1 IN ring_carrier r /\ y1 IN ring_carrier r /\
  x2 IN ring_carrier r /\ y2 IN ring_carrier r /\ di IN ring_carrier r /\
  y1 ** 2 = x1 ** 3 + ring_of_num r 3 /\
  y2 ** 2 = x2 ** 3 + ring_of_num r 3 /\
  (x2 - x1) * di = ring_1 r ==>
  let m = (y2 - y1) * di;
      xx = m ** 2 - x1 - x2;
      yy = m * (x1 - xx) - y1;
      mn = (ring_neg r y2 - y1) * di;
      rx = mn ** 2 - x1 - x2;
      ry = mn * (x1 - rx) - y1;
      rr = bn254_rcb_add r (x1,y1,ring_1 r) (x2,y2,ring_1 r)
  in
    FST rr = SND (SND rr) * xx /\
    FST (SND rr) = SND (SND rr) * yy /\
    SND (SND rr) * di ** 3 = ry
Proof
  simp[bn254_rcb_add_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >> ringLib.RING_TAC
QED

Theorem bn254_rcb_add_scale[local]:
  !(r:'a Ring) k l x1 y1 z1 x2 y2 z2.
  k IN ring_carrier r /\ l IN ring_carrier r /\
  x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ z1 IN ring_carrier r /\
  x2 IN ring_carrier r /\ y2 IN ring_carrier r /\ z2 IN ring_carrier r ==>
  let rr = bn254_rcb_add r (x1,y1,z1) (x2,y2,z2);
      d = k ** 2 * l ** 2
  in
    bn254_rcb_add r (k * x1,k * y1,k * z1) (l * x2,l * y2,l * z2) =
      (d * FST rr,d * FST (SND rr),d * SND (SND rr))
Proof
  simp[bn254_rcb_add_def, LET_THM] >> ringLib.RING_TAC
QED

Theorem bn254_rcb_add_comm[local]:
  !(r:'a Ring) x1 y1 z1 x2 y2 z2.
  x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ z1 IN ring_carrier r /\
  x2 IN ring_carrier r /\ y2 IN ring_carrier r /\ z2 IN ring_carrier r ==>
  bn254_rcb_add r (x1,y1,z1) (x2,y2,z2) =
    bn254_rcb_add r (x2,y2,z2) (x1,y1,z1)
Proof
  simp[bn254_rcb_add_def, LET_THM] >> ringLib.RING_TAC
QED

Theorem bn254_rcb_add_infinity[local]:
  !(r:'a Ring) a x y z.
  a IN ring_carrier r /\ x IN ring_carrier r /\
  y IN ring_carrier r /\ z IN ring_carrier r ==>
  let d = a ** 2 * y
  in bn254_rcb_add r (ring_0 r,a,ring_0 r) (x,y,z) =
       (d * x,d * y,d * z)
Proof
  simp[bn254_rcb_add_def, LET_THM] >> ringLib.RING_TAC
QED

Theorem bn254_rcb_add_opposite[local]:
  !(r:'a Ring) x y.
  x IN ring_carrier r /\ y IN ring_carrier r ==>
  bn254_rcb_add r (x,y,ring_1 r) (x,ring_neg r y,ring_1 r) =
    (ring_0 r,FST (SND (bn254_rcb_double r (x,y,ring_1 r))),ring_0 r)
Proof
  simp[bn254_rcb_add_def, bn254_rcb_double_def, LET_THM] >>
  ringLib.RING_TAC
QED

Theorem bn254_neg_member[local]:
  P IN bn254_g1_group.carrier ==>
  sw_neg bn254_base_field P IN bn254_g1_group.carrier
Proof
  rewrite_tac[bn254_g1_group_def, sw_group_carrier] >>
  metis_tac[sw_neg_mem, bn254_g1_curve]
QED

Theorem bn254_field_difference_nonzero[local]:
  x < bn254p /\ y < bn254p /\ x <> y ==>
  bn254_base_field.sum.op x (bn254_base_field.sum.inv y) <> 0
Proof
  strip_tac >>
  `x IN bn254_base_field.carrier /\ y IN bn254_base_field.carrier` by
    simp[bn254_base_carrier] >>
  CCONTR_TAC >>
  `bn254_base_field.sum.inv y = bn254_base_field.sum.inv x` by
    metis_tac[bn254_base_field_field, field_add_eq_zero,
              field_neg_element, bn254_field_identities] >>
  metis_tac[bn254_base_field_field, field_neg_eq]
QED

val bn254_rcb_add_secant_field =
  SIMP_RULE std_ss [bn254_field_identities, bn254_base_carrier]
    (SIMP_RULE std_ss (CONJUNCTS bn254_ring_ops)
      (SIMP_RULE (srw_ss()) [bn254_ring_numeral, bn254Theory.bn254p_def]
        (Q.SPEC `toRing bn254_base_field`
          (INST_TYPE [alpha |-> ``:num``] bn254_rcb_add_secant))));

Theorem bn254_field_mul_zero[local]:
  bn254_base_field.prod.op 0 x = 0 /\
  bn254_base_field.prod.op x 0 = 0
Proof
  simp[bn254_base_field_def, GF_eval]
QED

Theorem bn254_triple_projections[local]:
  (p:'a # 'b # 'c) = q <=>
  FST p = FST q /\
  FST (SND p) = FST (SND q) /\ SND (SND p) = SND (SND q)
Proof
  PairCases_on `p` >> PairCases_on `q` >> simp[]
QED

Theorem bn254_add_distinct_rep[local]:
  ECAffine x1 y1 IN bn254_g1_group.carrier /\
  ECAffine x2 y2 IN bn254_g1_group.carrier /\ x1 <> x2 ==>
  bn254_rep (bn254$add (x1,y1,1) (x2,y2,1))
    (bn254_g1_group.op (ECAffine x1 y1) (ECAffine x2 y2))
Proof
  strip_tac >>
  `x1 < bn254p /\ y1 < bn254p /\
   bn254_base_field.prod.exp y1 2 =
     bn254_base_field.sum.op (bn254_base_field.prod.exp x1 3) 3` by
    metis_tac[bn254_affine_curve] >>
  `x2 < bn254p /\ y2 < bn254p /\
   bn254_base_field.prod.exp y2 2 =
     bn254_base_field.sum.op (bn254_base_field.prod.exp x2 3) 3` by
    metis_tac[bn254_affine_curve] >>
  qabbrev_tac
    `di = bn254_base_field.prod.inv
      (bn254_base_field.sum.op x2 (bn254_base_field.sum.inv x1))` >>
  qabbrev_tac `m = sw_slope bn254_base_field bn254_g1_a x1 y1 x2 y2` >>
  qabbrev_tac `xp = sw_add_x bn254_base_field m x1 x2` >>
  qabbrev_tac `yp = sw_add_y bn254_base_field m x1 y1 xp` >>
  qabbrev_tac
    `mn = sw_slope bn254_base_field bn254_g1_a x1 y1 x2
      (bn254_base_field.sum.inv y2)` >>
  qabbrev_tac `xm = sw_add_x bn254_base_field mn x1 x2` >>
  qabbrev_tac `ym = sw_add_y bn254_base_field mn x1 y1 xm` >>
  qabbrev_tac `rr = bn254$add (x1,y1,1) (x2,y2,1)` >>
  `bn254_g1_group.op (ECAffine x1 y1) (ECAffine x2 y2) = ECAffine xp yp /\
   bn254_g1_group.op (ECAffine x1 y1)
     (sw_neg bn254_base_field (ECAffine x2 y2)) = ECAffine xm ym` by
    simp[bn254_g1_group_def, sw_group_op, sw_add_def, sw_neg_def,
         Abbr `m`, Abbr `xp`, Abbr `yp`, Abbr `mn`, Abbr `xm`, Abbr `ym`] >>
  `bn254_base_field.sum.op x2 (bn254_base_field.sum.inv x1)
     IN bn254_base_field.carrier /\
   bn254_base_field.sum.op x2 (bn254_base_field.sum.inv x1) <>
     bn254_base_field.sum.id` by
   (simp_tac std_ss
      [bn254_base_carrier, bn254_field_identities, bn254_field_add_closed] >>
    irule bn254_field_difference_nonzero >>
    asm_rewrite_tac[] >> metis_tac[]) >>
  `di < bn254p /\
   bn254_base_field.prod.op
     (bn254_base_field.sum.op x2 (bn254_base_field.sum.inv x1)) di = 1` by
   (qunabbrev_tac `di` >>
    metis_tac[sw_field_prod_inv, bn254_base_field_field,
              bn254_base_carrier, bn254_field_identities]) >>
  `FST rr = bn254_base_field.prod.op (SND (SND rr)) xp /\
   FST (SND rr) = bn254_base_field.prod.op (SND (SND rr)) yp /\
   bn254_base_field.prod.op (SND (SND rr))
     (bn254_base_field.prod.exp di 3) = ym` by
   (mp_tac (Q.SPECL [`x1`, `y1`, `x2`, `y2`, `di`]
      bn254_rcb_add_secant_field) >>
    asm_simp_tac std_ss
      [LET_THM, Abbr `rr`, Abbr `m`, Abbr `xp`, Abbr `yp`,
       Abbr `mn`, Abbr `xm`, Abbr `ym`, Abbr `di`,
       sw_slope_def, sw_add_x_def, sw_add_y_def,
       bn254_add_polynomial, bn254_moduli_positive]) >>
  `sw_neg bn254_base_field (ECAffine x2 y2)
     IN bn254_g1_group.carrier` by metis_tac[bn254_neg_member] >>
  `ECAffine xm ym IN bn254_g1_group.carrier` by
    metis_tac[bn254_g1_is_group, group_op_element] >>
  `ym <> 0` by metis_tac[bn254_affine_ordinate_nonzero] >>
  `SND (SND rr) <> 0` by (CCONTR_TAC >> fs[bn254_field_mul_zero]) >>
  `SND (SND rr) < bn254p` by
   (qunabbrev_tac `rr` >> simp_tac std_ss [bn254_add_canonical]) >>
  `ECAffine xp yp IN bn254_g1_group.carrier` by
    metis_tac[bn254_g1_is_group, group_op_element] >>
  `bn254_rep (xp,yp,1) (ECAffine xp yp)` by metis_tac[bn254_affine_rep] >>
  `bn254_rep
     (sw_projective_scale bn254_base_field (SND (SND rr)) (xp,yp,1))
     (ECAffine xp yp)` by
   (irule bn254_projective_scale_rep >> asm_rewrite_tac[]) >>
  `rr = sw_projective_scale bn254_base_field (SND (SND rr)) (xp,yp,1)` by
    asm_simp_tac std_ss
      [bn254_triple_projections, bn254_scale_projections,
       bn254_field_mul_one] >>
  metis_tac[]
QED

val bn254_rcb_add_self_field =
  SIMP_RULE std_ss [bn254_base_carrier]
    (SIMP_RULE std_ss (CONJUNCTS bn254_ring_ops)
      (SIMP_RULE (srw_ss()) [bn254_ring_numeral, bn254Theory.bn254p_def]
        (Q.SPEC `toRing bn254_base_field`
          (INST_TYPE [alpha |-> ``:num``] bn254_rcb_add_self))));

Theorem bn254_add_self:
  bn254_rep p P ==> bn254$add p p = bn254$dbl p
Proof
  PairCases_on `p` >> rename1 `bn254_rep (x,y,z) P` >> strip_tac >>
  imp_res_tac bn254_rep_canonical >>
  imp_res_tac bn254_rep_equation >>
  mp_tac (Q.SPECL [`x`, `y`, `z`] bn254_rcb_add_self_field) >>
  asm_simp_tac std_ss [bn254_add_polynomial, bn254_dbl_polynomial]
QED

val bn254_rcb_add_opposite_field =
  SIMP_RULE std_ss [bn254_field_identities, bn254_base_carrier]
    (SIMP_RULE std_ss (CONJUNCTS bn254_ring_ops)
      (Q.SPEC `toRing bn254_base_field`
        (INST_TYPE [alpha |-> ``:num``] bn254_rcb_add_opposite)));

Theorem bn254_add_opposite[local]:
  x < bn254p /\ y < bn254p ==>
  bn254$add (x,y,1) (x,bn254_base_field.sum.inv y,1) =
    (0,FST (SND (bn254$dbl (x,y,1))),0)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`x`, `y`] bn254_rcb_add_opposite_field) >>
  asm_simp_tac std_ss
    [bn254_add_polynomial, bn254_dbl_polynomial,
     bn254_field_neg_closed, bn254_moduli_positive]
QED

Theorem bn254_rep_middle_nonzero[local]:
  bn254_rep p P ==> FST (SND p) <> 0
Proof
  PairCases_on `p` >> simp_tac std_ss [] >>
  metis_tac[bn254_rep_ordinate_nonzero]
QED

(* The opposite-input formula has exactly the ordinate of the actual double.
   The proved doubling refinement and odd group order make it nonzero. *)
Theorem bn254_add_opposite_rep[local]:
  ECAffine x y IN bn254_g1_group.carrier ==>
  bn254_rep
    (bn254$add (x,y,1) (x,bn254_base_field.sum.inv y,1)) ECInfinity
Proof
  strip_tac >>
  `x < bn254p /\ y < bn254p` by metis_tac[bn254_affine_curve] >>
  `bn254_rep (bn254$dbl (x,y,1))
     (bn254_g1_group.op (ECAffine x y) (ECAffine x y))` by
    metis_tac[bn254_affine_rep, bn254_dbl_rep] >>
  `FST (SND (bn254$dbl (x,y,1))) <> 0` by
    metis_tac[bn254_rep_middle_nonzero] >>
  asm_simp_tac std_ss
    [bn254_add_opposite, bn254_rep_infinity, bn254_dbl_canonical]
QED

Theorem bn254_same_x[local]:
  ECAffine x y1 IN bn254_g1_group.carrier /\
  ECAffine x y2 IN bn254_g1_group.carrier ==>
  y2 = y1 \/ y2 = bn254_base_field.sum.inv y1
Proof
  rewrite_tac[bn254_g1_group_def, sw_group_carrier, sw_points_member] >>
  metis_tac[sw_same_x_on_curve, bn254_g1_curve]
QED

Theorem bn254_field_neg_neg[local]:
  y < bn254p ==>
  bn254_base_field.sum.inv (bn254_base_field.sum.inv y) = y
Proof
  metis_tac[bn254_base_field_field, field_neg_neg, bn254_base_carrier]
QED

Theorem bn254_add_affine_rep[local]:
  ECAffine x1 y1 IN bn254_g1_group.carrier /\
  ECAffine x2 y2 IN bn254_g1_group.carrier ==>
  bn254_rep (bn254$add (x1,y1,1) (x2,y2,1))
    (bn254_g1_group.op (ECAffine x1 y1) (ECAffine x2 y2))
Proof
  strip_tac >> Cases_on `x1 = x2`
  >- (gvs[] >>
      `y2 = y1 \/ y2 = bn254_base_field.sum.inv y1` by
        metis_tac[bn254_same_x]
      >- metis_tac[bn254_add_self, bn254_affine_rep, bn254_dbl_rep] >>
      gvs[] >>
      `y1 < bn254p` by metis_tac[bn254_affine_curve] >>
      asm_simp_tac std_ss
        [bn254_g1_group_def, sw_group_op, sw_add_def,
         bn254_field_neg_neg] >>
      metis_tac[bn254_add_opposite_rep]) >>
  metis_tac[bn254_add_distinct_rep]
QED

val bn254_rcb_add_comm_field =
  SIMP_RULE std_ss [bn254_base_carrier]
    (SIMP_RULE std_ss (CONJUNCTS bn254_ring_ops)
      (Q.SPEC `toRing bn254_base_field`
        (INST_TYPE [alpha |-> ``:num``] bn254_rcb_add_comm)));

Theorem bn254_add_comm:
  bn254_rep p P /\ bn254_rep q Q ==> bn254$add p q = bn254$add q p
Proof
  PairCases_on `p` >> PairCases_on `q` >> strip_tac >>
  `p0 < bn254p /\ p1 < bn254p /\ p2 < bn254p /\
   q0 < bn254p /\ q1 < bn254p /\ q2 < bn254p` by
    metis_tac[bn254_rep_canonical] >>
  mp_tac (Q.SPECL [`p0`, `p1`, `p2`, `q0`, `q1`, `q2`]
    bn254_rcb_add_comm_field) >>
  asm_simp_tac std_ss [bn254_add_polynomial]
QED

val bn254_rcb_add_scale_field =
  SIMP_RULE std_ss [bn254_base_carrier]
    (SIMP_RULE std_ss (CONJUNCTS bn254_ring_ops)
      (Q.SPEC `toRing bn254_base_field`
        (INST_TYPE [alpha |-> ``:num``] bn254_rcb_add_scale)));

Theorem bn254_add_scale:
  k < bn254p /\ l < bn254p /\
  x1 < bn254p /\ y1 < bn254p /\ z1 < bn254p /\
  x2 < bn254p /\ y2 < bn254p /\ z2 < bn254p ==>
  bn254$add
    (sw_projective_scale bn254_base_field k (x1,y1,z1))
    (sw_projective_scale bn254_base_field l (x2,y2,z2)) =
  sw_projective_scale bn254_base_field
    (bn254_base_field.prod.op
      (bn254_base_field.prod.exp k 2) (bn254_base_field.prod.exp l 2))
    (bn254$add (x1,y1,z1) (x2,y2,z2))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`k`, `l`, `x1`, `y1`, `z1`, `x2`, `y2`, `z2`]
    bn254_rcb_add_scale_field) >>
  asm_simp_tac std_ss
    [LET_THM, bn254_scale_projections, bn254_add_polynomial,
     bn254_field_mul_closed]
QED

Theorem bn254_field_one_mul[local]:
  x < bn254p ==> bn254_base_field.prod.op 1 x = x
Proof
  simp[bn254_base_field_def, GF_eval, GSYM (CONJUNCT1 bn254_params)]
QED

val bn254_rcb_add_infinity_field =
  SIMP_RULE std_ss [bn254_field_identities, bn254_base_carrier]
    (SIMP_RULE std_ss (CONJUNCTS bn254_ring_ops)
      (Q.SPEC `toRing bn254_base_field`
        (INST_TYPE [alpha |-> ``:num``] bn254_rcb_add_infinity)));

Theorem bn254_add_zero_scale[local]:
  x < bn254p /\ y < bn254p /\ z < bn254p ==>
  bn254$add bn254$zero (x,y,z) =
    sw_projective_scale bn254_base_field y (x,y,z)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`1`, `x`, `y`, `z`] bn254_rcb_add_infinity_field) >>
  asm_simp_tac std_ss
    [LET_THM, bn254Theory.zero_def, bn254_add_polynomial,
     bn254_scale_projections, bn254_field_one_power,
     bn254_field_one_mul, bn254_moduli_positive]
QED

Theorem bn254_add_zero_rep[local]:
  bn254_rep p P ==> bn254_rep (bn254$add bn254$zero p) P
Proof
  PairCases_on `p` >> strip_tac >>
  `p0 < bn254p /\ p1 < bn254p /\ p2 < bn254p /\ p1 <> 0` by
    metis_tac[bn254_rep_canonical, bn254_rep_ordinate_nonzero] >>
  asm_simp_tac std_ss [bn254_add_zero_scale] >>
  irule bn254_projective_scale_rep >> asm_rewrite_tac[]
QED

Theorem bn254_add_encode_rep[local]:
  P IN bn254_g1_group.carrier /\ Q IN bn254_g1_group.carrier ==>
  bn254_rep
    (bn254$add (sw_point_to_projective bn254_base_field P)
      (sw_point_to_projective bn254_base_field Q))
    (bn254_g1_group.op P Q)
Proof
  strip_tac >> Cases_on `P`
  >- (simp_tac std_ss
        [sw_point_to_projective_def, bn254_field_identities,
         GSYM bn254Theory.zero_def, bn254_g1_group_def,
         sw_group_op, sw_add_def] >>
      metis_tac[bn254_add_zero_rep, bn254_encode_rep]) >>
  rename1 `ECAffine u v IN bn254_g1_group.carrier` >>
  Cases_on `Q`
  >- (simp_tac std_ss
        [sw_point_to_projective_def, bn254_field_identities,
         GSYM bn254Theory.zero_def, bn254_g1_group_def,
         sw_group_op, sw_add_def] >>
      `bn254_rep (u,v,1) (ECAffine u v)` by metis_tac[bn254_affine_rep] >>
      `bn254$add (u,v,1) bn254$zero = bn254$add bn254$zero (u,v,1)` by
        metis_tac[bn254_add_comm, bn254_zero_rep] >>
      metis_tac[bn254_add_zero_rep]) >>
  rename1 `ECAffine x y IN bn254_g1_group.carrier` >>
  simp_tac std_ss [sw_point_to_projective_def, bn254_field_identities] >>
  metis_tac[bn254_add_affine_rep]
QED

Theorem bn254_reps_scaled[local]:
  bn254_rep p P /\ bn254_rep q P ==>
  ?k. k < bn254p /\ k <> 0 /\
      q = sw_projective_scale bn254_base_field k p
Proof
  strip_tac >>
  `sw_projective_equiv bn254_base_field p q` by
    metis_tac[bn254_reps_equivalent] >>
  fs[sw_projective_equiv_def, bn254_base_carrier, bn254_field_identities] >>
  metis_tac[]
QED

(* Complete addition: all chart branches have been established on canonical
   encodings; nonzero rescaling now handles arbitrary representatives. *)

Theorem bn254_add_rep:
  bn254_rep p P /\ bn254_rep q Q ==>
  bn254_rep (bn254$add p q) (bn254_g1_group.op P Q)
Proof
  strip_tac >>
  `P IN bn254_g1_group.carrier /\ Q IN bn254_g1_group.carrier` by
    metis_tac[bn254_rep_member] >>
  qabbrev_tac `ep = sw_point_to_projective bn254_base_field P` >>
  qabbrev_tac `eq = sw_point_to_projective bn254_base_field Q` >>
  `bn254_rep ep P /\ bn254_rep eq Q` by
   (simp_tac std_ss [Abbr `ep`, Abbr `eq`] >>
    metis_tac[bn254_encode_rep]) >>
  `?k. k < bn254p /\ k <> 0 /\
       p = sw_projective_scale bn254_base_field k ep` by
    metis_tac[bn254_reps_scaled] >>
  `?l. l < bn254p /\ l <> 0 /\
       q = sw_projective_scale bn254_base_field l eq` by
    metis_tac[bn254_reps_scaled] >>
  `bn254_rep (bn254$add ep eq) (bn254_g1_group.op P Q)` by
   (simp_tac std_ss [Abbr `ep`, Abbr `eq`] >>
    irule bn254_add_encode_rep >> asm_rewrite_tac[]) >>
  `bn254_base_field.prod.exp k 2 < bn254p /\
   bn254_base_field.prod.exp k 2 <> 0 /\
   bn254_base_field.prod.exp l 2 < bn254p /\
   bn254_base_field.prod.exp l 2 <> 0` by
    metis_tac[bn254_field_power_closed, bn254_field_power_nonzero,
              DECIDE ``(2:num) <> 0``] >>
  `bn254_base_field.prod.op
     (bn254_base_field.prod.exp k 2) (bn254_base_field.prod.exp l 2) < bn254p /\
   bn254_base_field.prod.op
     (bn254_base_field.prod.exp k 2) (bn254_base_field.prod.exp l 2) <> 0` by
    metis_tac[bn254_field_mul_closed, bn254_field_product_nonzero] >>
  `bn254_rep
     (sw_projective_scale bn254_base_field
       (bn254_base_field.prod.op
         (bn254_base_field.prod.exp k 2) (bn254_base_field.prod.exp l 2))
       (bn254$add ep eq))
     (bn254_g1_group.op P Q)` by
   (irule bn254_projective_scale_rep >> asm_rewrite_tac[]) >>
  PairCases_on `ep` >> PairCases_on `eq` >>
  `ep0 < bn254p /\ ep1 < bn254p /\ ep2 < bn254p /\
   eq0 < bn254p /\ eq1 < bn254p /\ eq2 < bn254p` by
    metis_tac[bn254_rep_canonical] >>
  asm_simp_tac std_ss [bn254_add_scale]
QED

Theorem bn254_add_nonzero_triple:
  bn254_rep p P /\ bn254_rep q Q ==> bn254$add p q <> (0,0,0)
Proof
  metis_tac[bn254_add_rep, bn254_rep_nonzero_triple]
QED

(* Scalar loop: binary group algebra and the generalized accumulator
   invariant, followed by the executable scalar-selection branches. *)

Theorem bn254_binary_scalar[local]:
  (n:num) = (if ODD n then 1 else 0) + 2 * (n DIV 2)
Proof
  `n = n DIV 2 * 2 + n MOD 2` by
    metis_tac[DIVISION, DECIDE ``(0:num) < 2``] >>
  Cases_on `ODD n` >> fs[MOD_2, EVEN_ODD]
QED

Theorem bn254_binary_exp[local]:
  P IN bn254_g1_group.carrier ==>
  bn254_g1_group.exp P n =
    if ODD n then
      bn254_g1_group.op P
        (bn254_g1_group.exp (bn254_g1_group.op P P) (n DIV 2))
    else bn254_g1_group.exp (bn254_g1_group.op P P) (n DIV 2)
Proof
  strip_tac >>
  `bn254_g1_group.exp (bn254_g1_group.op P P) (n DIV 2) =
   bn254_g1_group.exp P (2 * (n DIV 2))` by
    metis_tac[bn254_g1_is_group, bn254_g1_exp_two, group_exp_mult] >>
  mp_tac bn254_binary_scalar >>
  Cases_on `ODD n` >> asm_simp_tac std_ss [] >> strip_tac >>
  metis_tac[bn254_g1_is_group, group_exp_add, group_exp_1]
QED

Theorem bn254_accumulator_step[local]:
  A IN bn254_g1_group.carrier /\ P IN bn254_g1_group.carrier ==>
  bn254_g1_group.op
    (if ODD n then bn254_g1_group.op A P else A)
    (bn254_g1_group.exp (bn254_g1_group.op P P) (n DIV 2)) =
  bn254_g1_group.op A (bn254_g1_group.exp P n)
Proof
  strip_tac >>
  `bn254_g1_group.op P P IN bn254_g1_group.carrier` by
    metis_tac[bn254_g1_is_group, group_op_element] >>
  `bn254_g1_group.exp (bn254_g1_group.op P P) (n DIV 2)
     IN bn254_g1_group.carrier` by
    metis_tac[bn254_g1_is_group, group_exp_element] >>
  mp_tac bn254_binary_exp >> asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >>
  Cases_on `ODD n` >> fs[] >>
  metis_tac[bn254_g1_is_group, group_assoc]
QED

(* The accumulator denotes A + [n]P at every recursive call.  In particular
   the invariant is not restricted to reduced scalars or a distinguished
   starting accumulator. *)
Theorem bn254_mul_loop_rep:
  !a p n. !A P.
  bn254_rep a A /\ bn254_rep p P ==>
  bn254_rep (bn254$mul_loop a p n)
    (bn254_g1_group.op A (bn254_g1_group.exp P n))
Proof
  ho_match_mp_tac bn254Theory.mul_loop_ind >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  `A IN bn254_g1_group.carrier /\ P IN bn254_g1_group.carrier` by
    metis_tac[bn254_rep_member] >>
  Cases_on `n = 0`
  >- asm_simp_tac std_ss
       [Once bn254Theory.mul_loop_def, group_exp_0,
        GSYM bn254_g1_identity, bn254_g1_is_group, group_rid] >>
  `bn254_rep (if ODD n then bn254$add a p else a)
     (if ODD n then bn254_g1_group.op A P else A)` by
   (Cases_on `ODD n` >> asm_simp_tac std_ss [] >>
    metis_tac[bn254_add_rep]) >>
  `bn254_rep (bn254$dbl p) (bn254_g1_group.op P P)` by
    metis_tac[bn254_dbl_rep] >>
  `bn254_rep
     (bn254$mul_loop (if ODD n then bn254$add a p else a)
       (bn254$dbl p) (n DIV 2))
     (bn254_g1_group.op (if ODD n then bn254_g1_group.op A P else A)
       (bn254_g1_group.exp (bn254_g1_group.op P P) (n DIV 2)))` by
   (qpat_x_assum `!a' p' n'. _` (qspecl_then
      [`if ODD n then bn254$add a p else a`, `bn254$dbl p`, `n DIV 2`]
      mp_tac) >>
    asm_rewrite_tac[] >>
    disch_then (qspecl_then
      [`if ODD n then bn254_g1_group.op A P else A`,
       `bn254_g1_group.op P P`] mp_tac) >>
    asm_rewrite_tac[]) >>
  asm_simp_tac std_ss [Once bn254Theory.mul_loop_def, LET_THM] >>
  metis_tac[bn254_accumulator_step]
QED

Theorem bn254_mul_loop_zero_rep:
  bn254_rep p P ==>
  bn254_rep (bn254$mul_loop bn254$zero p k) (bn254_g1_group.exp P k)
Proof
  strip_tac >>
  `P IN bn254_g1_group.carrier` by metis_tac[bn254_rep_member] >>
  `bn254_g1_group.exp P k IN bn254_g1_group.carrier` by
    metis_tac[bn254_g1_is_group, group_exp_element] >>
  mp_tac (Q.SPECL [`bn254$zero`, `p`, `k`, `ECInfinity`, `P`]
    bn254_mul_loop_rep) >>
  asm_simp_tac std_ss
    [bn254_zero_rep, GSYM bn254_g1_identity, bn254_g1_is_group, group_lid]
QED

Theorem bn254_mul_rep:
  bn254_rep p P ==>
  bn254_rep (bn254$mul p k) (bn254_g1_group.exp P k)
Proof
  PairCases_on `p` >> strip_tac >>
  `P IN bn254_g1_group.carrier` by metis_tac[bn254_rep_member] >>
  Cases_on `k = 0`
  >- asm_simp_tac std_ss
       [bn254Theory.mul_def, group_exp_0, bn254_g1_identity,
        bn254_zero_rep] >>
  Cases_on `p2 = 0`
  >- (`P = ECInfinity` by
       (gvs[] >> metis_tac[bn254_rep_zero_denominator]) >>
      `bn254_g1_group.exp P k = ECInfinity` by
        metis_tac[bn254_g1_is_group, bn254_g1_identity, group_id_exp] >>
      asm_simp_tac std_ss [bn254Theory.mul_def] >> metis_tac[]) >>
  Cases_on `k = 1`
  >- asm_simp_tac std_ss
       [bn254Theory.mul_def, bn254_g1_is_group, group_exp_1] >>
  asm_simp_tac std_ss [bn254Theory.mul_def, LET_THM] >>
  Cases_on `k MOD bn254n = 0` >> asm_simp_tac std_ss [] >>
  metis_tac[bn254_mul_loop_zero_rep, bn254_rep_scalar_reduce]
QED

Theorem bn254_mul_nonzero_triple:
  bn254_rep p P ==> bn254$mul p k <> (0,0,0)
Proof
  metis_tac[bn254_mul_rep, bn254_rep_nonzero_triple]
QED
