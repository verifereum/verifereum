(* P-256 complete homogeneous group operations and ECDSA verification.
   r1_dbl_rep, r1_add_rep and r1_mul_rep refine executable operations for
   represented curve points. p256verify_correct equates the boolean verifier
   on a bytes32 hash with p256_ecdsa_verify on its natural-number value.
   p256verify_rejection characterizes invalid scalars/keys, infinity sums
   and affine x-coordinate mismatch; soundness and completeness follow
   without additional caller-side validity hypotheses. *)

Theory secp256r1GroupCorrectness
Ancestors
  secp256r1 secp256r1Correctness secp256r1FieldCorrectness p256Instance
  cofactorOneInstances namedPrimes namedPrimeFields fieldInstances
  shortWeierstrass shortWeierstrassGroup shortWeierstrassProjective
  field ring ringLib group arithmetic words vfmTypes
Libs
  ringLib


(* Representation and closure: full-group facts and strict homogeneous
   guards needed by the complete operation charts. *)

(* All rational P-256 points are covered.  In particular, completeness does
   not require a separate generator-subgroup premise for either input. *)

Theorem p256_is_group[local]:
  Group p256_group
Proof
  metis_tac[p256_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem p256_identity[local]:
  p256_group.id = ECInfinity
Proof
  simp[p256_group_def, sw_group_id]
QED

Theorem p256_exp_two[local]:
  P IN p256_group.carrier ==>
  p256_group.exp P 2 = p256_group.op P P
Proof
  strip_tac >> `(2:num) = 1 + 1` by decide_tac >>
  metis_tac[group_exp_add, group_exp_1, p256_is_group]
QED

Theorem r1_field_neg_zero[local]:
  p256_base_field.sum.inv 0 = 0
Proof
  mp_tac (Q.INST [`x` |-> `0`] r1_fneg_field) >>
  simp[r1_moduli_positive, secp256r1Theory.r1_fneg_def]
QED

(* The upstream full-curve exclusion, not merely the order of the generator,
   rules out the zero ordinates that would make an RCB chart degenerate. *)

Theorem r1_no_two_torsion:
  P IN p256_group.carrier /\
  p256_group.exp P 2 = ECInfinity ==> P = ECInfinity
Proof
  simp[p256_group_def, sw_group_carrier, p256_no_two_torsion]
QED

Theorem r1_affine_ordinate_nonzero:
  ECAffine x y IN p256_group.carrier ==> y <> 0
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `p256_group.exp (ECAffine x 0) 2 = ECInfinity` by
   (asm_simp_tac std_ss [p256_exp_two] >>
    simp[p256_group_def, sw_group_def, sw_add_def,
         r1_field_neg_zero]) >>
  metis_tac[r1_no_two_torsion, sw_point_distinct]
QED

Theorem r1_rep_canonical:
  r1_rep (x,y,z) P ==> x < secp256r1P /\ y < secp256r1P /\ z < secp256r1P
Proof
  simp[r1_rep_def, sw_projective_rep_def, sw_projective_valid_def,
       r1_field_carrier]
QED

Theorem r1_rep_nonzero_triple:
  r1_rep p P ==> p <> (0,0,0)
Proof
  PairCases_on `p` >>
  simp[r1_rep_def, sw_projective_rep_def, sw_projective_valid_def,
       r1_field_identities]
QED

Theorem r1_rep_affine_full[local]:
  r1_rep (x,y,z) (ECAffine u v) ==>
  u = p256_base_field.prod.op x ((Invertibles p256_base_field.prod).inv z) /\
  v = p256_base_field.prod.op y ((Invertibles p256_base_field.prod).inv z)
Proof
  simp[r1_rep_def, sw_projective_rep_affine] >> metis_tac[]
QED

Theorem r1_rep_ordinate_nonzero:
  r1_rep (x,y,z) P ==> y <> 0
Proof
  strip_tac >> Cases_on `P`
  >- fs[r1_rep_infinity] >>
  rename1 `r1_rep (x,y,z) (ECAffine u v)` >>
  CCONTR_TAC >> fs[] >>
  `v = 0` by
    (imp_res_tac r1_rep_affine_full >>
     fs[p256_base_field_def, GF_eval]) >>
  metis_tac[r1_rep_member, r1_affine_ordinate_nonzero]
QED

Theorem r1_curve_coefficients[local]:
  p256_a < secp256r1P /\ p256_b < secp256r1P
Proof
  simp[p256_a_def, p256_b_def, r1_parameters, p256_p_def]
QED

Theorem r1_rep_curve:
  r1_rep p P ==> sw_projective_on_curve p256_base_field p256_a p256_b p
Proof
  metis_tac[r1_rep_def, sw_projective_rep_iff_curve, p256_base_field_field,
            r1_curve_coefficients, r1_field_carrier]
QED

Theorem r1_fadd_closed[local]:
  r1_fadd x y < secp256r1P
Proof
  simp[secp256r1Theory.r1_fadd_def, r1_moduli_positive]
QED

Theorem r1_fmul_closed[local]:
  r1_fmul x y < secp256r1P
Proof
  simp[secp256r1Theory.r1_fmul_def, r1_moduli_positive]
QED

Theorem r1_dbl_canonical:
  FST (r1_dbl p) < secp256r1P /\
  FST (SND (r1_dbl p)) < secp256r1P /\
  SND (SND (r1_dbl p)) < secp256r1P
Proof
  PairCases_on `p` >>
  simp[secp256r1Theory.r1_dbl_def, LET_THM, r1_fsub_canonical,
       r1_fadd_closed, r1_fmul_closed]
QED

Theorem r1_add_canonical:
  FST (r1_add p q) < secp256r1P /\
  FST (SND (r1_add p q)) < secp256r1P /\
  SND (SND (r1_add p q)) < secp256r1P
Proof
  PairCases_on `p` >> PairCases_on `q` >>
  simp[secp256r1Theory.r1_add_def, LET_THM, r1_fsub_canonical,
       r1_fadd_closed, r1_fmul_closed]
QED

val r1_ring_ops = MATCH_MP sw_ring_ops p256_base_field_field;

Theorem r1_ring_numeral[local]:
  ring_of_num (toRing p256_base_field) n = n MOD secp256r1P
Proof
  simp_tac std_ss
    [r1_ring_ops, p256_base_field_def, GF_one] >>
  simp[GF_property, add_mod_exp, GSYM (CONJUNCT1 r1_parameters),
       r1_moduli_positive]
QED

Theorem r1_ring_carrier[local]:
  x IN ring_carrier (toRing p256_base_field) <=> x < secp256r1P
Proof
  simp[r1_ring_ops, r1_field_carrier]
QED

Theorem r1_field_add_closed[local]:
  p256_base_field.sum.op x y < secp256r1P
Proof
  simp[GSYM r1_fadd_field, r1_fadd_closed]
QED

Theorem r1_field_mul_closed[local]:
  p256_base_field.prod.op x y < secp256r1P
Proof
  simp[GSYM r1_fmul_field, r1_fmul_closed]
QED

Theorem r1_field_neg_closed[local]:
  x < secp256r1P ==> p256_base_field.sum.inv x < secp256r1P
Proof
  metis_tac[r1_fneg_field, r1_fneg_canonical]
QED

(* Polynomial operation charts: the ring argument makes field subtraction
   explicit; executable identities and completeness witnesses follow. *)

Overload "+"[local] = ``ring_add (r:'a Ring)``

Overload "-"[local] =
  ``\x y. ring_add (r:'a Ring) x (ring_neg r y)``

Overload "*"[local] = ``ring_mul (r:'a Ring)``

Overload "**"[local] = ``ring_pow (r:'a Ring)``

Definition r1_rcb_double_def:
  r1_rcb_double (r:'a Ring) a b (x,y,z) =
    let h = ring_of_num r 2 * a * x * z + ring_of_num r 3 * b * z ** 2;
        k = a * (x ** 2 - a * z ** 2) + ring_of_num r 6 * b * x * z;
        l = ring_of_num r 3 * x ** 2 + a * z ** 2
    in
      (ring_of_num r 2 * x * y * (y ** 2 - h) - ring_of_num r 2 * y * z * k,
       y ** 4 - h ** 2 + l * k,
       ring_of_num r 8 * y ** 3 * z)
End

Definition r1_rcb_add_def:
  r1_rcb_add (r:'a Ring) a b (x1,y1,z1) (x2,y2,z2) =
    let aa = x1 * y2 + y1 * x2;
        bb = x1 * z2 + z1 * x2;
        cc = y1 * z2 + z1 * y2;
        tt = x1 * x2;
        uu = y1 * y2;
        vv = z1 * z2;
        hh = a * bb + ring_of_num r 3 * b * vv;
        kk = ring_of_num r 3 * b * bb + a * (tt - a * vv);
        ll = ring_of_num r 3 * tt + a * vv
    in
      (aa * (uu - hh) - cc * kk,
       uu ** 2 - hh ** 2 + ll * kk,
       cc * (uu + hh) + aa * ll)
End

val r1_ring_three = SIMP_RULE (srw_ss()) [secp256r1P_def]
  (Q.INST [`n` |-> `3`] r1_ring_numeral);

Theorem r1_b3_ring[local]:
  ring_mul (toRing p256_base_field) p256_b 3 =
  ring_mul (toRing p256_base_field) p256_b
    (ring_of_num (toRing p256_base_field) 3)
Proof
  metis_tac[r1_ring_three]
QED

(* These equalities concern the actual executable formulas.  All subsequent
   group contracts use the strict homogeneous representation relation. *)

Theorem r1_dbl_polynomial:
  !x y z. x < secp256r1P /\ y < secp256r1P /\ z < secp256r1P ==>
  r1_dbl (x,y,z) =
    r1_rcb_double (toRing p256_base_field) p256_a p256_b (x,y,z)
Proof
  rpt strip_tac >>
  simp_tac std_ss
    [r1_rcb_double_def, secp256r1Theory.r1_dbl_def, LET_THM] >>
  asm_simp_tac std_ss
    [r1_fsub_field, r1_fadd_closed, r1_fmul_closed,
     r1_field_add_closed, r1_field_mul_closed,
     r1_field_neg_closed] >>
  rewrite_tac[r1_fadd_field, r1_fmul_field, r1_parameters] >>
  rewrite_tac (map GSYM (CONJUNCTS r1_ring_ops)) >>
  rewrite_tac[r1_b3_ring] >>
  `p256_a < secp256r1P /\ p256_b < secp256r1P` by simp[r1_curve_coefficients] >>
  fs[GSYM r1_ring_carrier] >>
  qabbrev_tac `r = toRing p256_base_field` >>
  ringLib.RING_TAC
QED

Theorem r1_add_polynomial:
  !x1 y1 z1 x2 y2 z2.
  x1 < secp256r1P /\ y1 < secp256r1P /\ z1 < secp256r1P /\
  x2 < secp256r1P /\ y2 < secp256r1P /\ z2 < secp256r1P ==>
  r1_add (x1,y1,z1) (x2,y2,z2) =
    r1_rcb_add (toRing p256_base_field) p256_a p256_b (x1,y1,z1) (x2,y2,z2)
Proof
  rpt strip_tac >>
  simp_tac std_ss [r1_rcb_add_def, secp256r1Theory.r1_add_def, LET_THM] >>
  asm_simp_tac std_ss
    [r1_fsub_field, r1_fadd_closed, r1_fmul_closed,
     r1_field_add_closed, r1_field_mul_closed,
     r1_field_neg_closed] >>
  rewrite_tac[r1_fadd_field, r1_fmul_field, r1_parameters] >>
  rewrite_tac (map GSYM (CONJUNCTS r1_ring_ops)) >>
  rewrite_tac[r1_b3_ring] >>
  `p256_a < secp256r1P /\ p256_b < secp256r1P` by simp[r1_curve_coefficients] >>
  fs[GSYM r1_ring_carrier] >>
  qabbrev_tac `r = toRing p256_base_field` >>
  ringLib.RING_TAC
QED

Theorem r1_dbl_denominator:
  x < secp256r1P /\ y < secp256r1P /\ z < secp256r1P ==>
  SND (SND (r1_dbl (x,y,z))) =
  p256_base_field.prod.op
    (p256_base_field.prod.op 8 (p256_base_field.prod.exp y 3)) z
Proof
  strip_tac >>
  asm_simp_tac std_ss [r1_dbl_polynomial, r1_rcb_double_def, LET_THM] >>
  simp_tac std_ss [r1_ring_numeral] >>
  rewrite_tac (CONJUNCTS r1_ring_ops) >>
  `8 MOD secp256r1P = 8` by EVAL_TAC >> asm_rewrite_tac[]
QED

Theorem r1_dbl_denominator_nonzero:
  x < secp256r1P /\ y < secp256r1P /\ z < secp256r1P /\ y <> 0 /\ z <> 0 ==>
  SND (SND (r1_dbl (x,y,z))) <> 0
Proof
  strip_tac >> asm_simp_tac std_ss [r1_dbl_denominator] >>
  `8 IN p256_base_field.carrier /\
   y IN p256_base_field.carrier /\ z IN p256_base_field.carrier /\
   8 <> p256_base_field.sum.id /\ y <> p256_base_field.sum.id /\
   z <> p256_base_field.sum.id /\ p256_base_field.sum.id = 0` by
    simp[r1_field_carrier, p256_base_field_def, GF_eval,
         secp256r1P_def] >>
  `p256_base_field.prod.exp y 3 IN p256_base_field.carrier /\
   p256_base_field.prod.exp y 3 <> p256_base_field.sum.id` by
    metis_tac[p256_base_field_field, field_exp_element, field_exp_eq_zero,
              DECIDE ``(3:num) <> 0``] >>
  metis_tac[p256_base_field_field, field_mult_element, field_mult_eq_zero]
QED

Theorem r1_rcb_double_infinity[local]:
  !(r:'a Ring) a b y.
  a IN ring_carrier r /\ b IN ring_carrier r /\ y IN ring_carrier r ==>
  r1_rcb_double r a b (ring_0 r,y,ring_0 r) =
    (ring_0 r,y ** 4,ring_0 r)
Proof
  simp[r1_rcb_double_def, LET_THM] >> ringLib.RING_TAC
QED

Theorem r1_field_power_closed[local]:
  y < secp256r1P ==> p256_base_field.prod.exp y n < secp256r1P
Proof
  metis_tac[p256_base_field_field, field_exp_element, r1_field_carrier]
QED

Theorem r1_field_power_nonzero[local]:
  y < secp256r1P /\ y <> 0 /\ n <> 0 ==>
  p256_base_field.prod.exp y n <> 0
Proof
  metis_tac[p256_base_field_field, field_exp_eq_zero,
            r1_field_carrier, r1_field_identities]
QED

Theorem r1_dbl_infinity:
  y < secp256r1P ==>
  r1_dbl (0,y,0) = (0,p256_base_field.prod.exp y 4,0)
Proof
  strip_tac >> `0 < secp256r1P` by simp[r1_moduli_positive] >>
  asm_simp_tac std_ss [r1_dbl_polynomial] >>
  mp_tac (Q.SPECL [`toRing p256_base_field`, `p256_a`, `p256_b`, `y`]
    (INST_TYPE [alpha |-> ``:num``] r1_rcb_double_infinity)) >>
  simp[r1_ring_ops, r1_field_carrier, p256_base_field_def,
       GF_eval, GSYM (CONJUNCT1 r1_parameters), r1_curve_coefficients]
QED

Theorem r1_dbl_infinity_rep:
  r1_rep p ECInfinity ==> r1_rep (r1_dbl p) ECInfinity
Proof
  PairCases_on `p` >> simp_tac std_ss [r1_rep_infinity] >>
  strip_tac >> gvs[] >>
  asm_simp_tac std_ss [r1_dbl_infinity, r1_rep_infinity] >>
  metis_tac[r1_field_power_closed, r1_field_power_nonzero,
            DECIDE ``(4:num) <> 0``]
QED

Theorem r1_rep_zero_denominator[local]:
  r1_rep (x,y,0) P ==> P = ECInfinity
Proof
  simp_tac std_ss
    [r1_rep_def, sw_projective_rep_def, sw_projective_to_point_def,
     r1_field_identities] >>
  metis_tac[]
QED

Theorem r1_dbl_nonzero_triple:
  r1_rep p P ==> r1_dbl p <> (0,0,0)
Proof
  PairCases_on `p` >> strip_tac >>
  `p1 <> 0` by metis_tac[r1_rep_ordinate_nonzero] >>
  `p0 < secp256r1P /\ p1 < secp256r1P /\ p2 < secp256r1P` by
    metis_tac[r1_rep_canonical] >>
  Cases_on `p2 = 0`
  >- (gvs[] >>
      `P = ECInfinity` by metis_tac[r1_rep_zero_denominator] >>
      `r1_rep (r1_dbl (p0,p1,0)) ECInfinity` by
        metis_tac[r1_dbl_infinity_rep] >>
      metis_tac[r1_rep_nonzero_triple]) >>
  `SND (SND (r1_dbl (p0,p1,p2))) <> 0` by
    metis_tac[r1_dbl_denominator_nonzero] >>
  CCONTR_TAC >> fs[]
QED

Theorem r1_rcb_add_self:
  !(r:'a Ring) a b x y z.
  a IN ring_carrier r /\ b IN ring_carrier r /\
  x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
  y ** 2 * z = x ** 3 + a * x * z ** 2 + b * z ** 3 ==>
  r1_rcb_add r a b (x,y,z) (x,y,z) = r1_rcb_double r a b (x,y,z)
Proof
  simp[r1_rcb_add_def, r1_rcb_double_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >| [
    ringLib.RING_USING_TAC [],
    ringLib.RING_USING_TAC [],
    ringLib.RING_TAC
  ]
QED

Theorem r1_rcb_double_tangent[local]:
  !(r:'a Ring) a b u v di.
  a IN ring_carrier r /\ b IN ring_carrier r /\
  u IN ring_carrier r /\ v IN ring_carrier r /\ di IN ring_carrier r /\
  v ** 2 = u ** 3 + a * u + b /\
  (ring_of_num r 2 * v) * di = ring_1 r ==>
  let m = (ring_of_num r 3 * u ** 2 + a) * di;
      xx = m ** 2 - u - u;
      yy = m * (u - xx) - v;
      d = ring_of_num r 8 * v ** 3
  in r1_rcb_double r a b (u,v,ring_1 r) = (d * xx,d * yy,d)
Proof
  simp[r1_rcb_double_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >| [
    ringLib.RING_TAC,
    ringLib.RING_TAC,
    ringLib.RING_USING_TAC []
  ]
QED

Theorem r1_rcb_double_scale[local]:
  !(r:'a Ring) a b k x y z.
  a IN ring_carrier r /\ b IN ring_carrier r /\
  k IN ring_carrier r /\ x IN ring_carrier r /\
  y IN ring_carrier r /\ z IN ring_carrier r ==>
  r1_rcb_double r a b (k * x,k * y,k * z) =
    (k ** 4 * FST (r1_rcb_double r a b (x,y,z)),
     k ** 4 * FST (SND (r1_rcb_double r a b (x,y,z))),
     k ** 4 * SND (SND (r1_rcb_double r a b (x,y,z))))
Proof
  simp[r1_rcb_double_def, LET_THM] >> ringLib.RING_TAC
QED

(* In the secant chart, Z/(x2-x1)^3 is the ordinate of P-Q.
   This is the completeness witness: the ordinate cannot vanish for an
   affine rational point, by the full-curve two-torsion exclusion above. *)

Theorem r1_rcb_add_secant[local]:
  !(r:'a Ring) a b x1 y1 x2 y2 di.
  a IN ring_carrier r /\ b IN ring_carrier r /\
  x1 IN ring_carrier r /\ y1 IN ring_carrier r /\
  x2 IN ring_carrier r /\ y2 IN ring_carrier r /\ di IN ring_carrier r /\
  y1 ** 2 = x1 ** 3 + a * x1 + b /\
  y2 ** 2 = x2 ** 3 + a * x2 + b /\
  (x2 - x1) * di = ring_1 r ==>
  let m = (y2 - y1) * di;
      xx = m ** 2 - x1 - x2;
      yy = m * (x1 - xx) - y1;
      mn = (ring_neg r y2 - y1) * di;
      rx = mn ** 2 - x1 - x2;
      ry = mn * (x1 - rx) - y1;
      rr = r1_rcb_add r a b (x1,y1,ring_1 r) (x2,y2,ring_1 r)
  in
    FST rr = SND (SND rr) * xx /\
    FST (SND rr) = SND (SND rr) * yy /\
    SND (SND rr) * di ** 3 = ry
Proof
  simp[r1_rcb_add_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >> ringLib.RING_TAC
QED

Theorem r1_rcb_add_scale[local]:
  !(r:'a Ring) a b k l x1 y1 z1 x2 y2 z2.
  a IN ring_carrier r /\ b IN ring_carrier r /\
  k IN ring_carrier r /\ l IN ring_carrier r /\
  x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ z1 IN ring_carrier r /\
  x2 IN ring_carrier r /\ y2 IN ring_carrier r /\ z2 IN ring_carrier r ==>
  let rr = r1_rcb_add r a b (x1,y1,z1) (x2,y2,z2);
      d = k ** 2 * l ** 2
  in
    r1_rcb_add r a b (k * x1,k * y1,k * z1) (l * x2,l * y2,l * z2) =
      (d * FST rr,d * FST (SND rr),d * SND (SND rr))
Proof
  simp[r1_rcb_add_def, LET_THM] >> ringLib.RING_TAC
QED

Theorem r1_rcb_add_comm[local]:
  !(r:'a Ring) a b x1 y1 z1 x2 y2 z2.
  a IN ring_carrier r /\ b IN ring_carrier r /\
  x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ z1 IN ring_carrier r /\
  x2 IN ring_carrier r /\ y2 IN ring_carrier r /\ z2 IN ring_carrier r ==>
  r1_rcb_add r a b (x1,y1,z1) (x2,y2,z2) =
    r1_rcb_add r a b (x2,y2,z2) (x1,y1,z1)
Proof
  simp[r1_rcb_add_def, LET_THM] >> ringLib.RING_TAC
QED

Theorem r1_rcb_add_opposite[local]:
  !(r:'a Ring) a b x y.
  a IN ring_carrier r /\ b IN ring_carrier r /\
  x IN ring_carrier r /\ y IN ring_carrier r ==>
  r1_rcb_add r a b (x,y,ring_1 r) (x,ring_neg r y,ring_1 r) =
    (ring_0 r,FST (SND (r1_rcb_double r a b (x,y,ring_1 r))),ring_0 r)
Proof
  simp[r1_rcb_add_def, r1_rcb_double_def, LET_THM] >>
  ringLib.RING_TAC
QED

(* Polynomial-to-field bridge and doubling: specialize the generic chart
   identities once, then establish the affine and scaled group operations. *)

val r1_rcb_double_tangent_field =
  SIMP_RULE std_ss [r1_field_identities, r1_field_carrier, r1_curve_coefficients]
    (SIMP_RULE std_ss (CONJUNCTS r1_ring_ops)
      (SIMP_RULE (srw_ss()) [r1_ring_numeral, secp256r1P_def]
        (Q.SPECL [`toRing p256_base_field`, `p256_a`, `p256_b`]
          (INST_TYPE [alpha |-> ``:num``] r1_rcb_double_tangent))));

val r1_rcb_double_scale_field =
  SIMP_RULE std_ss [r1_field_carrier, r1_curve_coefficients]
    (SIMP_RULE std_ss (CONJUNCTS r1_ring_ops)
      (Q.SPECL [`toRing p256_base_field`, `p256_a`, `p256_b`]
        (INST_TYPE [alpha |-> ``:num``] r1_rcb_double_scale)));

val r1_rcb_add_secant_field =
  SIMP_RULE std_ss [r1_field_identities, r1_field_carrier, r1_curve_coefficients]
    (SIMP_RULE std_ss (CONJUNCTS r1_ring_ops)
      (SIMP_RULE (srw_ss()) [r1_ring_numeral, secp256r1P_def]
        (Q.SPECL [`toRing p256_base_field`, `p256_a`, `p256_b`]
          (INST_TYPE [alpha |-> ``:num``] r1_rcb_add_secant))));

val r1_rcb_add_self_field =
  SIMP_RULE std_ss [r1_field_carrier, r1_curve_coefficients]
    (SIMP_RULE std_ss (CONJUNCTS r1_ring_ops)
      (SIMP_RULE (srw_ss()) [r1_ring_numeral, secp256r1P_def]
        (Q.SPECL [`toRing p256_base_field`, `p256_a`, `p256_b`]
          (INST_TYPE [alpha |-> ``:num``] r1_rcb_add_self))));

val r1_rcb_add_opposite_field =
  SIMP_RULE std_ss [r1_field_identities, r1_field_carrier, r1_curve_coefficients]
    (SIMP_RULE std_ss (CONJUNCTS r1_ring_ops)
      (Q.SPECL [`toRing p256_base_field`, `p256_a`, `p256_b`]
        (INST_TYPE [alpha |-> ``:num``] r1_rcb_add_opposite)));

val r1_rcb_add_comm_field =
  SIMP_RULE std_ss [r1_field_carrier, r1_curve_coefficients]
    (SIMP_RULE std_ss (CONJUNCTS r1_ring_ops)
      (Q.SPECL [`toRing p256_base_field`, `p256_a`, `p256_b`]
        (INST_TYPE [alpha |-> ``:num``] r1_rcb_add_comm)));

val r1_rcb_add_scale_field =
  SIMP_RULE std_ss [r1_field_carrier, r1_curve_coefficients]
    (SIMP_RULE std_ss (CONJUNCTS r1_ring_ops)
      (Q.SPECL [`toRing p256_base_field`, `p256_a`, `p256_b`]
        (INST_TYPE [alpha |-> ``:num``] r1_rcb_add_scale)));

Theorem r1_encode_rep[local]:
  P IN p256_group.carrier ==>
  r1_rep (sw_point_to_projective p256_base_field P) P
Proof
  rewrite_tac[r1_rep_def, p256_group_def, sw_group_carrier] >>
  metis_tac[sw_point_to_projective_rep, p256_base_field_field]
QED

Theorem r1_affine_rep[local]:
  ECAffine u v IN p256_group.carrier ==>
  r1_rep (u,v,1) (ECAffine u v)
Proof
  mp_tac (Q.INST [`P` |-> `ECAffine u v`] r1_encode_rep) >>
  simp[sw_point_to_projective_def, r1_field_identities]
QED

Theorem r1_field_one_power[local]:
  p256_base_field.prod.exp 1 n = 1
Proof
  metis_tac[p256_base_field_field, field_one_exp, r1_field_identities]
QED

Theorem r1_field_product_nonzero[local]:
  x < secp256r1P /\ y < secp256r1P /\ x <> 0 /\ y <> 0 ==>
  p256_base_field.prod.op x y <> 0
Proof
  metis_tac[p256_base_field_field, field_mult_eq_zero,
            r1_field_carrier, r1_field_identities]
QED

Theorem r1_affine_not_vertical[local]:
  ECAffine u v IN p256_group.carrier ==>
  v <> p256_base_field.sum.inv v
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `p256_group.exp (ECAffine u v) 2 = ECInfinity` by
   (asm_simp_tac std_ss [p256_exp_two] >>
    simp[p256_group_def, sw_group_def, sw_add_def]) >>
  metis_tac[r1_no_two_torsion, sw_point_distinct]
QED

val r1_field_num_two = SIMP_RULE std_ss [r1_ring_ops]
  (SIMP_RULE (srw_ss()) [secp256r1P_def]
    (Q.INST [`n` |-> `2`] r1_ring_numeral));

val r1_field_num_three =
  SIMP_RULE std_ss [r1_ring_ops] r1_ring_three;

Theorem r1_affine_curve[local]:
  ECAffine u v IN p256_group.carrier ==>
  u < secp256r1P /\ v < secp256r1P /\
  p256_base_field.prod.exp v 2 =
    p256_base_field.sum.op
      (p256_base_field.sum.op (p256_base_field.prod.exp u 3)
        (p256_base_field.prod.op p256_a u)) p256_b
Proof
  simp[p256_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def, sw_curve_rhs_def, r1_field_carrier]
QED

Theorem r1_rep_equation[local]:
  r1_rep (x,y,z) P ==>
  p256_base_field.prod.op (p256_base_field.prod.exp y 2) z =
  p256_base_field.sum.op
    (p256_base_field.sum.op (p256_base_field.prod.exp x 3)
      (p256_base_field.prod.op (p256_base_field.prod.op p256_a x)
        (p256_base_field.prod.exp z 2)))
    (p256_base_field.prod.op p256_b (p256_base_field.prod.exp z 3))
Proof
  strip_tac >> imp_res_tac r1_rep_curve >> fs[sw_projective_on_curve_def]
QED

Theorem r1_slope_self[local]:
  sw_slope p256_base_field p256_a u v u v =
  p256_base_field.prod.op
    (p256_base_field.sum.op
      (p256_base_field.prod.op 3 (p256_base_field.prod.exp u 2)) p256_a)
    (p256_base_field.prod.inv (p256_base_field.prod.op 2 v))
Proof
  simp[sw_slope_def, r1_field_num_two, r1_field_num_three]
QED

Theorem r1_field_mul_one[local]:
  x < secp256r1P ==> p256_base_field.prod.op x 1 = x
Proof
  simp[p256_base_field_def, GF_eval, GSYM (CONJUNCT1 r1_parameters)]
QED

Theorem r1_scale_projections[local]:
  sw_projective_scale (r:'a field) k p =
    (r.prod.op k (FST p), r.prod.op k (FST (SND p)),
     r.prod.op k (SND (SND p)))
Proof
  PairCases_on `p` >> simp[sw_projective_scale_def]
QED

Theorem r1_dbl_scale:
  k < secp256r1P /\ x < secp256r1P /\ y < secp256r1P /\ z < secp256r1P ==>
  r1_dbl (sw_projective_scale p256_base_field k (x,y,z)) =
  sw_projective_scale p256_base_field (p256_base_field.prod.exp k 4)
    (r1_dbl (x,y,z))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`k`, `x`, `y`, `z`] r1_rcb_double_scale_field) >>
  asm_simp_tac std_ss
    [r1_scale_projections, r1_dbl_polynomial,
     r1_field_mul_closed]
QED

Theorem r1_projective_scale_rep[local]:
  k < secp256r1P /\ k <> 0 /\ r1_rep p P ==>
  r1_rep (sw_projective_scale p256_base_field k p) P
Proof
  metis_tac[r1_rep_scale]
QED

Theorem r1_dbl_affine_scale[local]:
  ECAffine u v IN p256_group.carrier ==>
  r1_dbl (u,v,1) =
  sw_projective_scale p256_base_field
    (p256_base_field.prod.op 8 (p256_base_field.prod.exp v 3))
    (sw_point_to_projective p256_base_field
      (p256_group.op (ECAffine u v) (ECAffine u v)))
Proof
  strip_tac >>
  `u < secp256r1P /\ v < secp256r1P /\
   p256_base_field.prod.exp v 2 =
     p256_base_field.sum.op
     (p256_base_field.sum.op (p256_base_field.prod.exp u 3)
       (p256_base_field.prod.op p256_a u)) p256_b` by
    metis_tac[r1_affine_curve] >>
  `v <> 0` by metis_tac[r1_affine_ordinate_nonzero] >>
  `v <> p256_base_field.sum.inv v` by
    metis_tac[r1_affine_not_vertical] >>
  `p256_base_field.prod.op 2 v IN p256_base_field.carrier /\
   p256_base_field.prod.op 2 v <> p256_base_field.sum.id` by
   (simp_tac std_ss [r1_field_carrier, r1_field_identities,
                    r1_field_mul_closed] >>
    irule r1_field_product_nonzero >> simp[secp256r1P_def]) >>
  `p256_base_field.prod.inv (p256_base_field.prod.op 2 v) < secp256r1P /\
   p256_base_field.prod.op (p256_base_field.prod.op 2 v)
     (p256_base_field.prod.inv (p256_base_field.prod.op 2 v)) = 1` by
    metis_tac[sw_field_prod_inv, p256_base_field_field,
              r1_field_carrier, r1_field_identities] >>
  mp_tac (Q.SPECL
    [`u`, `v`, `p256_base_field.prod.inv (p256_base_field.prod.op 2 v)`]
    r1_rcb_double_tangent_field) >>
  asm_simp_tac std_ss
    [LET_THM, r1_dbl_polynomial, r1_moduli_positive,
     p256_group_def, sw_group_op, sw_add_def, r1_slope_self,
     sw_add_x_def, sw_add_y_def, sw_point_to_projective_def,
     sw_projective_scale_def, r1_field_identities,
     r1_field_mul_one, r1_field_mul_closed]
QED

Theorem r1_dbl_affine_rep[local]:
  ECAffine u v IN p256_group.carrier ==>
  r1_rep (r1_dbl (u,v,1))
    (p256_group.op (ECAffine u v) (ECAffine u v))
Proof
  strip_tac >>
  `u < secp256r1P /\ v < secp256r1P` by metis_tac[r1_affine_curve] >>
  `v <> 0` by metis_tac[r1_affine_ordinate_nonzero] >>
  `p256_base_field.prod.exp v 3 < secp256r1P /\
   p256_base_field.prod.exp v 3 <> 0` by
    metis_tac[r1_field_power_closed, r1_field_power_nonzero,
              DECIDE ``(3:num) <> 0``] >>
  `8 < secp256r1P /\ (8:num) <> 0` by simp[secp256r1P_def] >>
  `p256_base_field.prod.op 8 (p256_base_field.prod.exp v 3) < secp256r1P /\
   p256_base_field.prod.op 8 (p256_base_field.prod.exp v 3) <> 0` by
    metis_tac[r1_field_product_nonzero, r1_field_mul_closed] >>
  `p256_group.op (ECAffine u v) (ECAffine u v)
     IN p256_group.carrier` by
    metis_tac[p256_is_group, group_op_element] >>
  asm_simp_tac std_ss [r1_dbl_affine_scale] >>
  irule r1_projective_scale_rep >> asm_rewrite_tac[] >>
  irule r1_encode_rep >> asm_rewrite_tac[]
QED

(* Lift the affine chart through nonzero homogeneous scaling.  Infinity is
   handled separately, retaining the nonzero-triple guard of r1_rep. *)

Theorem r1_dbl_rep:
  r1_rep p P ==>
  r1_rep (r1_dbl p) (p256_group.op P P)
Proof
  Cases_on `P`
  >- (simp_tac std_ss [p256_group_def, sw_group_op, sw_add_def] >>
      metis_tac[r1_dbl_infinity_rep]) >>
  rename1 `r1_rep p (ECAffine u v)` >> strip_tac >>
  `ECAffine u v IN p256_group.carrier` by
    metis_tac[r1_rep_member] >>
  `r1_rep (u,v,1) (ECAffine u v)` by metis_tac[r1_affine_rep] >>
  `sw_projective_equiv p256_base_field (u,v,1) p` by
    metis_tac[r1_reps_equivalent] >>
  fs[sw_projective_equiv_def, r1_field_carrier, r1_field_identities] >>
  rename1 `p = sw_projective_scale p256_base_field k (u,v,1)` >>
  `u < secp256r1P /\ v < secp256r1P` by metis_tac[r1_affine_curve] >>
  `r1_dbl (sw_projective_scale p256_base_field k (u,v,1)) =
   sw_projective_scale p256_base_field (p256_base_field.prod.exp k 4)
     (r1_dbl (u,v,1))` by
   (irule r1_dbl_scale >> simp[r1_moduli_positive]) >>
  asm_rewrite_tac[] >> irule r1_projective_scale_rep >>
  asm_simp_tac std_ss
    [r1_field_power_closed, r1_field_power_nonzero,
     r1_dbl_affine_rep]
QED

Theorem r1_neg_member[local]:
  P IN p256_group.carrier ==>
  sw_neg p256_base_field P IN p256_group.carrier
Proof
  rewrite_tac[p256_group_def, sw_group_carrier] >>
  metis_tac[sw_neg_mem, p256_curve]
QED

Theorem r1_field_difference_nonzero[local]:
  x < secp256r1P /\ y < secp256r1P /\ x <> y ==>
  p256_base_field.sum.op x (p256_base_field.sum.inv y) <> 0
Proof
  strip_tac >>
  `x IN p256_base_field.carrier /\ y IN p256_base_field.carrier` by
    simp[r1_field_carrier] >>
  CCONTR_TAC >>
  `p256_base_field.sum.inv y = p256_base_field.sum.inv x` by
    metis_tac[p256_base_field_field, field_add_eq_zero,
              field_neg_element, r1_field_identities] >>
  metis_tac[p256_base_field_field, field_neg_eq]
QED

Theorem r1_field_mul_zero[local]:
  p256_base_field.prod.op 0 x = 0 /\
  p256_base_field.prod.op x 0 = 0
Proof
  simp[p256_base_field_def, GF_eval]
QED

Theorem r1_add_self:
  r1_rep p P ==> r1_add p p = r1_dbl p
Proof
  PairCases_on `p` >> rename1 `r1_rep (x,y,z) P` >> strip_tac >>
  imp_res_tac r1_rep_canonical >>
  imp_res_tac r1_rep_equation >>
  mp_tac (Q.SPECL [`x`, `y`, `z`] r1_rcb_add_self_field) >>
  asm_simp_tac std_ss [r1_add_polynomial, r1_dbl_polynomial]
QED

Theorem r1_add_opposite[local]:
  x < secp256r1P /\ y < secp256r1P ==>
  r1_add (x,y,1) (x,p256_base_field.sum.inv y,1) =
    (0,FST (SND (r1_dbl (x,y,1))),0)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`x`, `y`] r1_rcb_add_opposite_field) >>
  asm_simp_tac std_ss
    [r1_add_polynomial, r1_dbl_polynomial,
     r1_field_neg_closed, r1_moduli_positive]
QED

Theorem r1_rep_middle_nonzero[local]:
  r1_rep p P ==> FST (SND p) <> 0
Proof
  PairCases_on `p` >> simp_tac std_ss [] >>
  metis_tac[r1_rep_ordinate_nonzero]
QED

Theorem r1_add_opposite_rep[local]:
  ECAffine x y IN p256_group.carrier ==>
  r1_rep
    (r1_add (x,y,1) (x,p256_base_field.sum.inv y,1)) ECInfinity
Proof
  strip_tac >>
  `x < secp256r1P /\ y < secp256r1P` by metis_tac[r1_affine_curve] >>
  `r1_rep (r1_dbl (x,y,1))
     (p256_group.op (ECAffine x y) (ECAffine x y))` by
    metis_tac[r1_affine_rep, r1_dbl_rep] >>
  `FST (SND (r1_dbl (x,y,1))) <> 0` by
    metis_tac[r1_rep_middle_nonzero] >>
  asm_simp_tac std_ss
    [r1_add_opposite, r1_rep_infinity, r1_dbl_canonical]
QED

Theorem r1_same_x[local]:
  ECAffine x y1 IN p256_group.carrier /\
  ECAffine x y2 IN p256_group.carrier ==>
  y2 = y1 \/ y2 = p256_base_field.sum.inv y1
Proof
  rewrite_tac[p256_group_def, sw_group_carrier, sw_points_member] >>
  metis_tac[sw_same_x_on_curve, p256_curve]
QED

Theorem r1_field_neg_neg[local]:
  y < secp256r1P ==>
  p256_base_field.sum.inv (p256_base_field.sum.inv y) = y
Proof
  metis_tac[p256_base_field_field, field_neg_neg, r1_field_carrier]
QED

Theorem r1_triple_projections[local]:
  (p:'a # 'b # 'c) = q <=>
  FST p = FST q /\
  FST (SND p) = FST (SND q) /\ SND (SND p) = SND (SND q)
Proof
  PairCases_on `p` >> PairCases_on `q` >> simp[]
QED

Theorem r1_add_distinct_rep[local]:
  ECAffine x1 y1 IN p256_group.carrier /\
  ECAffine x2 y2 IN p256_group.carrier /\ x1 <> x2 ==>
  r1_rep (r1_add (x1,y1,1) (x2,y2,1))
    (p256_group.op (ECAffine x1 y1) (ECAffine x2 y2))
Proof
  strip_tac >>
  `x1 < secp256r1P /\ y1 < secp256r1P /\
   p256_base_field.prod.exp y1 2 =
     p256_base_field.sum.op
     (p256_base_field.sum.op (p256_base_field.prod.exp x1 3)
       (p256_base_field.prod.op p256_a x1)) p256_b` by
    metis_tac[r1_affine_curve] >>
  `x2 < secp256r1P /\ y2 < secp256r1P /\
   p256_base_field.prod.exp y2 2 =
     p256_base_field.sum.op
     (p256_base_field.sum.op (p256_base_field.prod.exp x2 3)
       (p256_base_field.prod.op p256_a x2)) p256_b` by
    metis_tac[r1_affine_curve] >>
  qabbrev_tac
    `di = p256_base_field.prod.inv
      (p256_base_field.sum.op x2 (p256_base_field.sum.inv x1))` >>
  qabbrev_tac `m = sw_slope p256_base_field p256_a x1 y1 x2 y2` >>
  qabbrev_tac `xp = sw_add_x p256_base_field m x1 x2` >>
  qabbrev_tac `yp = sw_add_y p256_base_field m x1 y1 xp` >>
  qabbrev_tac
    `mn = sw_slope p256_base_field p256_a x1 y1 x2
      (p256_base_field.sum.inv y2)` >>
  qabbrev_tac `xm = sw_add_x p256_base_field mn x1 x2` >>
  qabbrev_tac `ym = sw_add_y p256_base_field mn x1 y1 xm` >>
  qabbrev_tac `rr = r1_add (x1,y1,1) (x2,y2,1)` >>
  `p256_group.op (ECAffine x1 y1) (ECAffine x2 y2) = ECAffine xp yp /\
   p256_group.op (ECAffine x1 y1)
     (sw_neg p256_base_field (ECAffine x2 y2)) = ECAffine xm ym` by
    simp[p256_group_def, sw_group_op, sw_add_def, sw_neg_def,
         Abbr `m`, Abbr `xp`, Abbr `yp`, Abbr `mn`, Abbr `xm`, Abbr `ym`] >>
  `p256_base_field.sum.op x2 (p256_base_field.sum.inv x1)
     IN p256_base_field.carrier /\
   p256_base_field.sum.op x2 (p256_base_field.sum.inv x1) <>
     p256_base_field.sum.id` by
   (simp_tac std_ss
      [r1_field_carrier, r1_field_identities, r1_field_add_closed] >>
    irule r1_field_difference_nonzero >>
    asm_rewrite_tac[] >> metis_tac[]) >>
  `di < secp256r1P /\
   p256_base_field.prod.op
     (p256_base_field.sum.op x2 (p256_base_field.sum.inv x1)) di = 1` by
   (qunabbrev_tac `di` >>
    metis_tac[sw_field_prod_inv, p256_base_field_field,
              r1_field_carrier, r1_field_identities]) >>
  `FST rr = p256_base_field.prod.op (SND (SND rr)) xp /\
   FST (SND rr) = p256_base_field.prod.op (SND (SND rr)) yp /\
   p256_base_field.prod.op (SND (SND rr))
     (p256_base_field.prod.exp di 3) = ym` by
   (mp_tac (Q.SPECL [`x1`, `y1`, `x2`, `y2`, `di`]
      r1_rcb_add_secant_field) >>
    asm_simp_tac std_ss
      [LET_THM, Abbr `rr`, Abbr `m`, Abbr `xp`, Abbr `yp`,
       Abbr `mn`, Abbr `xm`, Abbr `ym`, Abbr `di`,
       sw_slope_def, sw_add_x_def, sw_add_y_def,
       r1_add_polynomial, r1_moduli_positive]) >>
  `sw_neg p256_base_field (ECAffine x2 y2)
     IN p256_group.carrier` by metis_tac[r1_neg_member] >>
  `ECAffine xm ym IN p256_group.carrier` by
    metis_tac[p256_is_group, group_op_element] >>
  `ym <> 0` by metis_tac[r1_affine_ordinate_nonzero] >>
  `SND (SND rr) <> 0` by (CCONTR_TAC >> fs[r1_field_mul_zero]) >>
  `SND (SND rr) < secp256r1P` by
   (qunabbrev_tac `rr` >> simp_tac std_ss [r1_add_canonical]) >>
  `ECAffine xp yp IN p256_group.carrier` by
    metis_tac[p256_is_group, group_op_element] >>
  `r1_rep (xp,yp,1) (ECAffine xp yp)` by metis_tac[r1_affine_rep] >>
  `r1_rep
     (sw_projective_scale p256_base_field (SND (SND rr)) (xp,yp,1))
     (ECAffine xp yp)` by
   (irule r1_projective_scale_rep >> asm_rewrite_tac[]) >>
  `rr = sw_projective_scale p256_base_field (SND (SND rr)) (xp,yp,1)` by
    asm_simp_tac std_ss
      [r1_triple_projections, r1_scale_projections,
       r1_field_mul_one] >>
  metis_tac[]
QED

Theorem r1_add_affine_rep[local]:
  ECAffine x1 y1 IN p256_group.carrier /\
  ECAffine x2 y2 IN p256_group.carrier ==>
  r1_rep (r1_add (x1,y1,1) (x2,y2,1))
    (p256_group.op (ECAffine x1 y1) (ECAffine x2 y2))
Proof
  strip_tac >> Cases_on `x1 = x2`
  >- (gvs[] >>
      `y2 = y1 \/ y2 = p256_base_field.sum.inv y1` by
        metis_tac[r1_same_x]
      >- metis_tac[r1_add_self, r1_affine_rep, r1_dbl_rep] >>
      gvs[] >>
      `y1 < secp256r1P` by metis_tac[r1_affine_curve] >>
      asm_simp_tac std_ss
        [p256_group_def, sw_group_op, sw_add_def,
         r1_field_neg_neg] >>
      metis_tac[r1_add_opposite_rep]) >>
  metis_tac[r1_add_distinct_rep]
QED

Theorem r1_add_comm:
  r1_rep p P /\ r1_rep q Q ==> r1_add p q = r1_add q p
Proof
  PairCases_on `p` >> PairCases_on `q` >> strip_tac >>
  `p0 < secp256r1P /\ p1 < secp256r1P /\ p2 < secp256r1P /\
   q0 < secp256r1P /\ q1 < secp256r1P /\ q2 < secp256r1P` by
    metis_tac[r1_rep_canonical] >>
  mp_tac (Q.SPECL [`p0`, `p1`, `p2`, `q0`, `q1`, `q2`]
    r1_rcb_add_comm_field) >>
  asm_simp_tac std_ss [r1_add_polynomial]
QED

Theorem r1_add_scale:
  k < secp256r1P /\ l < secp256r1P /\
  x1 < secp256r1P /\ y1 < secp256r1P /\ z1 < secp256r1P /\
  x2 < secp256r1P /\ y2 < secp256r1P /\ z2 < secp256r1P ==>
  r1_add
    (sw_projective_scale p256_base_field k (x1,y1,z1))
    (sw_projective_scale p256_base_field l (x2,y2,z2)) =
  sw_projective_scale p256_base_field
    (p256_base_field.prod.op
      (p256_base_field.prod.exp k 2) (p256_base_field.prod.exp l 2))
    (r1_add (x1,y1,z1) (x2,y2,z2))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`k`, `l`, `x1`, `y1`, `z1`, `x2`, `y2`, `z2`]
    r1_rcb_add_scale_field) >>
  asm_simp_tac std_ss
    [LET_THM, r1_scale_projections, r1_add_polynomial,
     r1_field_mul_closed]
QED

Theorem r1_field_one_mul[local]:
  x < secp256r1P ==> p256_base_field.prod.op 1 x = x
Proof
  simp[p256_base_field_def, GF_eval, GSYM (CONJUNCT1 r1_parameters)]
QED

Theorem r1_rcb_add_infinity[local]:
  !(r:'a Ring) a b q x y z.
  a IN ring_carrier r /\ b IN ring_carrier r /\ q IN ring_carrier r /\
  x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r ==>
  let d = q ** 2 * y
  in r1_rcb_add r a b (ring_0 r,q,ring_0 r) (x,y,z) =
       (d * x,d * y,d * z)
Proof
  simp[r1_rcb_add_def, LET_THM] >> ringLib.RING_TAC
QED

val r1_rcb_add_infinity_field =
  SIMP_RULE std_ss [r1_field_identities, r1_field_carrier, r1_curve_coefficients]
    (SIMP_RULE std_ss (CONJUNCTS r1_ring_ops)
      (Q.SPECL [`toRing p256_base_field`, `p256_a`, `p256_b`]
        (INST_TYPE [alpha |-> ``:num``] r1_rcb_add_infinity)));

Theorem r1_add_zero_scale[local]:
  x < secp256r1P /\ y < secp256r1P /\ z < secp256r1P ==>
  r1_add r1_zero (x,y,z) =
    sw_projective_scale p256_base_field y (x,y,z)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`1`, `x`, `y`, `z`] r1_rcb_add_infinity_field) >>
  asm_simp_tac std_ss
    [LET_THM, secp256r1Theory.r1_zero_def, r1_add_polynomial,
     r1_scale_projections, r1_field_one_power,
     r1_field_one_mul, r1_moduli_positive, secp256r1P_def]
QED

Theorem r1_add_zero_rep[local]:
  r1_rep p P ==> r1_rep (r1_add r1_zero p) P
Proof
  PairCases_on `p` >> strip_tac >>
  `p0 < secp256r1P /\ p1 < secp256r1P /\ p2 < secp256r1P /\ p1 <> 0` by
    metis_tac[r1_rep_canonical, r1_rep_ordinate_nonzero] >>
  asm_simp_tac std_ss [r1_add_zero_scale] >>
  irule r1_projective_scale_rep >> asm_rewrite_tac[]
QED

Theorem r1_add_encode_rep[local]:
  P IN p256_group.carrier /\ Q IN p256_group.carrier ==>
  r1_rep
    (r1_add (sw_point_to_projective p256_base_field P)
      (sw_point_to_projective p256_base_field Q))
    (p256_group.op P Q)
Proof
  strip_tac >> Cases_on `P`
  >- (simp_tac std_ss
        [sw_point_to_projective_def, r1_field_identities,
         GSYM secp256r1Theory.r1_zero_def, p256_group_def,
         sw_group_op, sw_add_def] >>
      metis_tac[r1_add_zero_rep, r1_encode_rep]) >>
  rename1 `ECAffine u v IN p256_group.carrier` >>
  Cases_on `Q`
  >- (simp_tac std_ss
        [sw_point_to_projective_def, r1_field_identities,
         GSYM secp256r1Theory.r1_zero_def, p256_group_def,
         sw_group_op, sw_add_def] >>
      `r1_rep (u,v,1) (ECAffine u v)` by metis_tac[r1_affine_rep] >>
      `r1_add (u,v,1) r1_zero = r1_add r1_zero (u,v,1)` by
        metis_tac[r1_add_comm, r1_rep_zero] >>
      metis_tac[r1_add_zero_rep]) >>
  rename1 `ECAffine x y IN p256_group.carrier` >>
  simp_tac std_ss [sw_point_to_projective_def, r1_field_identities] >>
  metis_tac[r1_add_affine_rep]
QED

Theorem r1_reps_scaled[local]:
  r1_rep p P /\ r1_rep q P ==>
  ?k. k < secp256r1P /\ k <> 0 /\
      q = sw_projective_scale p256_base_field k p
Proof
  strip_tac >>
  `sw_projective_equiv p256_base_field p q` by
    metis_tac[r1_reps_equivalent] >>
  fs[sw_projective_equiv_def, r1_field_carrier, r1_field_identities] >>
  metis_tac[]
QED

(* Arbitrary strict representatives, including both infinity arguments and
   equal/opposite affine points, refine the named upstream group operation. *)

Theorem r1_add_rep:
  r1_rep p P /\ r1_rep q Q ==>
  r1_rep (r1_add p q) (p256_group.op P Q)
Proof
  strip_tac >>
  `P IN p256_group.carrier /\ Q IN p256_group.carrier` by
    metis_tac[r1_rep_member] >>
  qabbrev_tac `ep = sw_point_to_projective p256_base_field P` >>
  qabbrev_tac `eq = sw_point_to_projective p256_base_field Q` >>
  `r1_rep ep P /\ r1_rep eq Q` by
   (simp_tac std_ss [Abbr `ep`, Abbr `eq`] >>
    metis_tac[r1_encode_rep]) >>
  `?k. k < secp256r1P /\ k <> 0 /\
       p = sw_projective_scale p256_base_field k ep` by
    metis_tac[r1_reps_scaled] >>
  `?l. l < secp256r1P /\ l <> 0 /\
       q = sw_projective_scale p256_base_field l eq` by
    metis_tac[r1_reps_scaled] >>
  `r1_rep (r1_add ep eq) (p256_group.op P Q)` by
   (simp_tac std_ss [Abbr `ep`, Abbr `eq`] >>
    irule r1_add_encode_rep >> asm_rewrite_tac[]) >>
  `p256_base_field.prod.exp k 2 < secp256r1P /\
   p256_base_field.prod.exp k 2 <> 0 /\
   p256_base_field.prod.exp l 2 < secp256r1P /\
   p256_base_field.prod.exp l 2 <> 0` by
    metis_tac[r1_field_power_closed, r1_field_power_nonzero,
              DECIDE ``(2:num) <> 0``] >>
  `p256_base_field.prod.op
     (p256_base_field.prod.exp k 2) (p256_base_field.prod.exp l 2) < secp256r1P /\
   p256_base_field.prod.op
     (p256_base_field.prod.exp k 2) (p256_base_field.prod.exp l 2) <> 0` by
    metis_tac[r1_field_mul_closed, r1_field_product_nonzero] >>
  `r1_rep
     (sw_projective_scale p256_base_field
       (p256_base_field.prod.op
         (p256_base_field.prod.exp k 2) (p256_base_field.prod.exp l 2))
       (r1_add ep eq))
     (p256_group.op P Q)` by
   (irule r1_projective_scale_rep >> asm_rewrite_tac[]) >>
  PairCases_on `ep` >> PairCases_on `eq` >>
  `ep0 < secp256r1P /\ ep1 < secp256r1P /\ ep2 < secp256r1P /\
   eq0 < secp256r1P /\ eq1 < secp256r1P /\ eq2 < secp256r1P` by
    metis_tac[r1_rep_canonical] >>
  asm_simp_tac std_ss [r1_add_scale]
QED

Theorem r1_add_nonzero_triple:
  r1_rep p P /\ r1_rep q Q ==> r1_add p q <> (0,0,0)
Proof
  metis_tac[r1_add_rep, r1_rep_nonzero_triple]
QED

(* Scalar loop and multiplication: binary exponent decomposition, the
   unrestricted accumulator invariant and multiplication by any natural
   scalar. *)

Theorem r1_binary_scalar[local]:
  (n:num) = (if ODD n then 1 else 0) + 2 * (n DIV 2)
Proof
  `n = n DIV 2 * 2 + n MOD 2` by
    metis_tac[DIVISION, DECIDE ``(0:num) < 2``] >>
  Cases_on `ODD n` >> fs[MOD_2, EVEN_ODD]
QED

Theorem r1_binary_exp[local]:
  P IN p256_group.carrier ==>
  p256_group.exp P n =
    if ODD n then
      p256_group.op P
        (p256_group.exp (p256_group.op P P) (n DIV 2))
    else p256_group.exp (p256_group.op P P) (n DIV 2)
Proof
  strip_tac >>
  `p256_group.exp (p256_group.op P P) (n DIV 2) =
   p256_group.exp P (2 * (n DIV 2))` by
    metis_tac[p256_is_group, p256_exp_two, group_exp_mult] >>
  mp_tac r1_binary_scalar >>
  Cases_on `ODD n` >> asm_simp_tac std_ss [] >> strip_tac >>
  metis_tac[p256_is_group, group_exp_add, group_exp_1]
QED

Theorem r1_accumulator_step[local]:
  A IN p256_group.carrier /\ P IN p256_group.carrier ==>
  p256_group.op
    (if ODD n then p256_group.op A P else A)
    (p256_group.exp (p256_group.op P P) (n DIV 2)) =
  p256_group.op A (p256_group.exp P n)
Proof
  strip_tac >>
  `p256_group.op P P IN p256_group.carrier` by
    metis_tac[p256_is_group, group_op_element] >>
  `p256_group.exp (p256_group.op P P) (n DIV 2)
     IN p256_group.carrier` by
    metis_tac[p256_is_group, group_exp_element] >>
  mp_tac r1_binary_exp >> asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >>
  Cases_on `ODD n` >> fs[] >>
  metis_tac[p256_is_group, group_assoc]
QED

(* Generalized accumulator invariant: the accumulator denotes A + [n]P.
   Neither scalars nor the initial accumulator are restricted here. *)

Theorem r1_mul_loop_rep:
  !a p n. !A P.
  r1_rep a A /\ r1_rep p P ==>
  r1_rep (r1_mul_loop a p n)
    (p256_group.op A (p256_group.exp P n))
Proof
  ho_match_mp_tac secp256r1Theory.r1_mul_loop_ind >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  `A IN p256_group.carrier /\ P IN p256_group.carrier` by
    metis_tac[r1_rep_member] >>
  Cases_on `n = 0`
  >- asm_simp_tac std_ss
       [Once secp256r1Theory.r1_mul_loop_def, group_exp_0,
        GSYM p256_identity, p256_is_group, group_rid] >>
  `r1_rep (if ODD n then r1_add a p else a)
     (if ODD n then p256_group.op A P else A)` by
   (Cases_on `ODD n` >> asm_simp_tac std_ss [] >>
    metis_tac[r1_add_rep]) >>
  `r1_rep (r1_dbl p) (p256_group.op P P)` by
    metis_tac[r1_dbl_rep] >>
  `r1_rep
     (r1_mul_loop (if ODD n then r1_add a p else a)
       (r1_dbl p) (n DIV 2))
     (p256_group.op (if ODD n then p256_group.op A P else A)
       (p256_group.exp (p256_group.op P P) (n DIV 2)))` by
   (qpat_x_assum `!a' p' n'. _` (qspecl_then
      [`if ODD n then r1_add a p else a`, `r1_dbl p`, `n DIV 2`]
      mp_tac) >>
    asm_rewrite_tac[] >>
    disch_then (qspecl_then
      [`if ODD n then p256_group.op A P else A`,
       `p256_group.op P P`] mp_tac) >>
    asm_rewrite_tac[]) >>
  asm_simp_tac std_ss [Once secp256r1Theory.r1_mul_loop_def, LET_THM] >>
  metis_tac[r1_accumulator_step]
QED

Theorem r1_mul_loop_zero_rep:
  r1_rep p P ==>
  r1_rep (r1_mul_loop r1_zero p k) (p256_group.exp P k)
Proof
  strip_tac >>
  `P IN p256_group.carrier` by metis_tac[r1_rep_member] >>
  `p256_group.exp P k IN p256_group.carrier` by
    metis_tac[p256_is_group, group_exp_element] >>
  mp_tac (Q.SPECL [`r1_zero`, `p`, `k`, `ECInfinity`, `P`]
    r1_mul_loop_rep) >>
  asm_simp_tac std_ss
    [r1_rep_zero, GSYM p256_identity, p256_is_group, group_lid]
QED

Theorem r1_mul_rep:
  r1_rep p P ==>
  r1_rep (r1_mul p k) (p256_group.exp P k)
Proof
  PairCases_on `p` >> strip_tac >>
  `P IN p256_group.carrier` by metis_tac[r1_rep_member] >>
  Cases_on `k = 0`
  >- asm_simp_tac std_ss
       [secp256r1Theory.r1_mul_def, group_exp_0, p256_identity,
        r1_rep_zero] >>
  Cases_on `p2 = 0`
  >- (`P = ECInfinity` by
       (gvs[] >> metis_tac[r1_rep_zero_denominator]) >>
      `p256_group.exp P k = ECInfinity` by
        metis_tac[p256_is_group, p256_identity, group_id_exp] >>
      asm_simp_tac std_ss [secp256r1Theory.r1_mul_def] >> metis_tac[r1_rep_zero]) >>
  Cases_on `k = 1`
  >- asm_simp_tac std_ss
       [secp256r1Theory.r1_mul_def, p256_is_group, group_exp_1] >>
  asm_simp_tac std_ss [secp256r1Theory.r1_mul_def, LET_THM] >>
  metis_tac[r1_mul_loop_zero_rep]
QED

Theorem r1_mul_nonzero_triple:
  r1_rep p P ==> r1_mul p k <> (0,0,0)
Proof
  metis_tac[r1_mul_rep, r1_rep_nonzero_triple]
QED

Theorem r1_mul_zero:
  r1_rep p P ==> r1_rep (r1_mul p 0) ECInfinity
Proof
  simp[r1_mul_def, r1_rep_zero]
QED

Theorem r1_mul_one:
  r1_rep p P ==> r1_rep (r1_mul p 1) P
Proof
  metis_tac[r1_mul_rep, r1_rep_member, p256_is_group, group_exp_1]
QED

(* ECDSA verification: scalar-field normalization, the represented group
   sum, and exact acceptance/rejection of the public verifier. *)

Theorem r1_hash_scalar_normalize[local]:
  r1_nmul h w = p256_scalar_field.prod.op (h MOD p256_n) w
Proof
  simp_tac std_ss [r1_nmul_def, p256_scalar_field_def, GF_eval, r1_parameters] >>
  once_rewrite_tac[GSYM MOD_TIMES2] >> simp[]
QED

(* The executable sum is related to independent named-group mathematics.
   The hash is reduced only in the scalar field, never in the base field. *)

Theorem r1_verify_sum_rep:
  0 < s /\ s < secp256r1N /\
  ECAffine qx qy IN p256_group.carrier ==>
  r1_rep
    (r1_add (r1_mul r1_base (r1_nmul h (r1_finvN s)))
      (r1_mul (qx,qy,1) (r1_nmul r (r1_finvN s))))
    (p256_group.op
      (p256_group.exp p256_generator
        (p256_scalar_field.prod.op (h MOD p256_n)
          ((Invertibles p256_scalar_field.prod).inv s)))
      (p256_group.exp (ECAffine qx qy)
        (p256_scalar_field.prod.op r
          ((Invertibles p256_scalar_field.prod).inv s))))
Proof
  strip_tac >>
  `r1_rep (qx,qy,1) (ECAffine qx qy)` by metis_tac[r1_affine_rep] >>
  `r1_finvN s = (Invertibles p256_scalar_field.prod).inv s` by
    metis_tac[r1_finvN_correct] >>
  `r1_nmul h (r1_finvN s) =
   p256_scalar_field.prod.op (h MOD p256_n)
     ((Invertibles p256_scalar_field.prod).inv s)` by
    metis_tac[r1_hash_scalar_normalize] >>
  `r1_nmul r (r1_finvN s) =
   p256_scalar_field.prod.op r
     ((Invertibles p256_scalar_field.prod).inv s)` by
    metis_tac[r1_nmul_field] >>
  metis_tac[r1_add_rep, r1_mul_rep, r1_rep_base]
QED

Theorem r1_verify_output_correct[local]:
  r1_rep p P ==> !r.
  ((if r1_is_zero p then F
    else let (x,y) = r1_to_affine p in x MOD secp256r1N = r) <=>
   ?x y. P = ECAffine x y /\ x MOD secp256r1N = r)
Proof
  strip_tac >> gen_tac >> imp_res_tac r1_rep_is_zero >> Cases_on `P` >>
  imp_res_tac r1_to_affine_correct >> gvs[]
QED

(* The complete public contract: every bytes32 hash, natural scalars and
   affine coordinate input.  No low-s premise or subgroup-only key
   restriction is introduced. *)

Theorem p256verify_correct:
  p256verify (msgHash:bytes32) r s qx qy <=>
  p256_ecdsa_verify (w2n msgHash) r s (ECAffine qx qy)
Proof
  Cases_on `r = 0 \/ r >= secp256r1N`
  >- (fs[p256verify_def, p256_ecdsa_verify_def, r1_parameters] >> decide_tac) >>
  Cases_on `s = 0 \/ s >= secp256r1N`
  >- (fs[p256verify_def, p256_ecdsa_verify_def, r1_parameters] >> decide_tac) >>
  Cases_on `ECAffine qx qy IN p256_group.carrier`
  >- (`qx < secp256r1P /\ qy < secp256r1P /\ r1_on_curve qx qy` by
        metis_tac[r1_public_key_valid] >>
      `0 < s /\ s < secp256r1N` by decide_tac >>
      mp_tac (Q.INST [`h` |-> `w2n (msgHash:bytes32)`, `r` |-> `r`, `s` |-> `s`,
        `qx` |-> `qx`, `qy` |-> `qy`] r1_verify_sum_rep) >>
      asm_rewrite_tac[] >>
      disch_then (mp_tac o Q.SPEC `r` o
        MATCH_MP r1_verify_output_correct) >>
      asm_simp_tac std_ss
        [p256verify_def, p256_ecdsa_verify_def, LET_THM,
         r1_is_zero_def, r1_parameters, sw_point_distinct] >>
      fs[GSYM r1_parameters] >> decide_tac) >>
  `~(qx < secp256r1P /\ qy < secp256r1P /\ r1_on_curve qx qy)` by
    metis_tac[r1_public_key_valid] >>
  fs[p256verify_def, p256_ecdsa_verify_def, LET_THM] >> decide_tac
QED

Theorem p256verify_sound:
  p256verify (msgHash:bytes32) r s qx qy ==>
  p256_ecdsa_verify (w2n msgHash) r s (ECAffine qx qy)
Proof
  simp[p256verify_correct]
QED

Theorem p256verify_complete:
  p256_ecdsa_verify (w2n (msgHash:bytes32)) r s (ECAffine qx qy) ==>
  p256verify msgHash r s qx qy
Proof
  simp[p256verify_correct]
QED

Theorem r1_affine_x_rejection[local]:
  !(P:num sw_point).
  (~(?x y. P = ECAffine x y /\ x MOD secp256r1N = r) <=>
   P = ECInfinity \/ (?x y. P = ECAffine x y /\ x MOD secp256r1N <> r))
Proof
  Cases >> simp[]
QED

(* Exact rejection: scalar/key guards, an infinity sum, or a mismatching
   affine x-coordinate.  The scalar field inverse is total, so the final
   disjunct remains meaningful even when an earlier input guard fails. *)

Theorem p256verify_rejection:
  ~p256verify (msgHash:bytes32) r s qx qy <=>
  r = 0 \/ r >= secp256r1N \/ s = 0 \/ s >= secp256r1N \/
  qx >= secp256r1P \/ qy >= secp256r1P \/ ~r1_on_curve qx qy \/
  (let w = (Invertibles p256_scalar_field.prod).inv s;
       rp = p256_group.op
         (p256_group.exp p256_generator
           (p256_scalar_field.prod.op (w2n msgHash MOD p256_n) w))
         (p256_group.exp (ECAffine qx qy)
           (p256_scalar_field.prod.op r w))
   in rp = ECInfinity \/
      (?x y. rp = ECAffine x y /\ x MOD secp256r1N <> r))
Proof
  simp_tac std_ss
    [p256verify_correct, p256_ecdsa_verify_def, LET_THM,
     sw_point_distinct, GSYM r1_public_key_valid,
     GSYM r1_parameters, GSYM r1_affine_x_rejection] >>
  simp[GREATER_EQ, NOT_LESS, DISJ_ASSOC]
QED

Theorem p256verify_reject_invalid:
  r = 0 \/ r >= secp256r1N \/ s = 0 \/ s >= secp256r1N \/
  qx >= secp256r1P \/ qy >= secp256r1P \/ ~r1_on_curve qx qy ==>
  ~p256verify (msgHash:bytes32) r s qx qy
Proof
  metis_tac[p256verify_rejection]
QED

Theorem p256verify_reject_infinity:
  p256_group.op
    (p256_group.exp p256_generator
      (p256_scalar_field.prod.op (w2n (msgHash:bytes32) MOD p256_n)
        ((Invertibles p256_scalar_field.prod).inv s)))
    (p256_group.exp (ECAffine qx qy)
      (p256_scalar_field.prod.op r
        ((Invertibles p256_scalar_field.prod).inv s))) = ECInfinity ==>
  ~p256verify msgHash r s qx qy
Proof
  simp[p256verify_rejection, LET_THM]
QED

Theorem p256verify_affine_sum:
  0 < r /\ r < secp256r1N /\ 0 < s /\ s < secp256r1N /\
  ECAffine qx qy IN p256_group.carrier /\
  p256_group.op
    (p256_group.exp p256_generator
      (p256_scalar_field.prod.op (w2n (msgHash:bytes32) MOD p256_n)
        ((Invertibles p256_scalar_field.prod).inv s)))
    (p256_group.exp (ECAffine qx qy)
      (p256_scalar_field.prod.op r
        ((Invertibles p256_scalar_field.prod).inv s))) = ECAffine x y ==>
  (p256verify msgHash r s qx qy <=> x MOD secp256r1N = r)
Proof
  strip_tac >>
  simp[p256verify_correct, p256_ecdsa_verify_def, LET_THM,
       GSYM r1_parameters]
QED
