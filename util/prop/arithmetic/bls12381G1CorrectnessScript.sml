(* Relate executable homogeneous G1 triples to the full BLS12-381 curve.
   bls12381_g1_add_rep and bls12381_g1_double_rep refine the group operations.
   bls12381_g1_mul_reduced_rep proves multiplication by k MOD bls12381n;
   unreduced scalar interpretation therefore requires annihilation by the order.
   bls12381_g1_subgroup_torsion and bls12381_g1_in_subgroup_correct identify
   the executable subgroup test exactly. Zero-denominator sentinels are infinity. *)

Theory bls12381G1Correctness
Ancestors
  bls12381 bls12381FieldCorrectness bls12381G1Instance
  bls12381Cardinality ellipticTorsion gcd divides pred_set
  shortWeierstrass shortWeierstrassGroup shortWeierstrassProjective
  namedPrimeFields namedPrimes fieldInstances field ring group monoid arithmetic
  cryptoSubgroup
Libs
  ringLib

(* Representation and closure: sentinel-aware homogeneous coordinates,
   wire conversion, normalization and nonzero rescaling. *)

(* These are ordinary homogeneous coordinates, not Jacobian coordinates.
   Every zero denominator denotes infinity, including (1,1,0) and (0,0,0).
   The finite chart retains the upstream mathematical membership condition. *)
Definition bls12381_g1_rep_def:
  bls12381_g1_rep (x,y,z) P <=>
    if z = 0 then P = ECInfinity
    else sw_projective_rep bls12381_base_field
           bls12381_g1_a bls12381_g1_b (x,y,z) P
End

Definition bls12381_g1_wire_point_def:
  bls12381_g1_wire_point (x:num,y:num) =
    if (x,y) = (0,0) then ECInfinity else ECAffine x y
End

Definition bls12381_g1_point_wire_def:
  (bls12381_g1_point_wire ECInfinity = (0n,0n)) /\
  (bls12381_g1_point_wire (ECAffine x y) = (x,y))
End

Theorem bls12381_g1_parameters:
  bls12381p = bls12381_p /\ bls12381n = bls12381_n /\
  bls12381b = bls12381_g1_b
Proof
  simp[bls12381_moduli, bls12381b_def, bls12381_g1_b_def]
QED

Theorem bls12381_g1_identities[local]:
  bls12381_base_field.sum.id = 0 /\ bls12381_base_field.prod.id = 1
Proof
  simp[bls12381_fields, GF_eval]
QED

Theorem bls12381_g1_group_is_group[local]:
  Group bls12381_g1_group
Proof
  metis_tac[bls12381_g1_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem bls12381_g1_identity[local]:
  bls12381_g1_group.id = ECInfinity
Proof
  simp[bls12381_g1_group_def, sw_group_id]
QED

Theorem bls12381_g1_rep_member:
  bls12381_g1_rep p P ==> P IN bls12381_g1_group.carrier
Proof
  PairCases_on `p` >> rw[bls12381_g1_rep_def]
  >- simp[bls12381_g1_group_def, sw_group_carrier, sw_points_member,
          sw_on_curve_def]
  >> metis_tac[sw_projective_rep_member, bls12381_g1_group_def,
               sw_group_carrier]
QED

Theorem bls12381_g1_rep_unique:
  bls12381_g1_rep p P /\ bls12381_g1_rep p Q ==> P = Q
Proof
  PairCases_on `p` >> rw[bls12381_g1_rep_def] >>
  metis_tac[sw_projective_rep_unique]
QED

Theorem bls12381_g1_rep_finite_canonical:
  bls12381_g1_rep (x,y,z) P /\ z <> 0 ==>
  x < bls12381p /\ y < bls12381p /\ z < bls12381p
Proof
  strip_tac >>
  fs[bls12381_g1_rep_def, sw_projective_rep_def,
     sw_projective_valid_def, bls12381_base_carrier]
QED

Theorem bls12381_g1_rep_infinity:
  bls12381_g1_rep (x,y,z) ECInfinity <=> z = 0
Proof
  Cases_on `z = 0` >>
  simp[bls12381_g1_rep_def, sw_projective_rep_infinity,
       bls12381_base_field_field, bls12381_g1_identities]
QED

Theorem bls12381_g1_rep_affine:
  bls12381_g1_rep (x,y,z) (ECAffine u v) <=>
  x < bls12381p /\ y < bls12381p /\ z < bls12381p /\ z <> 0 /\
  ECAffine u v IN bls12381_g1_group.carrier /\
  u = bls12381_base_field.prod.op x
        ((Invertibles bls12381_base_field.prod).inv z) /\
  v = bls12381_base_field.prod.op y
        ((Invertibles bls12381_base_field.prod).inv z)
Proof
  Cases_on `z = 0` >>
  simp[bls12381_g1_rep_def, sw_projective_rep_affine,
       bls12381_base_carrier, bls12381_g1_group_def, sw_group_carrier,
       sw_points_member, bls12381_g1_identities]
QED

Theorem bls12381_g1_zero_rep:
  bls12381_g1_rep g1_zero ECInfinity
Proof
  simp[g1_zero_def, bls12381_g1_rep_infinity]
QED

Theorem bls12381_g1_is_inf_correct:
  bls12381_g1_rep p P ==> (g1_is_inf p <=> P = ECInfinity)
Proof
  PairCases_on `p` >>
  metis_tac[g1_is_inf_def, bls12381_g1_rep_infinity,
            bls12381_g1_rep_unique]
QED

Theorem bls12381_g1_encode_rep:
  P IN bls12381_g1_group.carrier ==>
  bls12381_g1_rep (sw_point_to_projective bls12381_base_field P) P
Proof
  strip_tac >> Cases_on `P`
  >- simp[sw_point_to_projective_def, bls12381_g1_identities,
          bls12381_g1_rep_def] >>
  simp[sw_point_to_projective_def, bls12381_g1_identities,
       bls12381_g1_rep_def] >>
  metis_tac[sw_point_to_projective_rep, bls12381_base_field_field,
            sw_point_to_projective_def, bls12381_g1_identities,
            bls12381_g1_group_def, sw_group_carrier]
QED

Theorem bls12381_g1_generator_rep:
  bls12381_g1_rep g1_gen bls12381_g1_generator
Proof
  `bls12381_g1_generator IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_generator_member, bls12381_g1_group_def,
              sw_group_carrier] >>
  mp_tac (Q.INST [`P` |-> `bls12381_g1_generator`]
    bls12381_g1_encode_rep) >>
  asm_rewrite_tac[] >>
  simp[g1_gen_def, bls12381_g1_generator_def,
       sw_point_to_projective_def, bls12381_g1_identities]
QED

Theorem bls12381_g1_affine_zero_not_member[local]:
  ~(ECAffine 0 0 IN bls12381_g1_group.carrier)
Proof
  simp[bls12381_g1_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def, sw_curve_rhs_def, bls12381_fields,
       bls12381_g1_a_def, bls12381_g1_b_def, bls12381p_def,
       GF_eval, monoid_exp_def, FUNPOW] >> EVAL_TAC
QED

Theorem bls12381_g1_from_affine_rep:
  x < bls12381p /\ y < bls12381p /\
  bls12381_g1_wire_point (x,y) IN bls12381_g1_group.carrier ==>
  bls12381_g1_rep (g1_from_affine (x,y))
    (bls12381_g1_wire_point (x,y))
Proof
  Cases_on `x = 0` >> Cases_on `y = 0` >>
  simp[g1_from_affine_def, bls12381_g1_wire_point_def,
       bls12381_g1_zero_rep] >> strip_tac >>
  mp_tac (Q.INST [`P` |-> `ECAffine x y`] bls12381_g1_encode_rep) >>
  asm_simp_tac std_ss
    [sw_point_to_projective_def, bls12381_g1_identities]
QED

Theorem bls12381_g1_from_to_affine:
  g1_to_affine (g1_from_affine (x,y)) = (x,y)
Proof
  rw[g1_from_affine_def, g1_zero_def, g1_to_affine_def]
QED

Theorem bls12381_g1_to_affine_correct:
  bls12381_g1_rep p P ==> g1_to_affine p = bls12381_g1_point_wire P
Proof
  PairCases_on `p` >> strip_tac >> Cases_on `p2 = 0`
  >- (`P = ECInfinity` by
       metis_tac[bls12381_g1_rep_infinity, bls12381_g1_rep_unique] >>
      simp[g1_to_affine_def, bls12381_g1_point_wire_def]) >>
  `p0 < bls12381p /\ p1 < bls12381p /\ p2 < bls12381p` by
    metis_tac[bls12381_g1_rep_finite_canonical] >>
  `0 < p2` by decide_tac >>
  `bls12381$finv p2 =
   (Invertibles bls12381_base_field.prod).inv p2` by
    metis_tac[bls12381_finv_correct] >>
  `P = ECAffine (bls12381$fmul p0 (bls12381$finv p2))
                  (bls12381$fmul p1 (bls12381$finv p2))` by
    fs[bls12381_g1_rep_def, sw_projective_rep_def,
       sw_projective_to_point_def, bls12381_g1_identities,
       GSYM bls12381_fmul_field] >>
  Cases_on `p2 = 1`
  >- (`(Invertibles bls12381_base_field.prod).inv 1 = 1` by
        metis_tac[field_inv_one, bls12381_base_field_field,
                  bls12381_g1_identities] >>
      `bls12381_base_field.prod.op p0 1 = p0 /\
       bls12381_base_field.prod.op p1 1 = p1` by
        metis_tac[field_mult_rone, bls12381_base_field_field,
                  bls12381_base_carrier, bls12381_g1_identities] >>
      fs[g1_to_affine_def, bls12381_fmul_field,
         bls12381_g1_point_wire_def]) >>
  qpat_x_assum `bls12381$finv p2 = _` kall_tac >>
  simp[g1_to_affine_def, bls12381_g1_point_wire_def]
QED

Theorem bls12381_g1_to_affine_canonical:
  bls12381_g1_rep p P ==>
  FST (g1_to_affine p) < bls12381p /\
  SND (g1_to_affine p) < bls12381p
Proof
  PairCases_on `p` >> strip_tac >> Cases_on `p2 = 0` >>
  simp[g1_to_affine_def, bls12381_moduli_positive] >>
  `p0 < bls12381p /\ p1 < bls12381p` by
    metis_tac[bls12381_g1_rep_finite_canonical] >>
  rw[g1_to_affine_def] >> simp[bls12381_fmul_closed]
QED

Theorem bls12381_g1_wire_roundtrip:
  P IN bls12381_g1_group.carrier ==>
  bls12381_g1_wire_point (bls12381_g1_point_wire P) = P
Proof
  Cases_on `P` >>
  rw[bls12381_g1_point_wire_def, bls12381_g1_wire_point_def] >>
  metis_tac[bls12381_g1_affine_zero_not_member]
QED

Theorem bls12381_g1_normalize_rep:
  bls12381_g1_rep p P ==>
  bls12381_g1_rep (g1_from_affine (g1_to_affine p)) P
Proof
  strip_tac >>
  `P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_rep_member] >>
  `bls12381_g1_wire_point (g1_to_affine p) = P` by
    metis_tac[bls12381_g1_wire_roundtrip, bls12381_g1_to_affine_correct] >>
  Cases_on `g1_to_affine p` >>
  metis_tac[bls12381_g1_from_affine_rep, bls12381_g1_to_affine_canonical,
            pairTheory.FST, pairTheory.SND]
QED

Theorem bls12381_g1_product_nonzero[local]:
  x < bls12381p /\ y < bls12381p /\ x <> 0 /\ y <> 0 ==>
  bls12381_base_field.prod.op x y <> 0
Proof
  metis_tac[bls12381_base_field_field, field_mult_eq_zero,
            bls12381_base_carrier, bls12381_g1_identities]
QED

Theorem bls12381_g1_scale_rep:
  k < bls12381p /\ k <> 0 /\ bls12381_g1_rep p P ==>
  bls12381_g1_rep (sw_projective_scale bls12381_base_field k p) P
Proof
  PairCases_on `p` >> strip_tac >> Cases_on `p2 = 0`
  >- (fs[bls12381_g1_rep_def] >>
      simp[sw_projective_scale_def, bls12381_g1_rep_def,
           bls12381_fields, GF_eval]) >>
  `p2 < bls12381p` by
    metis_tac[bls12381_g1_rep_finite_canonical] >>
  `bls12381_base_field.prod.op k p2 <> 0` by
    metis_tac[bls12381_g1_product_nonzero] >>
  fs[bls12381_g1_rep_def] >>
  `sw_projective_rep bls12381_base_field
     bls12381_g1_a bls12381_g1_b
     (sw_projective_scale bls12381_base_field k (p0,p1,p2)) P` by
   (irule sw_projective_rep_scale >>
    simp[bls12381_base_field_field, bls12381_base_carrier,
         bls12381_g1_identities]) >>
  fs[sw_projective_scale_def, bls12381_g1_rep_def]
QED

Theorem bls12381_g1_finite_scaled[local]:
  bls12381_g1_rep p (ECAffine u v) ==>
  ?k. k < bls12381p /\ k <> 0 /\
      p = sw_projective_scale bls12381_base_field k (u,v,1)
Proof
  PairCases_on `p` >> strip_tac >>
  `ECAffine u v IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_rep_member] >>
  `sw_projective_rep bls12381_base_field bls12381_g1_a bls12381_g1_b
     (u,v,1) (ECAffine u v)` by
   (`bls12381_g1_rep (u,v,1) (ECAffine u v)` by
     (mp_tac (Q.INST [`P` |-> `ECAffine u v`]
        bls12381_g1_encode_rep) >>
      asm_simp_tac std_ss
        [sw_point_to_projective_def, bls12381_g1_identities]) >>
    fs[bls12381_g1_rep_def]) >>
  `sw_projective_rep bls12381_base_field bls12381_g1_a bls12381_g1_b
     (p0,p1,p2) (ECAffine u v)` by
    fs[bls12381_g1_rep_def] >>
  `sw_projective_equiv bls12381_base_field (u,v,1) (p0,p1,p2)` by
    metis_tac[sw_projective_reps_equiv, bls12381_base_field_field] >>
  fs[sw_projective_equiv_def, bls12381_base_carrier,
     bls12381_g1_identities] >>
  metis_tac[]
QED

(* Polynomial operation charts: bridge executable residues to ring
   arithmetic, then isolate the tangent and secant identities. *)

val bls12381_g1_ring_ops =
  MATCH_MP sw_ring_ops bls12381_base_field_field;

Theorem bls12381_g1_ring_numeral[local]:
  ring_of_num (toRing bls12381_base_field) n = n MOD bls12381p
Proof
  simp_tac std_ss
    [bls12381_g1_ring_ops, bls12381_fields, GF_one] >>
  simp[GF_property, add_mod_exp, bls12381_moduli_positive]
QED

Theorem bls12381_g1_ring_carrier[local]:
  x IN ring_carrier (toRing bls12381_base_field) <=> x < bls12381p
Proof
  simp[bls12381_g1_ring_ops, bls12381_base_carrier]
QED

Theorem bls12381_g1_field_mul_closed[local]:
  bls12381_base_field.prod.op x y < bls12381p
Proof
  simp[GSYM bls12381_fmul_field, bls12381_fmul_closed]
QED

Theorem bls12381_g1_field_add_closed[local]:
  bls12381_base_field.sum.op x y < bls12381p
Proof
  simp[GSYM bls12381_fadd_field, bls12381_fadd_closed]
QED

Theorem bls12381_g1_field_neg_closed[local]:
  x < bls12381p ==> bls12381_base_field.sum.inv x < bls12381p
Proof
  metis_tac[bls12381_fneg_field, bls12381_fneg_closed]
QED

val bls12381_g1_small_numerals = map
  (fn n => SIMP_RULE (srw_ss()) [bls12381p_def]
    (INST [mk_var ("n", ``:num``) |-> numSyntax.term_of_int n]
      bls12381_g1_ring_numeral))
  [2,3,4,8];

Overload "+"[local] = ``ring_add (r:'a Ring)``
Overload "-"[local] =
  ``\x y. ring_add (r:'a Ring) x (ring_neg r y)``
Overload "*"[local] = ``ring_mul (r:'a Ring)``
Overload "**"[local] = ``ring_pow (r:'a Ring)``

Definition bls12381_g1_double_polynomial_def:
  bls12381_g1_double_polynomial (r:'a Ring) (x,y,z) =
    let w = ring_of_num r 3 * (x * x);
        s = y * z;
        bb = x * (y * s);
        h = w * w - ring_of_num r 8 * bb;
        ss = s * s
    in (ring_of_num r 2 * (h * s),
        w * (ring_of_num r 4 * bb - h) -
          ring_of_num r 8 * ((y * y) * ss),
        ring_of_num r 8 * (s * ss))
End

Definition bls12381_g1_add_polynomial_def:
  bls12381_g1_add_polynomial (r:'a Ring) (x1,y1,z1) (x2,y2,z2) =
    let u1 = y2 * z1; u2 = y1 * z2;
        v1 = x2 * z1; v2 = x1 * z2;
        u = u1 - u2; v = v1 - v2;
        vv = v * v; vvv2 = vv * v2; vvv = v * vv;
        w = z1 * z2;
        aa = (u * u) * w - vvv - ring_of_num r 2 * vvv2
    in (v * aa, u * (vvv2 - aa) - vvv * u2, vvv * w)
End

Theorem bls12381_g1_double_polynomial:
  x < bls12381p /\ y < bls12381p /\ z < bls12381p /\
  y <> 0 /\ z <> 0 ==>
  g1_double (x,y,z) =
    bls12381_g1_double_polynomial (toRing bls12381_base_field) (x,y,z)
Proof
  strip_tac >>
  asm_simp_tac std_ss
    [g1_double_def, bls12381_g1_double_polynomial_def, LET_THM] >>
  asm_simp_tac std_ss
    [bls12381_fsub_field, bls12381_fmul_closed, bls12381_fsub_closed,
     bls12381_g1_field_mul_closed, bls12381_g1_field_add_closed,
     bls12381_g1_field_neg_closed] >>
  rewrite_tac[bls12381_fmul_field] >>
  rewrite_tac (map GSYM (CONJUNCTS bls12381_g1_ring_ops)) >>
  rewrite_tac bls12381_g1_small_numerals
QED

Theorem bls12381_g1_add_polynomial:
  x1 < bls12381p /\ y1 < bls12381p /\ z1 < bls12381p /\
  x2 < bls12381p /\ y2 < bls12381p /\ z2 < bls12381p /\
  z1 <> 0 /\ z2 <> 0 /\
  bls12381$fmul x2 z1 <> bls12381$fmul x1 z2 ==>
  g1_add (x1,y1,z1) (x2,y2,z2) =
    bls12381_g1_add_polynomial (toRing bls12381_base_field)
      (x1,y1,z1) (x2,y2,z2)
Proof
  strip_tac >>
  asm_simp_tac std_ss
    [g1_add_def, bls12381_g1_add_polynomial_def, LET_THM] >>
  asm_simp_tac std_ss
    [bls12381_fsub_field, bls12381_fmul_closed, bls12381_fsub_closed,
     bls12381_g1_field_mul_closed, bls12381_g1_field_add_closed,
     bls12381_g1_field_neg_closed] >>
  rewrite_tac[bls12381_fmul_field] >>
  rewrite_tac (map GSYM (CONJUNCTS bls12381_g1_ring_ops)) >>
  rewrite_tac bls12381_g1_small_numerals
QED

(* Both chart identities are polynomial consequences of a single inverse
   equation. No subgroup, nonzero ordinate, or curve-cardinality premise is
   used in the polynomial algebra. *)
Theorem bls12381_g1_double_chart:
  !(r:'a Ring) k u v di.
  k IN ring_carrier r /\ u IN ring_carrier r /\
  v IN ring_carrier r /\ di IN ring_carrier r /\
  (ring_of_num r 2 * v) * di = ring_1 r ==>
  let m = ring_of_num r 3 * u ** 2 * di;
      xx = m ** 2 - u - u;
      yy = m * (u - xx) - v;
      d = ring_of_num r 8 * v ** 3 * k ** 6
  in bls12381_g1_double_polynomial r (k*u,k*v,k) =
       (d*xx,d*yy,d)
Proof
  simp[bls12381_g1_double_polynomial_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >| [
    ringLib.RING_TAC,
    ringLib.RING_TAC,
    ringLib.RING_USING_TAC []
  ]
QED

Theorem bls12381_g1_add_chart:
  !(r:'a Ring) k l x1 y1 x2 y2 di.
  k IN ring_carrier r /\ l IN ring_carrier r /\
  x1 IN ring_carrier r /\ y1 IN ring_carrier r /\
  x2 IN ring_carrier r /\ y2 IN ring_carrier r /\
  di IN ring_carrier r /\ (x2-x1)*di = ring_1 r ==>
  let m = (y2-y1)*di;
      xx = m ** 2 - x1 - x2;
      yy = m*(x1-xx)-y1;
      d = (k*l) ** 4 * (x2-x1) ** 3
  in bls12381_g1_add_polynomial r (k*x1,k*y1,k) (l*x2,l*y2,l) =
       (d*xx,d*yy,d)
Proof
  simp[bls12381_g1_add_polynomial_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >| [
    ringLib.RING_TAC,
    ringLib.RING_TAC,
    ringLib.RING_USING_TAC []
  ]
QED

val bls12381_g1_field_numbers = map
  (SIMP_RULE std_ss [bls12381_g1_ring_ops, bls12381_g1_identities])
  bls12381_g1_small_numerals;

val bls12381_g1_double_chart_field =
  SIMP_RULE std_ss [bls12381_g1_identities, bls12381_base_carrier]
    (SIMP_RULE std_ss (CONJUNCTS bls12381_g1_ring_ops)
      (SIMP_RULE (srw_ss()) [bls12381_g1_ring_numeral, bls12381p_def]
        (Q.SPEC `toRing bls12381_base_field`
          (INST_TYPE [alpha |-> ``:num``] bls12381_g1_double_chart))));

val bls12381_g1_add_chart_field =
  SIMP_RULE std_ss [bls12381_g1_identities, bls12381_base_carrier]
    (SIMP_RULE std_ss (CONJUNCTS bls12381_g1_ring_ops)
      (SIMP_RULE (srw_ss()) [bls12381_g1_ring_numeral, bls12381p_def]
        (Q.SPEC `toRing bls12381_base_field`
          (INST_TYPE [alpha |-> ``:num``] bls12381_g1_add_chart))));

(* Complete group operations: discharge chart side conditions, including
   vertical/infinity cases, before lifting to arbitrary representatives. *)

Theorem bls12381_g1_affine_bounds[local]:
  ECAffine u v IN bls12381_g1_group.carrier ==>
  u < bls12381p /\ v < bls12381p
Proof
  simp[bls12381_g1_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def, bls12381_base_carrier]
QED

Theorem bls12381_g1_mul_one[local]:
  x < bls12381p ==> bls12381_base_field.prod.op x 1 = x
Proof
  simp[bls12381_fields, GF_eval]
QED

Theorem bls12381_g1_power_closed[local]:
  x < bls12381p ==> bls12381_base_field.prod.exp x n < bls12381p
Proof
  metis_tac[bls12381_base_field_field, field_exp_element,
            bls12381_base_carrier]
QED

Theorem bls12381_g1_power_nonzero[local]:
  x < bls12381p /\ x <> 0 ==>
  bls12381_base_field.prod.exp x n <> 0
Proof
  metis_tac[bls12381_base_field_field, field_exp_eq_zero,
            bls12381_base_carrier, bls12381_g1_identities]
QED

Theorem bls12381_g1_self_vertical[local]:
  v < bls12381p ==>
  (v = bls12381_base_field.sum.inv v <=> v = 0)
Proof
  strip_tac >> reverse eq_tac
  >- simp[bls12381_fields, GF_sum_inv] >>
  strip_tac >>
  `bls12381_base_field.sum.op v v = 0` by
    metis_tac[field_add_eq_zero, bls12381_base_field_field,
              bls12381_base_carrier, bls12381_g1_identities] >>
  `bls12381_base_field.prod.op 2 v =
   bls12381_base_field.sum.op v v` by
    simp_tac std_ss [bls12381_fields, GF_eval, TIMES2] >>
  `2 < bls12381p /\ (2:num) <> 0` by simp[bls12381p_def] >>
  metis_tac[bls12381_g1_product_nonzero]
QED

Theorem bls12381_g1_slope_self[local]:
  u < bls12381p ==>
  sw_slope bls12381_base_field bls12381_g1_a u v u v =
    bls12381_base_field.prod.op
      (bls12381_base_field.prod.op 3
        (bls12381_base_field.prod.exp u 2))
      (bls12381_base_field.prod.inv
        (bls12381_base_field.prod.op 2 v))
Proof
  strip_tac >>
  simp_tac std_ss [sw_slope_def, bls12381_g1_a_def,
                   bls12381_g1_identities] >>
  simp_tac std_ss bls12381_g1_field_numbers >>
  simp[bls12381_fields, GF_eval]
QED

Theorem bls12381_g1_double_scaled[local]:
  ECAffine u v IN bls12381_g1_group.carrier /\
  k < bls12381p /\ k <> 0 ==>
  bls12381_g1_rep
    (g1_double (bls12381_base_field.prod.op k u,
                bls12381_base_field.prod.op k v,k))
    (bls12381_g1_group.op (ECAffine u v) (ECAffine u v))
Proof
  strip_tac >>
  `u < bls12381p /\ v < bls12381p` by
    metis_tac[bls12381_g1_affine_bounds] >>
  Cases_on `v = 0`
  >- (fs[g1_double_def, bls12381_fields, GF_eval,
         bls12381_g1_group_def, sw_group_op, sw_add_def,
         GF_sum_inv, bls12381_g1_rep_infinity]) >>
  `bls12381_base_field.prod.op k v <> 0` by
    metis_tac[bls12381_g1_product_nonzero] >>
  `v <> bls12381_base_field.sum.inv v` by
    metis_tac[bls12381_g1_self_vertical] >>
  `2 < bls12381p /\ 8 < bls12381p` by simp[bls12381p_def] >>
  `bls12381_base_field.prod.op 2 v IN bls12381_base_field.carrier /\
   bls12381_base_field.prod.op 2 v <> bls12381_base_field.sum.id` by
   (simp_tac std_ss
      [bls12381_base_carrier, bls12381_g1_field_mul_closed,
       bls12381_g1_identities] >>
    metis_tac[bls12381_g1_product_nonzero, DECIDE ``(2:num) <> 0``]) >>
  `bls12381_base_field.prod.inv (bls12381_base_field.prod.op 2 v)
      < bls12381p /\
   bls12381_base_field.prod.op (bls12381_base_field.prod.op 2 v)
     (bls12381_base_field.prod.inv (bls12381_base_field.prod.op 2 v)) = 1`
    by metis_tac[sw_field_prod_inv, bls12381_base_field_field,
                 bls12381_base_carrier, bls12381_g1_identities] >>
  qabbrev_tac `d = bls12381_base_field.prod.op
    (bls12381_base_field.prod.op 8 (bls12381_base_field.prod.exp v 3))
    (bls12381_base_field.prod.exp k 6)` >>
  `d < bls12381p /\ d <> 0` by
   (simp_tac std_ss [Abbr `d`, bls12381_g1_field_mul_closed] >>
    metis_tac[bls12381_g1_product_nonzero,
              bls12381_g1_power_closed, bls12381_g1_power_nonzero,
              bls12381_g1_field_mul_closed, DECIDE ``(8:num) <> 0``]) >>
  `g1_double (bls12381_base_field.prod.op k u,
               bls12381_base_field.prod.op k v,k) =
   sw_projective_scale bls12381_base_field d
     (sw_point_to_projective bls12381_base_field
       (bls12381_g1_group.op (ECAffine u v) (ECAffine u v)))` by
   (mp_tac (Q.SPECL
      [`k`, `u`, `v`,
       `bls12381_base_field.prod.inv (bls12381_base_field.prod.op 2 v)`]
      bls12381_g1_double_chart_field) >>
    asm_simp_tac std_ss
      [LET_THM, bls12381_g1_double_polynomial,
       bls12381_g1_field_mul_closed, bls12381_g1_mul_one, Abbr `d`,
       bls12381_g1_group_def, sw_group_op, sw_add_def,
       bls12381_g1_slope_self, sw_add_x_def, sw_add_y_def,
       sw_point_to_projective_def, sw_projective_scale_def,
       bls12381_g1_identities]) >>
  `bls12381_g1_group.op (ECAffine u v) (ECAffine u v)
      IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_group_is_group, group_op_element] >>
  metis_tac[bls12381_g1_scale_rep, bls12381_g1_encode_rep]
QED

Theorem bls12381_g1_double_rep:
  bls12381_g1_rep p P ==>
  bls12381_g1_rep (g1_double p) (bls12381_g1_group.op P P)
Proof
  strip_tac >> Cases_on `P`
  >- (PairCases_on `p` >>
      fs[bls12381_g1_rep_infinity, g1_double_def,
         bls12381_g1_group_def, sw_group_op, sw_add_def,
         GSYM g1_zero_def, bls12381_g1_zero_rep]) >>
  rename1 `bls12381_g1_rep p (ECAffine u v)` >>
  `ECAffine u v IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_rep_member] >>
  `?k. k < bls12381p /\ k <> 0 /\
       p = sw_projective_scale bls12381_base_field k (u,v,1)` by
    metis_tac[bls12381_g1_finite_scaled] >>
  fs[sw_projective_scale_def, bls12381_g1_mul_one] >>
  metis_tac[bls12381_g1_double_scaled]
QED

Theorem bls12381_g1_cross_shuffle[local]:
  !(r:'a Ring) k l x.
  k IN ring_carrier r /\ l IN ring_carrier r /\ x IN ring_carrier r ==>
  (l*x)*k = (k*l)*x
Proof
  ringLib.RING_TAC
QED

val bls12381_g1_cross_shuffle_field =
  SIMP_RULE std_ss [bls12381_base_carrier]
    (SIMP_RULE std_ss (CONJUNCTS bls12381_g1_ring_ops)
      (Q.SPEC `toRing bls12381_base_field`
        (INST_TYPE [alpha |-> ``:num``] bls12381_g1_cross_shuffle)));

Theorem bls12381_g1_scaled_cross[local]:
  k < bls12381p /\ l < bls12381p /\ k <> 0 /\ l <> 0 /\
  x < bls12381p /\ y < bls12381p ==>
  (bls12381$fmul (bls12381_base_field.prod.op l y) k =
   bls12381$fmul (bls12381_base_field.prod.op k x) l <=> x = y)
Proof
  strip_tac >>
  `bls12381_base_field.prod.op k l < bls12381p /\
   bls12381_base_field.prod.op k l <> 0` by
    metis_tac[bls12381_g1_product_nonzero,
              bls12381_g1_field_mul_closed] >>
  asm_simp_tac std_ss
    [bls12381_fmul_field, bls12381_g1_cross_shuffle_field] >>
  `bls12381_base_field.prod.op k l =
   bls12381_base_field.prod.op l k` by
    metis_tac[field_mult_comm, bls12381_base_field_field,
              bls12381_base_carrier] >>
  `bls12381_base_field.prod.op (bls12381_base_field.prod.op k x) l =
   bls12381_base_field.prod.op (bls12381_base_field.prod.op k l) x` by
    metis_tac[bls12381_g1_cross_shuffle_field] >>
  asm_rewrite_tac[] >>
  metis_tac[field_mult_lcancel, bls12381_base_field_field,
            field_nonzero_eq, bls12381_base_carrier,
            bls12381_g1_identities]
QED

Theorem bls12381_g1_add_scaled[local]:
  ECAffine x1 y1 IN bls12381_g1_group.carrier /\
  ECAffine x2 y2 IN bls12381_g1_group.carrier /\
  k < bls12381p /\ l < bls12381p /\ k <> 0 /\ l <> 0 ==>
  bls12381_g1_rep
    (g1_add
      (bls12381_base_field.prod.op k x1,
       bls12381_base_field.prod.op k y1,k)
      (bls12381_base_field.prod.op l x2,
       bls12381_base_field.prod.op l y2,l))
    (bls12381_g1_group.op (ECAffine x1 y1) (ECAffine x2 y2))
Proof
  strip_tac >>
  `x1 < bls12381p /\ y1 < bls12381p /\
   x2 < bls12381p /\ y2 < bls12381p` by
    metis_tac[bls12381_g1_affine_bounds] >>
  Cases_on `x1 = x2`
  >- (Cases_on `y1 = y2`
      >- (asm_simp_tac std_ss
            [g1_add_def, LET_THM, bls12381_g1_scaled_cross] >>
          metis_tac[bls12381_g1_double_scaled]) >>
      `bls12381_g1_group.op (ECAffine x1 y1) (ECAffine x2 y2) =
       ECInfinity` by
       (asm_rewrite_tac[bls12381_g1_group_def, sw_group_op] >>
        irule sw_add_same_x_distinct >>
        asm_rewrite_tac[bls12381_g1_curve] >>
        metis_tac[sw_points_member, bls12381_g1_group_def,
                  sw_group_carrier]) >>
      asm_simp_tac std_ss
        [g1_add_def, LET_THM, bls12381_g1_scaled_cross,
         bls12381_g1_rep_infinity]) >>
  `bls12381$fmul (bls12381_base_field.prod.op l x2) k <>
   bls12381$fmul (bls12381_base_field.prod.op k x1) l` by
    metis_tac[bls12381_g1_scaled_cross] >>
  qabbrev_tac `delta = bls12381_base_field.sum.op x2
    (bls12381_base_field.sum.inv x1)` >>
  `delta < bls12381p /\ delta <> 0` by
   (simp_tac std_ss
      [Abbr `delta`, bls12381_g1_field_add_closed] >>
    metis_tac[field_add_eq_zero, field_neg_eq, field_neg_element,
              bls12381_base_field_field, bls12381_base_carrier,
              bls12381_g1_identities]) >>
  `bls12381_base_field.prod.inv delta < bls12381p /\
   bls12381_base_field.prod.op delta
     (bls12381_base_field.prod.inv delta) = 1` by
    metis_tac[sw_field_prod_inv, bls12381_base_field_field,
              bls12381_base_carrier, bls12381_g1_identities] >>
  qabbrev_tac `d = bls12381_base_field.prod.op
    (bls12381_base_field.prod.exp
      (bls12381_base_field.prod.op k l) 4)
    (bls12381_base_field.prod.exp delta 3)` >>
  `d < bls12381p /\ d <> 0` by
   (simp_tac std_ss [Abbr `d`, bls12381_g1_field_mul_closed] >>
    metis_tac[bls12381_g1_product_nonzero,
              bls12381_g1_power_closed, bls12381_g1_power_nonzero,
              bls12381_g1_field_mul_closed]) >>
  `g1_add
      (bls12381_base_field.prod.op k x1,
       bls12381_base_field.prod.op k y1,k)
      (bls12381_base_field.prod.op l x2,
       bls12381_base_field.prod.op l y2,l) =
   sw_projective_scale bls12381_base_field d
     (sw_point_to_projective bls12381_base_field
       (bls12381_g1_group.op (ECAffine x1 y1) (ECAffine x2 y2)))` by
   (qunabbrev_tac `delta` >>
    mp_tac (Q.SPECL
      [`k`, `l`, `x1`, `y1`, `x2`, `y2`,
       `bls12381_base_field.prod.inv
          (bls12381_base_field.sum.op x2
            (bls12381_base_field.sum.inv x1))`]
      bls12381_g1_add_chart_field) >>
    asm_simp_tac std_ss
      [LET_THM, bls12381_g1_add_polynomial,
       bls12381_g1_field_mul_closed, bls12381_g1_mul_one, Abbr `d`,
       bls12381_g1_group_def, sw_group_op, sw_add_def,
       sw_slope_def, sw_add_x_def, sw_add_y_def,
       sw_point_to_projective_def, sw_projective_scale_def,
       bls12381_g1_identities]) >>
  `bls12381_g1_group.op (ECAffine x1 y1) (ECAffine x2 y2)
      IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_group_is_group, group_op_element] >>
  metis_tac[bls12381_g1_scale_rep, bls12381_g1_encode_rep]
QED

Theorem bls12381_g1_add_rep:
  bls12381_g1_rep p P /\ bls12381_g1_rep q Q ==>
  bls12381_g1_rep (g1_add p q) (bls12381_g1_group.op P Q)
Proof
  strip_tac >> Cases_on `P`
  >- (PairCases_on `p` >> PairCases_on `q` >>
      fs[bls12381_g1_rep_infinity, g1_add_def,
         bls12381_g1_group_def, sw_group_op, sw_add_def]) >>
  rename1 `bls12381_g1_rep p (ECAffine x1 y1)` >>
  Cases_on `Q`
  >- (PairCases_on `p` >> PairCases_on `q` >>
      `p2 <> 0` by fs[bls12381_g1_rep_affine] >>
      fs[bls12381_g1_rep_infinity, g1_add_def,
         bls12381_g1_group_def, sw_group_op, sw_add_def]) >>
  rename1 `bls12381_g1_rep q (ECAffine x2 y2)` >>
  `ECAffine x1 y1 IN bls12381_g1_group.carrier /\
   ECAffine x2 y2 IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_rep_member] >>
  `?k. k < bls12381p /\ k <> 0 /\
       p = sw_projective_scale bls12381_base_field k (x1,y1,1)` by
    metis_tac[bls12381_g1_finite_scaled] >>
  `?l. l < bls12381p /\ l <> 0 /\
       q = sw_projective_scale bls12381_base_field l (x2,y2,1)` by
    metis_tac[bls12381_g1_finite_scaled] >>
  fs[sw_projective_scale_def, bls12381_g1_mul_one] >>
  metis_tac[bls12381_g1_add_scaled]
QED

Theorem bls12381_g1_neg_rep:
  bls12381_g1_rep p P ==>
  bls12381_g1_rep (g1_neg p) (bls12381_g1_group.inv P)
Proof
  strip_tac >>
  `P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_rep_member] >>
  `bls12381_g1_group.inv P = sw_neg bls12381_base_field P` by
    metis_tac[sw_group_inv, bls12381_g1_curve,
              bls12381_g1_group_def, sw_group_carrier] >>
  PairCases_on `p` >> Cases_on `P`
  >- fs[g1_neg_def, sw_neg_def, bls12381_g1_rep_infinity] >>
  rename1 `bls12381_g1_rep (p0,p1,p2) (ECAffine u v)` >>
  `p0 < bls12381p /\ p1 < bls12381p /\ p2 < bls12381p /\
   p2 <> 0 /\ ECAffine u v IN bls12381_g1_group.carrier /\
   u = bls12381_base_field.prod.op p0
         ((Invertibles bls12381_base_field.prod).inv p2) /\
   v = bls12381_base_field.prod.op p1
         ((Invertibles bls12381_base_field.prod).inv p2)` by
    fs[bls12381_g1_rep_affine] >>
  `(Invertibles bls12381_base_field.prod).inv p2
      IN bls12381_base_field.carrier` by
    metis_tac[field_inv_element, bls12381_base_field_field,
              field_nonzero_eq, bls12381_base_carrier,
              bls12381_g1_identities] >>
  `ECAffine u (bls12381_base_field.sum.inv v)
      IN bls12381_g1_group.carrier` by
    metis_tac[sw_neg_mem, sw_neg_def, bls12381_g1_curve,
              bls12381_g1_group_def, sw_group_carrier] >>
  `bls12381_base_field.prod.op (bls12381_base_field.sum.inv p1)
      ((Invertibles bls12381_base_field.prod).inv p2) =
   bls12381_base_field.sum.inv v` by
    metis_tac[field_mult_lneg, bls12381_base_field_field,
              bls12381_base_carrier] >>
  asm_simp_tac std_ss
    [g1_neg_def, sw_neg_def, bls12381_g1_rep_affine,
     bls12381_fneg_closed, bls12381_fneg_field] >>
  metis_tac[bls12381_g1_field_neg_closed]
QED

(* Scalar loop: unreduced accumulator invariant, reduced public
   multiplication, and the precise conditions for exact scalar action. *)

Theorem bls12381_g1_exp_two[local]:
  P IN bls12381_g1_group.carrier ==>
  bls12381_g1_group.exp P 2 = bls12381_g1_group.op P P
Proof
  strip_tac >> `(2:num) = 1 + 1` by decide_tac >>
  metis_tac[group_exp_add, group_exp_1, bls12381_g1_group_is_group]
QED

Theorem bls12381_g1_binary_scalar[local]:
  (n:num) = (if ODD n then 1 else 0) + 2 * (n DIV 2)
Proof
  `n = n DIV 2 * 2 + n MOD 2` by
    metis_tac[DIVISION, DECIDE ``(0:num) < 2``] >>
  Cases_on `ODD n` >> fs[MOD_2, EVEN_ODD]
QED

Theorem bls12381_g1_binary_exp[local]:
  P IN bls12381_g1_group.carrier ==>
  bls12381_g1_group.exp P n =
    if ODD n then
      bls12381_g1_group.op P
        (bls12381_g1_group.exp
          (bls12381_g1_group.op P P) (n DIV 2))
    else bls12381_g1_group.exp
      (bls12381_g1_group.op P P) (n DIV 2)
Proof
  strip_tac >>
  `bls12381_g1_group.exp (bls12381_g1_group.op P P) (n DIV 2) =
   bls12381_g1_group.exp P (2 * (n DIV 2))` by
    metis_tac[bls12381_g1_group_is_group, bls12381_g1_exp_two,
              group_exp_mult] >>
  mp_tac bls12381_g1_binary_scalar >>
  Cases_on `ODD n` >> asm_simp_tac std_ss [] >> strip_tac >>
  metis_tac[bls12381_g1_group_is_group, group_exp_add, group_exp_1]
QED

Theorem bls12381_g1_accumulator_step[local]:
  A IN bls12381_g1_group.carrier /\ P IN bls12381_g1_group.carrier ==>
  bls12381_g1_group.op
    (if ODD n then bls12381_g1_group.op A P else A)
    (bls12381_g1_group.exp (bls12381_g1_group.op P P) (n DIV 2)) =
  bls12381_g1_group.op A (bls12381_g1_group.exp P n)
Proof
  strip_tac >>
  `bls12381_g1_group.op P P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_group_is_group, group_op_element] >>
  `bls12381_g1_group.exp (bls12381_g1_group.op P P) (n DIV 2)
      IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_group_is_group, group_exp_element] >>
  mp_tac bls12381_g1_binary_exp >> asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >>
  Cases_on `ODD n` >> fs[] >>
  metis_tac[bls12381_g1_group_is_group, group_assoc]
QED

(* Neither the accumulator nor the base is restricted to the generated
   prime-order subgroup, and the remaining scalar is unreduced. *)
Theorem bls12381_g1_mul_loop_rep:
  !a p n. !A P.
  bls12381_g1_rep a A /\ bls12381_g1_rep p P ==>
  bls12381_g1_rep (g1_mul_loop a p n)
    (bls12381_g1_group.op A (bls12381_g1_group.exp P n))
Proof
  ho_match_mp_tac g1_mul_loop_ind >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  `A IN bls12381_g1_group.carrier /\ P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_rep_member] >>
  Cases_on `n = 0`
  >- asm_simp_tac std_ss
       [Once g1_mul_loop_def, group_exp_0,
        GSYM bls12381_g1_identity, bls12381_g1_group_is_group, group_rid] >>
  `bls12381_g1_rep (if ODD n then g1_add a p else a)
     (if ODD n then bls12381_g1_group.op A P else A)` by
   (Cases_on `ODD n` >> asm_simp_tac std_ss [] >>
    metis_tac[bls12381_g1_add_rep]) >>
  `bls12381_g1_rep (g1_double p) (bls12381_g1_group.op P P)` by
    metis_tac[bls12381_g1_double_rep] >>
  `bls12381_g1_rep
     (g1_mul_loop (if ODD n then g1_add a p else a)
       (g1_double p) (n DIV 2))
     (bls12381_g1_group.op
       (if ODD n then bls12381_g1_group.op A P else A)
       (bls12381_g1_group.exp
         (bls12381_g1_group.op P P) (n DIV 2)))` by
   (qpat_x_assum `!a' p' n'. _` (qspecl_then
      [`if ODD n then g1_add a p else a`, `g1_double p`, `n DIV 2`]
      mp_tac) >>
    asm_rewrite_tac[] >>
    disch_then (qspecl_then
      [`if ODD n then bls12381_g1_group.op A P else A`,
       `bls12381_g1_group.op P P`] mp_tac) >>
    asm_rewrite_tac[]) >>
  asm_simp_tac std_ss [Once g1_mul_loop_def, LET_THM] >>
  metis_tac[bls12381_g1_accumulator_step]
QED

Theorem bls12381_g1_mul_loop_zero_rep:
  bls12381_g1_rep p P ==>
  bls12381_g1_rep (g1_mul_loop g1_zero p k)
    (bls12381_g1_group.exp P k)
Proof
  strip_tac >>
  `P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_rep_member] >>
  `bls12381_g1_group.exp P k IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_group_is_group, group_exp_element] >>
  mp_tac (Q.SPECL [`g1_zero`, `p`, `k`, `ECInfinity`, `P`]
    bls12381_g1_mul_loop_rep) >>
  asm_simp_tac std_ss
    [bls12381_g1_zero_rep, GSYM bls12381_g1_identity,
     bls12381_g1_group_is_group, group_lid]
QED

Theorem bls12381_g1_mul_reduced_rep:
  bls12381_g1_rep p P ==>
  bls12381_g1_rep (g1_mul p k)
    (bls12381_g1_group.exp P (k MOD bls12381n))
Proof
  strip_tac >> Cases_on `k = 0`
  >- simp[g1_mul_def, group_exp_0, bls12381_g1_identity,
          bls12381_g1_zero_rep] >>
  simp[g1_mul_def] >> metis_tac[bls12381_g1_mul_loop_zero_rep]
QED

Theorem bls12381_g1_scalar_reduce_annihilated:
  P IN bls12381_g1_group.carrier /\
  bls12381_g1_group.exp P bls12381n = ECInfinity ==>
  bls12381_g1_group.exp P (k MOD bls12381n) =
    bls12381_g1_group.exp P k
Proof
  strip_tac >>
  `bls12381_g1_group.exp P bls12381n = bls12381_g1_group.id` by
    metis_tac[bls12381_g1_identity] >>
  `k = (k DIV bls12381n) * bls12381n + k MOD bls12381n` by
    metis_tac[DIVISION, bls12381_moduli_positive] >>
  metis_tac[bls12381_g1_group_is_group, group_exp_add, group_exp_mult,
            group_id_exp, group_exp_element, group_lid, MULT_COMM]
QED

Theorem bls12381_g1_mul_exact_rep:
  bls12381_g1_rep p P /\
  (k < bls12381n \/ bls12381_g1_group.exp P bls12381n = ECInfinity) ==>
  bls12381_g1_rep (g1_mul p k) (bls12381_g1_group.exp P k)
Proof
  metis_tac[bls12381_g1_mul_reduced_rep, bls12381_g1_rep_member,
            bls12381_g1_scalar_reduce_annihilated, LESS_MOD]
QED

(* Subgroup test: connect unreduced annihilation to the named subgroup
   using the full curve cardinality and its coprime cofactor. *)

Theorem bls12381_g1_in_subgroup_torsion:
  bls12381_g1_rep p P ==>
  (g1_in_subgroup p <=>
   bls12381_g1_group.exp P bls12381n = ECInfinity)
Proof
  strip_tac >>
  `bls12381_g1_rep (g1_mul_loop g1_zero p bls12381n)
     (bls12381_g1_group.exp P bls12381n)` by
    metis_tac[bls12381_g1_mul_loop_zero_rep] >>
  metis_tac[g1_in_subgroup_def, bls12381_g1_is_inf_correct]
QED


Theorem bls12381_g1_full_group_cardinality:
  CARD bls12381_g1_group.carrier =
  bls12381_full_cofactor * bls12381n
Proof
  rewrite_tac[bls12381_g1_group_def, sw_group_carrier,
              bls12381_g1_a_def, bls12381_g1_b_def,
              bls12381_moduli] >>
  ACCEPT_TAC bls12381_g1_full_cardinality
QED

Theorem bls12381_g1_cofactor_coprime:
  coprime bls12381n bls12381_full_cofactor
Proof
  simp[bls12381n_def, bls12381_full_cofactor_def] >> EVAL_TAC
QED

Theorem bls12381_g1_subgroup_torsion:
  P IN bls12381_g1_group.carrier ==>
  (P IN bls12381_g1_subgroup.carrier <=>
   bls12381_g1_group.exp P bls12381n = ECInfinity)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >>
      `?m. P = bls12381_g1_group.exp bls12381_g1_generator m` by
        metis_tac[bls12381_g1_subgroup_def, generated_element] >>
      `bls12381_g1_generator IN bls12381_g1_group.carrier` by
        metis_tac[bls12381_g1_generator_rep, bls12381_g1_rep_member] >>
      metis_tac[bls12381_g1_generator_annihilated, bls12381_moduli,
                bls12381_g1_group_is_group, group_exp_mult,
                bls12381_g1_identity, group_id_exp, MULT_COMM]) >>
  strip_tac >>
  mp_tac (Q.ISPECL
    [`bls12381_g1_group`, `bls12381_g1_subgroup`,
     `bls12381n`, `bls12381_full_cofactor`]
    crypto_coprime_index_torsion_subset) >>
  asm_simp_tac std_ss
    [bls12381_g1_finite_group, bls12381_g1_subgroup_is_subgroup,
     bls12381_g1_subgroup_card, bls12381_g1_full_group_cardinality,
     GSYM (CONJUNCT2 bls12381_moduli), bls12381_moduli_positive,
     bls12381_g1_cofactor_coprime, bls12381_g1_identity] >>
  metis_tac[]
QED

Theorem bls12381_g1_in_subgroup_correct:
  bls12381_g1_rep p P ==>
  (g1_in_subgroup p <=> P IN bls12381_g1_subgroup.carrier)
Proof
  metis_tac[bls12381_g1_in_subgroup_torsion,
            bls12381_g1_subgroup_torsion, bls12381_g1_rep_member]
QED
