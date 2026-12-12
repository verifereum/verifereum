(* Complete group-operation and subgroup-test correctness for BLS12-381 G2.
   bls12381_g2_double_rep, bls12381_g2_add_rep and bls12381_g2_mul_rep
   refine executable operations under the G2 representation relation.
   bls12381_g2_subgroup_torsion characterizes subgroup membership on the full
   twist by annihilation by bls12381n, using the coprime cofactor;
   bls12381_g2_in_subgroup_correct transfers this equivalence to the code. *)

Theory bls12381G2GroupCorrectness
Ancestors
  bls12381G2Correctness bls12381G1Correctness
  bls12381 bls12381FieldCorrectness
  cryptoQuadraticCorrectness cryptoQuadraticField cryptoSubgroup
  pairingTwistInstances pairingQuadraticFields
  bls12381TwistCardinality bls12381TwistCardinalityCertificates
  shortWeierstrass shortWeierstrassGroup shortWeierstrassProjective
  namedPrimes field group monoid arithmetic pred_set

Overload "+"[local] = ``bls12381_fp2.sum.op``
Overload "-"[local] = ``\x y. bls12381_fp2.sum.op x (bls12381_fp2.sum.inv y)``
Overload "*"[local] = ``bls12381_fp2.prod.op``
Overload "**"[local] = ``bls12381_fp2.prod.exp``
Overload "N"[local] = ``bls12381_fp2.sum.exp bls12381_fp2.prod.id``

(* Representation and closure: twist-field identities, carrier obligations,
   pair encoding and the nonzero factors required by the finite charts. *)

Theorem bls12381_g2_twist_field[local]:
  Field bls12381_fp2
Proof
  metis_tac[bls12381_fp2_finite_field, FiniteField_def]
QED

Theorem bls12381_g2_group_group[local]:
  Group bls12381_g2_group
Proof
  metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem bls12381_g2_group_id[local]:
  bls12381_g2_group.id = ECInfinity
Proof
  simp[bls12381_g2_group_def, sw_group_id]
QED

Theorem bls12381_g2_ids[local]:
  bls12381_fp2.sum.id = [] /\ bls12381_fp2.prod.id = [1]
Proof
  mp_tac bls12381_f2zero_rep >> mp_tac bls12381_f2one_rep >>
  simp[fp2_rep_def, bls12381Theory.f2zero_def,
       bls12381Theory.f2one_def]
QED

Theorem bls12381_g2_a_zero[local]:
  bls12381_g2_a = bls12381_fp2.sum.id
Proof
  simp[bls12381_g2_a_def, bls12381_g2_ids]
QED

Theorem bls12381_g2_affine_carrier[local]:
  ECAffine u v IN bls12381_g2_group.carrier ==>
  u IN bls12381_fp2.carrier /\ v IN bls12381_fp2.carrier
Proof
  simp[bls12381_g2_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def]
QED

Theorem bls12381_g2_pair_ids[local]:
  bls12381_g2_pair bls12381_fp2.sum.id = bls12381$f2zero /\
  bls12381_g2_pair bls12381_fp2.prod.id = bls12381$f2one
Proof
  metis_tac[bls12381_g2_pair_inverse, bls12381_f2zero_rep,
            bls12381_f2one_rep]
QED

Theorem bls12381_g2_pair_zero_iff[local]:
  x IN bls12381_fp2.carrier ==>
  (bls12381_g2_pair x = bls12381$f2zero <=> x = bls12381_fp2.sum.id)
Proof
  metis_tac[bls12381_g2_pair_rep, bls12381_g2_coordinate_zero]
QED

Theorem bls12381_g2_product_nonzero[local]:
  x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier /\
  x <> bls12381_fp2.sum.id /\ y <> bls12381_fp2.sum.id ==>
  x * y <> bls12381_fp2.sum.id
Proof
  metis_tac[field_mult_eq_zero, bls12381_g2_twist_field]
QED

Theorem bls12381_g2_power_nonzero[local]:
  x IN bls12381_fp2.carrier /\ x <> bls12381_fp2.sum.id ==>
  x ** n <> bls12381_fp2.sum.id
Proof
  metis_tac[field_exp_eq_zero, bls12381_g2_twist_field]
QED

Theorem bls12381_g2_small_nonzero[local]:
  N 2 <> bls12381_fp2.sum.id /\ N 8 <> bls12381_fp2.sum.id
Proof
  `0 < bls12381_p /\ 2 < bls12381_p /\ 8 < bls12381_p` by
    simp[bls12381_p_def] >>
  metis_tac[field_num_eq, field_num_0, bls12381_g2_twist_field,
            bls12381_fp2_char, DECIDE ``(2:num) <> 0``,
            DECIDE ``(8:num) <> 0``]
QED

Theorem bls12381_g2_self_vertical[local]:
  v IN bls12381_fp2.carrier ==>
  (v = bls12381_fp2.sum.inv v <=> v = bls12381_fp2.sum.id)
Proof
  strip_tac >> reverse eq_tac
  >- metis_tac[field_neg_zero, bls12381_g2_twist_field] >>
  strip_tac >>
  `v + v = bls12381_fp2.sum.id` by
    metis_tac[field_add_eq_zero, bls12381_g2_twist_field] >>
  `N 2 * v = v + v` by
    metis_tac[field_single_add_single, bls12381_g2_twist_field] >>
  metis_tac[bls12381_g2_product_nonzero, bls12381_g2_small_nonzero,
            field_num_element, bls12381_g2_twist_field]
QED

(* Polynomial operation charts: instantiate the G1 ring identities over
   the quadratic field; no parallel coordinate model is introduced. *)

val bls12381_g2_ops_ring = MATCH_MP sw_ring_ops bls12381_g2_twist_field;

val bls12381_g2_double_chart =
  SIMP_RULE std_ss [bls12381_g2_ops_ring]
    (Q.SPEC `toRing bls12381_fp2`
      (INST_TYPE [alpha |-> ``:num list``] bls12381_g1_double_chart));

val bls12381_g2_add_chart =
  SIMP_RULE std_ss [bls12381_g2_ops_ring]
    (Q.SPEC `toRing bls12381_fp2`
      (INST_TYPE [alpha |-> ``:num list``] bls12381_g1_add_chart));

fun bls12381_g2_ops_simp rules goal ctxt =
  Lib.with_flag (Cond_rewr.stack_limit, 128)
    (fn () => asm_simp_tac std_ss rules goal ctxt) ();

(* Complete group operations: scaled affine charts and their exceptional
   branches, then sentinel-aware doubling and addition refinements. *)

Theorem bls12381_g2_double_scaled[local]:
  ECAffine u v IN bls12381_g2_group.carrier /\
  k IN bls12381_fp2.carrier /\ k <> bls12381_fp2.sum.id ==>
  bls12381_g2_rep (g2_double (bls12381_g2_lower (k * u,k * v,k)))
    (bls12381_g2_group.op (ECAffine u v) (ECAffine u v))
Proof
  strip_tac >>
  `u IN bls12381_fp2.carrier /\ v IN bls12381_fp2.carrier` by
    metis_tac[bls12381_g2_affine_carrier] >>
  Cases_on `v = bls12381_fp2.sum.id`
  >- (bls12381_g2_ops_simp
        [g2_double_def, bls12381_g2_lower_def, bls12381_g2_pair_ids,
         field_mult_rzero, bls12381_g2_twist_field,
         bls12381_g2_group_def, sw_group_op, sw_add_def,
         field_neg_zero, bls12381_g2_zero_rep]) >>
  `k * v <> bls12381_fp2.sum.id` by
    metis_tac[bls12381_g2_product_nonzero] >>
  `v <> bls12381_fp2.sum.inv v` by
    metis_tac[bls12381_g2_self_vertical] >>
  `N 2 * v IN bls12381_fp2.carrier /\
   N 2 * v <> bls12381_fp2.sum.id` by
    metis_tac[field_num_element, field_mult_element,
              bls12381_g2_product_nonzero, bls12381_g2_small_nonzero,
              bls12381_g2_twist_field] >>
  `bls12381_fp2.prod.inv (N 2 * v) IN bls12381_fp2.carrier /\
   (N 2 * v) * bls12381_fp2.prod.inv (N 2 * v) = bls12381_fp2.prod.id` by
    metis_tac[sw_field_prod_inv, bls12381_g2_twist_field] >>
  qabbrev_tac `d = (N 8 * (v ** 3)) * (k ** 6)` >>
  `d IN bls12381_fp2.carrier /\ d <> bls12381_fp2.sum.id` by
    (bls12381_g2_ops_simp
       [Abbr `d`, field_mult_element, field_exp_element,
        field_num_element, bls12381_g2_product_nonzero,
        bls12381_g2_power_nonzero, bls12381_g2_small_nonzero,
        bls12381_g2_twist_field]) >>
  `g2_double (bls12381_g2_lower (k * u,k * v,k)) =
   bls12381_g2_lower
     (sw_projective_scale bls12381_fp2 d
       (sw_point_to_projective bls12381_fp2
         (bls12381_g2_group.op (ECAffine u v) (ECAffine u v))))` by
    (mp_tac (Q.SPECL
       [`k`, `u`, `v`, `bls12381_fp2.prod.inv (N 2 * v)`]
       bls12381_g2_double_chart) >>
     bls12381_g2_ops_simp
       [LET_THM, bls12381_g2_double_polynomial, field_mult_element,
        field_exp_element, field_num_element, Abbr `d`,
        bls12381_g2_group_def, sw_group_op, sw_add_def, sw_slope_def,
        bls12381_g2_a_zero, field_add_rzero,
        sw_add_x_def, sw_add_y_def, sw_point_to_projective_def,
        sw_projective_scale_def, field_mult_rone,
        bls12381_g2_twist_field]) >>
  `bls12381_g2_group.op (ECAffine u v) (ECAffine u v)
     IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_group_group, group_op_element] >>
  `sw_projective_rep bls12381_fp2 bls12381_g2_a bls12381_g2_b
     (sw_point_to_projective bls12381_fp2
       (bls12381_g2_group.op (ECAffine u v) (ECAffine u v)))
     (bls12381_g2_group.op (ECAffine u v) (ECAffine u v))` by
    metis_tac[sw_point_to_projective_rep, bls12381_g2_twist_field,
              bls12381_g2_group_def, sw_group_carrier] >>
  metis_tac[bls12381_g2_lower_scale_rep]
QED

Theorem bls12381_g2_double_rep:
  bls12381_g2_rep p P ==>
  bls12381_g2_rep (g2_double p) (bls12381_g2_group.op P P)
Proof
  strip_tac >> Cases_on `P`
  >- (PairCases_on `p` >>
      fs[bls12381_g2_rep_infinity, g2_double_def,
         bls12381_g2_group_def, sw_group_op, sw_add_def,
         bls12381_g2_zero_rep]) >>
  rename1 `bls12381_g2_rep p (ECAffine u v)` >>
  `ECAffine u v IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_rep_member] >>
  `?k. k IN bls12381_fp2.carrier /\ k <> bls12381_fp2.sum.id /\
       p = bls12381_g2_lower
         (sw_projective_scale bls12381_fp2 k
           (u,v,bls12381_fp2.prod.id))` by
    metis_tac[bls12381_g2_finite_scaled] >>
  fs[sw_projective_scale_def, field_mult_rone,
     bls12381_g2_twist_field] >>
  metis_tac[bls12381_g2_double_scaled]
QED

Theorem bls12381_g2_pair_product[local]:
  x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier ==>
  bls12381$f2mul (bls12381_g2_pair x) (bls12381_g2_pair y) =
    bls12381_g2_pair (x * y)
Proof
  metis_tac[bls12381_g2_pair_rep, bls12381_f2mul_rep,
            bls12381_g2_pair_inverse]
QED

Theorem bls12381_g2_pair_inj[local]:
  x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier ==>
  (bls12381_g2_pair x = bls12381_g2_pair y <=> x = y)
Proof
  metis_tac[bls12381_g2_pair_rep, fp2_rep_unique]
QED

Theorem bls12381_g2_shuffle[local]:
  k IN bls12381_fp2.carrier /\ l IN bls12381_fp2.carrier /\
  x IN bls12381_fp2.carrier ==>
  (l * x) * k = (k * l) * x
Proof
  metis_tac[field_mult_assoc, field_mult_comm,
            bls12381_g2_twist_field]
QED

Theorem bls12381_g2_scaled_cross[local]:
  k IN bls12381_fp2.carrier /\ l IN bls12381_fp2.carrier /\
  k <> bls12381_fp2.sum.id /\ l <> bls12381_fp2.sum.id /\
  x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier ==>
  ((l * y) * k = (k * x) * l <=> x = y)
Proof
  strip_tac >>
  `k * l IN bls12381_fp2.carrier /\
   k * l <> bls12381_fp2.sum.id` by
    metis_tac[field_mult_element, bls12381_g2_product_nonzero,
              bls12381_g2_twist_field] >>
  `(l * y) * k = (k * l) * y` by
    metis_tac[bls12381_g2_shuffle] >>
  `(k * x) * l = (k * l) * x` by
    metis_tac[bls12381_g2_shuffle, field_mult_comm,
              bls12381_g2_twist_field] >>
  asm_rewrite_tac[] >>
  metis_tac[field_mult_lcancel, field_nonzero_eq,
            bls12381_g2_twist_field]
QED

Theorem bls12381_g2_add_scaled[local]:
  ECAffine x1 y1 IN bls12381_g2_group.carrier /\
  ECAffine x2 y2 IN bls12381_g2_group.carrier /\
  k IN bls12381_fp2.carrier /\ l IN bls12381_fp2.carrier /\
  k <> bls12381_fp2.sum.id /\ l <> bls12381_fp2.sum.id ==>
  bls12381_g2_rep
    (g2_add (bls12381_g2_lower (k * x1,k * y1,k))
            (bls12381_g2_lower (l * x2,l * y2,l)))
    (bls12381_g2_group.op (ECAffine x1 y1) (ECAffine x2 y2))
Proof
  strip_tac >>
  `x1 IN bls12381_fp2.carrier /\ y1 IN bls12381_fp2.carrier /\
   x2 IN bls12381_fp2.carrier /\ y2 IN bls12381_fp2.carrier` by
    metis_tac[bls12381_g2_affine_carrier] >>
  Cases_on `x1 = x2`
  >- (Cases_on `y1 = y2`
      >- (`bls12381_g2_rep
             (g2_double (bls12381_g2_lower (k * x1,k * y1,k)))
             (bls12381_g2_group.op (ECAffine x1 y1) (ECAffine x1 y1))`
            by metis_tac[bls12381_g2_double_scaled] >>
          bls12381_g2_ops_simp
            [bls12381_g2_lower_def, g2_add_def, LET_THM,
             bls12381_g2_pair_product, bls12381_g2_pair_inj,
             bls12381_g2_pair_zero_iff, bls12381_g2_scaled_cross,
             field_mult_element, bls12381_g2_twist_field] >>
          fs[bls12381_g2_lower_def] >> metis_tac[]) >>
      `bls12381_g2_group.op (ECAffine x1 y1) (ECAffine x2 y2) =
       ECInfinity` by
       (asm_rewrite_tac[bls12381_g2_group_def, sw_group_op] >>
        irule sw_add_same_x_distinct >>
        asm_rewrite_tac[bls12381_g2_curve] >>
        metis_tac[sw_points_member, bls12381_g2_group_def,
                  sw_group_carrier]) >>
      bls12381_g2_ops_simp
        [bls12381_g2_lower_def, g2_add_def, LET_THM,
         bls12381_g2_pair_product, bls12381_g2_pair_inj,
         bls12381_g2_pair_zero_iff, bls12381_g2_scaled_cross,
         field_mult_element, bls12381_g2_twist_field,
         bls12381_g2_zero_rep]) >>
  `(l * x2) * k <> (k * x1) * l` by
    metis_tac[bls12381_g2_scaled_cross] >>
  qabbrev_tac `delta = x2 - x1` >>
  `delta IN bls12381_fp2.carrier /\
   delta <> bls12381_fp2.sum.id` by
    (bls12381_g2_ops_simp
       [Abbr `delta`, field_add_element, field_neg_element,
        bls12381_g2_twist_field] >>
     metis_tac[field_add_eq_zero, field_neg_eq, field_neg_element,
               bls12381_g2_twist_field]) >>
  `bls12381_fp2.prod.inv delta IN bls12381_fp2.carrier /\
   delta * bls12381_fp2.prod.inv delta = bls12381_fp2.prod.id` by
    metis_tac[sw_field_prod_inv, bls12381_g2_twist_field] >>
  qabbrev_tac `d = ((k * l) ** 4) * (delta ** 3)` >>
  `d IN bls12381_fp2.carrier /\ d <> bls12381_fp2.sum.id` by
    (bls12381_g2_ops_simp
       [Abbr `d`, field_mult_element, field_exp_element,
        bls12381_g2_product_nonzero, bls12381_g2_power_nonzero,
        bls12381_g2_twist_field]) >>
  `g2_add (bls12381_g2_lower (k * x1,k * y1,k))
          (bls12381_g2_lower (l * x2,l * y2,l)) =
   bls12381_g2_lower
     (sw_projective_scale bls12381_fp2 d
       (sw_point_to_projective bls12381_fp2
         (bls12381_g2_group.op (ECAffine x1 y1) (ECAffine x2 y2))))` by
    (qunabbrev_tac `delta` >>
     mp_tac (Q.SPECL
       [`k`, `l`, `x1`, `y1`, `x2`, `y2`,
        `bls12381_fp2.prod.inv (x2 - x1)`]
       bls12381_g2_add_chart) >>
     bls12381_g2_ops_simp
       [LET_THM, bls12381_g2_add_polynomial, field_mult_element,
        Abbr `d`, bls12381_g2_group_def, sw_group_op, sw_add_def,
        sw_slope_def, sw_add_x_def, sw_add_y_def,
        sw_point_to_projective_def, sw_projective_scale_def,
        field_mult_rone, bls12381_g2_twist_field]) >>
  `bls12381_g2_group.op (ECAffine x1 y1) (ECAffine x2 y2)
     IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_group_group, group_op_element] >>
  `sw_projective_rep bls12381_fp2 bls12381_g2_a bls12381_g2_b
     (sw_point_to_projective bls12381_fp2
       (bls12381_g2_group.op (ECAffine x1 y1) (ECAffine x2 y2)))
     (bls12381_g2_group.op (ECAffine x1 y1) (ECAffine x2 y2))` by
    metis_tac[sw_point_to_projective_rep, bls12381_g2_twist_field,
              bls12381_g2_group_def, sw_group_carrier] >>
  metis_tac[bls12381_g2_lower_scale_rep]
QED

Theorem bls12381_g2_add_rep:
  bls12381_g2_rep p P /\ bls12381_g2_rep q Q ==>
  bls12381_g2_rep (g2_add p q) (bls12381_g2_group.op P Q)
Proof
  strip_tac >> Cases_on `P`
  >- (PairCases_on `p` >> PairCases_on `q` >>
      fs[bls12381_g2_rep_infinity, g2_add_def,
         bls12381_g2_group_def, sw_group_op, sw_add_def]) >>
  rename1 `bls12381_g2_rep p (ECAffine x1 y1)` >>
  Cases_on `Q`
  >- (Cases_on `p` >>
      rename1 `bls12381_g2_rep (x,yz) (ECAffine x1 y1)` >>
      Cases_on `yz` >>
      rename1 `bls12381_g2_rep (x,y,z) (ECAffine x1 y1)` >>
      `z <> bls12381$f2zero` by
        (strip_tac >> fs[bls12381_g2_rep_def]) >>
      PairCases_on `q` >>
      fs[bls12381_g2_rep_infinity, g2_add_def,
         bls12381_g2_group_def, sw_group_op, sw_add_def]) >>
  rename1 `bls12381_g2_rep q (ECAffine x2 y2)` >>
  `ECAffine x1 y1 IN bls12381_g2_group.carrier /\
   ECAffine x2 y2 IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_rep_member] >>
  `?k. k IN bls12381_fp2.carrier /\ k <> bls12381_fp2.sum.id /\
       p = bls12381_g2_lower
         (sw_projective_scale bls12381_fp2 k
           (x1,y1,bls12381_fp2.prod.id))` by
    metis_tac[bls12381_g2_finite_scaled] >>
  `?l. l IN bls12381_fp2.carrier /\ l <> bls12381_fp2.sum.id /\
       q = bls12381_g2_lower
         (sw_projective_scale bls12381_fp2 l
           (x2,y2,bls12381_fp2.prod.id))` by
    metis_tac[bls12381_g2_finite_scaled] >>
  fs[sw_projective_scale_def, field_mult_rone,
     bls12381_g2_twist_field] >>
  metis_tac[bls12381_g2_add_scaled]
QED

(* Scalar loop: binary group algebra, the unrestricted accumulator
   invariant and exact public multiplication for every natural scalar. *)

Theorem bls12381_g2_exp_two[local]:
  P IN bls12381_g2_group.carrier ==>
  bls12381_g2_group.exp P 2 = bls12381_g2_group.op P P
Proof
  strip_tac >> `(2:num) = 1 + 1` by decide_tac >>
  metis_tac[group_exp_add, group_exp_1, bls12381_g2_group_group]
QED

Theorem bls12381_g2_binary_scalar[local]:
  (n:num) = (if ODD n then 1 else 0) + 2 * (n DIV 2)
Proof
  `n = n DIV 2 * 2 + n MOD 2` by
    metis_tac[DIVISION, DECIDE ``(0:num) < 2``] >>
  Cases_on `ODD n` >> fs[MOD_2, EVEN_ODD]
QED

Theorem bls12381_g2_binary_exp[local]:
  P IN bls12381_g2_group.carrier ==>
  bls12381_g2_group.exp P n =
    if ODD n then
      bls12381_g2_group.op P
        (bls12381_g2_group.exp
          (bls12381_g2_group.op P P) (n DIV 2))
    else bls12381_g2_group.exp
      (bls12381_g2_group.op P P) (n DIV 2)
Proof
  strip_tac >>
  `bls12381_g2_group.exp (bls12381_g2_group.op P P) (n DIV 2) =
   bls12381_g2_group.exp P (2 * (n DIV 2))` by
    metis_tac[bls12381_g2_group_group, bls12381_g2_exp_two,
              group_exp_mult] >>
  mp_tac bls12381_g2_binary_scalar >>
  Cases_on `ODD n` >> asm_simp_tac std_ss [] >> strip_tac >>
  metis_tac[bls12381_g2_group_group, group_exp_add, group_exp_1]
QED

Theorem bls12381_g2_accumulator_step[local]:
  A IN bls12381_g2_group.carrier /\ P IN bls12381_g2_group.carrier ==>
  bls12381_g2_group.op
    (if ODD n then bls12381_g2_group.op A P else A)
    (bls12381_g2_group.exp (bls12381_g2_group.op P P) (n DIV 2)) =
  bls12381_g2_group.op A (bls12381_g2_group.exp P n)
Proof
  strip_tac >>
  `bls12381_g2_group.op P P IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_group_group, group_op_element] >>
  `bls12381_g2_group.exp (bls12381_g2_group.op P P) (n DIV 2)
      IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_group_group, group_exp_element] >>
  mp_tac bls12381_g2_binary_exp >> asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >>
  Cases_on `ODD n` >> fs[] >>
  metis_tac[bls12381_g2_group_group, group_assoc]
QED

(* Both accumulator and base range over the full rational twist group. *)
Theorem bls12381_g2_mul_loop_rep:
  !a p n. !A P.
  bls12381_g2_rep a A /\ bls12381_g2_rep p P ==>
  bls12381_g2_rep (g2_mul_loop a p n)
    (bls12381_g2_group.op A (bls12381_g2_group.exp P n))
Proof
  ho_match_mp_tac g2_mul_loop_ind >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  `A IN bls12381_g2_group.carrier /\ P IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_rep_member] >>
  Cases_on `n = 0`
  >- asm_simp_tac std_ss
       [Once g2_mul_loop_def, group_exp_0,
        GSYM bls12381_g2_group_id, bls12381_g2_group_group, group_rid] >>
  `bls12381_g2_rep (if ODD n then g2_add a p else a)
     (if ODD n then bls12381_g2_group.op A P else A)` by
    (Cases_on `ODD n` >> asm_simp_tac std_ss [] >>
     metis_tac[bls12381_g2_add_rep]) >>
  `bls12381_g2_rep (g2_double p) (bls12381_g2_group.op P P)` by
    metis_tac[bls12381_g2_double_rep] >>
  `bls12381_g2_rep
     (g2_mul_loop (if ODD n then g2_add a p else a)
       (g2_double p) (n DIV 2))
     (bls12381_g2_group.op
       (if ODD n then bls12381_g2_group.op A P else A)
       (bls12381_g2_group.exp
         (bls12381_g2_group.op P P) (n DIV 2)))` by
    (qpat_x_assum `!a' p' n'. _` (qspecl_then
       [`if ODD n then g2_add a p else a`, `g2_double p`, `n DIV 2`]
       mp_tac) >>
     asm_rewrite_tac[] >>
     disch_then (qspecl_then
       [`if ODD n then bls12381_g2_group.op A P else A`,
        `bls12381_g2_group.op P P`] mp_tac) >>
     asm_rewrite_tac[]) >>
  asm_simp_tac std_ss [Once g2_mul_loop_def, LET_THM] >>
  metis_tac[bls12381_g2_accumulator_step]
QED

Theorem bls12381_g2_mul_loop_zero_rep:
  bls12381_g2_rep p P ==>
  bls12381_g2_rep (g2_mul_loop g2_zero p k)
    (bls12381_g2_group.exp P k)
Proof
  strip_tac >>
  `P IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_rep_member] >>
  `bls12381_g2_group.exp P k IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_group_group, group_exp_element] >>
  mp_tac (Q.SPECL [`g2_zero`, `p`, `k`, `ECInfinity`, `P`]
    bls12381_g2_mul_loop_rep) >>
  asm_simp_tac std_ss
    [bls12381_g2_zero_rep, GSYM bls12381_g2_group_id,
     bls12381_g2_group_group, group_lid]
QED

Theorem bls12381_g2_mul_rep:
  bls12381_g2_rep p P ==>
  bls12381_g2_rep (g2_mul p k) (bls12381_g2_group.exp P k)
Proof
  strip_tac >> Cases_on `k = 0`
  >- simp[g2_mul_def, group_exp_0, bls12381_g2_group_id,
          bls12381_g2_zero_rep] >>
  simp[g2_mul_def] >> metis_tac[bls12381_g2_mul_loop_zero_rep]
QED

(* Subgroup test: exact annihilation, the forward implication and the
   converse from the full twist cardinality and coprime cofactor. *)

Theorem bls12381_g2_in_subgroup_torsion:
  bls12381_g2_rep p P ==>
  (g2_in_subgroup p <=>
   bls12381_g2_group.exp P bls12381n = ECInfinity)
Proof
  metis_tac[g2_in_subgroup_def, bls12381_g2_mul_loop_zero_rep,
            bls12381_g2_is_inf_correct]
QED

Theorem bls12381_g2_subgroup_annihilated:
  P IN bls12381_g2_subgroup.carrier ==>
  bls12381_g2_group.exp P bls12381n = ECInfinity
Proof
  strip_tac >>
  `?m. P = bls12381_g2_group.exp bls12381_g2_generator m` by
    metis_tac[bls12381_g2_subgroup_def, generated_element] >>
  `bls12381_g2_generator IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_generator_member, bls12381_g2_group_def,
              sw_group_carrier] >>
  `bls12381n = bls12381_n` by
    simp[bls12381n_def, bls12381_n_def] >>
  metis_tac[bls12381_g2_generator_annihilated,
            bls12381_g2_group_group, group_exp_mult,
            bls12381_g2_group_id, group_id_exp, MULT_COMM]
QED

Theorem bls12381_g2_in_subgroup_complete:
  bls12381_g2_rep p P /\ P IN bls12381_g2_subgroup.carrier ==>
  g2_in_subgroup p
Proof
  metis_tac[bls12381_g2_in_subgroup_torsion,
            bls12381_g2_subgroup_annihilated]
QED

Theorem bls12381_g2_cofactor_coprime:
  coprime bls12381n bls12381_g2_full_cofactor
Proof
  simp[bls12381n_def, bls12381_g2_full_cofactor_def] >> EVAL_TAC
QED

(* The prime-order generated subgroup is the complete rational r-torsion:
   its index is the full twist cofactor, which is coprime to r. *)
Theorem bls12381_g2_subgroup_torsion:
  P IN bls12381_g2_group.carrier ==>
  (P IN bls12381_g2_subgroup.carrier <=>
   bls12381_g2_group.exp P bls12381n = ECInfinity)
Proof
  strip_tac >> eq_tac
  >- metis_tac[bls12381_g2_subgroup_annihilated] >>
  strip_tac >>
  mp_tac (Q.ISPECL
    [`bls12381_g2_group`, `bls12381_g2_subgroup`,
     `bls12381n`, `bls12381_g2_full_cofactor`]
    crypto_coprime_index_torsion_subset) >>
  asm_simp_tac std_ss
    [bls12381_g2_finite_group, bls12381_g2_subgroup_is_subgroup,
     bls12381_g2_subgroup_card, bls12381_g2_group_card,
     GSYM (CONJUNCT2 bls12381_moduli), bls12381_moduli_positive,
     bls12381_g2_cofactor_coprime, bls12381_g2_group_id] >>
  metis_tac[]
QED

Theorem bls12381_g2_in_subgroup_correct:
  bls12381_g2_rep p P ==>
  (g2_in_subgroup p <=> P IN bls12381_g2_subgroup.carrier)
Proof
  metis_tac[bls12381_g2_in_subgroup_torsion,
            bls12381_g2_subgroup_torsion, bls12381_g2_rep_member]
QED
