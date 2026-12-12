(* Correctness of BN254 twist doubling, mixed addition and scalar machinery.
   bn254_g2_dbl6_finite_rep handles finite doubling;
   bn254_g2_mixed_rep relates mixed addition to the mathematical group.
   bn254_g2_subgroup_check proves, for valid affine wire inputs, that
   multiplication by bn254n returns the infinity wire sentinel exactly when
   the decoded point belongs to the prime-order G2 subgroup. *)

Theory bn254G2GroupCorrectness
Ancestors
  bn254G2Correctness bn254G2Subgroup bn254TwistCardinality
  bn254 bn254Correctness bn254FieldCorrectness
  cryptoQuadraticField cryptoQuadraticCorrectness
  pairingTwistInstances pairingQuadraticFields namedPrimes
  shortWeierstrass shortWeierstrassGroup shortWeierstrassProjective
  field ring ringLib group monoid polynomial polyModuloRing arithmetic
Libs
  ringLib pairingCurveCertificateLib

(* Representation and closure: full-twist group laws, canonical executable
   pairs and the zero-coordinate identities used by sentinel execution. *)

Theorem bn254_g2_group_is_group[local]:
  Group bn254_g2_group
Proof
  metis_tac[bn254_g2_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem bn254_g2_group_identity[local]:
  bn254_g2_group.id = ECInfinity
Proof
  simp[bn254_g2_group_def, sw_group_id]
QED

Theorem bn254_g2_fadd_closed[local]:
  bn254$fadd x y < bn254p
Proof
  simp[bn254Theory.fadd_def, bn254_moduli_positive]
QED

Theorem bn254_g2_fmul_closed[local]:
  bn254$fmul x y < bn254p
Proof
  simp[bn254Theory.fmul_def, bn254_moduli_positive]
QED


Theorem bn254_g2_f2mul_canonical[local]:
  bn254_g2_canonical (bn254$f2mul x y)
Proof
  PairCases_on `x` >> PairCases_on `y` >>
  simp[bn254_g2_canonical_def, bn254Theory.f2mul_def, LET_THM,
       GSYM (CONJUNCT1 bn254_params), bn254_g2_fadd_closed, bn254_g2_fmul_closed,
       bn254_fsub_closed]
QED

Theorem bn254_g2_f2sqr_canonical[local]:
  bn254_g2_canonical (bn254$f2sqr x)
Proof
  PairCases_on `x` >>
  simp[bn254_g2_canonical_def, bn254Theory.f2sqr_def, LET_THM,
       GSYM (CONJUNCT1 bn254_params), bn254_g2_fmul_closed]
QED

Theorem bn254_g2_f2mul_zero[local]:
  bn254$f2mul bn254$f2zero x = bn254$f2zero /\
  bn254$f2mul x bn254$f2zero = bn254$f2zero
Proof
  PairCases_on `x` >>
  simp[bn254Theory.f2mul_def, bn254Theory.f2zero_def,
       bn254Theory.fmul_def, bn254Theory.fadd_def,
       bn254Theory.fsub_def, LET_THM]
QED

Theorem bn254_g2_f2sub_self[local]:
  bn254$f2sub x x = bn254$f2zero
Proof
  PairCases_on `x` >>
  simp[bn254Theory.f2sub_def, bn254Theory.fsub_def, bn254Theory.f2zero_def]
QED

Theorem bn254_g2_f2add_zero[local]:
  bn254_g2_canonical x ==>
  bn254$f2add x bn254$f2zero = x
Proof
  PairCases_on `x` >>
  simp[bn254_g2_canonical_def, bn254Theory.f2add_def,
       bn254Theory.f2zero_def, bn254Theory.fadd_def,
       GSYM (CONJUNCT1 bn254_params)]
QED

Theorem bn254_g2_f2sub_zero[local]:
  bn254_g2_canonical x ==>
  bn254$f2sub x bn254$f2zero = x
Proof
  PairCases_on `x` >>
  simp[bn254_g2_canonical_def, bn254Theory.f2sub_def,
       bn254Theory.f2zero_def, bn254Theory.fsub_def,
       GSYM (CONJUNCT1 bn254_params)]
QED


Theorem bn254_g2_f2zero_operations[local]:
  bn254$f2sqr bn254$f2zero = bn254$f2zero /\
  bn254$f2muls bn254$f2zero n = bn254$f2zero
Proof
  simp[bn254Theory.f2sqr_def, bn254Theory.f2muls_def,
       bn254Theory.f2zero_def, bn254Theory.fadd_def,
       bn254Theory.fsub_def, bn254Theory.fmul_def, LET_THM]
QED


Theorem bn254_g2_exp_two[local]:
  P IN bn254_g2_group.carrier ==>
  bn254_g2_group.exp P 2 = bn254_g2_group.op P P
Proof
  strip_tac >> `(2:num) = 1 + 1` by decide_tac >>
  metis_tac[bn254_g2_group_is_group, group_exp_add, group_exp_1]
QED

Theorem bn254_g2_double_noninfinity[local]:
  P IN bn254_g2_group.carrier /\ P <> ECInfinity ==>
  bn254_g2_group.op P P <> ECInfinity
Proof
  strip_tac >>
  `P IN sw_points bn254_fp2 bn254_g2_a bn254_g2_b` by
    fs[bn254_g2_group_def, sw_group_carrier] >>
  metis_tac[bn254_g2_no_two_torsion, bn254_g2_exp_two]
QED

Theorem bn254_g2_f2sub_canonical[local]:
  bn254_g2_canonical x /\ bn254_g2_canonical y ==>
  bn254_g2_canonical (bn254$f2sub x y)
Proof
  PairCases_on `x` >> PairCases_on `y` >>
  rw[bn254_g2_canonical_def, bn254Theory.f2sub_def,
     GSYM (CONJUNCT1 bn254_params)] >>
  metis_tac[bn254_fsub_closed]
QED

Theorem bn254_g2_f2muls_canonical[local]:
  bn254_g2_canonical (bn254$f2muls x n)
Proof
  PairCases_on `x` >>
  simp[bn254_g2_canonical_def, bn254Theory.f2muls_def,
       GSYM (CONJUNCT1 bn254_params), bn254_g2_fmul_closed]
QED

Theorem bn254_g2_double_canonical:
  bn254_g2_canonical (FST (bn254$dbl6 p)) /\
  bn254_g2_canonical (FST (SND (bn254$dbl6 p))) /\
  bn254_g2_canonical (SND (SND (bn254$dbl6 p)))
Proof
  PairCases_on `p` >> simp_tac std_ss [bn254Theory.dbl6_def, LET_THM] >>
  rpt conj_tac >| [
    metis_tac[bn254_g2_f2mul_canonical],
    metis_tac[bn254_g2_f2sub_canonical, bn254_g2_f2sqr_canonical,
              bn254_g2_f2muls_canonical],
    metis_tac[bn254_g2_f2mul_canonical]
  ]
QED

Theorem bn254_g2_double_origin_chart[local]:
  FST (bn254$dbl6 (bn254$f2zero,bn254$f2zero,z)) = bn254$f2zero /\
  SND (SND (bn254$dbl6 (bn254$f2zero,bn254$f2zero,z))) = bn254$f2zero
Proof
  simp[bn254Theory.dbl6_def, LET_THM,
       bn254_g2_f2zero_operations, bn254_g2_f2mul_zero]
QED

Theorem bn254_g2_add_origin_chart[local]:
  FST (bn254$add6 (bn254$f2zero,bn254$f2zero,z)
         (bn254$f2zero,bn254$f2zero)) = bn254$f2zero /\
  SND (SND (bn254$add6 (bn254$f2zero,bn254$f2zero,z)
              (bn254$f2zero,bn254$f2zero))) = bn254$f2zero
Proof
  simp_tac std_ss
    [bn254Theory.add6_def, LET_THM, bn254_g2_f2mul_zero,
     bn254_g2_f2sub_self] >>
  metis_tac[bn254_g2_double_origin_chart]
QED

(* Infinity execution: a separate accumulator invariant accounts for raw
   sentinel states without claiming that every state is a strict point. *)

(* This is solely an invariant for the public infinity-input execution.
   In particular the raw (0,0,1) state is not asserted to represent a point. *)
Definition bn254_g2_infinity_accumulator_def:
  bn254_g2_infinity_accumulator p <=>
    FST p = bn254$f2zero /\
    (FST (SND p) = bn254$f2zero \/ SND (SND p) = bn254$f2zero)
End

Theorem bn254_g2_constants[local]:
  bn254$f2one <> bn254$f2zero /\
  bn254_g2_canonical bn254$f2one /\ bn254_g2_canonical bn254$f2zero
Proof
  simp[bn254Theory.f2one_def, bn254Theory.f2zero_def,
       bn254_g2_canonical_def, bn254_p_def]
QED

Theorem bn254_g2_infinity_accumulator_affine[local]:
  bn254_g2_infinity_accumulator p ==>
  bn254$toAffineF2 p = (bn254$f2zero,bn254$f2zero)
Proof
  PairCases_on `p` >> rw[bn254_g2_infinity_accumulator_def] >>
  fs[bn254Theory.toAffineF2_def, bn254_g2_constants,
     bn254_g2_f2mul_zero]
QED

Theorem bn254_g2_double_zero_denominator[local]:
  bn254_g2_canonical y ==>
  SND (SND (bn254$dbl6 (x,y,bn254$f2zero))) = bn254$f2zero
Proof
  strip_tac >>
  simp[bn254Theory.dbl6_def, LET_THM, bn254_g2_f2mul_zero,
       bn254_g2_f2zero_operations, bn254_g2_f2add_zero,
       bn254_g2_f2sub_zero, bn254_g2_f2sub_self, bn254_g2_f2sqr_canonical]
QED

Definition bn254_g2_infinity_base_def:
  bn254_g2_infinity_base p <=>
    SND (SND p) = bn254$f2zero /\
    bn254_g2_canonical (FST (SND p))
End

Theorem bn254_g2_infinity_base_double[local]:
  bn254_g2_infinity_base p ==> bn254_g2_infinity_base (bn254$dbl6 p)
Proof
  PairCases_on `p` >> rw[bn254_g2_infinity_base_def] >>
  metis_tac[bn254_g2_double_zero_denominator, bn254_g2_double_canonical]
QED

Theorem bn254_g2_infinity_base_affine[local]:
  bn254_g2_infinity_base p ==>
  bn254$toAffineF2 p = (bn254$f2zero,bn254$f2zero)
Proof
  PairCases_on `p` >> rw[bn254_g2_infinity_base_def] >>
  fs[bn254Theory.toAffineF2_def, bn254_g2_constants]
QED

Theorem bn254_g2_infinity_step[local]:
  bn254_g2_infinity_accumulator a /\ bn254_g2_infinity_base p ==>
  bn254_g2_infinity_accumulator
    (let q = bn254$toAffineF2 p in
     if ODD n then
       if SND (SND a) = bn254$f2zero then (FST q,SND q,bn254$f2one)
       else bn254$add6 a q
     else a)
Proof
  strip_tac >>
  `bn254$toAffineF2 p = (bn254$f2zero,bn254$f2zero)` by
    metis_tac[bn254_g2_infinity_base_affine] >>
  PairCases_on `a` >>
  rw[bn254_g2_infinity_accumulator_def, LET_THM] >>
  fs[bn254_g2_infinity_accumulator_def] >>
  metis_tac[bn254_g2_add_origin_chart]
QED

Theorem bn254_g2_infinity_loop:
  !n a p.
  bn254_g2_infinity_accumulator a /\ bn254_g2_infinity_base p ==>
  bn254_g2_infinity_accumulator (bn254$mulF2_loop a p n)
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  Cases_on `n = 0`
  >- fs[Once bn254Theory.mulF2_loop_def] >>
  `n DIV 2 < n` by (simp[DIV_LT_X] >> decide_tac) >>
  `bn254_g2_infinity_base (bn254$dbl6 p)` by
    metis_tac[bn254_g2_infinity_base_double] >>
  `bn254_g2_infinity_accumulator
    (let q = bn254$toAffineF2 p in
     if ODD n then
       if SND (SND a) = bn254$f2zero then (FST q,SND q,bn254$f2one)
       else bn254$add6 a q
     else a)` by metis_tac[bn254_g2_infinity_step] >>
  once_rewrite_tac[bn254Theory.mulF2_loop_def] >>
  asm_simp_tac std_ss [LET_THM] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `n DIV 2` mp_tac) >>
  asm_rewrite_tac[] >> fs[LET_THM] >> metis_tac[]
QED

(* Polynomial doubling chart and its twist-field interpretation. *)

val _ = temp_overload_on ("+", ``ring_add (r:'a Ring)``);
val _ = temp_overload_on ("-", ``\x y. ring_add (r:'a Ring) x (ring_neg r y)``);
val _ = temp_overload_on ("*", ``ring_mul (r:'a Ring)``);
val _ = temp_overload_on ("**", ``ring_pow (r:'a Ring)``);

Definition bn254_g2_double_polynomial_def:
  bn254_g2_double_polynomial (r:'a Ring) b h (x,y,z) =
    let t0 = y ** 2;
        t1 = z ** 2;
        t2 = ring_of_num r 3 * t1 * b;
        t3 = ring_of_num r 3 * t2;
        t4 = (y + z) ** 2 - t1 - t0
    in ((t0 - t3) * x * y * h,
        ((t0 + t3) * h) ** 2 - ring_of_num r 3 * t2 ** 2,
        t0 * t4)
End

Theorem bn254_g2_double_chart:
  !(r:'a Ring) b h k u v di.
  b IN ring_carrier r /\ h IN ring_carrier r /\
  k IN ring_carrier r /\ u IN ring_carrier r /\
  v IN ring_carrier r /\ di IN ring_carrier r /\
  v ** 2 = u ** 3 + b /\
  (ring_of_num r 2 * v) * di = ring_1 r /\
  ring_of_num r 2 * h = ring_1 r ==>
  let m = ring_of_num r 3 * u ** 2 * di;
      xx = m ** 2 - u - u;
      yy = m * (u - xx) - v;
      d = ring_of_num r 2 * v ** 3 * k ** 4
  in bn254_g2_double_polynomial r b h (k * u,k * v,k) =
       (d * xx,d * yy,d)
Proof
  simp[bn254_g2_double_polynomial_def, LET_THM] >>
  rpt gen_tac >> strip_tac >>
  `h = (ring_of_num r 2 * h) * (v * di)` by
    ringLib.RING_USING_TAC
      [``(ring_of_num r 2 * v) * di = ring_1 r``] >>
  `h = v * di` by
    metis_tac[ringLibTheory.RING_MUL_LID, ringLibTheory.RING_MUL] >>
  `b = v ** 2 - u ** 3` by
    ringLib.RING_USING_TAC [``v ** 2 = u ** 3 + b``] >>
  pop_assum SUBST_ALL_TAC >> pop_assum SUBST_ALL_TAC >>
  rpt conj_tac >| [
    ringLib.RING_USING_TAC
      [``(ring_of_num r 2 * v) * di = ring_1 r``],
    ringLib.RING_USING_TAC
      [``(ring_of_num r 2 * v) * di = ring_1 r``],
    ringLib.RING_USING_TAC []
  ]
QED


Theorem bn254_g2_double_field[local]:
  Field bn254_fp2
Proof
  metis_tac[pairingQuadraticFieldsTheory.bn254_fp2_finite_field,
            FiniteField_def]
QED

Theorem bn254_g2_double_a_zero[local]:
  bn254_g2_a = bn254_fp2.sum.id
Proof
  simp[pairingTwistInstancesTheory.bn254_g2_a_def,
       pairingQuadraticFieldsTheory.bn254_fp2_def,
       pairingQuadraticFieldsTheory.bn254_fp2_poly_def,
       polyModuloRingTheory.poly_mod_ring_ids]
QED

Theorem bn254_g2_double_nonvertical:
  ECAffine u v IN bn254_g2_group.carrier ==>
  v <> bn254_fp2.sum.inv v /\ v <> bn254_fp2.sum.id
Proof
  strip_tac >>
  `Group bn254_g2_group` by
    metis_tac[bn254_g2_curve, bn254_g2_group_def, short_weierstrass_group] >>
  `ECAffine u v IN sw_points bn254_fp2 bn254_g2_a bn254_g2_b` by
    fs[bn254_g2_group_def, sw_group_carrier] >>
  `v <> bn254_fp2.sum.inv v` by
   (strip_tac >>
    `bn254_g2_group.exp (ECAffine u v) 2 = ECInfinity` by
     (ONCE_REWRITE_TAC [numLib.num_CONV ``2:num``] >>
      asm_simp_tac std_ss [groupTheory.group_exp_SUC,
        groupTheory.group_exp_1, bn254_g2_group_def, sw_group_op,
        sw_add_def]) >>
    metis_tac[bn254_g2_no_two_torsion, sw_point_distinct]) >>
  metis_tac[field_neg_zero, bn254_g2_double_field]
QED


Theorem bn254_g2_double_two[local]:
  bn254_fp2.sum.exp bn254_fp2.prod.id 2 = [2]
Proof
  let
    val defs = [pairingQuadraticFieldsTheory.bn254_fp2_def,
                pairingQuadraticFieldsTheory.bn254_fp2_poly_def,
                namedPrimesTheory.bn254_p_def]
    val prime = REWRITE_RULE defs namedPrimesTheory.bn254_p_prime
    val field = REWRITE_RULE defs bn254_g2_double_field
  in CONV_TAC (REWRITE_CONV defs THENC
       pairingCurveCertificateLib.FIELD_CONV prime field) end
QED

Theorem bn254_g2_double_two_nonzero[local]:
  bn254_fp2.sum.exp bn254_fp2.prod.id 2 IN bn254_fp2.carrier /\
  bn254_fp2.sum.exp bn254_fp2.prod.id 2 <> bn254_fp2.sum.id
Proof
  conj_tac >- metis_tac[field_num_element, bn254_g2_double_field] >>
  mp_tac (Q.SPECL [`2`, `0`]
    (MATCH_MP field_num_eq bn254_g2_double_field)) >>
  simp[pairingQuadraticFieldsTheory.bn254_fp2_char,
       namedPrimesTheory.bn254_p_def, field_num_0,
       bn254_g2_double_field]
QED

val bn254_g2_double_chart_field =
  SIMP_RULE std_ss [sw_ring_ops, bn254_g2_double_field]
    (Q.SPEC `toRing bn254_fp2`
      (INST_TYPE [alpha |-> ``:num list``] bn254_g2_double_chart));

Theorem bn254_g2_double_polynomial_scaled:
  ECAffine u v IN bn254_g2_group.carrier /\
  k IN bn254_fp2.carrier /\ k <> bn254_fp2.sum.id ==>
  sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (bn254_g2_double_polynomial (toRing bn254_fp2) bn254_g2_b
      ((Invertibles bn254_fp2.prod).inv [2])
      (bn254_fp2.prod.op k u,bn254_fp2.prod.op k v,k))
    (bn254_g2_group.op (ECAffine u v) (ECAffine u v))
Proof
  strip_tac >>
  `u IN bn254_fp2.carrier /\ v IN bn254_fp2.carrier /\
   bn254_fp2.prod.exp v 2 =
     bn254_fp2.sum.op (bn254_fp2.prod.exp u 3) bn254_g2_b` by
   (fs[bn254_g2_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def, sw_curve_rhs_def, bn254_g2_double_a_zero,
       field_mult_lzero, field_add_rzero, field_exp_element,
       bn254_g2_double_field]) >>
  `bn254_g2_b IN bn254_fp2.carrier` by
    metis_tac[bn254_g2_curve, ShortWeierstrassCurve_def] >>
  `v <> bn254_fp2.sum.inv v /\ v <> bn254_fp2.sum.id` by
    metis_tac[bn254_g2_double_nonvertical] >>
  qabbrev_tac `two = bn254_fp2.sum.exp bn254_fp2.prod.id 2` >>
  `two IN bn254_fp2.carrier /\ two <> bn254_fp2.sum.id` by
    metis_tac[bn254_g2_double_two_nonzero] >>
  `bn254_fp2.prod.op two v IN bn254_fp2.carrier /\
   bn254_fp2.prod.op two v <> bn254_fp2.sum.id` by
    metis_tac[field_mult_element, field_mult_eq_zero,
              bn254_g2_double_field] >>
  `bn254_fp2.prod.inv (bn254_fp2.prod.op two v) IN bn254_fp2.carrier /\
   bn254_fp2.prod.op (bn254_fp2.prod.op two v)
     (bn254_fp2.prod.inv (bn254_fp2.prod.op two v)) =
     bn254_fp2.prod.id` by
    metis_tac[sw_field_prod_inv, bn254_g2_double_field] >>
  `bn254_fp2.prod.inv two IN bn254_fp2.carrier /\
   bn254_fp2.prod.op two (bn254_fp2.prod.inv two) = bn254_fp2.prod.id /\
   bn254_fp2.prod.inv two = (Invertibles bn254_fp2.prod).inv [2]` by
    metis_tac[sw_field_prod_inv, sw_field_prod_inv_eq,
              bn254_g2_double_two, bn254_g2_double_field] >>
  qabbrev_tac `d = bn254_fp2.prod.op
    (bn254_fp2.prod.op two (bn254_fp2.prod.exp v 3))
    (bn254_fp2.prod.exp k 4)` >>
  `d IN bn254_fp2.carrier /\ d <> bn254_fp2.sum.id` by
    asm_simp_tac std_ss [Abbr `d`, field_mult_element,
      field_exp_element, field_mult_eq_zero, field_exp_eq_zero,
      bn254_g2_double_field] >>
  `bn254_g2_double_polynomial (toRing bn254_fp2) bn254_g2_b
      ((Invertibles bn254_fp2.prod).inv [2])
      (bn254_fp2.prod.op k u,bn254_fp2.prod.op k v,k) =
   sw_projective_scale bn254_fp2 d
     (sw_point_to_projective bn254_fp2
       (bn254_g2_group.op (ECAffine u v) (ECAffine u v)))` by
   (mp_tac (Q.SPECL [`bn254_g2_b`, `bn254_fp2.prod.inv two`,
      `k`, `u`, `v`, `bn254_fp2.prod.inv (bn254_fp2.prod.op two v)`]
      bn254_g2_double_chart_field) >>
    asm_simp_tac std_ss [LET_THM, Abbr `two`, Abbr `d`,
      bn254_g2_group_def, sw_group_op, sw_add_def, sw_slope_def,
      sw_add_x_def, sw_add_y_def, bn254_g2_double_a_zero,
      field_add_rzero, field_mult_element, field_exp_element,
      field_num_element, field_mult_rone, bn254_g2_double_field,
      sw_projective_scale_def, sw_point_to_projective_def]) >>
  `bn254_g2_group.op (ECAffine u v) (ECAffine u v)
     IN sw_points bn254_fp2 bn254_g2_a bn254_g2_b` by
    metis_tac[bn254_g2_group_def, sw_group_carrier,
      bn254_g2_curve, short_weierstrass_group, groupTheory.group_op_element] >>
  metis_tac[sw_projective_rep_scale, sw_point_to_projective_rep,
            bn254_g2_double_field]
QED


(* Executable quadratic arithmetic transfer: recursively compose the
   existing field refinements, then normalize the resulting ring equality. *)

val bn254_g2_ring_ops = MATCH_MP sw_ring_ops bn254_g2_field;
val bn254_g2_ring_three = prove (``
  ring_of_num (toRing bn254_fp2) 3 = fp2_of_pair bn254_p (3,0)``,
  simp_tac std_ss [bn254_g2_ring_ops] >>
  simp[fp2_of_pair_cases] >>
  let val defs = [bn254_fp2_def,bn254_fp2_poly_def,bn254_p_def]
      val prime = REWRITE_RULE defs bn254_p_prime
      val field = REWRITE_RULE defs bn254_g2_field
  in CONV_TAC(REWRITE_CONV defs THENC
       pairingCurveCertificateLib.FIELD_CONV prime field) end);

fun bn254_g2_transfer_step leaves tm =
  case List.find
    (fn th => let val (_,args) = strip_comb (concl th)
              in length args = 3 andalso aconv (List.nth(args,1)) tm end)
    leaves of
    SOME th => th
  | NONE =>
      let
        val (head,args) = strip_comb tm
        fun is name = is_const head andalso
          #Thy (dest_thy_const head) = "bn254" andalso
          #Name (dest_thy_const head) = name
        fun unary rule = MATCH_MP rule
          (bn254_g2_transfer_step leaves (hd args))
        fun binary rule = MATCH_MP rule
          (CONJ (bn254_g2_transfer_step leaves (hd args))
                (bn254_g2_transfer_step leaves (List.nth(args,1))))
      in
        if is "f2zero" then bn254_f2zero_rep
        else if is "f2one" then bn254_f2one_rep
        else if is "bn254bF2" then bn254_g2_coefficient_rep
        else if is "f2div2" then bn254_f2div2_rep
        else if is "f2add" then binary bn254_f2add_rep
        else if is "f2sub" then binary bn254_f2sub_rep
        else if is "f2mul" then binary bn254_f2mul_rep
        else if is "f2sqr" then unary bn254_f2sqr_rep
        else if is "f2neg" then unary bn254_f2neg_rep
        else if is "f2muls" then
          MATCH_MP bn254_f2muls_rep
            (CONJ (bn254_g2_transfer_step leaves (hd args))
              (EQT_ELIM (EVAL (numSyntax.mk_less
                (List.nth(args,1), ``bn254_p``)))))
        else raise mk_HOL_ERR "bn254G2GroupCorrectness"
          "bn254_g2_transfer_step" "Expected represented quadratic arithmetic"
      end;
fun bn254_g2_arithmetic_tac math_defs ring_three ring_ops =
  ASSUM_LIST (fn assumptions =>
    fn goal as (_,target) =>
      let
        val leaves = List.filter
          (fn th => let val (h,args) = strip_comb (concl th)
                    in is_const h andalso #Name (dest_thy_const h) = "fp2_rep"
                       andalso length args = 3 end)
          assumptions
        val (_,args) = strip_comb target
        val arithmetic = bn254_g2_transfer_step leaves (List.nth(args,1))
        val (_,result_args) = strip_comb (concl arithmetic)
        val equality = mk_eq (List.nth(result_args,2),List.nth(args,2))
      in
        (SUBGOAL_THEN equality
          (fn eqth => ACCEPT_TAC (REWRITE_RULE [eqth] arithmetic)) >>
         simp_tac std_ss (math_defs @ [LET_THM,field_exp_small,
                                      bn254_g2_field]) >>
         rewrite_tac [GSYM ring_three] >>
         rewrite_tac (map GSYM (CONJUNCTS ring_ops)) >>
         RULE_ASSUM_TAC (REWRITE_RULE (map GSYM (CONJUNCTS ring_ops))) >>
         qabbrev_tac `arithmetic_ring = toRing bn254_fp2` >>
         ringLib.RING_TAC) goal
      end);


Theorem bn254_g2_dbl6_polynomial_coordinates:
  !x ax y ay z az.
  fp2_rep bn254_p x ax /\ fp2_rep bn254_p y ay /\
  fp2_rep bn254_p z az ==>
  let q = bn254$dbl6 (x,y,z);
      Q = bn254_g2_double_polynomial (toRing bn254_fp2) bn254_g2_b
        ((Invertibles bn254_fp2.prod).inv (fp2_of_pair bn254_p (2,0)))
        (ax,ay,az)
  in fp2_rep bn254_p (FST q) (FST Q) /\
     fp2_rep bn254_p (FST (SND q)) (FST (SND Q)) /\
     fp2_rep bn254_p (SND (SND q)) (SND (SND Q))
Proof
  rpt gen_tac >> strip_tac >>
  `ax IN bn254_fp2.carrier /\ ay IN bn254_fp2.carrier /\
   az IN bn254_fp2.carrier /\ bn254_g2_b IN bn254_fp2.carrier /\
   (Invertibles bn254_fp2.prod).inv (fp2_of_pair bn254_p (2,0))
     IN bn254_fp2.carrier` by
    metis_tac[fp2_rep_bn254_carrier, bn254_f2div2_rep,
              bn254_g2_coefficient_rep] >>
  simp_tac std_ss [bn254Theory.dbl6_def, LET_THM,
    bn254_g2_double_polynomial_def, bn254_g2_ring_ops] >>
  rpt conj_tac >>
  bn254_g2_arithmetic_tac [] bn254_g2_ring_three bn254_g2_ring_ops
QED

Theorem bn254_g2_double_pair_decode[local]:
  !ab u. fp2_rep bn254_p ab u ==>
    bn254_g2_canonical ab /\ fp2_of_pair bn254_p ab = u
Proof
  rpt gen_tac >> PairCases_on `ab` >>
  simp[fp2_rep_def, bn254_g2_canonical_def]
QED

Theorem bn254_g2_dbl6_polynomial:
  bn254_g2_canonical x /\ bn254_g2_canonical y /\
  bn254_g2_canonical z ==>
  let q = bn254$dbl6 (x,y,z)
  in bn254_g2_canonical (FST q) /\
     bn254_g2_canonical (FST (SND q)) /\
     bn254_g2_canonical (SND (SND q)) /\
     bn254_g2_projective_coordinates q =
       bn254_g2_double_polynomial (toRing bn254_fp2) bn254_g2_b
         ((Invertibles bn254_fp2.prod).inv [2])
         (bn254_g2_projective_coordinates (x,y,z))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`x`, `fp2_of_pair bn254_p x`,
    `y`, `fp2_of_pair bn254_p y`, `z`, `fp2_of_pair bn254_p z`]
    (GEN_ALL bn254_g2_dbl6_polynomial_coordinates)) >>
  asm_simp_tac std_ss [bn254_g2_canonical_rep, LET_THM,
    fp2_of_pair_cases, bn254_g2_projective_coordinates_def] >>
  qabbrev_tac `q = bn254$dbl6 (x,y,z)` >>
  qabbrev_tac `qq = bn254_g2_double_polynomial (toRing bn254_fp2)
    bn254_g2_b ((Invertibles bn254_fp2.prod).inv [2])
    (fp2_of_pair bn254_p x,fp2_of_pair bn254_p y,fp2_of_pair bn254_p z)` >>
  PairCases_on `q` >> PairCases_on `qq` >>
  simp[bn254_g2_projective_coordinates_def] >>
  metis_tac[bn254_g2_double_pair_decode]
QED


Theorem bn254_g2_double_finite_scale:
  sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (ax,ay,az) (ECAffine u v) ==>
  az IN bn254_fp2.carrier /\ az <> bn254_fp2.sum.id /\
  ECAffine u v IN bn254_g2_group.carrier /\
  ax = bn254_fp2.prod.op az u /\ ay = bn254_fp2.prod.op az v
Proof
  rw[sw_projective_rep_affine]
  >- simp[bn254_g2_group_def, sw_group_carrier, sw_on_curve_def] >>
  metis_tac[field_mult_comm, field_mult_linv_assoc, field_nonzero_eq,
            field_inv_element, bn254_g2_double_field]
QED

Theorem bn254_g2_double_polynomial_finite:
  sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    p (ECAffine u v) ==>
  sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (bn254_g2_double_polynomial (toRing bn254_fp2) bn254_g2_b
      ((Invertibles bn254_fp2.prod).inv [2]) p)
    (bn254_g2_group.op (ECAffine u v) (ECAffine u v))
Proof
  PairCases_on `p` >> strip_tac >>
  drule bn254_g2_double_finite_scale >> strip_tac >>
  asm_rewrite_tac[] >>
  metis_tac[bn254_g2_double_polynomial_scaled]
QED

Theorem bn254_g2_dbl6_finite_rep:
  bn254_g2_rep p P /\ P <> ECInfinity ==>
  bn254_g2_rep (bn254$dbl6 p) (bn254_g2_group.op P P)
Proof
  strip_tac >> Cases_on `P` >> fs[] >>
  rename1 `bn254_g2_rep p (ECAffine u v)` >>
  PairCases_on `p` >>
  qabbrev_tac `x = (p0,p1)` >>
  qabbrev_tac `y = (p2,p3)` >>
  qabbrev_tac `z = (p4,p5)` >>
  `bn254_g2_canonical x /\ bn254_g2_canonical y /\
   bn254_g2_canonical z` by
    metis_tac[bn254_g2_rep_canonical] >>
  `z <> bn254$f2zero` by metis_tac[bn254_g2_rep_affine] >>
  `sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (bn254_g2_projective_coordinates (x,y,z)) (ECAffine u v)` by
    fs[bn254_g2_rep_decode] >>
  drule bn254_g2_double_polynomial_finite >> strip_tac >>
  mp_tac (Q.INST [`x` |-> `x`, `y` |-> `y`, `z` |-> `z`]
    bn254_g2_dbl6_polynomial) >>
  asm_simp_tac std_ss [LET_THM] >> strip_tac >>
  qabbrev_tac `q = bn254$dbl6 (x,y,z)` >>
  PairCases_on `q` >> fs[] >>
  metis_tac[bn254_g2_geometric_rep]
QED

(* Polynomial mixed-addition chart. The chord branch requires unequal
   affine abscissae. Same-point dispatch belongs to doubling; opposite
   inputs are handled by the executable zero-denominator sentinel. *)

Overload "+"[local] = ``ring_add (r:'a Ring)``;
Overload "-"[local] = ``\x y. ring_add (r:'a Ring) x (ring_neg r y)``;
Overload "*"[local] = ``ring_mul (r:'a Ring)``;
Overload "**"[local] = ``ring_pow (r:'a Ring)``;

Definition bn254_g2_mixed_polynomial_def:
  bn254_g2_mixed_polynomial (r:'a Ring) (x,y,z) (qx,qy) =
    let t0 = y - qy * z;
        t1 = x - qx * z;
        t2 = t1 ** 2;
        t3 = t2 * t1;
        t4 = t2 * x;
        t5 = t3 - ring_of_num r 2 * t4 + t0 ** 2 * z
    in (t1 * t5, (t4 - t5) * t0 - t3 * y, z * t3)
End

Theorem bn254_g2_mixed_chart:
  !(r:'a Ring) k u v qx qy di.
  k IN ring_carrier r /\ u IN ring_carrier r /\
  v IN ring_carrier r /\ qx IN ring_carrier r /\
  qy IN ring_carrier r /\ di IN ring_carrier r /\
  (qx - u) * di = ring_1 r ==>
  let m = (qy - v) * di;
      xx = m ** 2 - u - qx;
      yy = m * (u - xx) - v;
      d = k ** 4 * (u - qx) ** 3
  in bn254_g2_mixed_polynomial r (k * u,k * v,k) (qx,qy) =
       (d * xx,d * yy,d)
Proof
  simp[bn254_g2_mixed_polynomial_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac >| [
    ringLib.RING_TAC,
    ringLib.RING_TAC,
    ringLib.RING_USING_TAC []
  ]
QED

Overload "+"[local] = ``(r:'a field).sum.op``;
Overload "-"[local] = ``\x y. (r:'a field).sum.op x (r.sum.inv y)``;
Overload "*"[local] = ``(r:'a field).prod.op``;
Overload "**"[local] = ``(r:'a field).prod.exp``;

Theorem bn254_g2_mixed_field_scaled:
  !(r:'a field) a b k u v qx qy.
  ShortWeierstrassCurve r a b /\
  ECAffine u v IN sw_points r a b /\
  ECAffine qx qy IN sw_points r a b /\
  k IN r.carrier /\ k <> r.sum.id /\ u <> qx ==>
  sw_projective_rep r a b
    (bn254_g2_mixed_polynomial (toRing r) (k * u,k * v,k) (qx,qy))
    (sw_add r a b (ECAffine u v) (ECAffine qx qy))
Proof
  rpt gen_tac >> strip_tac >>
  `Field r /\ u IN r.carrier /\ v IN r.carrier /\
   qx IN r.carrier /\ qy IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_points_member,
              sw_on_curve_def] >>
  `qx - u IN r.carrier /\ qx - u <> r.sum.id /\
   u - qx IN r.carrier /\ u - qx <> r.sum.id` by
    (rpt conj_tac >|
      [metis_tac[field_add_element, field_neg_element],
       metis_tac[field_add_eq_zero, field_neg_eq, field_neg_element],
       metis_tac[field_add_element, field_neg_element],
       metis_tac[field_add_eq_zero, field_neg_eq, field_neg_element]]) >>
  `r.prod.inv (qx - u) IN r.carrier /\
   (qx - u) * r.prod.inv (qx - u) = r.prod.id` by
    metis_tac[sw_field_prod_inv] >>
  qabbrev_tac `d = k ** 4 * (u - qx) ** 3` >>
  `d IN r.carrier /\ d <> r.sum.id` by
    (asm_simp_tac std_ss
       [Abbr `d`, field_mult_element, field_exp_element,
        field_mult_eq_zero, field_exp_eq_zero]) >>
  `bn254_g2_mixed_polynomial (toRing r) (k * u,k * v,k) (qx,qy) =
   sw_projective_scale r d
     (sw_point_to_projective r
       (sw_add r a b (ECAffine u v) (ECAffine qx qy)))` by
    (mp_tac (Q.SPECL [`toRing r`, `k`, `u`, `v`, `qx`, `qy`,
       `r.prod.inv (qx - u)`] bn254_g2_mixed_chart) >>
     asm_simp_tac std_ss
       [sw_ring_ops, LET_THM, Abbr `d`, sw_add_def, sw_slope_def,
        sw_add_x_def, sw_add_y_def, sw_projective_scale_def,
        sw_point_to_projective_def, field_mult_rone,
        field_exp_element, field_mult_element]) >>
  `sw_add r a b (ECAffine u v) (ECAffine qx qy) IN sw_points r a b` by
    metis_tac[sw_points_member, sw_add_on_curve] >>
  metis_tac[sw_point_to_projective_rep, sw_projective_rep_scale]
QED

Theorem bn254_g2_mixed_field_rep:
  !(r:'a field) a b p u v qx qy.
  ShortWeierstrassCurve r a b /\
  sw_projective_rep r a b p (ECAffine u v) /\
  ECAffine qx qy IN sw_points r a b /\ u <> qx ==>
  sw_projective_rep r a b
    (bn254_g2_mixed_polynomial (toRing r) p (qx,qy))
    (sw_add r a b (ECAffine u v) (ECAffine qx qy))
Proof
  rpt gen_tac >> strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  `ECAffine u v IN sw_points r a b` by
    metis_tac[sw_projective_rep_member] >>
  `sw_projective_equiv r (sw_point_to_projective r (ECAffine u v)) p` by
    metis_tac[sw_projective_point_roundtrip, sw_projective_equiv_sym] >>
  `?k. k IN r.carrier /\ k <> r.sum.id /\
       p = sw_projective_scale r k
         (sw_point_to_projective r (ECAffine u v))` by
    metis_tac[sw_projective_equiv_def] >>
  fs[sw_point_to_projective_def, sw_projective_scale_def,
     field_mult_rone] >>
  metis_tac[bn254_g2_mixed_field_scaled, sw_points_member, sw_on_curve_def]
QED

Theorem bn254_g2_mixed_scaled:
  ECAffine u v IN bn254_g2_group.carrier /\
  ECAffine qx qy IN bn254_g2_group.carrier /\
  k IN bn254_fp2.carrier /\ k <> bn254_fp2.sum.id /\ u <> qx ==>
  sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (bn254_g2_mixed_polynomial (toRing bn254_fp2)
      (bn254_fp2.prod.op k u,bn254_fp2.prod.op k v,k) (qx,qy))
    (bn254_g2_group.op (ECAffine u v) (ECAffine qx qy))
Proof
  simp_tac std_ss [bn254_g2_group_def, sw_group_carrier, sw_group_op] >>
  metis_tac[bn254_g2_mixed_field_scaled, bn254_g2_curve]
QED

Theorem bn254_g2_mixed_rep:
  sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b p (ECAffine u v) /\
  ECAffine qx qy IN bn254_g2_group.carrier /\ u <> qx ==>
  sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (bn254_g2_mixed_polynomial (toRing bn254_fp2) p (qx,qy))
    (bn254_g2_group.op (ECAffine u v) (ECAffine qx qy))
Proof
  simp_tac std_ss [bn254_g2_group_def, sw_group_carrier, sw_group_op] >>
  metis_tac[bn254_g2_mixed_field_rep, bn254_g2_curve]
QED

(* Mixed-addition refinement: transfer executable coordinates to the
   existing projective model, then prove chord/equal/vertical dispatch. *)

Definition bn254_g2_coords_rep_def:
  bn254_g2_coords_rep (x,y,z) (X,Y,Z) <=>
    fp2_rep bn254_p x X /\ fp2_rep bn254_p y Y /\
    fp2_rep bn254_p z Z
End

val bn254_g2_mixed_ring_ops = MATCH_MP sw_ring_ops bn254_g2_field;
val bn254_g2_mixed_executable_two =
  EVAL ``bn254$f2add bn254$f2one bn254$f2one``;

Theorem bn254_g2_mixed_ring_two:
  ring_of_num (toRing bn254_fp2) 2 = fp2_of_pair bn254_p (2,0)
Proof
  mp_tac (MATCH_MP bn254_f2add_rep
    (CONJ bn254_f2one_rep bn254_f2one_rep)) >>
  rewrite_tac[bn254_g2_mixed_executable_two] >>
  simp[fp2_rep_def, sw_ring_ops, bn254_g2_field, field_num_2]
QED

Theorem bn254_g2_add6_polynomial:
  fp2_rep bn254_p x xx /\ fp2_rep bn254_p y yy /\
  fp2_rep bn254_p z zz /\ fp2_rep bn254_p qx ax /\
  fp2_rep bn254_p qy ay /\
  ~(bn254$f2sub y (bn254$f2mul qy z) = bn254$f2zero /\
    bn254$f2sub x (bn254$f2mul qx z) = bn254$f2zero) ==>
  bn254_g2_coords_rep (bn254$add6 (x,y,z) (qx,qy))
    (bn254_g2_mixed_polynomial (toRing bn254_fp2) (xx,yy,zz) (ax,ay))
Proof
  strip_tac >>
  `xx IN bn254_fp2.carrier /\ yy IN bn254_fp2.carrier /\
   zz IN bn254_fp2.carrier /\ ax IN bn254_fp2.carrier /\
   ay IN bn254_fp2.carrier` by metis_tac[fp2_rep_bn254_carrier] >>
  asm_simp_tac std_ss
    [bn254Theory.add6_def, LET_THM, bn254_g2_mixed_polynomial_def,
     bn254_g2_coords_rep_def] >>
  rpt conj_tac >>
  bn254_g2_arithmetic_tac [sw_ring_ops]
    bn254_g2_mixed_ring_two bn254_g2_mixed_ring_ops
QED

Theorem bn254_g2_coords_rep_canonical:
  bn254_g2_coords_rep (x,y,z) q ==>
  bn254_g2_canonical x /\ bn254_g2_canonical y /\
  bn254_g2_canonical z
Proof
  PairCases_on `q` >> PairCases_on `x` >>
  PairCases_on `y` >> PairCases_on `z` >>
  simp[bn254_g2_coords_rep_def, fp2_rep_def, bn254_g2_canonical_def]
QED

Theorem bn254_g2_coords_rep_decode:
  bn254_g2_coords_rep p q ==>
  bn254_g2_projective_coordinates p = q
Proof
  PairCases_on `p` >> PairCases_on `q` >>
  simp[bn254_g2_coords_rep_def, fp2_rep_def,
       bn254_g2_projective_coordinates_def]
QED

Theorem bn254_g2_coords_geometric_rep:
  bn254_g2_coords_rep p q /\
  sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b q P ==>
  bn254_g2_rep p P
Proof
  PairCases_on `p` >> strip_tac >>
  irule bn254_g2_geometric_rep >>
  metis_tac[bn254_g2_coords_rep_canonical, bn254_g2_coords_rep_decode]
QED

Theorem bn254_g2_mixed_cross_neq:
  !(r:'a field) a b x y z u v ax.
  Field r /\ sw_projective_rep r a b (x,y,z) (ECAffine u v) /\
  ax IN r.carrier /\ u <> ax ==>
  x <> r.prod.op ax z
Proof
  rpt gen_tac >> strip_tac >> fs[sw_projective_rep_affine] >>
  metis_tac[field_mult_rinv_eqn, field_nonzero_eq, sw_field_prod_inv_eq]
QED

Theorem bn254_g2_add6_chord_guard:
  fp2_rep bn254_p x xx /\ fp2_rep bn254_p z zz /\
  fp2_rep bn254_p qx ax /\
  sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
    (xx,yy,zz) (ECAffine u v) /\ u <> ax ==>
  bn254$f2sub x (bn254$f2mul qx z) <> bn254$f2zero
Proof
  strip_tac >>
  `xx IN bn254_fp2.carrier /\ zz IN bn254_fp2.carrier /\
   ax IN bn254_fp2.carrier /\
   bn254_fp2.prod.op ax zz IN bn254_fp2.carrier` by
    metis_tac[fp2_rep_bn254_carrier, field_mult_element, bn254_g2_field] >>
  `xx <> bn254_fp2.prod.op ax zz` by
    metis_tac[bn254_g2_mixed_cross_neq, bn254_g2_field] >>
  `fp2_rep bn254_p (bn254$f2sub x (bn254$f2mul qx z))
     (bn254_fp2.sum.op xx
       (bn254_fp2.sum.inv (bn254_fp2.prod.op ax zz)))` by
    metis_tac[bn254_f2sub_rep, bn254_f2mul_rep] >>
  strip_tac >>
  `bn254_fp2.sum.op xx
     (bn254_fp2.sum.inv (bn254_fp2.prod.op ax zz)) =
   bn254_fp2.sum.id` by
    metis_tac[fp2_rep_unique, bn254_f2zero_rep] >>
  metis_tac[field_add_eq_zero, field_neg_neg, field_neg_element,
            bn254_g2_field]
QED

Theorem bn254_g2_add6_unequal_explicit:
  bn254_g2_rep (x,y,z) (ECAffine u v) /\
  fp2_rep bn254_p qx ax /\ fp2_rep bn254_p qy ay /\
  ECAffine ax ay IN bn254_g2_group.carrier /\ u <> ax ==>
  bn254_g2_rep (bn254$add6 (x,y,z) (qx,qy))
    (bn254_g2_group.op (ECAffine u v) (ECAffine ax ay))
Proof
  strip_tac >>
  `bn254_g2_canonical x /\ bn254_g2_canonical y /\
   bn254_g2_canonical z /\ z <> bn254$f2zero` by
    metis_tac[bn254_g2_rep_affine] >>
  `fp2_rep bn254_p x (fp2_of_pair bn254_p x) /\
   fp2_rep bn254_p y (fp2_of_pair bn254_p y) /\
   fp2_rep bn254_p z (fp2_of_pair bn254_p z)` by
    metis_tac[bn254_g2_canonical_rep] >>
  `sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
     (fp2_of_pair bn254_p x,fp2_of_pair bn254_p y,
      fp2_of_pair bn254_p z) (ECAffine u v)` by
    fs[bn254_g2_rep_decode, bn254_g2_projective_coordinates_def] >>
  `bn254$f2sub x (bn254$f2mul qx z) <> bn254$f2zero` by
    metis_tac[bn254_g2_add6_chord_guard] >>
  `bn254_g2_coords_rep (bn254$add6 (x,y,z) (qx,qy))
     (bn254_g2_mixed_polynomial (toRing bn254_fp2)
       (fp2_of_pair bn254_p x,fp2_of_pair bn254_p y,
        fp2_of_pair bn254_p z) (ax,ay))` by
    metis_tac[bn254_g2_add6_polynomial] >>
  metis_tac[bn254_g2_mixed_rep, bn254_g2_coords_geometric_rep]
QED

Theorem bn254_g2_add6_unequal:
  bn254_g2_rep (x,y,z) (ECAffine u v) /\
  bn254_g2_mixed_rep (qx,qy) (ECAffine ax ay) /\ u <> ax ==>
  bn254_g2_rep (bn254$add6 (x,y,z) (qx,qy))
    (bn254_g2_group.op (ECAffine u v) (ECAffine ax ay))
Proof
  simp_tac std_ss [bn254_g2_mixed_rep_def, sw_point_11] >>
  metis_tac[bn254_g2_add6_unequal_explicit]
QED

Theorem bn254_g2_add6_unequal_canonical:
  bn254_g2_rep (x,y,z) (ECAffine u v) /\
  bn254_g2_mixed_rep (qx,qy) (ECAffine ax ay) /\ u <> ax ==>
  bn254_g2_canonical (FST (bn254$add6 (x,y,z) (qx,qy))) /\
  bn254_g2_canonical (FST (SND (bn254$add6 (x,y,z) (qx,qy)))) /\
  bn254_g2_canonical (SND (SND (bn254$add6 (x,y,z) (qx,qy))))
Proof
  strip_tac >>
  `bn254_g2_rep (bn254$add6 (x,y,z) (qx,qy))
     (bn254_g2_group.op (ECAffine u v) (ECAffine ax ay))` by
    metis_tac[bn254_g2_add6_unequal] >>
  qabbrev_tac `out = bn254$add6 (x,y,z) (qx,qy)` >>
  PairCases_on `out` >> fs[] >>
  metis_tac[bn254_g2_rep_canonical]
QED

Theorem bn254_g2_mixed_cross_iff:
  !(r:'a field) a b x y z u v ax ay.
  Field r /\ sw_projective_rep r a b (x,y,z) (ECAffine u v) /\
  ax IN r.carrier /\ ay IN r.carrier ==>
  (x = r.prod.op ax z <=> u = ax) /\
  (y = r.prod.op ay z <=> v = ay)
Proof
  rpt gen_tac >> strip_tac >> fs[sw_projective_rep_affine] >>
  metis_tac[field_mult_rinv_eqn, field_nonzero_eq, sw_field_prod_inv_eq]
QED

Theorem bn254_g2_field_sub_zero:
  x IN bn254_fp2.carrier /\ y IN bn254_fp2.carrier ==>
  (bn254_fp2.sum.op x (bn254_fp2.sum.inv y) = bn254_fp2.sum.id <=> x = y)
Proof
  metis_tac[field_add_eq_zero, field_neg_neg, field_neg_element,
            bn254_g2_field]
QED

Theorem bn254_g2_add6_guard_iff:
  bn254_g2_rep (x,y,z) (ECAffine u v) /\
  fp2_rep bn254_p qx ax /\ fp2_rep bn254_p qy ay ==>
  (bn254$f2sub x (bn254$f2mul qx z) = bn254$f2zero <=> u = ax) /\
  (bn254$f2sub y (bn254$f2mul qy z) = bn254$f2zero <=> v = ay)
Proof
  strip_tac >>
  `bn254_g2_canonical x /\ bn254_g2_canonical y /\
   bn254_g2_canonical z /\ z <> bn254$f2zero` by
    metis_tac[bn254_g2_rep_affine] >>
  `fp2_rep bn254_p x (fp2_of_pair bn254_p x) /\
   fp2_rep bn254_p y (fp2_of_pair bn254_p y) /\
   fp2_rep bn254_p z (fp2_of_pair bn254_p z)` by
    metis_tac[bn254_g2_canonical_rep] >>
  `sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
     (fp2_of_pair bn254_p x,fp2_of_pair bn254_p y,
      fp2_of_pair bn254_p z) (ECAffine u v)` by
    fs[bn254_g2_rep_decode, bn254_g2_projective_coordinates_def] >>
  `ax IN bn254_fp2.carrier /\ ay IN bn254_fp2.carrier /\
   fp2_of_pair bn254_p x IN bn254_fp2.carrier /\
   fp2_of_pair bn254_p y IN bn254_fp2.carrier /\
   bn254_fp2.prod.op ax (fp2_of_pair bn254_p z) IN bn254_fp2.carrier /\
   bn254_fp2.prod.op ay (fp2_of_pair bn254_p z) IN bn254_fp2.carrier` by
    metis_tac[fp2_rep_bn254_carrier, field_mult_element, bn254_g2_field] >>
  `fp2_rep bn254_p (bn254$f2sub x (bn254$f2mul qx z))
     (bn254_fp2.sum.op (fp2_of_pair bn254_p x)
       (bn254_fp2.sum.inv (bn254_fp2.prod.op ax (fp2_of_pair bn254_p z)))) /\
   fp2_rep bn254_p (bn254$f2sub y (bn254$f2mul qy z))
     (bn254_fp2.sum.op (fp2_of_pair bn254_p y)
       (bn254_fp2.sum.inv (bn254_fp2.prod.op ay (fp2_of_pair bn254_p z))))` by
    metis_tac[bn254_f2sub_rep, bn254_f2mul_rep] >>
  mp_tac (Q.SPECL [`bn254_fp2`, `bn254_g2_a`, `bn254_g2_b`,
    `fp2_of_pair bn254_p x`, `fp2_of_pair bn254_p y`,
    `fp2_of_pair bn254_p z`, `u`, `v`, `ax`, `ay`]
    (INST_TYPE [alpha |-> ``:num list``] bn254_g2_mixed_cross_iff)) >>
  asm_simp_tac std_ss [bn254_g2_field] >>
  metis_tac[bn254_g2_fp2_equality, bn254_f2zero_rep,
            bn254_g2_field_sub_zero]
QED

Theorem bn254_g2_add6_equal_dispatch:
  bn254_g2_rep (x,y,z) (ECAffine u v) /\
  bn254_g2_mixed_rep (qx,qy) (ECAffine u v) ==>
  bn254$f2sub x (bn254$f2mul qx z) = bn254$f2zero /\
  bn254$f2sub y (bn254$f2mul qy z) = bn254$f2zero /\
  bn254$add6 (x,y,z) (qx,qy) = bn254$dbl6 (x,y,z)
Proof
  simp_tac std_ss [bn254_g2_mixed_rep_def, sw_point_11] >>
  strip_tac >>
  `bn254$f2sub x (bn254$f2mul qx z) = bn254$f2zero /\
   bn254$f2sub y (bn254$f2mul qy z) = bn254$f2zero` by
    metis_tac[bn254_g2_add6_guard_iff] >>
  asm_simp_tac std_ss [bn254Theory.add6_def, LET_THM]
QED

Theorem bn254_g2_mixed_zero_denominator:
  !(r:'a Ring) x y z qx qy.
  x IN ring_carrier r /\ y IN ring_carrier r /\
  z IN ring_carrier r /\ qx IN ring_carrier r /\
  qy IN ring_carrier r /\ x = ring_mul r qx z ==>
  FST (bn254_g2_mixed_polynomial r (x,y,z) (qx,qy)) = ring_0 r /\
  SND (SND (bn254_g2_mixed_polynomial r (x,y,z) (qx,qy))) = ring_0 r
Proof
  simp[bn254_g2_mixed_polynomial_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> conj_tac >> ringLib.RING_TAC
QED

val bn254_g2_mixed_zero_denominator_field =
  SIMP_RULE std_ss [sw_ring_ops, bn254_g2_field]
    (Q.SPEC `toRing bn254_fp2`
      (INST_TYPE [alpha |-> ``:num list``] bn254_g2_mixed_zero_denominator));

Theorem bn254_g2_coords_rep_canonical_projections:
  bn254_g2_coords_rep p q ==>
  bn254_g2_canonical (FST p) /\
  bn254_g2_canonical (FST (SND p)) /\
  bn254_g2_canonical (SND (SND p))
Proof
  PairCases_on `p` >> simp[] >>
  metis_tac[bn254_g2_coords_rep_canonical]
QED

Theorem bn254_g2_coords_rep_zero_last:
  bn254_g2_coords_rep p q /\
  SND (SND q) = bn254_fp2.sum.id ==>
  SND (SND p) = bn254$f2zero
Proof
  PairCases_on `p` >> PairCases_on `q` >>
  simp[bn254_g2_coords_rep_def] >>
  metis_tac[fp2_rep_pair_unique, bn254_f2zero_rep]
QED

Theorem bn254_g2_add6_vertical_explicit:
  bn254_g2_rep (x,y,z) (ECAffine u v) /\
  fp2_rep bn254_p qx u /\ fp2_rep bn254_p qy ay /\ v <> ay ==>
  bn254$f2sub x (bn254$f2mul qx z) = bn254$f2zero /\
  bn254$f2sub y (bn254$f2mul qy z) <> bn254$f2zero /\
  SND (SND (bn254$add6 (x,y,z) (qx,qy))) = bn254$f2zero /\
  bn254_g2_canonical (FST (bn254$add6 (x,y,z) (qx,qy))) /\
  bn254_g2_canonical (FST (SND (bn254$add6 (x,y,z) (qx,qy)))) /\
  bn254_g2_canonical (SND (SND (bn254$add6 (x,y,z) (qx,qy)))) /\
  bn254_g2_rep (bn254$add6 (x,y,z) (qx,qy)) ECInfinity
Proof
  strip_tac >>
  `bn254$f2sub x (bn254$f2mul qx z) = bn254$f2zero /\
   bn254$f2sub y (bn254$f2mul qy z) <> bn254$f2zero` by
    metis_tac[bn254_g2_add6_guard_iff] >>
  `bn254_g2_canonical x /\ bn254_g2_canonical y /\
   bn254_g2_canonical z /\ z <> bn254$f2zero` by
    metis_tac[bn254_g2_rep_affine] >>
  `fp2_rep bn254_p x (fp2_of_pair bn254_p x) /\
   fp2_rep bn254_p y (fp2_of_pair bn254_p y) /\
   fp2_rep bn254_p z (fp2_of_pair bn254_p z)` by
    metis_tac[bn254_g2_canonical_rep] >>
  `sw_projective_rep bn254_fp2 bn254_g2_a bn254_g2_b
     (fp2_of_pair bn254_p x,fp2_of_pair bn254_p y,
      fp2_of_pair bn254_p z) (ECAffine u v)` by
    fs[bn254_g2_rep_decode, bn254_g2_projective_coordinates_def] >>
  `u IN bn254_fp2.carrier /\ ay IN bn254_fp2.carrier /\
   fp2_of_pair bn254_p x IN bn254_fp2.carrier /\
   fp2_of_pair bn254_p y IN bn254_fp2.carrier /\
   fp2_of_pair bn254_p z IN bn254_fp2.carrier` by
    metis_tac[fp2_rep_bn254_carrier] >>
  `fp2_of_pair bn254_p x =
   bn254_fp2.prod.op u (fp2_of_pair bn254_p z)` by
    metis_tac[bn254_g2_mixed_cross_iff, bn254_g2_field] >>
  `bn254_g2_coords_rep (bn254$add6 (x,y,z) (qx,qy))
     (bn254_g2_mixed_polynomial (toRing bn254_fp2)
       (fp2_of_pair bn254_p x,fp2_of_pair bn254_p y,
        fp2_of_pair bn254_p z) (u,ay))` by
    metis_tac[bn254_g2_add6_polynomial] >>
  `SND (SND (bn254$add6 (x,y,z) (qx,qy))) = bn254$f2zero` by
    metis_tac[bn254_g2_coords_rep_zero_last,
              bn254_g2_mixed_zero_denominator_field] >>
  `bn254_g2_canonical (FST (bn254$add6 (x,y,z) (qx,qy))) /\
   bn254_g2_canonical (FST (SND (bn254$add6 (x,y,z) (qx,qy)))) /\
   bn254_g2_canonical (SND (SND (bn254$add6 (x,y,z) (qx,qy))))` by
    metis_tac[bn254_g2_coords_rep_canonical_projections] >>
  asm_rewrite_tac[] >>
  qabbrev_tac `out = bn254$add6 (x,y,z) (qx,qy)` >>
  PairCases_on `out` >> fs[bn254_g2_rep_infinity]
QED

Theorem bn254_g2_add6_vertical:
  bn254_g2_rep (x,y,z) (ECAffine u v) /\
  bn254_g2_mixed_rep (qx,qy) (ECAffine u ay) /\ v <> ay ==>
  bn254$f2sub x (bn254$f2mul qx z) = bn254$f2zero /\
  bn254$f2sub y (bn254$f2mul qy z) <> bn254$f2zero /\
  SND (SND (bn254$add6 (x,y,z) (qx,qy))) = bn254$f2zero /\
  bn254_g2_rep (bn254$add6 (x,y,z) (qx,qy))
    (bn254_g2_group.op (ECAffine u v) (ECAffine u ay))
Proof
  simp_tac std_ss [bn254_g2_mixed_rep_def, sw_point_11] >>
  strip_tac >>
  `ECAffine u v IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_rep_member] >>
  `bn254_g2_group.op (ECAffine u v) (ECAffine u ay) = ECInfinity` by
    (simp_tac std_ss [bn254_g2_group_def, sw_group_op] >>
     irule sw_add_same_x_distinct >>
     asm_simp_tac std_ss [bn254_g2_curve] >>
     metis_tac[bn254_g2_group_def, sw_group_carrier, sw_points_member]) >>
  metis_tac[bn254_g2_add6_vertical_explicit]
QED

(* Complete operations and scalar execution: combine finite charts with
   sentinel handling before establishing the generalized loop invariant. *)

Theorem bn254_g2_zero_accumulator:
bn254_g2_infinity_accumulator bn254$zeroF2
Proof
  simp[bn254_g2_infinity_accumulator_def,bn254Theory.zeroF2_def]
QED

Theorem bn254_g2_zero_affine:
bn254$toAffineF2 bn254$zeroF2 = (bn254$f2zero,bn254$f2zero)
Proof
  metis_tac[bn254_g2_zero_accumulator,bn254_g2_infinity_accumulator_affine]
QED

Theorem bn254_g2_mul_infinity:
bn254_g2_rep p ECInfinity ==>
  bn254$toAffineF2 (bn254$mulF2 p n) = (bn254$f2zero,bn254$f2zero)
Proof
  strip_tac >>
  `bn254_g2_infinity_base p` by
    (PairCases_on `p` >> fs[bn254_g2_infinity_base_def,bn254_g2_rep_infinity]) >>
  `!k. bn254_g2_infinity_accumulator (bn254$mulF2_loop bn254$zeroF2 p k)` by
    metis_tac[bn254_g2_infinity_loop,bn254_g2_zero_accumulator] >>
  rw[bn254Theory.mulF2_def,LET_THM] >>
  metis_tac[bn254_g2_zero_affine,bn254_g2_infinity_accumulator_affine]
QED

Theorem bn254_g2_mul_affine_infinity:
bn254$mulAffineF2 (bn254$f2zero,bn254$f2zero) n =
  (bn254$f2zero,bn254$f2zero)
Proof
  simp[bn254Theory.mulAffineF2_def,bn254Theory.fromAffineF2_def] >>
  metis_tac[bn254_g2_mul_infinity,bn254_g2_zero_rep]
QED

Theorem bn254_g2_affine_lift:
bn254_g2_rep p P /\ P <> ECInfinity ==>
  bn254_g2_rep (FST (bn254$toAffineF2 p),SND (bn254$toAffineF2 p),bn254$f2one) P
Proof
  strip_tac >>
  `bn254$validAffineF2 (bn254$toAffineF2 p) /\
   bn254_g2_wire_point (bn254$toAffineF2 p)=P` by
    metis_tac[bn254_g2_to_affine_rep] >>
  `bn254$toAffineF2 p <> (bn254$f2zero,bn254$f2zero)` by
    metis_tac[bn254_g2_wire_infinity] >>
  `bn254_g2_rep (bn254$fromAffineF2 (bn254$toAffineF2 p)) P` by
    metis_tac[bn254_g2_from_affine_rep,pairTheory.PAIR] >>
  `bn254$fromAffineF2 (bn254$toAffineF2 p) =
   (FST (bn254$toAffineF2 p),SND (bn254$toAffineF2 p),bn254$f2one)` by
    (Cases_on `bn254$toAffineF2 p` >> rw[bn254Theory.fromAffineF2_def] >> fs[]) >>
  metis_tac[]
QED

Theorem bn254_g2_zero_denominator_rep:
bn254_g2_canonical (FST p) /\ bn254_g2_canonical (FST (SND p)) /\
  SND (SND p)=bn254$f2zero ==> bn254_g2_rep p ECInfinity
Proof
  PairCases_on `p` >> rw[bn254_g2_rep_infinity]
QED

Theorem bn254_g2_dbl6_rep:
bn254_g2_rep p P ==>
  bn254_g2_rep (bn254$dbl6 p) (bn254_g2_group.op P P)
Proof
  strip_tac >> Cases_on `P`
  >- (PairCases_on `p` >> fs[bn254_g2_rep_infinity] >>
      simp_tac std_ss [bn254_g2_group_def,sw_group_op,sw_add_def] >>
      metis_tac[bn254_g2_zero_denominator_rep,bn254_g2_double_canonical,
                bn254_g2_double_zero_denominator]) >>
  metis_tac[bn254_g2_dbl6_finite_rep,sw_point_distinct]
QED

Theorem bn254_g2_add6_rep:
bn254_g2_rep (x,y,z) P /\ P<>ECInfinity /\
  bn254_g2_mixed_rep (qx,qy) Q ==>
  bn254_g2_rep (bn254$add6 (x,y,z) (qx,qy)) (bn254_g2_group.op P Q)
Proof
  strip_tac >> Cases_on `P` >- fs[] >>
  Cases_on `Q` >- metis_tac[bn254_g2_mixed_noninfinity] >>
  rename1 `bn254_g2_rep (x,y,z) (ECAffine u v)` >>
  rename1 `bn254_g2_mixed_rep (qx,qy) (ECAffine ax ay)` >>
  Cases_on `u=ax`
  >- (Cases_on `v=ay` >> fs[] >>
      metis_tac[bn254_g2_add6_equal_dispatch,bn254_g2_dbl6_rep,
                bn254_g2_add6_vertical]) >>
  metis_tac[bn254_g2_add6_unequal]
QED

Theorem bn254_g2_unit_mixed:
bn254_g2_rep (x,y,bn254$f2one) P /\ P<>ECInfinity ==>
  bn254_g2_mixed_rep (x,y) P
Proof
  Cases_on `P` >- simp[] >>
  rename1 `bn254_g2_rep (x,y,bn254$f2one) (ECAffine u v)` >> strip_tac >>
  `fp2_rep bn254_p x u /\ fp2_rep bn254_p y v` by
    (mp_tac (Q.INST [`x` |-> `x`,`y` |-> `y`,`z` |-> `bn254$f2one`,
                     `u` |-> `u`,`v` |-> `v`] bn254_g2_to_affine_reps) >>
     asm_simp_tac std_ss [bn254Theory.toAffineF2_def]) >>
  simp_tac std_ss [bn254_g2_mixed_rep_def] >>
  metis_tac[bn254_g2_rep_member]
QED

Theorem bn254_g2_to_affine_mixed:
bn254_g2_rep p P /\ P<>ECInfinity ==>
  bn254_g2_mixed_rep (bn254$toAffineF2 p) P
Proof
  metis_tac[bn254_g2_affine_lift,bn254_g2_unit_mixed,pairTheory.PAIR]
QED

(* Binary scalar algebra, kept independent of coordinate execution. *)

Theorem bn254_g2_binary_scalar[local]:
  (n:num) = (if ODD n then 1 else 0) + 2 * (n DIV 2)
Proof
  `n = n DIV 2 * 2 + n MOD 2` by
    metis_tac[DIVISION, DECIDE ``(0:num) < 2``] >>
  Cases_on `ODD n` >> fs[MOD_2, EVEN_ODD]
QED

Theorem bn254_g2_binary_exp[local]:
  P IN bn254_g2_group.carrier ==>
  bn254_g2_group.exp P n =
    if ODD n then
      bn254_g2_group.op P
        (bn254_g2_group.exp (bn254_g2_group.op P P) (n DIV 2))
    else bn254_g2_group.exp (bn254_g2_group.op P P) (n DIV 2)
Proof
  strip_tac >>
  `bn254_g2_group.exp (bn254_g2_group.op P P) (n DIV 2) =
   bn254_g2_group.exp P (2 * (n DIV 2))` by
    metis_tac[bn254_g2_group_is_group, bn254_g2_exp_two, group_exp_mult] >>
  mp_tac bn254_g2_binary_scalar >>
  Cases_on `ODD n` >> asm_simp_tac std_ss [] >> strip_tac >>
  metis_tac[bn254_g2_group_is_group, group_exp_add, group_exp_1]
QED

Theorem bn254_g2_accumulator_step[local]:
  A IN bn254_g2_group.carrier /\ P IN bn254_g2_group.carrier ==>
  bn254_g2_group.op
    (if ODD n then bn254_g2_group.op A P else A)
    (bn254_g2_group.exp (bn254_g2_group.op P P) (n DIV 2)) =
  bn254_g2_group.op A (bn254_g2_group.exp P n)
Proof
  strip_tac >>
  `bn254_g2_group.op P P IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_group_is_group, group_op_element] >>
  `bn254_g2_group.exp (bn254_g2_group.op P P) (n DIV 2)
     IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_group_is_group, group_exp_element] >>
  mp_tac bn254_g2_binary_exp >> asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >>
  Cases_on `ODD n` >> fs[] >>
  metis_tac[bn254_g2_group_is_group, group_assoc]
QED

(* The accumulator ranges over the full twist group. The non-infinite
   doubled base remains non-infinite by the true full-group no-two-torsion
   theorem. Public infinity inputs use the separate execution invariant. *)
Theorem bn254_g2_accumulator_rep:
bn254_g2_rep a A /\ bn254_g2_rep p P /\ P<>ECInfinity ==>
  bn254_g2_rep
    (let q = bn254$toAffineF2 p in
     if ODD n then
       if SND (SND a)=bn254$f2zero then (FST q,SND q,bn254$f2one)
       else bn254$add6 a q
     else a)
    (if ODD n then bn254_g2_group.op A P else A)
Proof
  strip_tac >>
  `A IN bn254_g2_group.carrier /\ P IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_rep_member] >>
  simp_tac std_ss [LET_THM] >>
  Cases_on `ODD n` >> asm_simp_tac std_ss [] >>
  Cases_on `SND (SND a)=bn254$f2zero` >> asm_simp_tac std_ss []
  >- (`A=ECInfinity` by (PairCases_on `a` >> fs[bn254_g2_rep_decode]) >>
      `bn254_g2_group.op A P=P` by
        metis_tac[bn254_g2_group_identity,bn254_g2_group_is_group,group_lid] >>
      metis_tac[bn254_g2_affine_lift]) >>
  `A<>ECInfinity` by
    (strip_tac >> PairCases_on `a` >> fs[bn254_g2_rep_infinity]) >>
  `bn254_g2_mixed_rep (bn254$toAffineF2 p) P` by
    metis_tac[bn254_g2_to_affine_mixed] >>
  PairCases_on `a` >> Cases_on `bn254$toAffineF2 p` >>
  fs[] >> metis_tac[bn254_g2_add6_rep]
QED

Theorem bn254_g2_mulF2_loop_rep:
!n a p A P. bn254_g2_rep a A /\ bn254_g2_rep p P /\ P<>ECInfinity ==>
  bn254_g2_rep (bn254$mulF2_loop a p n)
    (bn254_g2_group.op A (bn254_g2_group.exp P n))
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  `A IN bn254_g2_group.carrier /\ P IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_rep_member] >>
  Cases_on `n=0`
  >- asm_simp_tac std_ss [Once bn254Theory.mulF2_loop_def,group_exp_0,
       GSYM bn254_g2_group_identity,bn254_g2_group_is_group,group_rid] >>
  `n DIV 2 < n` by (simp[DIV_LT_X] >> decide_tac) >>
  `bn254_g2_rep
    (let q = bn254$toAffineF2 p in
     if ODD n then
       if SND (SND a)=bn254$f2zero then (FST q,SND q,bn254$f2one)
       else bn254$add6 a q
     else a)
    (if ODD n then bn254_g2_group.op A P else A)` by
    metis_tac[bn254_g2_accumulator_rep] >>
  `bn254_g2_rep (bn254$dbl6 p) (bn254_g2_group.op P P)` by
    metis_tac[bn254_g2_dbl6_rep] >>
  `bn254_g2_group.op P P<>ECInfinity` by
    metis_tac[bn254_g2_double_noninfinity] >>
  RULE_ASSUM_TAC (SIMP_RULE std_ss [LET_THM]) >>
  once_rewrite_tac[bn254Theory.mulF2_loop_def] >>
  asm_simp_tac std_ss [LET_THM] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `n DIV 2` mp_tac) >>
  asm_rewrite_tac[] >>
  disch_then (qspecl_then
    [`let q=bn254$toAffineF2 p in
       if ODD n then
         if SND (SND a)=bn254$f2zero then (FST q,SND q,bn254$f2one)
         else bn254$add6 a q
       else a`, `bn254$dbl6 p`,
     `if ODD n then bn254_g2_group.op A P else A`,
     `bn254_g2_group.op P P`] mp_tac) >>
  asm_simp_tac std_ss [LET_THM] >>
  metis_tac[bn254_g2_accumulator_step]
QED

Theorem bn254_g2_mulF2_loop_zero_rep:
bn254_g2_rep p P /\ P<>ECInfinity ==>
  bn254_g2_rep (bn254$mulF2_loop bn254$zeroF2 p n)
    (bn254_g2_group.exp P n)
Proof
  strip_tac >>
  `P IN bn254_g2_group.carrier /\ bn254_g2_group.exp P n IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_rep_member,bn254_g2_group_is_group,group_exp_element] >>
  mp_tac (Q.SPECL [`n`,`bn254$zeroF2`,`p`,`ECInfinity`,`P`]
    bn254_g2_mulF2_loop_rep) >>
  asm_simp_tac std_ss [bn254_g2_zero_rep,GSYM bn254_g2_group_identity,
                      bn254_g2_group_is_group,group_lid]
QED

(* This is the actual scalar-selection policy on arbitrary full-twist
   inputs, not an unjustified reduction modulo the prime subgroup order.
   Scalars through bn254n, including the subgroup check, are exact. *)
Theorem bn254_g2_mulF2_finite_rep:
bn254_g2_rep p P /\ P<>ECInfinity ==>
  bn254_g2_rep (bn254$mulF2 p k)
    (bn254_g2_group.exp P (if k MOD bn254n=0 then k else k MOD bn254n))
Proof
  rw[bn254Theory.mulF2_def,LET_THM,group_exp_0,bn254_g2_group_identity] >>
  metis_tac[bn254_g2_zero_rep,bn254_g2_mulF2_loop_zero_rep]
QED

Theorem bn254_g2_mulF2_wire:
bn254_g2_rep p P ==>
  bn254$validAffineF2 (bn254$toAffineF2 (bn254$mulF2 p k)) /\
  bn254_g2_wire_point (bn254$toAffineF2 (bn254$mulF2 p k)) =
    bn254_g2_group.exp P (if k MOD bn254n=0 then k else k MOD bn254n)
Proof
  strip_tac >> Cases_on `P=ECInfinity`
  >- (`!n. bn254_g2_group.exp ECInfinity n=ECInfinity` by
        metis_tac[bn254_g2_group_identity,bn254_g2_group_is_group,group_id_exp] >>
      fs[bn254_g2_mul_infinity,bn254_g2_wire_point_def,
         bn254Theory.validAffineF2_def,bn254Theory.f2zero_def,
         bn254Theory.bn254p_def]) >>
  metis_tac[bn254_g2_mulF2_finite_rep,bn254_g2_to_affine_rep]
QED

Theorem bn254_g2_from_affine_rep_pair:
bn254$validAffineF2 q ==>
  bn254_g2_rep (bn254$fromAffineF2 q) (bn254_g2_wire_point q)
Proof
  Cases_on `q` >> metis_tac[bn254_g2_from_affine_rep]
QED

Theorem bn254_g2_mul_affine_wire:
bn254$validAffineF2 q ==>
  bn254$validAffineF2 (bn254$mulAffineF2 q k) /\
  bn254_g2_wire_point (bn254$mulAffineF2 q k) =
    bn254_g2_group.exp (bn254_g2_wire_point q)
      (if k MOD bn254n=0 then k else k MOD bn254n)
Proof
  rw[bn254Theory.mulAffineF2_def] >>
  metis_tac[bn254_g2_from_affine_rep_pair,bn254_g2_mulF2_wire]
QED

(* Exact scalar range and subgroup check: retain the executable piecewise
   scalar policy on the full twist, rather than assuming subgroup reduction. *)

Theorem bn254_g2_scalar_selection_exact:
k<=bn254n ==> (if k MOD bn254n=0 then k else k MOD bn254n)=k
Proof
  strip_tac >> Cases_on `k=bn254n` >- fs[] >>
  `k<bn254n` by decide_tac >> simp[MOD_LESS]
QED

Theorem bn254_g2_mul_affine_exact:
bn254$validAffineF2 q /\ k<=bn254n ==>
  bn254$validAffineF2 (bn254$mulAffineF2 q k) /\
  bn254_g2_wire_point (bn254$mulAffineF2 q k) =
    bn254_g2_group.exp (bn254_g2_wire_point q) k
Proof
  metis_tac[bn254_g2_mul_affine_wire,bn254_g2_scalar_selection_exact]
QED

Theorem bn254_g2_valid_wire_member:
bn254$validAffineF2 q ==> bn254_g2_wire_point q IN bn254_g2_group.carrier
Proof
  Cases_on `q` >> fs[bn254_g2_valid_affine]
QED

Theorem bn254_g2_subgroup_check:
bn254$validAffineF2 q ==>
  (bn254$mulAffineF2 q bn254n = (bn254$f2zero,bn254$f2zero) <=>
   bn254_g2_wire_point q IN bn254_g2_subgroup.carrier)
Proof
  strip_tac >>
  `bn254_g2_wire_point q IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_valid_wire_member] >>
  `bn254_g2_wire_point (bn254$mulAffineF2 q bn254n) =
   bn254_g2_group.exp (bn254_g2_wire_point q) bn254_n` by
    metis_tac[bn254_g2_mul_affine_exact,LESS_EQ_REFL,bn254_params] >>
  metis_tac[bn254_g2_wire_infinity,bn254_g2_subgroup_identity]
QED
