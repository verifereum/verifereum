(* Definitions and basic laws for geometric pairing fractions and charts.
   pairing_tate_auxiliary_chart_target puts an auxiliary-chart value in the
   roots-of-unity target under finite-field divisibility and two regular
   Miller evaluations. pairing_eigen_fixed_abscissa_separation separates
   eigenpoints from fixed points under its order obstruction. This does not
   establish auxiliary-choice independence or a classical Tate quotient. *)

Theory cryptoPairingModel
Ancestors
  shortWeierstrass shortWeierstrassGroup ellipticMorphisms cryptoPairingGroups
  pairingDegree12Fields namedPrimes field ring group
  integer arithmetic pred_set list
Libs
  intLib ringLib certificateComputeLib
val _ = Parse.hide "X";


(* Formal divisors are integer coefficient functions on mathematical points.
   These identities concern formal divisors, not orders of vanishing.  In
   particular, no valuation map or principal-divisor theorem is postulated. *)
Definition pairing_delta_def:
  pairing_delta P X : int = if P = X then 1 else 0
End

Definition pairing_boundary_def:
  pairing_boundary (g:'a group) P Q X =
    pairing_delta P X + pairing_delta Q X -
    pairing_delta (g.op P Q) X - pairing_delta g.id X
End

Definition pairing_miller_divisor_def:
  pairing_miller_divisor (g:'a group) P n X =
    (&n) * pairing_delta P X - pairing_delta (g.exp P n) X -
    ((&n)-1) * pairing_delta g.id X
End

Theorem pairing_boundary_cocycle:
  Group (g:'a group) /\ P1 IN g.carrier /\ P2 IN g.carrier /\
  P3 IN g.carrier ==>
  pairing_boundary g P1 P2 X + pairing_boundary g (g.op P1 P2) P3 X =
  pairing_boundary g P2 P3 X + pairing_boundary g P1 (g.op P2 P3) X
Proof
  rpt strip_tac >>
  `g.op (g.op P1 P2) P3 = g.op P1 (g.op P2 P3)` by
    metis_tac[group_assoc] >>
  simp[pairing_boundary_def] >> intLib.ARITH_TAC
QED

Theorem pairing_miller_divisor_add:
  Group (g:'a group) /\ P IN g.carrier ==>
  pairing_miller_divisor g P (m+n) X =
  pairing_miller_divisor g P m X + pairing_miller_divisor g P n X +
  pairing_boundary g (g.exp P m) (g.exp P n) X
Proof
  rpt strip_tac >>
  simp[pairing_miller_divisor_def, pairing_boundary_def, group_exp_add,
       INT_ADD, INT_RDISTRIB, INT_SUB_RDISTRIB] >>
  intLib.ARITH_TAC
QED

Theorem pairing_miller_divisor_zero:
  pairing_miller_divisor (g:'a group) P 0 X = (0:int)
Proof
  rw[pairing_miller_divisor_def, group_exp_0, pairing_delta_def] >>
  intLib.ARITH_TAC
QED

Theorem pairing_miller_divisor_one:
  Group (g:'a group) /\ P IN g.carrier ==>
  pairing_miller_divisor g P 1 X = 0
Proof
  simp[pairing_miller_divisor_def, group_exp_1]
QED

Theorem pairing_miller_divisor_torsion:
  g.exp P n = g.id ==>
  pairing_miller_divisor (g:'a group) P n X =
  (&n) * (pairing_delta P X - pairing_delta g.id X)
Proof
  strip_tac >> ASM_REWRITE_TAC[pairing_miller_divisor_def] >>
  pop_assum kall_tac >>
  REWRITE_TAC[INT_SUB_LDISTRIB, INT_SUB_RDISTRIB, INT_MUL_LID] >>
  intLib.ARITH_TAC
QED

Theorem pairing_boundary_support:
  {X | pairing_boundary (g:'a group) P Q X <> 0} SUBSET
  {P; Q; g.op P Q; g.id}
Proof
  rw[SUBSET_DEF] >> CCONTR_TAC >>
  fs[pairing_boundary_def, pairing_delta_def]
QED

Theorem pairing_miller_divisor_support:
  {X | pairing_miller_divisor (g:'a group) P n X <> 0} SUBSET
  {P; g.exp P n; g.id}
Proof
  rw[SUBSET_DEF] >> CCONTR_TAC >>
  fs[pairing_miller_divisor_def, pairing_delta_def]
QED

(* Telescoping the formal correction divisors along scalar multiplication.
   The invariant does not assert that these coefficients are already known
   to be valuations of the rational functions defined below. *)
Definition pairing_miller_divisor_sum_def:
  (pairing_miller_divisor_sum (g:'a group) P 0 X = (0:int)) /\
  (pairing_miller_divisor_sum g P (SUC n) X =
     pairing_miller_divisor_sum g P n X +
     pairing_boundary g (g.exp P n) P X)
End

Theorem pairing_miller_divisor_sum_invariant:
  !n. Group (g:'a group) /\ P IN g.carrier ==>
  pairing_miller_divisor_sum g P n X = pairing_miller_divisor g P n X
Proof
  Induct >>
  simp[pairing_miller_divisor_sum_def, pairing_miller_divisor_zero] >>
  rpt strip_tac >>
  `SUC n = n+1` by simp[] >>
  ASM_SIMP_TAC bool_ss
    [pairing_miller_divisor_add, pairing_miller_divisor_one,
     group_exp_1, INT_ADD_RID]
QED

Definition pairing_bn_parameter_def:
  pairing_bn_parameter : int = 4965661367192848881
End

Definition pairing_bls_parameter_def:
  pairing_bls_parameter : int = -15132376222941642752
End

Theorem pairing_bn_loop_parameter:
  29793968203157093288 = Num (6 * pairing_bn_parameter + 2)
Proof
  REWRITE_TAC[pairing_bn_parameter_def] >> EVAL_TAC
QED

Theorem pairing_bls_loop_parameter:
  15132376222941642752 = Num (-pairing_bls_parameter)
Proof
  REWRITE_TAC[pairing_bls_parameter_def] >> EVAL_TAC
QED

(* Substituting a tangent into the curve equation gives a double root at u.
   The secant identity gives its two prescribed roots and the reflected
   group-sum x-coordinate.  These are polynomial identities, including
   coincident third intersections; no division-by-zero convention is used.
   The abstract Ring interface is the one used by the native curve proofs. *)
Theorem pairing_tangent_intersection_algebra:
  !(r:'a Ring) x u v m a b.
  EVERY (\z. z IN ring_carrier r) [x;u;v;m;a;b] /\
  ring_pow r v 2 =
    ring_add r (ring_add r (ring_pow r u 3) (ring_mul r a u)) b /\
  ring_mul r m (ring_mul r (ring_of_num r 2) v) =
    ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r u 2)) a ==>
  ring_add r
    (ring_pow r (ring_add r v
      (ring_mul r m (ring_add r x (ring_neg r u)))) 2)
    (ring_neg r
      (ring_add r (ring_add r (ring_pow r x 3) (ring_mul r a x)) b)) =
  ring_neg r
    (ring_mul r (ring_pow r (ring_add r x (ring_neg r u)) 2)
      (ring_add r x (ring_neg r
        (ring_add r (ring_pow r m 2)
          (ring_neg r (ring_mul r (ring_of_num r 2) u))))))
Proof
  simp[EVERY_DEF] >> ringLib.RING_TAC
QED

Theorem pairing_secant_intersection_algebra:
  !(r:'a Ring) x u v s t m di a b line x3.
  EVERY (\z. z IN ring_carrier r) [x;u;v;s;t;m;di;a;b] /\
    ring_pow r v 2 =
      ring_add r (ring_add r (ring_pow r u 3) (ring_mul r a u)) b /\
    ring_pow r t 2 =
      ring_add r (ring_add r (ring_pow r s 3) (ring_mul r a s)) b /\
    ring_mul r (ring_add r s (ring_neg r u)) di = ring_1 r /\
    m = ring_mul r (ring_add r t (ring_neg r v)) di /\
  line = ring_add r v (ring_mul r m (ring_add r x (ring_neg r u))) /\
  x3 = ring_add r (ring_add r (ring_pow r m 2) (ring_neg r u))
                       (ring_neg r s) ==>
  ring_add r (ring_pow r line 2)
        (ring_neg r
          (ring_add r (ring_add r (ring_pow r x 3) (ring_mul r a x)) b)) =
      ring_neg r
        (ring_mul r
          (ring_mul r (ring_add r x (ring_neg r u))
                      (ring_add r x (ring_neg r s)))
          (ring_add r x (ring_neg r x3)))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `x3 = _` SUBST_ALL_TAC >>
  qpat_x_assum `line = _` SUBST_ALL_TAC >>
  qpat_x_assum `m = _` SUBST_ALL_TAC >>
  fs[EVERY_DEF] >> ringLib.RING_TAC
QED

(* Field notation below is local.  The normalization of a nonvertical line
   is y-v-m*(x-u), and a vertical line is x-u.  Infinity is handled as a
   mathematical point, never by equality of projective representatives. *)
Overload "+"[local] = ``(r:'a ring).sum.op``
Overload "-"[local] = ``\x y. (r:'a ring).sum.op x (r.sum.inv y)``
Overload "*"[local] = ``(r:'a ring).prod.op``
Overload "**"[local] = ``(r:'a ring).prod.exp``

Definition pairing_vertical_def:
  (pairing_vertical (r:'a ring) ECInfinity x = r.prod.id) /\
  (pairing_vertical r (ECAffine u v) x = x-u)
End

Definition pairing_affine_line_def:
  pairing_affine_line (r:'a ring) m u v x y = (y-v)-m*(x-u)
End

Definition pairing_chord_def:
  (pairing_chord (r:'a ring) a ECInfinity Q x y =
     pairing_vertical r Q x) /\
  (pairing_chord r a (ECAffine u v) ECInfinity x y =
     pairing_vertical r (ECAffine u v) x) /\
  (pairing_chord r a (ECAffine u v) (ECAffine s t) x y =
     if u=s /\ v=r.sum.inv t then
       pairing_vertical r (ECAffine u v) x
     else pairing_affine_line r (sw_slope r a u v s t) u v x y)
End

(* A numerator/denominator presentation of l(P,Q)/v(P+Q).
   Cancellation to 1 when an input is infinity is performed before
   evaluation; this avoids introducing a removable 0/0 at Q or -Q. *)
Definition pairing_factor_def:
  pairing_factor (r:'a ring) (a:'a) (b:'a) P Q x y =
    if P=ECInfinity \/ Q=ECInfinity then (r.prod.id,r.prod.id)
    else (pairing_chord r a P Q x y,
          pairing_vertical r (sw_add r a b P Q) x)
End

Theorem pairing_vertical_zero:
  Field (r:'a ring) /\ x IN r.carrier /\ u IN r.carrier ==>
  (pairing_vertical r (ECAffine u v) x = r.sum.id <=> x=u)
Proof
  rpt strip_tac >>
  REWRITE_TAC[pairing_vertical_def, GSYM field_sub_def] >>
  ASM_SIMP_TAC bool_ss [field_sub_eq_zero]
QED

Theorem pairing_affine_line_at_origin:
  Field (r:'a ring) /\ m IN r.carrier /\
  u IN r.carrier /\ v IN r.carrier ==>
  pairing_affine_line r m u v u v = r.sum.id
Proof
  rpt strip_tac >>
  REWRITE_TAC[pairing_affine_line_def, GSYM field_sub_def] >>
  ASM_SIMP_TAC bool_ss
    [field_sub_eq, field_mult_rzero, field_sub_zero, field_zero_element]
QED

Theorem pairing_raw_inverse_cancel:
  Field (r:'a ring) /\ c IN r.carrier /\
  d IN r.carrier /\ d<>r.sum.id ==>
  (c * r.prod.inv d) * d = c
Proof
  rpt strip_tac >>
  `r.prod.inv d IN r.carrier /\
   r.prod.op d (r.prod.inv d) = r.prod.id` by
    metis_tac[sw_field_prod_inv] >>
  `r.prod.op (r.prod.inv d) d = r.prod.id` by
    metis_tac[field_mult_comm] >>
  ASM_SIMP_TAC bool_ss [field_mult_assoc, field_mult_rone]
QED

Theorem pairing_affine_line_secant:
  Field (r:'a ring) /\ u IN r.carrier /\ v IN r.carrier /\
  s IN r.carrier /\ t IN r.carrier /\ u<>s ==>
  pairing_affine_line r (sw_slope r a u v s t) u v s t = r.sum.id
Proof
  rpt strip_tac >> REWRITE_TAC[pairing_affine_line_def] >>
  ASM_SIMP_TAC bool_ss [sw_slope_secant] >>
  REWRITE_TAC[GSYM field_sub_def] >>
  `ring_sub r s u IN r.carrier /\ ring_sub r s u <> r.sum.id /\
   ring_sub r t v IN r.carrier` by
    ASM_SIMP_TAC bool_ss [field_sub_element, field_sub_eq_zero] >>
  `r.prod.inv (ring_sub r s u) IN r.carrier /\
   r.prod.op (ring_sub r s u) (r.prod.inv (ring_sub r s u)) =
     r.prod.id` by metis_tac[sw_field_prod_inv] >>
  `r.prod.op (r.prod.inv (ring_sub r s u)) (ring_sub r s u) =
     r.prod.id` by metis_tac[field_mult_comm] >>
  ASM_SIMP_TAC bool_ss [field_mult_assoc, field_mult_rone, field_sub_eq]
QED

Theorem pairing_tangent_denominator:
  Field (r:'a ring) /\ y IN r.carrier ==>
  (r.prod.op (r.sum.exp r.prod.id 2) y = r.sum.id <=>
   y=r.sum.inv y)
Proof
  rpt strip_tac >>
  ASM_SIMP_TAC bool_ss
    [field_num_2, field_mult_ladd, field_mult_radd, field_mult_lone,
     field_add_eq_zero, field_one_element]
QED

Theorem pairing_tangent_slope_equation:
  Field (r:'a ring) /\ u IN r.carrier /\ v IN r.carrier /\
  a IN r.carrier /\ v<>r.sum.inv v ==>
  r.prod.op (sw_slope r a u v u v) (r.prod.op (r.sum.exp r.prod.id 2) v) =
  r.sum.op (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp u 2)) a
Proof
  rpt strip_tac >> REWRITE_TAC[sw_slope_tangent] >>
  irule pairing_raw_inverse_cancel >>
  ASM_SIMP_TAC bool_ss
    [field_num_element, field_exp_element, field_mult_element,
     field_add_element, pairing_tangent_denominator]
QED

(* Partial evaluation distinguishes an actual pole from the total HOL
   inverse at zero.  Regularity additionally excludes zero numerators;
   this stronger condition is used only when a nonzero value is needed. *)
Definition pairing_fraction_value_def:
  pairing_fraction_value (r:'a ring) (n,d) =
    if d=r.sum.id then NONE else SOME (r.prod.op n (Inv r d))
End

Definition pairing_fraction_mul_def:
  pairing_fraction_mul (r:'a ring) (n1,d1) (n2,d2) =
    (r.prod.op n1 n2,r.prod.op d1 d2)
End

Definition pairing_fraction_regular_def:
  pairing_fraction_regular (r:'a ring) f <=>
  FST f IN ring_nonzero r /\ SND f IN ring_nonzero r
End

Theorem pairing_fraction_undefined:
  pairing_fraction_value (r:'a ring) (n,d) = NONE <=> d=r.sum.id
Proof
  simp[pairing_fraction_value_def]
QED

Theorem pairing_fraction_regular_mul:
  Field (r:'a ring) /\ pairing_fraction_regular r f1 /\
  pairing_fraction_regular r f2 ==>
  pairing_fraction_regular r (pairing_fraction_mul r f1 f2)
Proof
  PairCases_on `f1` >> PairCases_on `f2` >>
  simp[pairing_fraction_regular_def, pairing_fraction_mul_def,
       field_mult_nonzero]
QED

Theorem pairing_fraction_regular_value:
  Field (r:'a ring) /\ pairing_fraction_regular r f ==>
  ?z. pairing_fraction_value r f = SOME z /\ z IN ring_nonzero r
Proof
  PairCases_on `f` >>
  simp[pairing_fraction_regular_def, pairing_fraction_value_def] >>
  metis_tac[field_nonzero_eq, field_inv_nonzero, field_mult_nonzero]
QED

Theorem pairing_factor_infinity:
  pairing_factor (r:'a ring) a b ECInfinity Q x y =
    (r.prod.id,r.prod.id) /\
  pairing_factor r a b P ECInfinity x y = (r.prod.id,r.prod.id)
Proof
  simp[pairing_factor_def]
QED

Theorem pairing_factor_vertical:
  v=r.sum.inv t ==>
  pairing_factor (r:'a ring) a b (ECAffine u v) (ECAffine u t) x y =
    (r.sum.op x (r.sum.inv u),r.prod.id)
Proof
  simp[pairing_factor_def, pairing_chord_def, sw_add_def,
       pairing_vertical_def]
QED

Theorem pairing_factor_affine_pole:
  Field (r:'a ring) /\ x IN r.carrier /\ u IN r.carrier /\
  P<>ECInfinity /\ Q<>ECInfinity /\
  sw_add r a b P Q = ECAffine u v ==>
  (pairing_fraction_value r (pairing_factor r a b P Q x y) = NONE <=>
   x=u)
Proof
  rpt strip_tac >>
  ASM_SIMP_TAC bool_ss
    [pairing_factor_def, pairing_vertical_def, pairing_fraction_undefined,
     GSYM field_sub_def, field_sub_eq_zero]
QED

Theorem pairing_fraction_unit_value:
  Field (r:'a ring) ==>
  pairing_fraction_value r (r.prod.id,r.prod.id) = SOME r.prod.id
Proof
  simp[pairing_fraction_value_def, field_one_ne_zero, field_inv_one,
       field_mult_lone, field_one_element]
QED

Theorem pairing_fraction_mul_value:
  Field (r:'a ring) /\ pairing_fraction_regular r f1 /\
  pairing_fraction_regular r f2 /\
  pairing_fraction_value r f1 = SOME z1 /\
  pairing_fraction_value r f2 = SOME z2 ==>
  pairing_fraction_value r (pairing_fraction_mul r f1 f2) =
    SOME (r.prod.op z1 z2)
Proof
  PairCases_on `f1` >> PairCases_on `f2` >>
  rw[pairing_fraction_regular_def, field_nonzero_eq,
     pairing_fraction_value_def, pairing_fraction_mul_def] >>
  ASM_SIMP_TAC bool_ss
    [field_mult_eq_zero, field_inv_mult, field_inv_element,
     GSYM field_nonzero_eq] >>
  `Inv r f11 IN r.carrier /\ Inv r f21 IN r.carrier` by
    metis_tac[field_inv_element, field_nonzero_eq] >>
  ASM_SIMP_TAC bool_ss
    [field_mult_assoc, field_mult_comm, field_mult_assoc_comm,
     field_mult_element]
QED

(* Mathematical scalar-by-scalar rational-function recurrence.  This uses
   the native curve group and the geometric factors above, not any
   executable projective loop, bit encoding, or accumulator. *)
Definition pairing_miller_fraction_def:
  (pairing_miller_fraction (r:'a ring) (a:'a) (b:'a) P 0 x y =
     (r.prod.id,r.prod.id)) /\
  (pairing_miller_fraction r a b P (SUC n) x y =
     pairing_fraction_mul r (pairing_miller_fraction r a b P n x y)
       (pairing_factor r a b ((sw_group r a b).exp P n) P x y))
End

Definition pairing_miller_regular_def:
  (pairing_miller_regular (r:'a ring) (a:'a) (b:'a) P 0 x y = T) /\
  (pairing_miller_regular r a b P (SUC n) x y =
     (pairing_miller_regular r a b P n x y /\
      pairing_fraction_regular r
        (pairing_factor r a b ((sw_group r a b).exp P n) P x y)))
End

Theorem pairing_miller_regular_factors:
  !n. pairing_miller_regular (r:'a ring) a b P n x y <=>
  !i. i<n ==>
    pairing_fraction_regular r
      (pairing_factor r a b ((sw_group r a b).exp P i) P x y)
Proof
  Induct >>
  simp[pairing_miller_regular_def, LT_SUC_LE, LESS_OR_EQ] >> metis_tac[]
QED

Theorem pairing_miller_fraction_regular:
  !n. Field (r:'a ring) /\ pairing_miller_regular r a b P n x y ==>
  pairing_fraction_regular r (pairing_miller_fraction r a b P n x y)
Proof
  Induct >-
    simp[pairing_miller_fraction_def, pairing_fraction_regular_def,
         field_one_nonzero] >>
  simp[pairing_miller_fraction_def, pairing_miller_regular_def] >>
  metis_tac[pairing_fraction_regular_mul]
QED

Theorem pairing_miller_fraction_value_nonzero:
  Field (r:'a ring) /\ pairing_miller_regular r a b P n x y ==>
  ?z. pairing_fraction_value r (pairing_miller_fraction r a b P n x y) =
        SOME z /\ z IN ring_nonzero r
Proof
  metis_tac[pairing_miller_fraction_regular, pairing_fraction_regular_value]
QED

Theorem pairing_miller_fraction_one:
  Field (r:'a ring) ==>
  pairing_miller_fraction r a b P 1 x y = (r.prod.id,r.prod.id)
Proof
  strip_tac >> `1=SUC 0` by decide_tac >> ONCE_ASM_REWRITE_TAC[] >>
  simp[pairing_miller_fraction_def, group_exp_0, sw_group_def,
       pairing_factor_def, pairing_fraction_mul_def, field_mult_lone,
       field_one_element]
QED

(* Infinity here is the pairing input convention, not a purported
   evaluation of a rational function at its pole at infinity. *)
Definition pairing_geometric_miller_def:
  (pairing_geometric_miller (r:'a ring) (a:'a) (b:'a) n Q ECInfinity =
     (r.prod.id,r.prod.id)) /\
  (pairing_geometric_miller r a b n Q (ECAffine x y) =
     if Q=ECInfinity then (r.prod.id,r.prod.id)
     else pairing_miller_fraction r a b Q n x y)
End

Theorem pairing_geometric_miller_infinity:
  pairing_geometric_miller (r:'a ring) a b n Q ECInfinity =
    (r.prod.id,r.prod.id) /\
  pairing_geometric_miller r a b n ECInfinity P =
    (r.prod.id,r.prod.id)
Proof
  Cases_on `P` >> simp[pairing_geometric_miller_def]
QED

(* Fixed geometric normalizations, G2-first and G1-second after embedding
   into the mathematical degree-twelve field.

   BN uses u>0, 6u+2, then Q1=Frob(Q) and Q2=-Frob^2(Q).
   BLS uses the positive magnitude -x of the negative BLS parameter;
   no conjugation/inversion is silently inserted.  Thus its name records
   the positive-parameter convention rather than claiming the signed-x
   Ate normalization.  The affine chord is monic in y in both families.

   These expressions fix a normalization independently of executable code.
   cryptoPairingTate and cryptoPairingNormalization compare them with
   canonical reduced r-Miller evaluations on the named source groups.
   Descent to the full classical Tate quotient is not asserted here. *)
Definition bls12381_geometric_positive_miller_def:
  bls12381_geometric_positive_miller Q P =
    pairing_geometric_miller bls12381_fp12 bls12381_fp12.sum.id
      (bls12381_fp12.sum.exp bls12381_fp12.prod.id 4)
      15132376222941642752 Q P
End

Definition bn254_geometric_optimal_miller_def:
  (bn254_geometric_optimal_miller Q ECInfinity =
     (bn254_fp12.prod.id,bn254_fp12.prod.id)) /\
  (bn254_geometric_optimal_miller Q (ECAffine x y) =
     if Q=ECInfinity then (bn254_fp12.prod.id,bn254_fp12.prod.id)
     else
       let r = bn254_fp12;
           a = r.sum.id;
           b = r.sum.exp r.prod.id 3;
           q1 = sw_map_point (\z. r.prod.exp z bn254_p) Q;
           q2 = sw_neg r (sw_map_point
                  (\z. r.prod.exp z (arithmetic$EXP bn254_p 2)) Q);
           t = (sw_group r a b).exp Q 29793968203157093288
       in
         pairing_fraction_mul r
           (pairing_fraction_mul r
             (pairing_miller_fraction r a b Q 29793968203157093288 x y)
             (pairing_factor r a b t q1 x y))
           (pairing_factor r a b (sw_add r a b t q1) q2 x y))
End

Definition bls12381_geometric_positive_ate_def:
  bls12381_geometric_positive_ate Q P =
    OPTION_MAP
      (\z. bls12381_fp12.prod.exp z
        ((arithmetic$EXP bls12381_p 12 - 1) DIV bls12381_n))
      (pairing_fraction_value bls12381_fp12
        (bls12381_geometric_positive_miller Q P))
End

Definition bn254_geometric_optimal_ate_def:
  bn254_geometric_optimal_ate Q P =
    OPTION_MAP
      (\z. bn254_fp12.prod.exp z
        ((arithmetic$EXP bn254_p 12 - 1) DIV bn254_n))
      (pairing_fraction_value bn254_fp12
        (bn254_geometric_optimal_miller Q P))
End

Theorem bn254_geometric_optimal_miller_infinity:
  bn254_geometric_optimal_miller Q ECInfinity =
    (bn254_fp12.prod.id,bn254_fp12.prod.id) /\
  bn254_geometric_optimal_miller ECInfinity P =
    (bn254_fp12.prod.id,bn254_fp12.prod.id)
Proof
  Cases_on `P` >> simp[bn254_geometric_optimal_miller_def]
QED

Theorem bls12381_geometric_positive_ate_infinity:
  bls12381_geometric_positive_ate Q ECInfinity =
    SOME bls12381_fp12.prod.id /\
  bls12381_geometric_positive_ate ECInfinity P =
    SOME bls12381_fp12.prod.id
Proof
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  simp[bls12381_geometric_positive_ate_def,
       bls12381_geometric_positive_miller_def,
       pairing_geometric_miller_infinity, pairing_fraction_unit_value,
       field_one_exp]
QED

Theorem bn254_geometric_optimal_ate_infinity:
  bn254_geometric_optimal_ate Q ECInfinity = SOME bn254_fp12.prod.id /\
  bn254_geometric_optimal_ate ECInfinity P = SOME bn254_fp12.prod.id
Proof
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  simp[bn254_geometric_optimal_ate_def,
       bn254_geometric_optimal_miller_infinity,
       pairing_fraction_unit_value, field_one_exp]
QED

Theorem bn254_geometric_optimal_reduction:
  bn254_geometric_optimal_ate Q P =
  OPTION_MAP bn254_pairing_final
    (pairing_fraction_value bn254_fp12
      (bn254_geometric_optimal_miller Q P))
Proof
  Cases_on
    `pairing_fraction_value bn254_fp12
       (bn254_geometric_optimal_miller Q P)` >>
  simp[bn254_geometric_optimal_ate_def, bn254_pairing_final_quotient]
QED

Theorem bls12381_geometric_positive_reduction:
  bls12381_geometric_positive_ate Q P =
  OPTION_MAP bls12381_pairing_final
    (pairing_fraction_value bls12381_fp12
      (bls12381_geometric_positive_miller Q P))
Proof
  Cases_on
    `pairing_fraction_value bls12381_fp12
       (bls12381_geometric_positive_miller Q P)` >>
  simp[bls12381_geometric_positive_ate_def, bls12381_pairing_final_quotient]
QED

Theorem bn254_geometric_optimal_target:
  pairing_fraction_regular bn254_fp12
    (bn254_geometric_optimal_miller Q P) ==>
  ?z. bn254_geometric_optimal_ate Q P = SOME z /\
      z IN bn254_pairing_target.carrier
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  drule_all pairing_fraction_regular_value >> strip_tac >>
  ASM_REWRITE_TAC
    [bn254_geometric_optimal_reduction, optionTheory.OPTION_MAP_DEF] >>
  metis_tac[bn254_pairing_final_target, field_nonzero_eq]
QED

Theorem bls12381_geometric_positive_target:
  pairing_fraction_regular bls12381_fp12
    (bls12381_geometric_positive_miller Q P) ==>
  ?z. bls12381_geometric_positive_ate Q P = SOME z /\
      z IN bls12381_pairing_target.carrier
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  drule_all pairing_fraction_regular_value >> strip_tac >>
  ASM_REWRITE_TAC
    [bls12381_geometric_positive_reduction, optionTheory.OPTION_MAP_DEF] >>
  metis_tac[bls12381_pairing_final_target, field_nonzero_eq]
QED

Definition pairing_fraction_divide_def:
  pairing_fraction_divide (r:'a ring) (n1,d1) (n2,d2) =
    (r.prod.op n1 d2,r.prod.op d1 n2)
End

Theorem pairing_fraction_regular_divide:
  Field (r:'a ring) /\ pairing_fraction_regular r f1 /\
  pairing_fraction_regular r f2 ==>
  pairing_fraction_regular r (pairing_fraction_divide r f1 f2)
Proof
  PairCases_on `f1` >> PairCases_on `f2` >>
  simp[pairing_fraction_regular_def, pairing_fraction_divide_def,
       field_mult_nonzero]
QED

(* The affine-chart evaluation of f_(n,P) on [Q+S]-[S], with reduction.
   A point at infinity in this chart is rejected, not assigned a value.
   Independence of S and descent to divisor classes are not asserted.
   Regularity lemmas above are internal evaluation domains, not extra
   admissibility restrictions on public pairing inputs. *)
Definition pairing_tate_auxiliary_def:
  pairing_tate_auxiliary (r:'a ring) (a:'a) (b:'a) n P Q S =
    case S of
      ECInfinity => NONE
    | ECAffine sx sy =>
        case sw_add r a b Q S of
          ECInfinity => NONE
        | ECAffine ux uy =>
            OPTION_MAP (pairing_final_exponent r n)
              (pairing_fraction_value r
                (pairing_fraction_divide r
                  (pairing_miller_fraction r a b P n ux uy)
                  (pairing_miller_fraction r a b P n sx sy)))
End

Theorem pairing_fraction_reduction_target:
  FiniteField (r:'a ring) /\ 0<n /\
  n divides (CARD r.carrier - 1) /\ pairing_fraction_regular r f ==>
  ?z. OPTION_MAP (pairing_final_exponent r n)
        (pairing_fraction_value r f) = SOME z /\
      z IN (pairing_target r n).carrier
Proof
  strip_tac >> `Field r` by metis_tac[finite_field_is_field] >>
  drule_all pairing_fraction_regular_value >> strip_tac >>
  ASM_REWRITE_TAC[optionTheory.OPTION_MAP_DEF] >>
  metis_tac[pairing_final_exponent_target, field_nonzero_eq]
QED

(* Algebraic normalization lemmas.  Fixed-power membership and nonzero
   denominators remain obligations for concrete embedded curve inputs. *)
Theorem pairing_final_exponent_neg:
  Field (r:'a ring) /\ x IN r.carrier /\
  EVEN ((CARD r.carrier - 1) DIV n) ==>
  pairing_final_exponent r n (r.sum.inv x) = pairing_final_exponent r n x
Proof
  simp[pairing_final_exponent_def, field_exp_neg]
QED

Theorem pairing_fixed_power_predecessor:
  Field (r:'a ring) /\ x IN ring_nonzero r /\ 0<m /\
  r.prod.exp x m=x ==>
  r.prod.exp x (m-1)=r.prod.id
Proof
  rpt strip_tac >> `m=SUC (m-1)` by decide_tac >>
  `x IN r.carrier` by metis_tac[field_nonzero_element] >>
  `r.prod.op x (r.prod.exp x (m-1))=x` by
    metis_tac[field_exp_SUC] >>
  metis_tac[field_nonzero_mult_eq_self, field_exp_element]
QED

Theorem pairing_final_exponent_annihilator:
  Field (r:'a ring) /\ x IN r.carrier /\
  d divides ((CARD r.carrier - 1) DIV n) /\
  r.prod.exp x d=r.prod.id ==>
  pairing_final_exponent r n x=r.prod.id
Proof
  rpt strip_tac >>
  `?k. (CARD r.carrier - 1) DIV n = d*k` by
    metis_tac[dividesTheory.divides_def, MULT_COMM] >>
  ASM_SIMP_TAC bool_ss
    [pairing_final_exponent_def, field_exp_mult, field_one_exp]
QED

Theorem pairing_final_exponent_fixed_power:
  Field (r:'a ring) /\ x IN ring_nonzero r /\ 0<m /\
  (m-1) divides ((CARD r.carrier - 1) DIV n) /\
  r.prod.exp x m=x ==>
  pairing_final_exponent r n x=r.prod.id
Proof
  metis_tac[pairing_fixed_power_predecessor,
            pairing_final_exponent_annihilator, field_nonzero_element]
QED

Theorem bn254_final_exponent_even:
  EVEN ((arithmetic$EXP bn254_p 12 - 1) DIV bn254_n)
Proof
  REWRITE_TAC[bn254_final_exponent_literal] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  SIMP_TAC std_ss []
QED

Theorem bls12381_final_exponent_even:
  EVEN ((arithmetic$EXP bls12381_p 12 - 1) DIV bls12381_n)
Proof
  REWRITE_TAC[bls12381_final_exponent_literal] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  SIMP_TAC std_ss []
QED

Theorem bn254_fp6_exponent_divides:
  (arithmetic$EXP bn254_p 6 - 1) divides
    ((arithmetic$EXP bn254_p 12 - 1) DIV bn254_n)
Proof
  `0 < arithmetic$EXP bn254_p 6 - 1` by
    (REWRITE_TAC[bn254_p_def] >> CONV_TAC certificateComputeLib.NAT_CONV >> SIMP_TAC std_ss []) >>
  REWRITE_TAC
    [MATCH_MP
      (Q.SPEC `arithmetic$EXP bn254_p 6 - 1` dividesTheory.DIVIDES_MOD_0)
      (ASSUME ``0 < arithmetic$EXP bn254_p 6 - 1``)] >>
  REWRITE_TAC[bn254_final_exponent_literal, bn254_p_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  SIMP_TAC std_ss []
QED

Theorem bls12381_fp6_exponent_divides:
  (arithmetic$EXP bls12381_p 6 - 1) divides
    ((arithmetic$EXP bls12381_p 12 - 1) DIV bls12381_n)
Proof
  `0 < arithmetic$EXP bls12381_p 6 - 1` by
    (REWRITE_TAC[bls12381_p_def] >> CONV_TAC certificateComputeLib.NAT_CONV >> SIMP_TAC std_ss []) >>
  REWRITE_TAC
    [MATCH_MP
      (Q.SPEC `arithmetic$EXP bls12381_p 6 - 1` dividesTheory.DIVIDES_MOD_0)
      (ASSUME ``0 < arithmetic$EXP bls12381_p 6 - 1``)] >>
  REWRITE_TAC[bls12381_final_exponent_literal, bls12381_p_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  SIMP_TAC std_ss []
QED

Theorem pairing_final_exponent_denominator_elimination:
  Field (r:'a ring) /\ x IN r.carrier /\ d IN ring_nonzero r /\
  pairing_final_exponent r n d=r.prod.id ==>
  pairing_final_exponent r n (r.prod.op x (Inv r d)) =
    pairing_final_exponent r n x
Proof
  rpt strip_tac >>
  `d IN r.carrier /\ d<>r.sum.id` by simp[GSYM field_nonzero_eq] >>
  ASM_SIMP_TAC bool_ss
    [pairing_final_exponent_division, field_inv_one, field_mult_rone,
     pairing_final_exponent_def, field_exp_element]
QED

Theorem pairing_final_exponent_fixed_denominator:
  Field (r:'a ring) /\ x IN r.carrier /\ d IN ring_nonzero r /\
  0<m /\ (m-1) divides ((CARD r.carrier - 1) DIV n) /\
  r.prod.exp d m=d ==>
  pairing_final_exponent r n (r.prod.op x (Inv r d)) =
    pairing_final_exponent r n x
Proof
  metis_tac[pairing_final_exponent_fixed_power,
            pairing_final_exponent_denominator_elimination]
QED

Theorem bn254_pairing_final_neg:
  x IN bn254_fp12.carrier ==>
  bn254_pairing_final (bn254_fp12.sum.inv x)=bn254_pairing_final x
Proof
  strip_tac >> REWRITE_TAC[bn254_pairing_final_def] >>
  irule pairing_final_exponent_neg >>
  simp[bn254_fp12_finite_field, finite_field_is_field, bn254_fp12_card,
       bn254_final_exponent_even]
QED

Theorem bls12381_pairing_final_neg:
  x IN bls12381_fp12.carrier ==>
  bls12381_pairing_final (bls12381_fp12.sum.inv x)=bls12381_pairing_final x
Proof
  strip_tac >> REWRITE_TAC[bls12381_pairing_final_def] >>
  irule pairing_final_exponent_neg >>
  simp[bls12381_fp12_finite_field, finite_field_is_field, bls12381_fp12_card,
       bls12381_final_exponent_even]
QED

Theorem bn254_pairing_final_fp6_fixed:
  x IN ring_nonzero bn254_fp12 /\
  bn254_fp12.prod.exp x (arithmetic$EXP bn254_p 6)=x ==>
  bn254_pairing_final x=bn254_fp12.prod.id
Proof
  rpt strip_tac >>
  `0<arithmetic$EXP bn254_p 6` by simp[EXP_POS, bn254_p_def] >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  REWRITE_TAC[bn254_pairing_final_def] >>
  irule
    (Q.INST [`m` |-> `arithmetic$EXP bn254_p 6`]
      pairing_final_exponent_fixed_power) >>
  ASM_SIMP_TAC bool_ss [bn254_fp12_card, bn254_fp6_exponent_divides]
QED

Theorem bls12381_pairing_final_fp6_fixed:
  x IN ring_nonzero bls12381_fp12 /\
  bls12381_fp12.prod.exp x (arithmetic$EXP bls12381_p 6)=x ==>
  bls12381_pairing_final x=bls12381_fp12.prod.id
Proof
  rpt strip_tac >>
  `0<arithmetic$EXP bls12381_p 6` by simp[EXP_POS, bls12381_p_def] >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  REWRITE_TAC[bls12381_pairing_final_def] >>
  irule
    (Q.INST [`m` |-> `arithmetic$EXP bls12381_p 6`]
      pairing_final_exponent_fixed_power) >>
  ASM_SIMP_TAC bool_ss [bls12381_fp12_card, bls12381_fp6_exponent_divides]
QED

Theorem bn254_pairing_final_vertical_elimination:
  x IN bn254_fp12.carrier /\ d IN ring_nonzero bn254_fp12 /\
  bn254_fp12.prod.exp d (arithmetic$EXP bn254_p 6)=d ==>
  bn254_pairing_final (bn254_fp12.prod.op x (Inv bn254_fp12 d)) =
    bn254_pairing_final x
Proof
  rpt strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `pairing_final_exponent bn254_fp12 bn254_n d=bn254_fp12.prod.id` by
    metis_tac[bn254_pairing_final_fp6_fixed, bn254_pairing_final_def] >>
  metis_tac[pairing_final_exponent_denominator_elimination,
            bn254_pairing_final_def]
QED

Theorem bls12381_pairing_final_vertical_elimination:
  x IN bls12381_fp12.carrier /\ d IN ring_nonzero bls12381_fp12 /\
  bls12381_fp12.prod.exp d (arithmetic$EXP bls12381_p 6)=d ==>
  bls12381_pairing_final
    (bls12381_fp12.prod.op x (Inv bls12381_fp12 d)) =
    bls12381_pairing_final x
Proof
  rpt strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `pairing_final_exponent bls12381_fp12 bls12381_n d=
     bls12381_fp12.prod.id` by
    metis_tac[bls12381_pairing_final_fp6_fixed, bls12381_pairing_final_def] >>
  metis_tac[pairing_final_exponent_denominator_elimination,
            bls12381_pairing_final_def]
QED

(* Source-eigenspace facts used to establish denominator separation.
   These are not bilinearity theorems for the pairing, and do not assume
   that any executable subgroup check establishes the hypotheses. *)
Theorem pairing_scalar_eigen:
  Group (g:'a group) /\ GroupHomo f g g /\ a IN g.carrier /\
  f a=g.exp a p ==>
  f (g.exp a k)=g.exp (g.exp a k) p
Proof
  metis_tac[group_homo_exp, group_exp_mult_comm]
QED

Theorem pairing_eigen_nonfixed:
  Group (g:'a group) /\ x IN g.carrier /\ 1<p /\
  ~(order g x divides (p-1)) /\ f x=g.exp x p ==>
  f x<>x
Proof
  rpt strip_tac >>
  `g.exp x 1=g.exp x p` by metis_tac[group_exp_1] >>
  `g.exp x (p-1)=g.id` by metis_tac[group_exp_eq] >>
  metis_tac[group_order_divides_exp]
QED

Theorem pairing_eigen_fixed_separation:
  Group (g:'a group) /\ GroupHomo f g g /\
  x IN g.carrier /\ y IN g.carrier /\ 1<p /\
  ~(order g x divides (p-1)) /\ f x=g.exp x p /\ f y=y ==>
  y<>x /\ y<>g.inv x
Proof
  strip_tac >> `f x<>x` by metis_tac[pairing_eigen_nonfixed] >>
  conj_tac >- metis_tac[] >>
  strip_tac >>
  `f (g.inv x)=g.inv (f x)` by metis_tac[group_homo_inv] >>
  `f x IN g.carrier` by metis_tac[group_homo_element] >>
  metis_tac[group_inv_inv]
QED

Theorem pairing_tate_auxiliary_chart_target:
  FiniteField (r:'a ring) /\ 0<n /\
  n divides (CARD r.carrier - 1) /\
  aux=ECAffine sx sy /\ sw_add r a b Q aux=ECAffine ux uy /\
  pairing_fraction_regular r (pairing_miller_fraction r a b P n ux uy) /\
  pairing_fraction_regular r (pairing_miller_fraction r a b P n sx sy) ==>
  ?z. pairing_tate_auxiliary r a b n P Q aux=SOME z /\
      z IN (pairing_target r n).carrier
Proof
  strip_tac >>
  `pairing_tate_auxiliary r a b n P Q aux =
   OPTION_MAP (pairing_final_exponent r n)
     (pairing_fraction_value r
       (pairing_fraction_divide r
         (pairing_miller_fraction r a b P n ux uy)
         (pairing_miller_fraction r a b P n sx sy)))` by
    fs[pairing_tate_auxiliary_def] >>
  `?z. OPTION_MAP (pairing_final_exponent r n)
         (pairing_fraction_value r
           (pairing_fraction_divide r
             (pairing_miller_fraction r a b P n ux uy)
             (pairing_miller_fraction r a b P n sx sy))) = SOME z /\
       z IN (pairing_target r n).carrier` by
    (irule pairing_fraction_reduction_target >>
     metis_tac[pairing_fraction_regular_divide, finite_field_is_field]) >>
  metis_tac[]
QED

Theorem pairing_eigen_fixed_abscissa_separation:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine sx sy) /\
  sw_on_curve r a b (ECAffine ux uy) /\
  GroupHomo f (sw_group r a b) (sw_group r a b) /\ 1<p /\
  ~(order (sw_group r a b) (ECAffine sx sy) divides (p-1)) /\
  f (ECAffine sx sy)=(sw_group r a b).exp (ECAffine sx sy) p /\
  f (ECAffine ux uy)=ECAffine ux uy ==>
  ux<>sx
Proof
  strip_tac >>
  `Group (sw_group r a b)` by metis_tac[short_weierstrass_group] >>
  `ECAffine sx sy IN (sw_group r a b).carrier /\
   ECAffine ux uy IN (sw_group r a b).carrier` by
    ASM_SIMP_TAC bool_ss [sw_group_carrier, sw_points_member] >>
  `ECAffine ux uy<>ECAffine sx sy /\
   ECAffine ux uy<>(sw_group r a b).inv (ECAffine sx sy)` by
    metis_tac[pairing_eigen_fixed_separation] >>
  `(sw_group r a b).inv (ECAffine sx sy)=
     ECAffine sx (r.sum.inv sy)` by
    metis_tac[sw_group_inv, sw_neg_affine, sw_group_carrier] >>
  CCONTR_TAC >> `ux=sx` by fs[] >>
  `uy=sy \/ uy=r.sum.inv sy` by metis_tac[sw_same_x_on_curve] >>
  metis_tac[]
QED
