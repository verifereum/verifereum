(* Explicit intersection algebra for curve lines and vertical factors.
   pairing_line_intersection_elimination supplies polynomial elimination;
   pairing_factor_intersections_value identifies actual factor values, and
   pairing_factor_intersections_boundary gives their difference of finite
   intersection boundaries as the group boundary on a short-Weierstrass
   curve. Multiplicities are concrete lists, not assumed valuations. *)

Theory cryptoPairingGeometry
Ancestors
  cryptoPairingModel cryptoPairingReciprocity cryptoPairingOpposite
  cryptoPairingWords cryptoPairingDivisorEvaluation
  shortWeierstrass shortWeierstrassGroup field ring group ringLib
  integer arithmetic pred_set list
Libs
  ringLib intLib

val _ = Parse.hide "X";

Overload "+"[local] = ``ring_add (r:'a Ring)``
Overload "-"[local] = ``ring_sub (r:'a Ring)``
Overload "*"[local] = ``ring_mul (r:'a Ring)``
Overload "**"[local] = ``ring_pow (r:'a Ring)``

val RING_CLOSURE_TAC =
  ASM_SIMP_TAC bool_ss
    [RING_0, RING_1, RING_NEG, RING_ADD, RING_SUB, RING_MUL,
     RING_POW, RING_OF_NUM, RING_OF_INT];

val CURVE_RING_TAC = ringLib.RING_TAC THEN RING_CLOSURE_TAC;

fun USING_RING_TAC equations =
  ringLib.RING_USING_TAC equations THEN RING_CLOSURE_TAC;

val RING_DEEP_CLOSURE_TAC =
  REPEAT (FIRST
    [FIRST_ASSUM ACCEPT_TAC, MATCH_MP_TAC RING_SUB, MATCH_MP_TAC RING_MUL,
     MATCH_MP_TAC RING_ADD, MATCH_MP_TAC RING_NEG, MATCH_MP_TAC RING_POW,
     MATCH_MP_TAC RING_OF_NUM, CONJ_TAC]);

(* Exact elimination identities for the actual curve and line equations.
   These identify the finite intersection polynomials, with multiplicity;
   no abstract divisor or valuation assertion is assumed. *)
Theorem pairing_line_intersection_elimination:
  !(r:'a Ring) a b m c x1 x2 x3 x y.
  EVERY (\q. q IN ring_carrier r) [a;b;m;c;x1;x2;x3;x;y] /\
  pairing_cubic_split r a b m c x1 x2 x3 ==>
  y ** 2 - (x ** 3 + a * x + b) =
    (y - (m * x + c)) * (y + (m * x + c)) -
    (x - x1) * (x - x2) * (x - x3)
Proof
  simp[pairing_cubic_split_def, EVERY_DEF] >> CURVE_RING_TAC
QED

Theorem pairing_vertical_intersection_elimination:
  !(r:'a Ring) a b s t x y.
  EVERY (\q. q IN ring_carrier r) [a;b;s;t;x;y] /\
  t ** 2 = s ** 3 + a * s + b ==>
  y ** 2 - (x ** 3 + a * x + b) =
    (y - t) * (y + t) -
    (x - s) * (x ** 2 + x * s + s ** 2 + a)
Proof
  simp[EVERY_DEF] >> CURVE_RING_TAC
QED

(* In the projective Y=1 chart, s=X/Y and z=Z/Y satisfy
     z = s^3 + a*s*z^2 + b*z^3.
   The following are algebraic normalization certificates: after scaling
   the affine line by s^3, or the vertical by s^2, the displayed numerator
   has value 1 at (s,z)=(0,0).  They do not assign an affine evaluation to
   the point at infinity, nor postulate a local valuation theorem. *)
Theorem pairing_infinity_chart_unit:
  !(r:'a Ring) a b s z.
  EVERY (\q. q IN ring_carrier r) [a;b;s;z] /\
  z = s ** 3 + a * s * z ** 2 + b * z ** 3 ==>
  z * (ring_1 r - a * s * z - b * z ** 2) = s ** 3
Proof
  simp[EVERY_DEF] >> CURVE_RING_TAC
QED

Theorem pairing_infinity_chart_line:
  !(r:'a Ring) a b s z m c zi.
  EVERY (\q. q IN ring_carrier r) [a;b;s;z;m;c;zi] /\
  z = s ** 3 + a * s * z ** 2 + b * z ** 3 /\
  z * zi = ring_1 r ==>
  s ** 3 * (zi - (m * (s * zi) + c)) =
    (ring_1 r - a * s * z - b * z ** 2) *
    (ring_1 r - m * s - c * z)
Proof
  simp[EVERY_DEF] >> rpt strip_tac >>
  `z * (ring_1 r - a * s * z - b * z ** 2) = s ** 3` by
    (MP_TAC (Q.SPECL [`r`,`a`,`b`,`s`,`z`] pairing_infinity_chart_unit) >>
     ASM_SIMP_TAC bool_ss [EVERY_DEF]) >>
  USING_RING_TAC
    [``z * (ring_1 r - a * s * z - b * z ** 2) = s ** 3``,
     ``z * zi = ring_1 r``]
QED

Theorem pairing_infinity_chart_vertical:
  !(r:'a Ring) a b s z t zi.
  EVERY (\q. q IN ring_carrier r) [a;b;s;z;t;zi] /\
  z = s ** 3 + a * s * z ** 2 + b * z ** 3 /\
  z * zi = ring_1 r ==>
  s ** 2 * (s * zi - t) =
    (ring_1 r - a * s * z - b * z ** 2) - t * s ** 2
Proof
  simp[EVERY_DEF] >> rpt strip_tac >>
  `z * (ring_1 r - a * s * z - b * z ** 2) = s ** 3` by
    (MP_TAC (Q.SPECL [`r`,`a`,`b`,`s`,`z`] pairing_infinity_chart_unit) >>
     ASM_SIMP_TAC bool_ss [EVERY_DEF]) >>
  USING_RING_TAC
    [``z * (ring_1 r - a * s * z - b * z ** 2) = s ** 3``,
     ``z * zi = ring_1 r``]
QED

Theorem pairing_infinity_origin_units:
  !(r:'a Ring) a b m c t.
  EVERY (\q. q IN ring_carrier r) [a;b;m;c;t] ==>
  ring_1 r - a * ring_0 r * ring_0 r - b * ring_0 r ** 2 = ring_1 r /\
  (ring_1 r - a * ring_0 r * ring_0 r - b * ring_0 r ** 2) *
    (ring_1 r - m * ring_0 r - c * ring_0 r) = ring_1 r /\
  (ring_1 r - a * ring_0 r * ring_0 r - b * ring_0 r ** 2) -
    t * ring_0 r ** 2 = ring_1 r
Proof
  simp[EVERY_DEF] >> rpt strip_tac >> CURVE_RING_TAC
QED

Theorem pairing_line_zero_cubic:
  !(r:'a Ring) a b m c x1 x2 x3 x y.
  EVERY (\q. q IN ring_carrier r) [a;b;m;c;x1;x2;x3;x;y] /\
  pairing_cubic_split r a b m c x1 x2 x3 /\
  y ** 2 = x ** 3 + a * x + b /\
  y - (m * x + c) = ring_0 r ==>
  (x - x1) * (x - x2) * (x - x3) = ring_0 r
Proof
  simp[pairing_cubic_split_def, EVERY_DEF] >> CURVE_RING_TAC
QED

Theorem pairing_equal_square_factor:
  !(r:'a Ring) y t.
  EVERY (\q. q IN ring_carrier r) [y;t] /\ y ** 2 = t ** 2 ==>
  (y - t) * (y + t) = ring_0 r
Proof
  simp[EVERY_DEF] >> CURVE_RING_TAC
QED

Definition pairing_infinity_unit_def:
  pairing_infinity_unit (r:'a Ring) a b s z =
    ring_1 r - a * s * z - b * z ** 2
End

Definition pairing_intersection_local_numerator_def:
  (pairing_intersection_local_numerator (r:'a Ring) a b
     (PairingLineRoots m c x1 x2 x3) s z =
     pairing_infinity_unit r a b s z * (ring_1 r - m * s - c * z)) /\
  (pairing_intersection_local_numerator r a b
     (PairingVerticalRoots u v) s z =
     pairing_infinity_unit r a b s z - u * s ** 2) /\
  (pairing_intersection_local_numerator r a b PairingUnitRoots s z = ring_1 r)
End

Theorem pairing_intersection_local_carrier:
  EVERY (\q. q IN ring_carrier r) [a;b;s;z] /\
  pairing_intersection_valid (r:'a Ring) a b d ==>
  pairing_intersection_local_numerator r a b d s z IN ring_carrier r
Proof
  Cases_on `d` >>
  rw[pairing_intersection_valid_def, pairing_intersection_local_numerator_def,
     pairing_infinity_unit_def, EVERY_DEF] >>
  RING_DEEP_CLOSURE_TAC >> RING_CLOSURE_TAC
QED

Theorem pairing_intersection_local_origin:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_intersection_valid (r:'a Ring) a b d ==>
  pairing_intersection_local_numerator r a b d (ring_0 r) (ring_0 r) = ring_1 r
Proof
  Cases_on `d` >>
  rw[pairing_intersection_valid_def, pairing_intersection_local_numerator_def,
     pairing_infinity_unit_def, EVERY_DEF] >>
  USING_RING_TAC []
QED

Theorem pairing_intersection_local_normalization:
  EVERY (\q. q IN ring_carrier r) [a;b;s;z;zi] /\
  pairing_intersection_valid (r:'a Ring) a b d /\
  z = s ** 3 + a * s * z ** 2 + b * z ** 3 /\
  z * zi = ring_1 r ==>
  s ** LENGTH (pairing_intersection_roots r d) *
    pairing_intersection_value r d (s * zi,zi) =
  pairing_intersection_local_numerator r a b d s z
Proof
  Cases_on `d` >>
  simp[pairing_intersection_valid_def, pairing_intersection_local_numerator_def,
       pairing_infinity_unit_def, pairing_intersection_roots_def,
       pairing_intersection_value_def, EVERY_DEF] >>
  rpt strip_tac >>
  FIRST
    [irule pairing_infinity_chart_line >> ASM_SIMP_TAC bool_ss [EVERY_DEF],
     irule pairing_infinity_chart_vertical >> ASM_SIMP_TAC bool_ss [EVERY_DEF],
     USING_RING_TAC []]
QED

Theorem pairing_slope_cubic_split:
  !(r:'a Ring) u v s t a b m.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;a;b;m] /\
  v ** 2 = u ** 3 + a * u + b /\
  t - v = m * (s - u) /\
  m * (v + t) = u ** 2 + u * s + s ** 2 + a ==>
  pairing_cubic_split r a b m (v - m * u) u s (m ** 2 - u - s)
Proof
  simp[pairing_cubic_split_def, EVERY_DEF] >> rpt strip_tac >-
    USING_RING_TAC [] >-
    USING_RING_TAC
      [``t - v = m * (s - u)``,
       ``m * (v + t) = u ** 2 + u * s + s ** 2 + a``] >>
  USING_RING_TAC
    [``v ** 2 = u ** 3 + a * u + b``,
     ``t - v = m * (s - u)``,
     ``m * (v + t) = u ** 2 + u * s + s ** 2 + a``]
QED

Theorem pairing_chord_intercept:
  !(r:'a Ring) m u v x y.
  EVERY (\q. q IN ring_carrier r) [m;u;v;x;y] ==>
  pairing_ring_chord r m u v x y = y - (m * x + (v - m * u))
Proof
  simp[pairing_ring_chord_def, EVERY_DEF] >> CURVE_RING_TAC
QED

Theorem pairing_slope_root_ordinates:
  !(r:'a Ring) m u v s t w z.
  EVERY (\q. q IN ring_carrier r) [m;u;v;s;t;w;z] /\
  t - v = m * (s - u) /\ z = m * (u - w) - v ==>
  m * u + (v - m * u) = v /\
  m * s + (v - m * u) = t /\
  m * w + (v - m * u) = ring_neg r z
Proof
  simp[EVERY_DEF] >> rpt strip_tac >-
    USING_RING_TAC [] >-
    USING_RING_TAC [``t - v = m * (s - u)``] >>
  USING_RING_TAC [``z = m * (u - w) - v``]
QED

val _ = temp_overload_on ("+", ``(r:'a ring).sum.op``);
val _ = temp_overload_on
  ("-", ``\x y. (r:'a ring).sum.op x (r.sum.inv y)``);
val _ = temp_overload_on ("*", ``(r:'a ring).prod.op``);
val _ = temp_overload_on ("**", ``(r:'a ring).prod.exp``);

val FIELD_DIFFERENCE_ZERO =
  REWRITE_RULE [field_sub_def, ringTheory.ring_sub_def] field_sub_eq_zero;

Theorem pairing_intersection_zero_complete:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier /\
  sw_on_curve r a b (ECAffine x y) /\
  pairing_intersection_valid (toRing r) a b d /\
  pairing_intersection_value (toRing r) d (x,y) = r.sum.id ==>
  MEM (x,y) (pairing_intersection_roots (toRing r) d)
Proof
  Cases_on `d` >-
   (strip_tac >> rename1 `PairingLineRoots m c x1 x2 x3` >>
    fs[pairing_intersection_valid_def, pairing_intersection_value_def,
       sw_on_curve_ECAffine, sw_curve_rhs_def, EVERY_DEF,
       ringLibTheory.ring_sub,
       MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
    `(x - x1) * (x - x2) * (x - x3) = r.sum.id` by
      (MP_TAC (Q.SPECL
        [`toRing r`,`a`,`b`,`m`,`c`,`x1`,`x2`,`x3`,`x`,`y`]
        pairing_line_zero_cubic) >>
       ASM_SIMP_TAC bool_ss
         [EVERY_DEF, ringLibTheory.ring_sub,
          MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]) >>
    `(x - x1) IN r.carrier /\ (x - x2) IN r.carrier /\
     (x - x3) IN r.carrier` by
      ASM_SIMP_TAC bool_ss [field_add_element, field_neg_element] >>
    qpat_x_assum `(x - x1) * (x - x2) * (x - x3) = _` MP_TAC >>
    ASM_SIMP_TAC bool_ss
      [field_mult_eq_zero, field_mult_element, field_add_element,
       field_neg_element, FIELD_DIFFERENCE_ZERO] >>
    `y = m * x + c` by
      (qpat_x_assum `y - (m * x + c) = _` MP_TAC >>
       ASM_SIMP_TAC bool_ss
         [FIELD_DIFFERENCE_ZERO, field_add_element, field_mult_element]) >>
    strip_tac >>
    ASM_SIMP_TAC bool_ss
      [pairing_intersection_roots_def, MEM, pairTheory.PAIR_EQ,
       MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]) >-
   (strip_tac >> rename1 `PairingVerticalRoots s t` >>
    fs[pairing_intersection_valid_def, pairing_intersection_value_def,
       sw_on_curve_ECAffine, sw_curve_rhs_def, EVERY_DEF,
       ringLibTheory.ring_sub,
       MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
    `x = s` by
      (qpat_x_assum `x - s = _` MP_TAC >>
       ASM_SIMP_TAC bool_ss [FIELD_DIFFERENCE_ZERO]) >>
    `y ** 2 = t ** 2` by metis_tac[] >>
    `(y - t) * (y + t) = r.sum.id` by
      (MP_TAC (Q.SPECL [`toRing r`,`y`,`t`] pairing_equal_square_factor) >>
       ASM_SIMP_TAC bool_ss
         [EVERY_DEF, ringLibTheory.ring_sub,
          MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]) >>
    qpat_x_assum `(y - t) * (y + t) = _` MP_TAC >>
    ASM_SIMP_TAC bool_ss
      [field_mult_eq_zero, field_add_element, field_neg_element,
       FIELD_DIFFERENCE_ZERO, field_add_eq_zero,
       pairing_intersection_roots_def, MEM, pairTheory.PAIR_EQ,
       MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
    strip_tac >> ASM_SIMP_TAC bool_ss [field_neg_neg]) >>
  strip_tac >>
  fs[pairing_intersection_valid_def, pairing_intersection_value_def,
     pairing_intersection_roots_def, field_one_ne_zero,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  metis_tac[field_one_ne_zero]
QED

Theorem pairing_intersection_zero_iff:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier /\
  sw_on_curve r a b (ECAffine x y) /\
  pairing_intersection_valid (toRing r) a b d ==>
  (pairing_intersection_value (toRing r) d (x,y) = r.sum.id <=>
   MEM (x,y) (pairing_intersection_roots (toRing r) d))
Proof
  rpt strip_tac >> EQ_TAC >> strip_tac >-
    metis_tac[pairing_intersection_zero_complete] >>
  `pairing_intersection_value (toRing r) d (x,y) = ring_0 (toRing r)` by
    metis_tac[pairing_intersection_root_value] >>
  ASM_SIMP_TAC bool_ss
    [MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]
QED

Definition pairing_factor_intersections_def:
  (pairing_factor_intersections (r:'a ring) a b ECInfinity Q =
     (PairingUnitRoots,PairingUnitRoots)) /\
  (pairing_factor_intersections r a b (ECAffine u v) ECInfinity =
     (PairingUnitRoots,PairingUnitRoots)) /\
  (pairing_factor_intersections r a b (ECAffine u v) (ECAffine s t) =
     case sw_add r a b (ECAffine u v) (ECAffine s t) of
       ECInfinity => (PairingVerticalRoots u v,PairingUnitRoots)
     | ECAffine w z =>
         let m = sw_slope r a u v s t in
           (PairingLineRoots m (r.sum.op v (r.sum.inv (r.prod.op m u))) u s w,
            PairingVerticalRoots w z))
End

Definition pairing_intersection_points_def:
  pairing_intersection_points (r:'a Ring) d =
    MAP (\p. ECAffine (FST p) (SND p)) (pairing_intersection_roots r d)
End

val NATIVE_AFFINE_SLOPE =
  SIMP_RULE bool_ss [LET_THM, sw_on_curve_ECAffine]
    pairing_native_affine_slope_equations;

Theorem pairing_affine_factor_intersections_valid:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine w z ==>
  let m = sw_slope r a u v s t in
    pairing_intersection_valid (toRing r) a b
      (PairingLineRoots m (v - m * u) u s w) /\
    pairing_intersection_valid (toRing r) a b (PairingVerticalRoots w z)
Proof
  simp[LET_THM] >> strip_tac >>
  qabbrev_tac `m = sw_slope r a u v s t` >>
  `sw_on_curve r a b (ECAffine w z)` by
    metis_tac[sw_add_on_curve, sw_on_curve_ECAffine] >>
  `Field r /\ a IN r.carrier /\ b IN r.carrier /\
   u IN r.carrier /\ v IN r.carrier /\ s IN r.carrier /\ t IN r.carrier /\
   w IN r.carrier /\ z IN r.carrier /\
   v ** 2 = u ** 3 + a * u + b /\
   z ** 2 = w ** 3 + a * w + b` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine,
              sw_curve_rhs_def] >>
  `w = m ** 2 - u - s /\ z = m * (u - w) - v` by
    (simp[Abbr`m`] >>
     metis_tac[pairing_native_affine_sum_coordinates, LET_THM]) >>
  qunabbrev_tac `m` >>
  drule_all NATIVE_AFFINE_SLOPE >> strip_tac >>
  qabbrev_tac `m = sw_slope r a u v s t` >>
  `pairing_cubic_split (toRing r) a b m (v - m * u) u s w` by
    (MP_TAC (Q.SPECL
      [`toRing r`,`u`,`v`,`s`,`t`,`a`,`b`,`m`]
      pairing_slope_cubic_split) >>
     ASM_SIMP_TAC bool_ss
       [EVERY_DEF, ringLibTheory.ring_sub,
        MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]) >>
  ASM_SIMP_TAC bool_ss
    [pairing_intersection_valid_def, EVERY_DEF,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``),
     field_add_element, field_mult_element, field_neg_element] >>
  ASM_SIMP_TAC bool_ss
    [field_add_element, field_mult_element, field_neg_element,
     field_exp_element] >>
  ACCEPT_TAC
    (PURE_REWRITE_RULE
       [ASSUME ``z = m * (u - w) - v``,
        ASSUME ``w = m ** 2 - u - s``]
       (ASSUME ``z IN (r:'a ring).carrier``))
QED

Theorem pairing_factor_intersections_valid:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q ==>
  pairing_intersection_valid (toRing r) a b
    (FST (pairing_factor_intersections r a b P Q)) /\
  pairing_intersection_valid (toRing r) a b
    (SND (pairing_factor_intersections r a b P Q))
Proof
  strip_tac >> Cases_on `P` >> Cases_on `Q` >>
  ASM_SIMP_TAC bool_ss
    [pairing_factor_intersections_def, pairing_intersection_valid_def,
     pairTheory.FST, pairTheory.SND] >>
  rename1 `sw_add r a b (ECAffine u v) (ECAffine s t)` >>
  Cases_on `sw_add r a b (ECAffine u v) (ECAffine s t)` >-
   (`Field r` by metis_tac[ShortWeierstrassCurve_def] >>
    fs[sw_on_curve_ECAffine, sw_curve_rhs_def,
       pairing_intersection_valid_def, EVERY_DEF,
       MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]) >>
  drule_all
    (SIMP_RULE bool_ss [LET_THM] pairing_affine_factor_intersections_valid) >>
  simp[LET_THM]
QED

Theorem pairing_native_chord_intercept:
  Field (r:'a ring) /\ m IN r.carrier /\ u IN r.carrier /\ v IN r.carrier /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_affine_line r m u v x y =
  pairing_intersection_value (toRing r)
    (PairingLineRoots m (v - m * u) u s w) (x,y)
Proof
  rpt strip_tac >>
  MP_TAC (Q.SPECL [`toRing r`,`m`,`u`,`v`,`x`,`y`]
    pairing_chord_intercept) >>
  ASM_SIMP_TAC bool_ss
    [EVERY_DEF, pairing_ring_chord_def, pairing_affine_line_def,
     pairing_intersection_value_def, ringLibTheory.ring_sub,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]
QED

val NATIVE_AFFINE_COORDS =
  SIMP_RULE bool_ss [LET_THM] pairing_native_affine_sum_coordinates;

Theorem pairing_affine_chord_data:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine w z ==>
  let m = sw_slope r a u v s t in
    Field r /\ EVERY (\q. q IN r.carrier) [a;b;u;v;s;t;w;z;m] /\
    v ** 2 = u ** 3 + a * u + b /\
    z ** 2 = w ** 3 + a * w + b /\
    t - v = m * (s - u) /\
    m * (v + t) = u ** 2 + u * s + s ** 2 + a /\
    w = m ** 2 - u - s /\ z = m * (u - w) - v
Proof
  PURE_REWRITE_TAC [LET_THM] >> strip_tac >>
  `sw_on_curve r a b (ECAffine w z)` by
    metis_tac[sw_add_on_curve] >>
  `Field r /\ a IN r.carrier /\ b IN r.carrier /\
   u IN r.carrier /\ v IN r.carrier /\ s IN r.carrier /\ t IN r.carrier /\
   w IN r.carrier /\ z IN r.carrier /\
   v ** 2 = u ** 3 + a * u + b /\
   z ** 2 = w ** 3 + a * w + b` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine,
              sw_curve_rhs_def] >>
  BETA_TAC >>
  drule_all
    (SIMP_RULE bool_ss [LET_THM] pairing_native_affine_slope_equations) >>
  strip_tac >> drule_all NATIVE_AFFINE_COORDS >> strip_tac >>
  PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES] >> BETA_TAC >>
  REPEAT CONJ_TAC >> FIRST_ASSUM ACCEPT_TAC
QED

val SW_POINT_FINITE =
  METIS_PROVE [sw_point_distinct] ``ECAffine (x:'a) y <> ECInfinity``;

Theorem pairing_affine_sum_infinity:
  sw_add (r:'a ring) a b (ECAffine u v) (ECAffine s t) = ECInfinity <=>
  u = s /\ v = r.sum.inv t
Proof
  REWRITE_TAC [sw_add_def, LET_THM] >> BETA_TAC >>
  IF_CASES_TAC >> ASM_REWRITE_TAC [SW_POINT_FINITE]
QED

Theorem pairing_factor_intersections_value:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_factor r a b P Q x y =
    (pairing_intersection_value (toRing r)
       (FST (pairing_factor_intersections r a b P Q)) (x,y),
     pairing_intersection_value (toRing r)
       (SND (pairing_factor_intersections r a b P Q)) (x,y))
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  Cases_on `P` >> Cases_on `Q` >>
  ASM_SIMP_TAC std_ss
    [pairing_factor_intersections_def, pairing_factor_def,
     pairing_intersection_value_def,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  rename1 `sw_add r a b (ECAffine u v) (ECAffine s t)` >>
  simp[] >>
  Cases_on `sw_add r a b (ECAffine u v) (ECAffine s t)` >-
   (`u = s /\ v = r.sum.inv t` by
      metis_tac[pairing_affine_sum_infinity] >>
    simp[pairing_chord_def, pairing_vertical_def,
         pairing_intersection_value_def, LET_THM,
         ringLibTheory.ring_sub,
         MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]) >>
  rename1
    `sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine w z` >>
  simp[LET_THM] >>
  drule_all
    (SIMP_RULE bool_ss [LET_THM, EVERY_DEF] pairing_affine_chord_data) >>
  strip_tac >>
  `~(u = s /\ v = r.sum.inv t)` by
    (qpat_x_assum `sw_add _ _ _ _ _ = ECAffine w z` MP_TAC >>
     REWRITE_TAC [sw_add_def] >> IF_CASES_TAC >>
     ASM_REWRITE_TAC [sw_point_distinct]) >>
  conj_tac >-
   (ASM_SIMP_TAC bool_ss [pairing_chord_def] >>
    irule pairing_native_chord_intercept >> ASM_REWRITE_TAC []) >>
  ASM_SIMP_TAC bool_ss
    [pairing_vertical_def, pairing_intersection_value_def,
     ringLibTheory.ring_sub,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]
QED

val NATIVE_ROOT_ORDINATES =
  SIMP_RULE bool_ss
    [EVERY_DEF, ringLibTheory.ring_sub,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]
    (Q.SPECL [`toRing r`,`m`,`u`,`v`,`s`,`t`,`w`,`z`]
      pairing_slope_root_ordinates);

Theorem pairing_native_slope_root_points:
  Field (r:'a ring) /\
  EVERY (\q. q IN r.carrier) [m;u;v;s;t;w;z] /\
  t - v = m * (s - u) /\ z = m * (u - w) - v ==>
  pairing_intersection_points (toRing r)
    (PairingLineRoots m (v - m * u) u s w) =
  [ECAffine u v; ECAffine s t; sw_neg r (ECAffine w z)]
Proof
  PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES] >> BETA_TAC >>
  rpt strip_tac >>
  MP_TAC NATIVE_ROOT_ORDINATES >> ASM_SIMP_TAC bool_ss [] >> strip_tac >>
  PURE_REWRITE_TAC
    [pairing_intersection_points_def, pairing_intersection_roots_def,
     MAP, sw_neg_def,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  BETA_TAC >> PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
  PURE_REWRITE_TAC
    [ASSUME ``m * u + (v - m * u) = v``,
     ASSUME ``m * s + (v - m * u) = t``,
     ASSUME ``m * w + (v - m * u) = r.sum.inv (m * (u - w) - v)``] >>
  REFL_TAC
QED

Theorem pairing_factor_intersections_points:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q ==>
  pairing_intersection_points (toRing r)
    (FST (pairing_factor_intersections r a b P Q)) =
    (if P = ECInfinity \/ Q = ECInfinity then []
     else if sw_add r a b P Q = ECInfinity then [P;Q]
     else [P;Q;sw_neg r (sw_add r a b P Q)]) /\
  pairing_intersection_points (toRing r)
    (SND (pairing_factor_intersections r a b P Q)) =
    (if P = ECInfinity \/ Q = ECInfinity then []
     else if sw_add r a b P Q = ECInfinity then []
     else [sw_add r a b P Q;sw_neg r (sw_add r a b P Q)])
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  Cases_on `P` >> Cases_on `Q` >>
  simp[pairing_factor_intersections_def, pairing_intersection_points_def,
       pairing_intersection_roots_def, MAP, SW_POINT_FINITE] >>
  PURE_REWRITE_TAC [GSYM pairing_intersection_points_def] >>
  rename1 `sw_add r a b (ECAffine u v) (ECAffine s t)` >>
  Cases_on `sw_add r a b (ECAffine u v) (ECAffine s t)` >-
   (`u = s /\ v = r.sum.inv t` by
      metis_tac[pairing_affine_sum_infinity] >>
    `t IN r.carrier` by metis_tac[sw_on_curve_ECAffine] >>
    simp[pairing_intersection_points_def, pairing_intersection_roots_def,
         MAP, sw_neg_def, SW_POINT_FINITE, field_neg_neg,
         MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)]) >>
  rename1
    `sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine w z` >>
  simp[LET_THM, SW_POINT_FINITE] >>
  drule_all
    (SIMP_RULE bool_ss [LET_THM, EVERY_DEF] pairing_affine_chord_data) >>
  strip_tac >> conj_tac >-
   (MATCH_MP_TAC
      (PURE_REWRITE_RULE [sw_neg_def] pairing_native_slope_root_points) >>
    PURE_REWRITE_TAC [EVERY_DEF, AND_CLAUSES] >> BETA_TAC >>
    REPEAT CONJ_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
  PURE_REWRITE_TAC
    [pairing_intersection_points_def, pairing_intersection_roots_def,
     MAP, sw_neg_def,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  BETA_TAC >> PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >> REFL_TAC
QED

(* Actual finite intersection multiplicities, with infinity degree bookkeeping.
   The local polynomial certificates above fix leading coefficient one;
   this definition does not postulate a general valuation calculus. *)
Definition pairing_intersection_boundary_def:
  pairing_intersection_boundary (r:'a Ring) d X =
    integer$int_sub
      (pairing_point_divisor (pairing_intersection_points r d) X)
      (integer$int_mul
        (integer$int_of_num (LENGTH (pairing_intersection_points r d)))
        (pairing_delta ECInfinity X))
End

Theorem pairing_intersection_points_length:
  LENGTH (pairing_intersection_points (r:'a Ring) d) =
  LENGTH (pairing_intersection_roots r d)
Proof
  REWRITE_TAC [pairing_intersection_points_def, LENGTH_MAP]
QED

Theorem pairing_factor_intersections_boundary:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q ==>
  integer$int_sub
    (pairing_intersection_boundary (toRing r)
      (FST (pairing_factor_intersections r a b P Q)) X)
    (pairing_intersection_boundary (toRing r)
      (SND (pairing_factor_intersections r a b P Q)) X) =
  pairing_boundary (sw_group r a b) P Q X
Proof
  strip_tac >>
  MP_TAC pairing_factor_intersections_points >> ASM_REWRITE_TAC [] >>
  strip_tac >>
  Cases_on `P = ECInfinity` >-
   (gvs[pairing_intersection_boundary_def, pairing_boundary_def,
        sw_group_op, sw_group_id, sw_add_l_infinity,
        pairing_point_divisor_def, LENGTH] >>
    intLib.ARITH_TAC) >>
  Cases_on `Q = ECInfinity` >-
   (gvs[pairing_intersection_boundary_def, pairing_boundary_def,
        sw_group_op, sw_group_id, sw_add_r_infinity,
        pairing_point_divisor_def, LENGTH] >>
    intLib.ARITH_TAC) >>
  Cases_on `sw_add r a b P Q = ECInfinity` >>
  fs[pairing_intersection_boundary_def, pairing_boundary_def,
     sw_group_op, sw_group_id, pairing_point_divisor_def, LENGTH] >>
  intLib.ARITH_TAC
QED
