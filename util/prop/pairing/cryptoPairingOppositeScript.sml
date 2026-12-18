(* Chord symmetries including opposite and third-intersection cases.
   pairing_chord_third_intersection equates the chords through successive
   on-curve affine intersections when their sum is the negative of the
   third point; pairing_native_third_nonvertical rules out its exceptional
   opposite case under the stated short-Weierstrass hypotheses. *)

Theory cryptoPairingOpposite
Ancestors
  cryptoPairingModel shortWeierstrassGroup shortWeierstrass swAssocAlgebra
  ringLib field ring list
Libs
  ringLib

(* These identities use the monic-in-y mathematical line, not an executable
   projective line or a postulated cocycle.  The cubic calculation retains
   repeated intersections.  The native specialization proves that the
   second line is the reflected first line, including a final tangent. *)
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

Theorem pairing_opposite_cubic_algebra:
  !(r:'a Ring) u v s t a b m w x y.
  EVERY (\z. z IN ring_carrier r) [u;v;s;t;a;b;m;w;x;y] /\
  v ** 2 = u ** 3 + a * u + b /\
  y ** 2 = x ** 3 + a * x + b /\
  t - v = m * (s - u) /\
  m * (v + t) = u ** 2 + u * s + s ** 2 + a /\
  w = m ** 2 - u - s ==>
  ((y - v) - m * (x - u)) * ((y + v) + m * (x - u)) =
    (x - u) * (x - s) * (x - w)
Proof
  rpt gen_tac >> REWRITE_TAC[EVERY_DEF] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >>
  `m * (v + v) =
     u ** 2 + u * s + s ** 2 + a - m ** 2 * (s - u)` by
    USING_RING_TAC
      [``t - v = m * (s - u)``,
       ``m * (v + t) = u ** 2 + u * s + s ** 2 + a``] >>
  USING_RING_TAC
    [``v ** 2 = u ** 3 + a * u + b``,
     ``y ** 2 = x ** 3 + a * x + b``,
     ``m * (v + v) =
       u ** 2 + u * s + s ** 2 + a - m ** 2 * (s - u)``,
     ``w = m ** 2 - u - s``]
QED

Theorem pairing_opposite_secant_slope_algebra:
  !(r:'a Ring) u v s t m w z di.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;m;w;z;di] /\
  t - v = m * (s - u) /\ z = m * (u - w) - v /\
  (s - w) * di = ring_1 r ==>
  ((ring_neg r t) - z) * di = ring_neg r m
Proof
  simp[EVERY_DEF] >> CURVE_RING_TAC
QED

Theorem pairing_opposite_tangent_slope_algebra:
  !(r:'a Ring) u v s t a m w z di.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;a;m;w;z;di] /\
  t - v = m * (s - u) /\
  m * (v + t) = u ** 2 + u * s + s ** 2 + a /\
  w = m ** 2 - u - s /\ z = m * (u - w) - v /\ w = s /\
  (ring_of_num r 2 * z) * di = ring_1 r ==>
  (ring_of_num r 3 * w ** 2 + a) * di = ring_neg r m
Proof
  rpt gen_tac >> REWRITE_TAC[EVERY_DEF] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >> CURVE_RING_TAC
QED

Theorem pairing_opposite_reflected_line_algebra:
  !(r:'a Ring) u v m w z x y.
  EVERY (\q. q IN ring_carrier r) [u;v;m;w;z;x;y] /\
  z = m * (u - w) - v ==>
  (y - z) - (ring_neg r m) * (x - w) =
    (y + v) + m * (x - u)
Proof
  simp[EVERY_DEF] >> CURVE_RING_TAC
QED

Overload "+"[local] = ``(r:'a ring).sum.op``
Overload "-"[local] =
  ``\x y. (r:'a ring).sum.op x (r.sum.inv y)``
Overload "*"[local] = ``(r:'a ring).prod.op``
Overload "**"[local] = ``(r:'a ring).prod.exp``

(* This exports the native slope equations, which are local in the upstream
   group proof.  The same-x branch uses the actual tangent inverse equation;
   no inverse at zero is used. *)
Theorem pairing_native_slope_equations:
  ShortWeierstrassCurve (r:'a ring) a b /\
    sw_on_curve r a b (ECAffine x1 y1) /\
    sw_on_curve r a b (ECAffine x2 y2) /\
    ~(x1 = x2 /\ y1 = r.sum.inv y2) /\
  m = sw_slope r a x1 y1 x2 y2 ==>
  m IN r.carrier /\ y2 - y1 = m * (x2 - x1) /\
       m * (y1 + y2) = x1 ** 2 + x1 * x2 + x2 ** 2 + a
Proof
  strip_tac >> qpat_x_assum `m = _` SUBST_ALL_TAC >>
  `Field r /\ a IN r.carrier /\ b IN r.carrier /\
   x1 IN r.carrier /\ y1 IN r.carrier /\
   x2 IN r.carrier /\ y2 IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  Cases_on `x1 = x2` >-
    (`y2 = y1` by
       metis_tac[sw_same_x_on_curve, field_neg_neg,
                 sw_on_curve_ECAffine] >>
     gvs[] >>
     `r.prod.op (r.sum.exp r.prod.id 2) y1 IN r.carrier /\
      r.prod.op (r.sum.exp r.prod.id 2) y1 <> r.sum.id` by
       (conj_tac >-
          metis_tac[field_num_element, field_mult_element] >>
        `r.prod.op (r.sum.exp r.prod.id 2) y1 = r.sum.op y1 y1` by
          rw[field_num_2, field_mult_ladd, field_mult_lone] >>
        metis_tac[field_add_eq_zero]) >>
     drule_all sw_field_prod_inv >> strip_tac >>
     `r.prod.op
        (r.sum.op
          (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp x1 2)) a)
        (r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) y1))
        IN r.carrier` by
       metis_tac[field_mult_element, field_add_element,
                 field_num_element, field_exp_element] >>
     ASM_SIMP_TAC bool_ss [] >>
     MP_TAC (Q.SPECL
       [`toRing r`, `x1`, `y1`, `a`,
        `r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) y1)`,
        `r.prod.op
          (r.sum.op
            (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp x1 2)) a)
          (r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) y1))`]
       sw_tangent_equations_algebra) >>
     ASM_SIMP_TAC bool_ss
       [EVERY_DEF, ringLibTheory.ring_sub, sw_ring_ops,
        field_add_rneg, field_mult_rzero]) >>
  `r.sum.op x2 (r.sum.inv x1) IN r.carrier /\
   r.sum.op x2 (r.sum.inv x1) <> r.sum.id` by
    (conj_tac >-
       metis_tac[field_add_element, field_neg_element] >>
     spose_not_then strip_assume_tac >>
     `r.sum.inv x1 = r.sum.inv x2` by
       metis_tac[field_add_eq_zero, field_neg_element] >>
     metis_tac[field_neg_eq]) >>
  drule_all sw_field_prod_inv >> strip_tac >>
  ASM_SIMP_TAC bool_ss [sw_slope_def] >>
  `r.prod.op (r.sum.op y2 (r.sum.inv y1))
     (r.prod.inv (r.sum.op x2 (r.sum.inv x1))) IN r.carrier` by
    metis_tac[field_add_element, field_neg_element, field_mult_element] >>
  ASM_SIMP_TAC bool_ss [] >>
  `y1 ** 2 = x1 ** 3 + a * x1 + b /\
   y2 ** 2 = x2 ** 3 + a * x2 + b` by
    fs[sw_on_curve_ECAffine, sw_curve_rhs_def] >>
  MP_TAC (Q.SPECL
    [`toRing r`, `x1`, `y1`, `x2`, `y2`, `a`, `b`,
     `r.prod.inv (r.sum.op x2 (r.sum.inv x1))`,
     `r.prod.op (r.sum.op y2 (r.sum.inv y1))
       (r.prod.inv (r.sum.op x2 (r.sum.inv x1)))`]
    sw_secant_equations_algebra) >>
  ASM_SIMP_TAC bool_ss
    [EVERY_DEF, ringLibTheory.ring_sub, sw_ring_ops, sw_curve_rhs_def]
QED

Theorem pairing_native_opposite_sum:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q ==>
  sw_add r a b (sw_add r a b P Q) (sw_neg r Q) = P
Proof
  rpt strip_tac >>
  `P IN sw_points r a b /\ Q IN sw_points r a b /\
   sw_neg r Q IN sw_points r a b` by
    metis_tac[sw_points_member, sw_neg_on_curve] >>
  `sw_add r a b Q (sw_neg r Q) = ECInfinity` by
    metis_tac[sw_add_neg_r] >>
  metis_tac[sw_add_assoc, sw_add_r_infinity]
QED

Theorem pairing_native_opposite_nonvertical:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine w z ==>
  ~(u=s /\ v=r.sum.inv t) /\ ~(w=s /\ z=t)
Proof
  strip_tac >> conj_tac >-
    (spose_not_then strip_assume_tac >> fs[sw_add_def]) >>
  spose_not_then strip_assume_tac >>
  `sw_add r a b (ECAffine w z) (sw_neg r (ECAffine s t)) =
     ECAffine u v` by metis_tac[pairing_native_opposite_sum] >>
  `Field r /\ t IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  fs[sw_neg_def, sw_add_def, field_neg_neg] >>
  qpat_x_assum `w=s` SUBST_ALL_TAC >>
  qpat_x_assum `z=t` SUBST_ALL_TAC >> fs[]
QED

Theorem pairing_native_affine_slope_equations:
  ShortWeierstrassCurve (r:'a ring) a b /\
    sw_on_curve r a b (ECAffine x1 y1) /\
    sw_on_curve r a b (ECAffine x2 y2) /\
    sw_add r a b (ECAffine x1 y1) (ECAffine x2 y2) = ECAffine w z /\
  m = sw_slope r a x1 y1 x2 y2 ==>
  m IN r.carrier /\ y2 - y1 = m * (x2 - x1) /\
       m * (y1 + y2) = x1 ** 2 + x1 * x2 + x2 ** 2 + a
Proof
  metis_tac[pairing_native_opposite_nonvertical,
            pairing_native_slope_equations]
QED

Theorem pairing_native_affine_sum_coordinates:
  sw_add (r:'a ring) a (b:'a) (ECAffine u v) (ECAffine s t) =
      ECAffine w z /\
  m = sw_slope r a u v s t ==>
  w = m ** 2 - u - s /\ z = m * (u - w) - v
Proof
  strip_tac >> qpat_x_assum `m = _` SUBST_ALL_TAC >>
  pop_assum mp_tac >> simp[sw_add_def, LET_THM] >> IF_CASES_TAC >> simp[] >>
  strip_tac >> metis_tac[sw_add_x_def, sw_add_y_def]
QED

Theorem pairing_native_opposite_slope:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine w z ==>
  sw_slope r a w z s (r.sum.inv t) =
    r.sum.inv (sw_slope r a u v s t)
Proof
  strip_tac >> qabbrev_tac `m = sw_slope r a u v s t` >>
  `sw_on_curve r a b (ECAffine w z)` by
    metis_tac[sw_add_on_curve] >>
  `Field r /\ a IN r.carrier /\ b IN r.carrier /\
   u IN r.carrier /\ v IN r.carrier /\
   s IN r.carrier /\ t IN r.carrier /\
   w IN r.carrier /\ z IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `m IN r.carrier /\ t - v = m * (s - u) /\
   m * (v + t) = u ** 2 + u * s + s ** 2 + a` by
    metis_tac[pairing_native_affine_slope_equations, LET_THM] >>
  `w = m ** 2 - u - s /\ z = m * (u - w) - v` by
    metis_tac[pairing_native_affine_sum_coordinates, LET_THM] >>
  `~(w=s /\ z=t)` by metis_tac[pairing_native_opposite_nonvertical] >>
  `m = sw_slope r a u v s t` by metis_tac[markerTheory.Abbrev_def] >>
  PURE_ONCE_REWRITE_TAC
    [GSYM (ASSUME ``m = sw_slope r a u v s t``)] >>
  Cases_on `w=s` >-
    (`z = r.sum.inv t` by
       metis_tac[sw_same_x_on_curve, field_neg_neg] >>
     `z <> r.sum.inv z` by metis_tac[field_neg_neg] >>
     `r.prod.op (r.sum.exp r.prod.id 2) z IN r.carrier /\
      r.prod.op (r.sum.exp r.prod.id 2) z <> r.sum.id` by
       (conj_tac >-
          metis_tac[field_num_element, field_mult_element] >>
        `r.prod.op (r.sum.exp r.prod.id 2) z = r.sum.op z z` by
          metis_tac[field_num_2, field_mult_ladd, field_mult_lone,
                    field_one_element] >>
        metis_tac[field_add_eq_zero]) >>
     `r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) z) IN r.carrier /\
      r.prod.op (r.prod.op (r.sum.exp r.prod.id 2) z)
        (r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) z)) = r.prod.id` by
       metis_tac[sw_field_prod_inv] >>
     `r.prod.op
        (r.sum.op (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp w 2)) a)
        (r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) z)) = r.sum.inv m` by
       (MP_TAC (Q.SPECL
          [`toRing r`, `u`, `v`, `s`, `t`, `a`, `m`, `w`, `z`,
           `r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) z)`]
          pairing_opposite_tangent_slope_algebra) >>
        SIMP_TAC bool_ss
          [EVERY_DEF, ringLibTheory.ring_sub,
           MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
        metis_tac[]) >>
     metis_tac[sw_slope_tangent]) >>
  `r.sum.op s (r.sum.inv w) IN r.carrier /\
   r.sum.op s (r.sum.inv w) <> r.sum.id` by
    (conj_tac >-
       metis_tac[field_add_element, field_neg_element] >>
     metis_tac[field_sub_eq_zero, field_sub_def]) >>
  `r.prod.inv (r.sum.op s (r.sum.inv w)) IN r.carrier /\
   r.prod.op (r.sum.op s (r.sum.inv w))
     (r.prod.inv (r.sum.op s (r.sum.inv w))) = r.prod.id` by
    metis_tac[sw_field_prod_inv] >>
  `r.prod.op (r.sum.op (r.sum.inv t) (r.sum.inv z))
     (r.prod.inv (r.sum.op s (r.sum.inv w))) = r.sum.inv m` by
    (MP_TAC (Q.SPECL
       [`toRing r`, `u`, `v`, `s`, `t`, `m`, `w`, `z`,
        `r.prod.inv (r.sum.op s (r.sum.inv w))`]
       pairing_opposite_secant_slope_algebra) >>
     SIMP_TAC bool_ss
       [EVERY_DEF, ringLibTheory.ring_sub,
        MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
     metis_tac[]) >>
  metis_tac[sw_slope_secant]
QED

Theorem pairing_native_reflected_line:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine w z /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_affine_line r (sw_slope r a w z s (r.sum.inv t)) w z x y =
    (y + v) + (sw_slope r a u v s t) * (x - u)
Proof
  strip_tac >>
  `Field r /\ u IN r.carrier /\ v IN r.carrier /\
   w IN r.carrier /\ z IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine,
              sw_add_on_curve] >>
  `sw_slope r a u v s t IN r.carrier` by
    metis_tac[pairing_native_affine_slope_equations, LET_THM] >>
  `z = (sw_slope r a u v s t) * (u - w) - v` by
    metis_tac[pairing_native_affine_sum_coordinates, LET_THM] >>
  `sw_slope r a w z s (r.sum.inv t) =
     r.sum.inv (sw_slope r a u v s t)` by
    metis_tac[pairing_native_opposite_slope] >>
  PURE_REWRITE_TAC[pairing_affine_line_def] >>
  MP_TAC (Q.SPECL
    [`toRing r`, `u`, `v`, `sw_slope r a u v s t`, `w`, `z`, `x`, `y`]
    pairing_opposite_reflected_line_algebra) >>
  SIMP_TAC bool_ss
    [EVERY_DEF, ringLibTheory.ring_sub,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  metis_tac[]
QED

Theorem pairing_native_opposite_affine_product:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine w z /\
  sw_on_curve r a b (ECAffine x y) ==>
  (pairing_affine_line r (sw_slope r a u v s t) u v x y) *
  (pairing_affine_line r (sw_slope r a w z s (r.sum.inv t)) w z x y) =
    (x - u) * (x - s) * (x - w)
Proof
  strip_tac >>
  `Field r /\ a IN r.carrier /\ b IN r.carrier /\
   u IN r.carrier /\ v IN r.carrier /\
   s IN r.carrier /\ t IN r.carrier /\ w IN r.carrier /\
   x IN r.carrier /\ y IN r.carrier /\
   v ** 2 = u ** 3 + a * u + b /\
   y ** 2 = x ** 3 + a * x + b` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine,
              sw_add_on_curve, sw_curve_rhs_def] >>
  `sw_slope r a u v s t IN r.carrier /\
   t - v = (sw_slope r a u v s t) * (s - u) /\
   (sw_slope r a u v s t) * (v + t) =
     u ** 2 + u * s + s ** 2 + a` by
    metis_tac[pairing_native_affine_slope_equations, LET_THM] >>
  `w = (sw_slope r a u v s t) ** 2 - u - s` by
    metis_tac[pairing_native_affine_sum_coordinates, LET_THM] >>
  `pairing_affine_line r (sw_slope r a w z s (r.sum.inv t)) w z x y =
     (y + v) + (sw_slope r a u v s t) * (x - u)` by
    metis_tac[pairing_native_reflected_line] >>
  PURE_REWRITE_TAC[pairing_affine_line_def] >>
  MP_TAC (Q.SPECL
    [`toRing r`, `u`, `v`, `s`, `t`, `a`, `b`,
     `sw_slope r a u v s t`, `w`, `x`, `y`]
    pairing_opposite_cubic_algebra) >>
  SIMP_TAC bool_ss
    [EVERY_DEF, ringLibTheory.ring_sub,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  qpat_x_assum `pairing_affine_line _ _ _ _ _ _ = _`
    (MP_TAC o REWRITE_RULE[pairing_affine_line_def]) >>
  metis_tac[]
QED

Theorem pairing_opposite_affine_chords:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_on_curve r a b (ECAffine x y) ==>
  (pairing_chord r a (ECAffine u v) (ECAffine s t) x y) *
  (pairing_chord r a (sw_add r a b (ECAffine u v) (ECAffine s t))
    (sw_neg r (ECAffine s t)) x y) =
  (pairing_vertical r (ECAffine u v) x) *
  (pairing_vertical r (ECAffine s t) x) *
  (pairing_vertical r (sw_add r a b (ECAffine u v) (ECAffine s t)) x)
Proof
  strip_tac >>
  `Field r /\ u IN r.carrier /\ s IN r.carrier /\
   t IN r.carrier /\ x IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  Cases_on `sw_add r a b (ECAffine u v) (ECAffine s t)` >-
    (`u=s /\ v=r.sum.inv t` by
       (qpat_x_assum `sw_add _ _ _ _ _ = ECInfinity` mp_tac >>
        simp[sw_add_def] >> IF_CASES_TAC >> simp[]) >>
     ASM_SIMP_TAC bool_ss
       [pairing_chord_def, pairing_vertical_def, sw_neg_def,
        field_neg_neg, field_mult_rone, field_add_element,
        field_neg_element, field_mult_element]) >>
  rename1 `sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine w z` >>
  `~(u=s /\ v=r.sum.inv t) /\ ~(w=s /\ z=t)` by
    metis_tac[pairing_native_opposite_nonvertical] >>
  ASM_SIMP_TAC bool_ss
    [pairing_chord_def, pairing_vertical_def, sw_neg_def, field_neg_neg] >>
  metis_tac[pairing_native_opposite_affine_product]
QED

Theorem pairing_vertical_carrier:
  Field (r:'a ring) /\ sw_on_curve r a b P /\ x IN r.carrier ==>
  pairing_vertical r P x IN r.carrier
Proof
  Cases_on `P` >> simp[pairing_vertical_def, sw_on_curve_ECAffine] >>
  metis_tac[field_one_element, field_add_element, field_neg_element]
QED

Theorem pairing_vertical_neg:
  pairing_vertical (r:'a ring) (sw_neg r P) x = pairing_vertical r P x
Proof
  Cases_on `P` >> simp[pairing_vertical_def, sw_neg_def]
QED

(* No evaluation exclusions are needed for this cleared identity, and
   neither source point nor their sum is required to be affine. *)
Theorem pairing_opposite_chords:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  sw_on_curve r a b (ECAffine x y) ==>
  (pairing_chord r a P Q x y) *
  (pairing_chord r a (sw_add r a b P Q) (sw_neg r Q) x y) =
  (pairing_vertical r P x) * (pairing_vertical r Q x) *
  (pairing_vertical r (sw_add r a b P Q) x)
Proof
  strip_tac >>
  `Field r /\ x IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  Cases_on `P` >> Cases_on `Q` >| [
    ASM_SIMP_TAC bool_ss
      [sw_add_def, sw_neg_def, pairing_chord_def, pairing_vertical_def,
       field_one_element, field_mult_lone, field_mult_rone],
    rename1 `pairing_chord r a ECInfinity (ECAffine s t) x y` >>
    `s IN r.carrier /\ t IN r.carrier` by
      metis_tac[sw_on_curve_ECAffine] >>
    ASM_SIMP_TAC bool_ss
      [sw_add_def, sw_neg_def, pairing_chord_def, pairing_vertical_def,
       field_neg_neg, field_one_element, field_mult_lone,
       field_add_element, field_neg_element],
    rename1 `pairing_chord r a (ECAffine u v) ECInfinity x y` >>
    `u IN r.carrier` by metis_tac[sw_on_curve_ECAffine] >>
    ASM_SIMP_TAC bool_ss
      [sw_add_def, sw_neg_def, pairing_chord_def, pairing_vertical_def,
       field_one_element, field_mult_rone,
       field_add_element, field_neg_element],
    metis_tac[pairing_opposite_affine_chords]
  ]
QED

Theorem pairing_chord_infinite_sum:
  sw_add (r:'a ring) a (b:'a) P Q = ECInfinity ==>
  pairing_chord r a P Q x y = pairing_vertical r Q x
Proof
  Cases_on `P` >> Cases_on `Q` >>
  simp[sw_add_def, pairing_chord_def, pairing_vertical_def] >>
  IF_CASES_TAC >> simp[] >> strip_tac >> fs[]
QED

Theorem pairing_factor_opposite_self:
  ShortWeierstrassCurve (r:'a ring) a b /\ sw_on_curve r a b Q ==>
  pairing_factor r a b Q (sw_neg r Q) x y =
    (pairing_vertical r Q x,r.prod.id)
Proof
  Cases_on `Q` >>
  simp[pairing_factor_def, pairing_chord_def, pairing_vertical_def,
       sw_neg_def, sw_add_def] >>
  strip_tac >> `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  fs[sw_on_curve_ECAffine, field_neg_neg] >> simp[pairing_vertical_def]
QED

(* Canonical unit factors at infinity are handled before evaluation.  This
   cleared statement therefore applies even where a denominator vanishes. *)
Theorem pairing_opposite_factors_cleared:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  sw_on_curve r a b (ECAffine x y) ==>
  (FST (pairing_factor r a b P Q x y)) *
  (FST (pairing_factor r a b (sw_add r a b P Q) (sw_neg r Q) x y)) =
  (pairing_vertical r Q x) *
  ((SND (pairing_factor r a b P Q x y)) *
   (SND (pairing_factor r a b (sw_add r a b P Q) (sw_neg r Q) x y)))
Proof
  strip_tac >>
  `Field r /\ x IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `sw_on_curve r a b (sw_add r a b P Q)` by
    metis_tac[sw_add_on_curve] >>
  `pairing_vertical r P x IN r.carrier /\
   pairing_vertical r Q x IN r.carrier /\
   pairing_vertical r (sw_add r a b P Q) x IN r.carrier` by
    metis_tac[pairing_vertical_carrier] >>
  Cases_on `P=ECInfinity` >-
    ASM_SIMP_TAC bool_ss
      [sw_add_l_infinity, pairing_factor_infinity,
       pairing_factor_opposite_self, pairTheory.FST, pairTheory.SND,
       field_mult_lone, field_mult_rone, field_one_element] >>
  Cases_on `Q=ECInfinity` >-
    ASM_SIMP_TAC bool_ss
      [sw_add_r_infinity, sw_neg_infinity, pairing_factor_infinity,
       pairing_vertical_def, pairTheory.FST, pairTheory.SND,
       field_mult_lone, field_mult_rone, field_one_element] >>
  Cases_on `sw_add r a b P Q=ECInfinity` >-
    (`pairing_chord r a P Q x y = pairing_vertical r Q x` by
       metis_tac[pairing_chord_infinite_sum] >>
     ASM_SIMP_TAC bool_ss
       [pairing_factor_def, pairing_vertical_def,
        pairTheory.FST, pairTheory.SND, field_mult_lone,
        field_mult_rone, field_one_element]) >>
  `sw_neg r Q <> ECInfinity` by
    (Cases_on `Q` >> fs[sw_neg_def]) >>
  `sw_add r a b (sw_add r a b P Q) (sw_neg r Q) = P` by
    metis_tac[pairing_native_opposite_sum] >>
  `pairing_chord r a P Q x y *
   pairing_chord r a (sw_add r a b P Q) (sw_neg r Q) x y =
   pairing_vertical r P x * pairing_vertical r Q x *
   pairing_vertical r (sw_add r a b P Q) x` by
    metis_tac[pairing_opposite_chords] >>
  ASM_SIMP_TAC bool_ss
    [pairing_factor_def, pairTheory.FST, pairTheory.SND,
     field_mult_assoc, field_mult_comm, field_mult_element] >>
  irule field_mult_assoc_comm >> ASM_REWRITE_TAC[]
QED

Theorem pairing_fraction_cancel_value:
  Field (r:'a ring) /\ v IN r.carrier /\ d IN ring_nonzero r /\
  n = v * d ==>
  pairing_fraction_value r (n,d) = SOME v
Proof
  strip_tac >>
  `d IN r.carrier /\ d <> r.sum.id` by metis_tac[field_nonzero_eq] >>
  `n IN r.carrier` by metis_tac[field_mult_element] >>
  `v * d * Inv r d = v` by metis_tac[field_mult_rinv_assoc] >>
  ASM_SIMP_TAC bool_ss [pairing_fraction_value_def]
QED

Theorem pairing_fraction_mul_cancel_value:
  Field (r:'a ring) /\ v IN r.carrier /\
  SND f IN ring_nonzero r /\ SND h IN ring_nonzero r /\
  (FST f) * (FST h) = v * ((SND f) * (SND h)) ==>
  pairing_fraction_value r (pairing_fraction_mul r f h) = SOME v
Proof
  PairCases_on `f` >> PairCases_on `h` >>
  simp[pairing_fraction_mul_def] >>
  metis_tac[pairing_fraction_cancel_value, field_mult_nonzero]
QED

(* Only actual denominators are excluded.  Numerators may vanish; no
   geometric meaning is assigned to HOL's total inverse at zero. *)
Theorem pairing_opposite_factors_value:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  sw_on_curve r a b (ECAffine x y) /\
  SND (pairing_factor r a b P Q x y) IN ring_nonzero r /\
  SND (pairing_factor r a b (sw_add r a b P Q) (sw_neg r Q) x y)
    IN ring_nonzero r ==>
  pairing_fraction_value r
    (pairing_fraction_mul r
      (pairing_factor r a b P Q x y)
      (pairing_factor r a b (sw_add r a b P Q) (sw_neg r Q) x y)) =
    SOME (pairing_vertical r Q x)
Proof
  strip_tac >>
  `Field r /\ x IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `pairing_vertical r Q x IN r.carrier` by
    metis_tac[pairing_vertical_carrier] >>
  metis_tac[pairing_fraction_mul_cancel_value,
            pairing_opposite_factors_cleared]
QED

Theorem pairing_opposite_regular_values:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  sw_on_curve r a b (ECAffine x y) /\
  pairing_fraction_regular r (pairing_factor r a b P Q x y) /\
  pairing_fraction_regular r
    (pairing_factor r a b (sw_add r a b P Q) (sw_neg r Q) x y) /\
  pairing_fraction_value r (pairing_factor r a b P Q x y) = SOME g1 /\
  pairing_fraction_value r
    (pairing_factor r a b (sw_add r a b P Q) (sw_neg r Q) x y) =
    SOME g2 ==>
  g1 * g2 = pairing_vertical r Q x
Proof
  strip_tac >> `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  `pairing_fraction_value r
     (pairing_fraction_mul r (pairing_factor r a b P Q x y)
       (pairing_factor r a b (sw_add r a b P Q) (sw_neg r Q) x y)) =
     SOME (g1 * g2)` by metis_tac[pairing_fraction_mul_value] >>
  `SND (pairing_factor r a b P Q x y) IN ring_nonzero r /\
   SND (pairing_factor r a b (sw_add r a b P Q) (sw_neg r Q) x y)
     IN ring_nonzero r` by metis_tac[pairing_fraction_regular_def] >>
  metis_tac[pairing_opposite_factors_value, optionTheory.SOME_11]
QED

Theorem pairing_secant_slope_unique_algebra:
  !(r:'a Ring) u v s t m n di.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;m;n;di] /\
  ring_sub r t v = ring_mul r m (ring_sub r s u) /\
  ring_sub r v t = ring_mul r n (ring_sub r u s) /\
  ring_mul r (ring_sub r s u) di = ring_1 r ==>
  n=m
Proof
  simp[EVERY_DEF] >> CURVE_RING_TAC
QED

Theorem pairing_native_slope_symmetry:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  ~(u=s /\ v=r.sum.inv t) ==>
  sw_slope r a u v s t = sw_slope r a s t u v
Proof
  strip_tac >>
  `Field r /\ u IN r.carrier /\ v IN r.carrier /\
   s IN r.carrier /\ t IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `~(s=u /\ t=r.sum.inv v)` by metis_tac[field_neg_neg] >>
  Cases_on `u=s` >-
    (`v=t` by metis_tac[sw_same_x_on_curve] >> metis_tac[]) >>
  `sw_slope r a u v s t IN r.carrier /\
   t - v = (sw_slope r a u v s t) * (s - u) /\
   sw_slope r a s t u v IN r.carrier /\
   v - t = (sw_slope r a s t u v) * (u - s)` by
    metis_tac[pairing_native_slope_equations, LET_THM] >>
  `r.sum.op s (r.sum.inv u) IN r.carrier /\
   r.sum.op s (r.sum.inv u) <> r.sum.id` by
    metis_tac[field_sub_eq_zero, field_sub_def,
              field_add_element, field_neg_element] >>
  `r.prod.inv (r.sum.op s (r.sum.inv u)) IN r.carrier /\
   r.prod.op (r.sum.op s (r.sum.inv u))
     (r.prod.inv (r.sum.op s (r.sum.inv u))) = r.prod.id` by
    metis_tac[sw_field_prod_inv] >>
  MP_TAC (Q.SPECL
    [`toRing r`, `u`, `v`, `s`, `t`, `sw_slope r a u v s t`,
     `sw_slope r a s t u v`, `r.prod.inv (r.sum.op s (r.sum.inv u))`]
    pairing_secant_slope_unique_algebra) >>
  SIMP_TAC bool_ss
    [EVERY_DEF, ringLibTheory.ring_sub,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  metis_tac[]
QED

(* A second reflection recovers the original slope.  This is valid for
   repeated intersections as well as three distinct intersections. *)
Theorem pairing_native_third_slope:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_on_curve r a b (ECAffine h k) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) =
    ECAffine h (r.sum.inv k) ==>
  sw_slope r a u v h k = sw_slope r a u v s t
Proof
  strip_tac >>
  `Field r /\ k IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `sw_on_curve r a b (ECAffine s (r.sum.inv t)) /\
   sw_on_curve r a b (ECAffine h (r.sum.inv k))` by
    metis_tac[sw_neg_on_curve, sw_neg_def] >>
  `sw_add r a b (ECAffine h (r.sum.inv k))
     (ECAffine s (r.sum.inv t)) = ECAffine u v` by
    metis_tac[pairing_native_opposite_sum, sw_neg_def] >>
  `sw_add r a b (ECAffine s (r.sum.inv t))
     (ECAffine h (r.sum.inv k)) = ECAffine u v` by
    metis_tac[sw_add_comm, sw_points_member] >>
  `sw_slope r a u v s t IN r.carrier` by
    metis_tac[pairing_native_affine_slope_equations, LET_THM] >>
  `sw_slope r a h (r.sum.inv k) s (r.sum.inv t) =
     r.sum.inv (sw_slope r a u v s t)` by
    metis_tac[pairing_native_opposite_slope] >>
  `~(h=s /\ r.sum.inv k=r.sum.inv (r.sum.inv t))` by
    metis_tac[pairing_native_opposite_nonvertical] >>
  `sw_slope r a h (r.sum.inv k) s (r.sum.inv t) =
     sw_slope r a s (r.sum.inv t) h (r.sum.inv k)` by
    metis_tac[pairing_native_slope_symmetry] >>
  `sw_slope r a u v h (r.sum.inv (r.sum.inv k)) =
     r.sum.inv (sw_slope r a s (r.sum.inv t) h (r.sum.inv k))` by
    metis_tac[pairing_native_opposite_slope] >>
  metis_tac[field_neg_neg]
QED

Theorem pairing_line_origin_algebra:
  !(r:'a Ring) u v s t m x y.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;m;x;y] /\
  ring_sub r t v = ring_mul r m (ring_sub r s u) ==>
  ring_sub r (ring_sub r y v) (ring_mul r m (ring_sub r x u)) =
    ring_sub r (ring_sub r y t) (ring_mul r m (ring_sub r x s))
Proof
  simp[EVERY_DEF] >> CURVE_RING_TAC
QED

Theorem pairing_native_line_symmetry:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  ~(u=s /\ v=r.sum.inv t) /\ x IN r.carrier /\ y IN r.carrier ==>
  pairing_affine_line r (sw_slope r a u v s t) u v x y =
    pairing_affine_line r (sw_slope r a s t u v) s t x y
Proof
  strip_tac >>
  `Field r /\ u IN r.carrier /\ v IN r.carrier /\
   s IN r.carrier /\ t IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `sw_slope r a u v s t IN r.carrier /\
   t - v = (sw_slope r a u v s t) * (s - u)` by
    metis_tac[pairing_native_slope_equations, LET_THM] >>
  `sw_slope r a u v s t = sw_slope r a s t u v` by
    metis_tac[pairing_native_slope_symmetry] >>
  PURE_REWRITE_TAC[pairing_affine_line_def] >>
  MP_TAC (Q.SPECL
    [`toRing r`, `u`, `v`, `s`, `t`, `sw_slope r a u v s t`, `x`, `y`]
    pairing_line_origin_algebra) >>
  SIMP_TAC bool_ss
    [EVERY_DEF, ringLibTheory.ring_sub,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  metis_tac[]
QED

Theorem pairing_native_third_nonvertical:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) =
    ECAffine h (r.sum.inv k) ==>
  ~(s=h /\ t=r.sum.inv k)
Proof
  strip_tac >> spose_not_then strip_assume_tac >>
  `sw_add r a b
     (sw_add r a b (ECAffine u v) (ECAffine s t))
     (sw_neg r (ECAffine s t)) = ECAffine u v` by
    metis_tac[pairing_native_opposite_sum] >>
  `sw_add r a b (ECAffine s t) (sw_neg r (ECAffine s t)) =
     ECInfinity` by metis_tac[sw_add_neg_r, sw_points_member] >>
  `ECAffine u v = ECInfinity` by metis_tac[] >> fs[]
QED

(* The total-sum-at-infinity degeneracy: cyclic monic chords coincide.
   The theorem needs no distinct-point hypothesis and permits a tangent
   as either chord.  Evaluation need only have field coordinates. *)
Theorem pairing_chord_third_intersection:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_on_curve r a b (ECAffine h k) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) =
    sw_neg r (ECAffine h k) /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_chord r a (ECAffine u v) (ECAffine s t) x y =
    pairing_chord r a (ECAffine s t) (ECAffine h k) x y
Proof
  strip_tac >>
  `sw_add r a b (ECAffine u v) (ECAffine s t) =
     ECAffine h (r.sum.inv k)` by metis_tac[sw_neg_def] >>
  `sw_add r a b (ECAffine s t) (ECAffine u v) =
     ECAffine h (r.sum.inv k)` by
    metis_tac[sw_add_comm, sw_points_member] >>
  `~(u=s /\ v=r.sum.inv t)` by
    metis_tac[pairing_native_opposite_nonvertical] >>
  `~(s=h /\ t=r.sum.inv k)` by
    metis_tac[pairing_native_third_nonvertical] >>
  `sw_slope r a s t h k = sw_slope r a s t u v` by
    metis_tac[pairing_native_third_slope] >>
  `pairing_affine_line r (sw_slope r a u v s t) u v x y =
     pairing_affine_line r (sw_slope r a s t u v) s t x y` by
    metis_tac[pairing_native_line_symmetry] >>
  ASM_SIMP_TAC bool_ss [pairing_chord_def]
QED
