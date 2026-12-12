(* Geometric chord/vertical factors satisfy a cocycle identity on a
   short-Weierstrass curve. pairing_factor_cocycle_cleared is the cleared
   identity; pairing_factor_cocycle_value and
   pairing_factor_cocycle_regular_values obtain evaluated identities under
   nonzero-denominator or regularity hypotheses, rather than assuming them. *)

Theory cryptoPairingCocycle
Ancestors
  cryptoPairingModel cryptoPairingOpposite cryptoPairingTangent
  cryptoPairingReciprocity
  shortWeierstrassGroup shortWeierstrass ringLib field ring list arithmetic
Libs
  ringLib

Overload "+"[local] = ``(r:'a ring).sum.op``
Overload "-"[local] = ``\x y. (r:'a ring).sum.op x (r.sum.inv y)``
Overload "*"[local] = ``(r:'a ring).prod.op``
Overload "**"[local] = ``(r:'a ring).prod.exp``

Theorem pairing_chord_symmetry:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_chord r a P Q x y = pairing_chord r a Q P x y
Proof
  Cases_on `P` >-
    (Cases_on `Q` >> SIMP_TAC bool_ss [pairing_chord_def]) >>
  rename1 `ECAffine u v` >> Cases_on `Q` >-
    SIMP_TAC bool_ss [pairing_chord_def] >>
  rename1 `pairing_chord r a (ECAffine u v) (ECAffine s t) x y` >>
  strip_tac >>
  `Field r /\ v IN r.carrier /\ t IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `((u=s /\ v=r.sum.inv t) <=> (s=u /\ t=r.sum.inv v))` by
    metis_tac[field_neg_neg] >>
  Cases_on `u=s /\ v=r.sum.inv t` >-
    fs[pairing_chord_def, pairing_vertical_def] >>
  ASM_SIMP_TAC bool_ss [pairing_chord_def] >>
  metis_tac[pairing_native_line_symmetry]
QED

Theorem pairing_factor_symmetry:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_factor r a b P Q x y = pairing_factor r a b Q P x y
Proof
  strip_tac >>
  `sw_add r a b P Q = sw_add r a b Q P` by
    metis_tac[sw_add_comm, sw_points_member] >>
  `pairing_chord r a P Q x y = pairing_chord r a Q P x y` by
    metis_tac[pairing_chord_symmetry] >>
  ASM_SIMP_TAC bool_ss [pairing_factor_def] >> metis_tac[]
QED

(* Equality of actual values requires only nonzero denominators. *)
Theorem pairing_fraction_cross_value:
  Field (r:'a ring) /\ FST f IN r.carrier /\ FST h IN r.carrier /\
  SND f IN ring_nonzero r /\ SND h IN ring_nonzero r /\
  FST f * SND h = FST h * SND f ==>
  pairing_fraction_value r f = pairing_fraction_value r h
Proof
  PairCases_on `f` >> PairCases_on `h` >> simp[] >> strip_tac >>
  `f1 IN r.carrier /\ h1 IN r.carrier /\ h1 <> r.sum.id` by
    metis_tac[field_nonzero_eq] >>
  `Inv r h1 IN r.carrier` by
    metis_tac[field_inv_element, field_nonzero_eq] >>
  `h0 * Inv r h1 IN r.carrier` by metis_tac[field_mult_element] >>
  `f0 * h1 * Inv r h1 = h0 * Inv r h1 * f1` by
    (ASM_REWRITE_TAC[] >> ASM_SIMP_TAC bool_ss [field_mult_assoc] >>
     AP_TERM_TAC >> irule field_mult_comm >> ASM_REWRITE_TAC[]) >>
  `f0 = h0 * Inv r h1 * f1` by metis_tac[field_mult_rinv_assoc] >>
  `pairing_fraction_value r (f0,f1) = SOME (h0 * Inv r h1)` by
    (irule pairing_fraction_cancel_value >> ASM_REWRITE_TAC[]) >>
  ASM_SIMP_TAC bool_ss [pairing_fraction_value_def]
QED

Theorem pairing_native_tangent_derivative:
  Field (r:'a ring) /\ a IN r.carrier /\ h IN r.carrier /\
  j IN r.carrier /\ r.prod.op (r.sum.exp r.prod.id 2) j <> r.sum.id ==>
  sw_slope r a h j h j * (r.prod.op (r.sum.exp r.prod.id 2) j) =
    r.sum.op (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp h 2)) a
Proof
  strip_tac >>
  `r.prod.op (r.sum.exp r.prod.id 2) j IN r.carrier` by
    metis_tac[field_num_element, field_mult_element] >>
  `r.sum.op (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp h 2)) a
     IN r.carrier` by
    metis_tac[field_num_element, field_exp_element, field_mult_element,
              field_add_element] >>
  drule_all sw_field_prod_inv >> strip_tac >>
  SIMP_TAC bool_ss [sw_slope_def] >>
  `r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) j) *
     (r.prod.op (r.sum.exp r.prod.id 2) j) = r.prod.id` by
    metis_tac[field_mult_comm] >>
  ASM_SIMP_TAC bool_ss [field_mult_assoc, field_mult_rone]
QED

(* No restriction on source order: the final addition can be a tangent. *)
Theorem pairing_native_slope_product:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_on_curve r a b (ECAffine w z) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine ax ay /\
  sw_add r a b (ECAffine s t) (ECAffine w z) = ECAffine bx by /\
  sw_add r a b (ECAffine ax ay) (ECAffine w z) = ECAffine cx cy ==>
  let m = sw_slope r a u v s t;
      n = sw_slope r a s t w z;
      l = sw_slope r a ax ay w z
  in (m - n) * (m + l) = u - w
Proof
  SIMP_TAC bool_ss [LET_THM] >> strip_tac >>
  qabbrev_tac `m = sw_slope r a u v s t` >>
  qabbrev_tac `n = sw_slope r a s t w z` >>
  qabbrev_tac `l = sw_slope r a ax ay w z` >>
  `sw_on_curve r a b (ECAffine ax ay)` by
    metis_tac[sw_add_on_curve] >>
  `Field r /\ a IN r.carrier /\
   u IN r.carrier /\ v IN r.carrier /\
   s IN r.carrier /\ t IN r.carrier /\
   w IN r.carrier /\ z IN r.carrier /\
   ax IN r.carrier /\ ay IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `m IN r.carrier /\ t - v = m * (s - u) /\
   m * (v + t) = u ** 2 + u * s + s ** 2 + a /\
   n IN r.carrier /\ z - t = n * (w - s) /\
   n * (t + z) = s ** 2 + s * w + w ** 2 + a /\
   l IN r.carrier /\ z - ay = l * (w - ax)` by
    (RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
     metis_tac[pairing_native_affine_slope_equations, LET_THM]) >>
  `ax = m ** 2 - u - s /\ ay = m * (u - ax) - v` by
    (RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
     metis_tac[pairing_native_affine_sum_coordinates, LET_THM]) >>
  Cases_on `w = ax` >-
    (`~(ax = w /\ ay = r.sum.inv z)` by
       metis_tac[pairing_native_opposite_nonvertical] >>
     `z = ay` by metis_tac[sw_same_x_on_curve] >>
     `r.prod.op (r.sum.exp r.prod.id 2) ay = r.sum.op ay ay` by
       (qpat_x_assum `ay = _` (K ALL_TAC) >>
        qpat_x_assum `ax = _` (K ALL_TAC) >>
        ASM_SIMP_TAC bool_ss
          [field_num_2, field_mult_ladd, field_mult_lone,
           field_one_element]) >>
     `r.prod.op (r.sum.exp r.prod.id 2) ay IN r.carrier /\
      r.prod.op (r.sum.exp r.prod.id 2) ay <> r.sum.id` by
       (conj_tac >- metis_tac[field_num_element, field_mult_element] >>
        metis_tac[field_add_eq_zero]) >>
     `r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) ay) IN r.carrier /\
      r.prod.op (r.prod.op (r.sum.exp r.prod.id 2) ay)
        (r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) ay)) =
          r.prod.id` by metis_tac[sw_field_prod_inv] >>
     `l * (r.prod.op (r.sum.exp r.prod.id 2) ay) =
      r.sum.op (r.prod.op (r.sum.exp r.prod.id 3) (r.prod.exp ax 2)) a` by
       (RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
        metis_tac[pairing_native_tangent_derivative]) >>
     MP_TAC (Q.SPECL
       [`toRing r`, `u`, `v`, `s`, `t`, `a`, `m`, `n`, `l`, `ax`, `ay`,
        `r.prod.inv (r.prod.op (r.sum.exp r.prod.id 2) ay)`]
       pairing_final_tangent_slope_product) >>
     SIMP_TAC bool_ss
       [EVERY_DEF, ringLibTheory.ring_sub,
        MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
     metis_tac[]) >>
  `r.sum.op w (r.sum.inv ax) IN r.carrier /\
   r.sum.op w (r.sum.inv ax) <> r.sum.id` by
    metis_tac[field_sub_eq_zero, field_sub_def, field_add_element,
              field_neg_element] >>
  `r.prod.inv (r.sum.op w (r.sum.inv ax)) IN r.carrier /\
   r.prod.op (r.sum.op w (r.sum.inv ax))
     (r.prod.inv (r.sum.op w (r.sum.inv ax))) = r.prod.id` by
    metis_tac[sw_field_prod_inv] >>
  MP_TAC (Q.SPECL
    [`toRing r`, `u`, `v`, `s`, `t`, `w`, `z`, `a`, `m`, `n`, `l`,
     `ax`, `ay`, `r.prod.inv (r.sum.op w (r.sum.inv ax))`]
    pairing_slope_product_coordinates_algebra) >>
  SIMP_TAC bool_ss
    [EVERY_DEF, ringLibTheory.ring_sub,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  metis_tac[]
QED

Overload "+"[local] = ``ring_add (r:'a Ring)``
Overload "-"[local] = ``ring_sub (r:'a Ring)``
Overload "*"[local] = ``ring_mul (r:'a Ring)``

Theorem pairing_reversed_products_algebra:
  !(r:'a Ring) m n l k u w.
  EVERY (\q. q IN ring_carrier r) [m;n;l;k;u;w] /\
  (m - n) * (m + l) = u - w /\
  (n - m) * (n + k) = w - u ==>
  (m - n) * ((k - l) - (m - n)) = ring_0 r
Proof
  simp[EVERY_DEF] >> ringLib.RING_TAC >>
  ASM_SIMP_TAC bool_ss
    [RING_0, RING_1, RING_NEG, RING_ADD, RING_SUB, RING_MUL, RING_POW]
QED

Theorem pairing_equal_slopes_endpoints_algebra:
  !(r:'a Ring) u v s t w z m n l.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;w;z;m;n;l] /\
  t - v = m * (s - u) /\ z - t = n * (w - s) /\
  (m - n) * (m + l) = u - w /\ m = n ==>
  u = w /\ v = z
Proof
  simp[EVERY_DEF] >> rpt strip_tac >| [
    ringLib.RING_USING_TAC [``(n - n) * (n + l) = u - w``] >>
    ASM_SIMP_TAC bool_ss
      [RING_0, RING_1, RING_NEG, RING_ADD, RING_SUB, RING_MUL, RING_POW],
    ringLib.RING_USING_TAC
      [``t - v = n * (s - u)``, ``z - t = n * (w - s)``,
       ``(n - n) * (n + l) = u - w``] >>
    ASM_SIMP_TAC bool_ss
      [RING_0, RING_1, RING_NEG, RING_ADD, RING_SUB, RING_MUL, RING_POW]
  ]
QED

Overload "+"[local] = ``(r:'a ring).sum.op``
Overload "-"[local] = ``\x y. (r:'a ring).sum.op x (r.sum.inv y)``
Overload "*"[local] = ``(r:'a ring).prod.op``

(* Reversing the triple supplies a second slope-product identity.
   The equal-slope branch is geometric coincidence, not cancellation of
   an assumed nonzero slope difference.  Both final chords may be tangents. *)
Theorem pairing_native_slope_sum:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_on_curve r a b (ECAffine w z) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine ax ay /\
  sw_add r a b (ECAffine s t) (ECAffine w z) = ECAffine bx by /\
  sw_add r a b (ECAffine ax ay) (ECAffine w z) = ECAffine cx cy ==>
  let m = sw_slope r a u v s t;
      n = sw_slope r a s t w z;
      l = sw_slope r a ax ay w z;
      k = sw_slope r a u v bx by
  in k - l = m - n
Proof
  SIMP_TAC bool_ss [LET_THM] >> strip_tac >>
  `sw_on_curve r a b (ECAffine ax ay) /\
   sw_on_curve r a b (ECAffine bx by)` by
    metis_tac[sw_add_on_curve] >>
  `sw_add r a b (ECAffine u v) (ECAffine bx by) = ECAffine cx cy` by
    metis_tac[sw_add_assoc, sw_points_member] >>
  `sw_add r a b (ECAffine bx by) (ECAffine u v) = ECAffine cx cy /\
   sw_add r a b (ECAffine w z) (ECAffine s t) = ECAffine bx by /\
   sw_add r a b (ECAffine s t) (ECAffine u v) = ECAffine ax ay` by
    metis_tac[sw_add_comm, sw_points_member] >>
  qabbrev_tac `m = sw_slope r a u v s t` >>
  qabbrev_tac `n = sw_slope r a s t w z` >>
  qabbrev_tac `l = sw_slope r a ax ay w z` >>
  qabbrev_tac `k = sw_slope r a u v bx by` >>
  `Field r /\ u IN r.carrier /\ v IN r.carrier /\
   s IN r.carrier /\ t IN r.carrier /\
   w IN r.carrier /\ z IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `m IN r.carrier /\ n IN r.carrier /\
   k IN r.carrier /\ l IN r.carrier /\
   t - v = m * (s - u) /\ z - t = n * (w - s)` by
    (RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
     metis_tac[pairing_native_affine_slope_equations, LET_THM]) >>
  `(m - n) * (m + l) = u - w` by
    (RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
     metis_tac[pairing_native_slope_product, LET_THM]) >>
  `sw_slope r a w z s t = n /\
   sw_slope r a s t u v = m /\
   sw_slope r a bx by u v = k` by
    (RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
     metis_tac[pairing_native_slope_symmetry,
               pairing_native_opposite_nonvertical]) >>
  `(n - m) * (n + k) = w - u` by
    metis_tac[pairing_native_slope_product, LET_THM] >>
  Cases_on `m = n` >-
    (`u = w /\ v = z` by
       (MP_TAC (Q.SPECL
          [`toRing r`, `u`, `v`, `s`, `t`, `w`, `z`, `m`, `n`, `l`]
          pairing_equal_slopes_endpoints_algebra) >>
        SIMP_TAC bool_ss
          [EVERY_DEF, ringLibTheory.ring_sub,
           MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
        metis_tac[]) >>
     `ECAffine ax ay = ECAffine bx by` by
       metis_tac[sw_add_comm, sw_points_member] >>
     `ax = bx /\ ay = by` by fs[] >>
     `k = l` by
       (RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
        metis_tac[pairing_native_slope_symmetry,
                  pairing_native_opposite_nonvertical]) >>
     metis_tac[field_sub_def, field_add_rneg]) >>
  `(m - n) * ((k - l) - (m - n)) = r.sum.id` by
    (MP_TAC (Q.SPECL
       [`toRing r`, `m`, `n`, `l`, `k`, `u`, `w`]
       pairing_reversed_products_algebra) >>
     SIMP_TAC bool_ss
       [EVERY_DEF, ringLibTheory.ring_sub,
        MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
     metis_tac[]) >>
  `m - n IN r.carrier /\ k - l IN r.carrier /\
   (k - l) - (m - n) IN r.carrier` by
    metis_tac[field_add_element, field_neg_element] >>
  metis_tac[field_mult_eq_zero, field_sub_eq_zero, field_sub_def]
QED

Theorem pairing_affine_chord_cocycle:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b (ECAffine u v) /\
  sw_on_curve r a b (ECAffine s t) /\
  sw_on_curve r a b (ECAffine w z) /\
  sw_on_curve r a b (ECAffine x y) /\
  sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine ax ay /\
  sw_add r a b (ECAffine s t) (ECAffine w z) = ECAffine bx by /\
  sw_add r a b (ECAffine ax ay) (ECAffine w z) = ECAffine cx cy ==>
  pairing_chord r a (ECAffine u v) (ECAffine s t) x y *
    pairing_chord r a (ECAffine ax ay) (ECAffine w z) x y *
    pairing_vertical r (ECAffine bx by) x =
  pairing_chord r a (ECAffine s t) (ECAffine w z) x y *
    pairing_chord r a (ECAffine u v) (ECAffine bx by) x y *
    pairing_vertical r (ECAffine ax ay) x
Proof
  strip_tac >>
  `sw_on_curve r a b (ECAffine ax ay) /\
   sw_on_curve r a b (ECAffine bx by)` by
    metis_tac[sw_add_on_curve] >>
  `sw_add r a b (ECAffine u v) (ECAffine bx by) = ECAffine cx cy` by
    metis_tac[sw_add_assoc, sw_points_member] >>
  `~(u = s /\ v = r.sum.inv t) /\
   ~(s = w /\ t = r.sum.inv z) /\
   ~(ax = w /\ ay = r.sum.inv z) /\
   ~(u = bx /\ v = r.sum.inv by)` by
    metis_tac[pairing_native_opposite_nonvertical] >>
  ASM_SIMP_TAC bool_ss [pairing_chord_def, pairing_vertical_def] >>
  qabbrev_tac `m = sw_slope r a u v s t` >>
  qabbrev_tac `n = sw_slope r a s t w z` >>
  qabbrev_tac `l = sw_slope r a ax ay w z` >>
  qabbrev_tac `k = sw_slope r a u v bx by` >>
  `Field r /\ a IN r.carrier /\ b IN r.carrier /\
   u IN r.carrier /\ v IN r.carrier /\
   s IN r.carrier /\ t IN r.carrier /\
   w IN r.carrier /\ z IN r.carrier /\
   x IN r.carrier /\ y IN r.carrier /\
   v ** 2 = u ** 3 + a * u + b /\
   y ** 2 = x ** 3 + a * x + b` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine,
              sw_curve_rhs_def] >>
  `m IN r.carrier /\ n IN r.carrier /\
   k IN r.carrier /\ l IN r.carrier /\
   t - v = m * (s - u) /\
   m * (v + t) = u ** 2 + u * s + s ** 2 + a /\
   by - v = k * (bx - u)` by
    (RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
     metis_tac[pairing_native_affine_slope_equations, LET_THM]) >>
  `ax = m ** 2 - u - s /\ ay = m * (u - ax) - v /\
   bx = n ** 2 - s - w /\ by = n * (s - bx) - t` by
    (RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
     metis_tac[pairing_native_affine_sum_coordinates, LET_THM]) >>
  `k - l = m - n /\ (m - n) * (m + l) = u - w` by
    (RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
     metis_tac[pairing_native_slope_product, pairing_native_slope_sum,
               LET_THM]) >>
  MP_TAC (Q.SPECL
    [`toRing r`, `u`, `v`, `s`, `t`, `w`, `a`, `b`, `m`, `n`, `k`, `l`,
     `x`, `y`] pairing_nonvertical_cocycle_algebra) >>
  SIMP_TAC bool_ss
    [EVERY_DEF, LET_THM, pairing_ring_chord_def, ringLibTheory.ring_sub,
     MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)] >>
  PURE_REWRITE_TAC[GSYM pairing_affine_line_def] >> metis_tac[]
QED

Theorem pairing_chord_carrier:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_chord r a P Q x y IN r.carrier
Proof
  strip_tac >> `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  Cases_on `P` >-
    (SIMP_TAC bool_ss [pairing_chord_def] >>
     metis_tac[pairing_vertical_carrier]) >>
  rename1 `ECAffine u v` >> Cases_on `Q` >-
    (SIMP_TAC bool_ss [pairing_chord_def] >>
     metis_tac[pairing_vertical_carrier]) >>
  rename1 `pairing_chord r a (ECAffine u v) (ECAffine s t) x y` >>
  Cases_on `u = s /\ v = r.sum.inv t` >-
    (ASM_SIMP_TAC bool_ss [pairing_chord_def] >>
     metis_tac[pairing_vertical_carrier]) >>
  `u IN r.carrier /\ v IN r.carrier /\
   sw_slope r a u v s t IN r.carrier` by
    metis_tac[sw_on_curve_ECAffine, pairing_native_slope_equations,
              LET_THM] >>
  ASM_SIMP_TAC bool_ss [pairing_chord_def, pairing_affine_line_def] >>
  metis_tac[field_add_element, field_neg_element, field_mult_element]
QED

Theorem pairing_native_infinite_sum:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  sw_add r a b P Q = ECInfinity ==>
  P = sw_neg r Q
Proof
  metis_tac[pairing_native_opposite_sum, sw_add_l_infinity]
QED

Theorem pairing_chord_infinity:
  pairing_chord (r:'a ring) a ECInfinity P x y = pairing_vertical r P x /\
  pairing_chord r a P ECInfinity x y = pairing_vertical r P x
Proof
  Cases_on `P` >>
  SIMP_TAC bool_ss [pairing_chord_def, pairing_vertical_def]
QED

(* Transport only polynomial operations.  The old ring decision procedure
   requires a free ring parameter; rr abstracts the genuine toRing image. *)
fun NATIVE_RING_TAC equations =
  let
    val ops = map GSYM
      (CONJUNCTS (MATCH_MP sw_ring_ops (ASSUME ``Field (r:'a ring)``)))
    val cv = PURE_REWRITE_CONV ops
    val eqs = map
      (fn q => subst [``toRing (r:'a ring)`` |-> ``rr:'a Ring``]
        (rand (concl (cv (Parse.Term q))))) equations
  in
    RULE_ASSUM_TAC (PURE_REWRITE_RULE ops) >>
    CONV_TAC cv >> qabbrev_tac `rr = toRing r` >>
    ringLib.RING_USING_TAC eqs >>
    ASM_SIMP_TAC bool_ss
      [RING_0, RING_1, RING_NEG, RING_ADD, RING_SUB, RING_MUL, RING_POW]
  end;

(* All exceptional cases retain zero evaluation values. *)
Theorem pairing_chord_cocycle:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\ sw_on_curve r a b U /\
  sw_on_curve r a b (ECAffine x y) ==>
  pairing_chord r a P Q x y *
    pairing_chord r a (sw_add r a b P Q) U x y *
    pairing_vertical r (sw_add r a b Q U) x =
  pairing_chord r a Q U x y *
    pairing_chord r a P (sw_add r a b Q U) x y *
    pairing_vertical r (sw_add r a b P Q) x
Proof
  strip_tac >>
  `Field r /\ x IN r.carrier /\ y IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `sw_on_curve r a b (sw_add r a b P Q) /\
   sw_on_curve r a b (sw_add r a b Q U)` by
    metis_tac[sw_add_on_curve] >>
  `pairing_chord r a P Q x y IN r.carrier /\
   pairing_chord r a Q U x y IN r.carrier /\
   pairing_chord r a (sw_add r a b P Q) U x y IN r.carrier /\
   pairing_chord r a P (sw_add r a b Q U) x y IN r.carrier /\
   pairing_vertical r P x IN r.carrier /\
   pairing_vertical r Q x IN r.carrier /\
   pairing_vertical r U x IN r.carrier /\
   pairing_vertical r (sw_add r a b P Q) x IN r.carrier /\
   pairing_vertical r (sw_add r a b Q U) x IN r.carrier` by
    metis_tac[pairing_chord_carrier, pairing_vertical_carrier] >>
  Cases_on `P = ECInfinity` >-
    (ASM_SIMP_TAC bool_ss [sw_add_l_infinity, pairing_chord_def] >>
     NATIVE_RING_TAC []) >>
  Cases_on `Q = ECInfinity` >-
    (`pairing_chord r a P U x y IN r.carrier` by
       metis_tac[pairing_chord_carrier] >>
     ASM_SIMP_TAC bool_ss
       [sw_add_r_infinity, sw_add_l_infinity, pairing_chord_infinity] >>
     NATIVE_RING_TAC []) >>
  Cases_on `U = ECInfinity` >-
    (ASM_SIMP_TAC bool_ss [sw_add_r_infinity, pairing_chord_infinity] >>
     NATIVE_RING_TAC []) >>
  Cases_on `sw_add r a b P Q = ECInfinity` >-
    (`P = sw_neg r Q` by metis_tac[pairing_native_infinite_sum] >>
     `sw_add r a b U Q = sw_add r a b Q U` by
       metis_tac[sw_add_comm, sw_points_member] >>
     `pairing_chord r a U Q x y = pairing_chord r a Q U x y /\
      pairing_chord r a (sw_add r a b Q U) P x y =
        pairing_chord r a P (sw_add r a b Q U) x y` by
       metis_tac[pairing_chord_symmetry] >>
     `pairing_chord r a Q U x y *
        pairing_chord r a P (sw_add r a b Q U) x y =
      pairing_vertical r U x * pairing_vertical r Q x *
        pairing_vertical r (sw_add r a b Q U) x` by
       metis_tac[pairing_opposite_chords] >>
     `pairing_chord r a P Q x y = pairing_vertical r Q x` by
       metis_tac[pairing_chord_infinite_sum] >>
     ASM_SIMP_TAC bool_ss [pairing_chord_infinity, pairing_vertical_def] >>
     NATIVE_RING_TAC []) >>
  Cases_on `sw_add r a b Q U = ECInfinity` >-
    (`sw_add r a b U Q = ECInfinity` by
       metis_tac[sw_add_comm, sw_points_member] >>
     `U = sw_neg r Q` by metis_tac[pairing_native_infinite_sum] >>
     `pairing_chord r a P Q x y *
        pairing_chord r a (sw_add r a b P Q) U x y =
      pairing_vertical r P x * pairing_vertical r Q x *
        pairing_vertical r (sw_add r a b P Q) x` by
       metis_tac[pairing_opposite_chords] >>
     `pairing_chord r a Q U x y = pairing_vertical r U x` by
       metis_tac[pairing_chord_infinite_sum] >>
     `pairing_vertical r U x = pairing_vertical r Q x` by
       metis_tac[pairing_vertical_neg] >>
     ASM_SIMP_TAC bool_ss [pairing_chord_infinity, pairing_vertical_def] >>
     NATIVE_RING_TAC []) >>
  Cases_on `P` >- metis_tac[] >>
  rename1 `pairing_chord r a (ECAffine u v) Q x y` >>
  Cases_on `Q` >- metis_tac[] >>
  rename1 `pairing_chord r a (ECAffine u v) (ECAffine s t) x y` >>
  Cases_on `U` >- metis_tac[] >>
  rename1 `pairing_chord r a (ECAffine s t) (ECAffine w z) x y` >>
  Cases_on `sw_add r a b (ECAffine u v) (ECAffine s t)` >-
    metis_tac[] >>
  rename1 `sw_add r a b (ECAffine u v) (ECAffine s t) = ECAffine ax ay` >>
  Cases_on `sw_add r a b (ECAffine s t) (ECAffine w z)` >-
    metis_tac[] >>
  rename1 `sw_add r a b (ECAffine s t) (ECAffine w z) = ECAffine bx by` >>
  Cases_on `sw_add r a b (ECAffine ax ay) (ECAffine w z)` >-
    (`ECAffine ax ay = sw_neg r (ECAffine w z)` by
       metis_tac[pairing_native_infinite_sum] >>
     `sw_add r a b (ECAffine u v) (ECAffine bx by) = ECInfinity` by
       metis_tac[sw_add_assoc, sw_points_member] >>
     `sw_add r a b (ECAffine u v) (ECAffine s t) =
        sw_neg r (ECAffine w z)` by metis_tac[] >>
     `pairing_chord r a (ECAffine u v) (ECAffine s t) x y =
      pairing_chord r a (ECAffine s t) (ECAffine w z) x y` by
       (irule pairing_chord_third_intersection >> metis_tac[]) >>
     `pairing_chord r a (ECAffine ax ay) (ECAffine w z) x y =
        pairing_vertical r (ECAffine w z) x /\
      pairing_chord r a (ECAffine u v) (ECAffine bx by) x y =
        pairing_vertical r (ECAffine bx by) x` by
       metis_tac[pairing_chord_infinite_sum] >>
     `pairing_vertical r (ECAffine ax ay) x =
        pairing_vertical r (ECAffine w z) x` by
       metis_tac[pairing_vertical_neg] >>
     ASM_SIMP_TAC bool_ss [] >> NATIVE_RING_TAC []) >>
  irule pairing_affine_chord_cocycle >> metis_tac[]
QED

Theorem pairing_factor_carrier:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  x IN r.carrier /\ y IN r.carrier ==>
  FST (pairing_factor r a b P Q x y) IN r.carrier /\
  SND (pairing_factor r a b P Q x y) IN r.carrier
Proof
  strip_tac >>
  `Field r /\ sw_on_curve r a b (sw_add r a b P Q)` by
    metis_tac[ShortWeierstrassCurve_def, sw_add_on_curve] >>
  Cases_on `P = ECInfinity \/ Q = ECInfinity` >>
  ASM_SIMP_TAC bool_ss [pairing_factor_def, pairTheory.FST, pairTheory.SND] >>
  metis_tac[field_one_element, pairing_chord_carrier,
            pairing_vertical_carrier]
QED

Theorem pairing_factor_cocycle_cleared:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\ sw_on_curve r a b U /\
  sw_on_curve r a b (ECAffine x y) ==>
  (FST (pairing_factor r a b P Q x y) *
   FST (pairing_factor r a b (sw_add r a b P Q) U x y)) *
  (SND (pairing_factor r a b Q U x y) *
   SND (pairing_factor r a b P (sw_add r a b Q U) x y)) =
  (FST (pairing_factor r a b Q U x y) *
   FST (pairing_factor r a b P (sw_add r a b Q U) x y)) *
  (SND (pairing_factor r a b P Q x y) *
   SND (pairing_factor r a b (sw_add r a b P Q) U x y))
Proof
  strip_tac >>
  `Field r /\ x IN r.carrier /\ y IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `sw_on_curve r a b (sw_add r a b P Q) /\
   sw_on_curve r a b (sw_add r a b Q U)` by
    metis_tac[sw_add_on_curve] >>
  `FST (pairing_factor r a b P Q x y) IN r.carrier /\
   SND (pairing_factor r a b P Q x y) IN r.carrier /\
   FST (pairing_factor r a b Q U x y) IN r.carrier /\
   SND (pairing_factor r a b Q U x y) IN r.carrier /\
   FST (pairing_factor r a b (sw_add r a b P Q) U x y) IN r.carrier /\
   SND (pairing_factor r a b (sw_add r a b P Q) U x y) IN r.carrier /\
   FST (pairing_factor r a b P (sw_add r a b Q U) x y) IN r.carrier /\
   SND (pairing_factor r a b P (sw_add r a b Q U) x y) IN r.carrier /\
   FST (pairing_factor r a b P U x y) IN r.carrier /\
   SND (pairing_factor r a b P U x y) IN r.carrier` by
    metis_tac[pairing_factor_carrier] >>
  Cases_on `P = ECInfinity` >-
    (ASM_SIMP_TAC bool_ss
       [pairing_factor_infinity, sw_add_l_infinity, pairTheory.FST,
        pairTheory.SND, field_mult_lone, field_mult_rone,
        field_one_element] >>
     NATIVE_RING_TAC []) >>
  Cases_on `Q = ECInfinity` >-
    (ASM_SIMP_TAC bool_ss
       [pairing_factor_infinity, sw_add_l_infinity, sw_add_r_infinity,
        pairTheory.FST, pairTheory.SND, field_mult_lone, field_mult_rone,
        field_one_element] >>
     NATIVE_RING_TAC []) >>
  Cases_on `U = ECInfinity` >-
    (ASM_SIMP_TAC bool_ss
       [pairing_factor_infinity, sw_add_r_infinity, pairTheory.FST,
        pairTheory.SND, field_mult_lone, field_mult_rone,
        field_one_element] >>
     NATIVE_RING_TAC []) >>
  Cases_on `sw_add r a b P Q = ECInfinity` >-
    (`P = sw_neg r Q` by metis_tac[pairing_native_infinite_sum] >>
     `sw_add r a b U Q = sw_add r a b Q U` by
       metis_tac[sw_add_comm, sw_points_member] >>
     `pairing_factor r a b U Q x y = pairing_factor r a b Q U x y /\
      pairing_factor r a b (sw_add r a b Q U) P x y =
        pairing_factor r a b P (sw_add r a b Q U) x y` by
       metis_tac[pairing_factor_symmetry] >>
     `FST (pairing_factor r a b Q U x y) *
        FST (pairing_factor r a b P (sw_add r a b Q U) x y) =
      pairing_vertical r Q x *
        (SND (pairing_factor r a b Q U x y) *
         SND (pairing_factor r a b P (sw_add r a b Q U) x y))` by
       metis_tac[pairing_opposite_factors_cleared] >>
     `pairing_chord r a P Q x y = pairing_vertical r Q x` by
       metis_tac[pairing_chord_infinite_sum] >>
     `pairing_factor r a b P Q x y = (pairing_vertical r Q x,r.prod.id)` by
       ASM_SIMP_TAC bool_ss [pairing_factor_def, pairing_vertical_def] >>
     `pairing_vertical r Q x IN r.carrier` by
       metis_tac[pairing_vertical_carrier] >>
     `SND (pairing_factor r a b P (sw_add r a b Q U) x y) *
        SND (pairing_factor r a b Q U x y) IN r.carrier` by
       metis_tac[field_mult_element] >>
     ASM_SIMP_TAC bool_ss
       [pairing_factor_infinity, pairTheory.FST, pairTheory.SND,
        field_mult_lone, field_mult_rone, field_one_element] >>
     ASM_SIMP_TAC bool_ss [field_mult_rone, field_mult_element] >>
     sym_tac >> irule field_mult_rone >>
     `SND (pairing_factor r a b (sw_neg r Q) (sw_add r a b Q U) x y)
        IN r.carrier` by metis_tac[] >>
     ASM_SIMP_TAC bool_ss [field_mult_element]) >>
  Cases_on `sw_add r a b Q U = ECInfinity` >-
    (`sw_add r a b U Q = ECInfinity` by
       metis_tac[sw_add_comm, sw_points_member] >>
     `U = sw_neg r Q` by metis_tac[pairing_native_infinite_sum] >>
     `FST (pairing_factor r a b P Q x y) *
        FST (pairing_factor r a b (sw_add r a b P Q) U x y) =
      pairing_vertical r Q x *
        (SND (pairing_factor r a b P Q x y) *
         SND (pairing_factor r a b (sw_add r a b P Q) U x y))` by
       metis_tac[pairing_opposite_factors_cleared] >>
     `pairing_chord r a Q U x y = pairing_vertical r U x` by
       metis_tac[pairing_chord_infinite_sum] >>
     `pairing_factor r a b Q U x y = (pairing_vertical r U x,r.prod.id)` by
       ASM_SIMP_TAC bool_ss [pairing_factor_def, pairing_vertical_def] >>
     `pairing_vertical r U x = pairing_vertical r Q x` by
       metis_tac[pairing_vertical_neg] >>
     `pairing_vertical r Q x IN r.carrier` by
       metis_tac[pairing_vertical_carrier] >>
     qpat_x_assum `U = sw_neg r Q` (K ALL_TAC) >>
     ASM_SIMP_TAC bool_ss
       [pairing_factor_infinity, pairTheory.FST, pairTheory.SND,
        field_mult_lone, field_mult_rone, field_one_element,
        field_mult_element]) >>
  `sw_add r a b (sw_add r a b P Q) U =
     sw_add r a b P (sw_add r a b Q U)` by
    metis_tac[sw_add_assoc, sw_points_member] >>
  `sw_on_curve r a b (sw_add r a b (sw_add r a b P Q) U) /\
   sw_on_curve r a b (sw_add r a b P (sw_add r a b Q U))` by
    metis_tac[sw_add_on_curve] >>
  `pairing_chord r a P Q x y IN r.carrier /\
   pairing_chord r a Q U x y IN r.carrier /\
   pairing_chord r a (sw_add r a b P Q) U x y IN r.carrier /\
   pairing_chord r a P (sw_add r a b Q U) x y IN r.carrier /\
   pairing_vertical r (sw_add r a b P Q) x IN r.carrier /\
   pairing_vertical r (sw_add r a b Q U) x IN r.carrier /\
   pairing_vertical r (sw_add r a b (sw_add r a b P Q) U) x IN r.carrier /\
   pairing_vertical r (sw_add r a b P (sw_add r a b Q U)) x IN r.carrier` by
    metis_tac[pairing_chord_carrier, pairing_vertical_carrier] >>
  `pairing_chord r a P Q x y *
     pairing_chord r a (sw_add r a b P Q) U x y *
     pairing_vertical r (sw_add r a b Q U) x =
   pairing_chord r a Q U x y *
     pairing_chord r a P (sw_add r a b Q U) x y *
     pairing_vertical r (sw_add r a b P Q) x` by
    (irule pairing_chord_cocycle >> metis_tac[]) >>
  ASM_SIMP_TAC bool_ss [pairing_factor_def, pairTheory.FST, pairTheory.SND] >>
  ASM_SIMP_TAC bool_ss [GSYM field_mult_assoc, field_mult_element]
QED

Theorem pairing_fraction_mul_components:
  FST (pairing_fraction_mul (r:'a ring) f h) = FST f * FST h /\
  SND (pairing_fraction_mul r f h) = SND f * SND h
Proof
  PairCases_on `f` >> PairCases_on `h` >>
  SIMP_TAC bool_ss [pairing_fraction_mul_def, pairTheory.FST, pairTheory.SND]
QED

(* Only actual denominators are excluded; numerators may vanish. *)
Theorem pairing_factor_cocycle_value:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\ sw_on_curve r a b U /\
  sw_on_curve r a b (ECAffine x y) /\
  SND (pairing_factor r a b P Q x y) IN ring_nonzero r /\
  SND (pairing_factor r a b (sw_add r a b P Q) U x y) IN ring_nonzero r /\
  SND (pairing_factor r a b Q U x y) IN ring_nonzero r /\
  SND (pairing_factor r a b P (sw_add r a b Q U) x y) IN ring_nonzero r ==>
  pairing_fraction_value r
    (pairing_fraction_mul r (pairing_factor r a b P Q x y)
      (pairing_factor r a b (sw_add r a b P Q) U x y)) =
  pairing_fraction_value r
    (pairing_fraction_mul r (pairing_factor r a b Q U x y)
      (pairing_factor r a b P (sw_add r a b Q U) x y))
Proof
  strip_tac >>
  `Field r /\ x IN r.carrier /\ y IN r.carrier` by
    metis_tac[ShortWeierstrassCurve_def, sw_on_curve_ECAffine] >>
  `sw_on_curve r a b (sw_add r a b P Q) /\
   sw_on_curve r a b (sw_add r a b Q U)` by
    metis_tac[sw_add_on_curve] >>
  `FST (pairing_factor r a b P Q x y) IN r.carrier /\
   FST (pairing_factor r a b (sw_add r a b P Q) U x y) IN r.carrier /\
   FST (pairing_factor r a b Q U x y) IN r.carrier /\
   FST (pairing_factor r a b P (sw_add r a b Q U) x y) IN r.carrier` by
    metis_tac[pairing_factor_carrier] >>
  irule pairing_fraction_cross_value >>
  ASM_SIMP_TAC bool_ss
    [pairing_fraction_mul_components, field_mult_element,
     field_mult_nonzero] >>
  irule pairing_factor_cocycle_cleared >> ASM_REWRITE_TAC[]
QED

Theorem pairing_factor_cocycle_regular_values:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\ sw_on_curve r a b U /\
  sw_on_curve r a b (ECAffine x y) /\
  pairing_fraction_regular r (pairing_factor r a b P Q x y) /\
  pairing_fraction_regular r
    (pairing_factor r a b (sw_add r a b P Q) U x y) /\
  pairing_fraction_regular r (pairing_factor r a b Q U x y) /\
  pairing_fraction_regular r
    (pairing_factor r a b P (sw_add r a b Q U) x y) /\
  pairing_fraction_value r (pairing_factor r a b P Q x y) = SOME z1 /\
  pairing_fraction_value r
    (pairing_factor r a b (sw_add r a b P Q) U x y) = SOME z2 /\
  pairing_fraction_value r (pairing_factor r a b Q U x y) = SOME z3 /\
  pairing_fraction_value r
    (pairing_factor r a b P (sw_add r a b Q U) x y) = SOME z4 ==>
  z1 * z2 = z3 * z4
Proof
  strip_tac >> `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  `pairing_fraction_value r
     (pairing_fraction_mul r (pairing_factor r a b P Q x y)
       (pairing_factor r a b (sw_add r a b P Q) U x y)) =
       SOME (z1 * z2) /\
   pairing_fraction_value r
     (pairing_fraction_mul r (pairing_factor r a b Q U x y)
       (pairing_factor r a b P (sw_add r a b Q U) x y)) =
       SOME (z3 * z4)` by metis_tac[pairing_fraction_mul_value] >>
  metis_tac[pairing_factor_cocycle_value, pairing_fraction_regular_def,
            optionTheory.SOME_11]
QED
