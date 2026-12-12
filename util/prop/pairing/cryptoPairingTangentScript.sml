(* Ring identities for the final-tangent case of the geometric cocycle.
   pairing_final_tangent_slope_sum relates the four slopes and
   pairing_final_tangent_cocycle_algebra proves the cleared line-product
   identity under explicit curve, slope, coordinate and inverse equations.
   The denominators are justified by hypotheses, not cancelled at zero. *)

Theory cryptoPairingTangent
Ancestors
  ringLib list arithmetic
Libs
  ringLib

(* Final-tangent associativity for the monic affine line
     (y - v) - m * (x - u).
   This is independent of executable pairing helpers and of any assumed
   cocycle or divisor law.  All arithmetic is in the native abstract Ring
   interface, so no characteristic or integral-domain premise is needed.

   P=(u,v), Q=(s,t), A=P+Q=(ax,ay), B=Q+A=(bx,by).
   The two unit witnesses below are precisely the nonvertical denominators
   at the final tangent A+A and the final secant P+B.  No evaluation-point
   denominator is inverted: the conclusion is the cleared polynomial law.
   Initial chords may themselves be tangents. *)
Overload "+"[local] = ``ring_add (r:'a Ring)``
Overload "-"[local] = ``ring_sub (r:'a Ring)``
Overload "*"[local] = ``ring_mul (r:'a Ring)``
Overload "**"[local] = ``ring_pow (r:'a Ring)``

val RING_CLOSURE_TAC =
  ASM_SIMP_TAC bool_ss
    [RING_0, RING_1, RING_NEG, RING_ADD, RING_SUB, RING_MUL,
     RING_POW, RING_OF_NUM, RING_OF_INT];

val CURVE_RING_TAC = ringLib.RING_TAC THEN RING_CLOSURE_TAC;

(* Derivative of the actual chord-intersection cubic at its third root.
   The ordinate of that intersection is -ay, explaining the plus sign. *)
Theorem pairing_final_tangent_derivative:
  !(r:'a Ring) u v s t a m ax ay.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;a;m;ax;ay] /\
  ax = m ** 2 - u - s /\ ay = m * (u - ax) - v /\
  t - v = m * (s - u) /\
  m * (v + t) = u ** 2 + u * s + s ** 2 + a ==>
  (ring_of_num r 3) * ax ** 2 + a + (ring_of_num r 2) * m * ay =
    (ax - u) * (ax - s)
Proof
  simp[EVERY_DEF] >> CURVE_RING_TAC
QED

Theorem pairing_final_tangent_twice_ordinate:
  !(r:'a Ring) u v s t m n ax ay.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;m;n;ax;ay] /\
  ay = m * (u - ax) - v /\ t - v = m * (s - u) /\
  ay - t = n * (ax - s) ==>
  (ring_of_num r 2) * ay = (n - m) * (ax - s)
Proof
  simp[EVERY_DEF] >> CURVE_RING_TAC
QED

(* Cancelling only the genuine tangent denominator yields the slope
   product.  In particular, no inverse of ax-s or of m-n is assumed. *)
Theorem pairing_final_tangent_slope_product:
  !(r:'a Ring) u v s t a m n l ax ay ib.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;a;m;n;l;ax;ay;ib] /\
  ax = m ** 2 - u - s /\ ay = m * (u - ax) - v /\
  t - v = m * (s - u) /\
  m * (v + t) = u ** 2 + u * s + s ** 2 + a /\
  ay - t = n * (ax - s) /\
  l * ((ring_of_num r 2) * ay) = (ring_of_num r 3) * ax ** 2 + a /\
  ((ring_of_num r 2) * ay) * ib = ring_1 r ==>
  (m - n) * (m + l) = u - ax
Proof
  rpt gen_tac >> REWRITE_TAC[EVERY_DEF] >> BETA_TAC >> strip_tac >>
  `(ring_of_num r 3) * ax ** 2 + a + (ring_of_num r 2) * m * ay =
   (ax - u) * (ax - s)` by
    (mp_tac (Q.SPECL [`r`,`u`,`v`,`s`,`t`,`a`,`m`,`ax`,`ay`]
       pairing_final_tangent_derivative) >>
     ASM_SIMP_TAC bool_ss [EVERY_DEF]) >>
  `(ring_of_num r 2) * ay = (n - m) * (ax - s)` by
    (mp_tac (Q.SPECL [`r`,`u`,`v`,`s`,`t`,`m`,`n`,`ax`,`ay`]
       pairing_final_tangent_twice_ordinate) >>
     ASM_SIMP_TAC bool_ss [EVERY_DEF]) >>
  ringLib.RING_USING_TAC
    [``(ring_of_num r 3) * ax ** 2 + a + (ring_of_num r 2) * m * ay =
       (ax - u) * (ax - s)``,
     ``(ring_of_num r 2) * ay = (n - m) * (ax - s)``,
     ``l * ((ring_of_num r 2) * ay) =
       (ring_of_num r 3) * ax ** 2 + a``,
     ``((ring_of_num r 2) * ay) * ib = ring_1 r``] >>
  RING_CLOSURE_TAC
QED

Theorem pairing_final_tangent_slope_sum:
  !(r:'a Ring) u v s t m n l k ax ay bx by ia.
  EVERY (\q. q IN ring_carrier r)
    [u;v;s;t;m;n;l;k;ax;ay;bx;by;ia] /\
  ax = m ** 2 - u - s /\ ay = m * (u - ax) - v /\
  bx = n ** 2 - s - ax /\ by = n * (s - bx) - t /\
  t - v = m * (s - u) /\ ay - t = n * (ax - s) /\
  k * (bx - u) = by - v /\ (bx - u) * ia = ring_1 r /\
  (m - n) * (m + l) = u - ax ==>
  k - l = m - n
Proof
  simp[EVERY_DEF] >> CURVE_RING_TAC
QED

(* The public geometric theorem assumes only primitive coordinate,
   incidence, curve and tangent equations, never either slope identity.
   Q's and A's curve equations and the derivative identity for the initial
   QA chord are not needed: the weaker premises below already suffice.
   Thus any native secant/tangent realization satisfying the stated unit
   conditions is covered, including repeated initial intersections. *)
Theorem pairing_final_tangent_cocycle_algebra:
  !(r:'a Ring) u v s t a b m n l k ax ay bx by ia ib x y.
  EVERY (\q. q IN ring_carrier r)
    [u;v;s;t;a;b;m;n;l;k;ax;ay;bx;by;ia;ib;x;y] /\
  ax = m ** 2 - u - s /\ ay = m * (u - ax) - v /\
  bx = n ** 2 - s - ax /\ by = n * (s - bx) - t /\
  t - v = m * (s - u) /\
  m * (v + t) = u ** 2 + u * s + s ** 2 + a /\
  ay - t = n * (ax - s) /\
  k * (bx - u) = by - v /\ (bx - u) * ia = ring_1 r /\
  l * ((ring_of_num r 2) * ay) = (ring_of_num r 3) * ax ** 2 + a /\
  ((ring_of_num r 2) * ay) * ib = ring_1 r /\
  v ** 2 = u ** 3 + a * u + b /\
  y ** 2 = x ** 3 + a * x + b ==>
  ((y - v) - m * (x - u)) * ((y - ay) - l * (x - ax)) * (x - bx) =
  ((y - t) - n * (x - s)) * ((y - v) - k * (x - u)) * (x - ax)
Proof
  rpt gen_tac >> REWRITE_TAC[EVERY_DEF] >> BETA_TAC >> strip_tac >>
  `(m - n) * (m + l) = u - ax` by
    (mp_tac (Q.SPECL
       [`r`,`u`,`v`,`s`,`t`,`a`,`m`,`n`,`l`,`ax`,`ay`,`ib`]
       pairing_final_tangent_slope_product) >>
     ASM_SIMP_TAC bool_ss [EVERY_DEF]) >>
  `k - l = m - n` by
    (mp_tac (Q.SPECL
       [`r`,`u`,`v`,`s`,`t`,`m`,`n`,`l`,`k`,`ax`,`ay`,`bx`,`by`,`ia`]
       pairing_final_tangent_slope_sum) >>
     ASM_SIMP_TAC bool_ss [EVERY_DEF]) >>
  (* Solve only linear coordinate equations, then retain just the two
     residuals needed by the polynomial calculation.  Feeding every
     geometric premise to the ideal procedure obscures this small proof. *)
  `t = v + m * (s - u)` by
    (ringLib.RING_USING_TAC [``t - v = m * (s - u)``] >>
     RING_CLOSURE_TAC) >>
  `a = m * (v + t) - u ** 2 - u * s - s ** 2` by
    (ringLib.RING_USING_TAC
       [``m * (v + t) = u ** 2 + u * s + s ** 2 + a``] >>
     RING_CLOSURE_TAC) >>
  `b = v ** 2 - u ** 3 - a * u` by
    (ringLib.RING_USING_TAC [``v ** 2 = u ** 3 + a * u + b``] >>
     RING_CLOSURE_TAC) >>
  `k = l + m - n` by
    (ringLib.RING_USING_TAC [``k - l = m - n``] >> RING_CLOSURE_TAC) >>
  `s = m ** 2 - u - ax` by
    (ringLib.RING_USING_TAC [``ax = m ** 2 - u - s``] >>
     RING_CLOSURE_TAC) >>
  `ax = u - (m - n) * (m + l)` by
    (ringLib.RING_USING_TAC [``(m - n) * (m + l) = u - ax``] >>
     RING_CLOSURE_TAC) >>
  qpat_x_assum `ax = m ** 2 - u - s` kall_tac >>
  qpat_x_assum `k = _` SUBST_ALL_TAC >>
  qpat_x_assum `by = _` SUBST_ALL_TAC >>
  qpat_x_assum `bx = _` SUBST_ALL_TAC >>
  qpat_x_assum `ay = _` SUBST_ALL_TAC >>
  qpat_x_assum `b = _` SUBST_ALL_TAC >>
  qpat_x_assum `a = _` SUBST_ALL_TAC >>
  qpat_x_assum `t = _` SUBST_ALL_TAC >>
  qpat_x_assum `s = _` SUBST_ALL_TAC >>
  qpat_x_assum `ax = _` SUBST_ALL_TAC >>
  qpat_x_assum `y ** 2 = _` mp_tac >>
  qpat_x_assum `(l + m - n) * _ = _` mp_tac >>
  POP_ASSUM_LIST
    (MAP_EVERY ASSUME_TAC o List.filter (pred_setSyntax.is_in o concl)) >>
  CURVE_RING_TAC
QED
