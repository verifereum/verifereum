(* Elementary reciprocity of explicit line/vertical intersection descriptors.
   pairing_intersection_reciprocity relates the two cross products with
   their degree-parity sign for valid descriptors over a ring;
   pairing_intersection_odd_degree identifies that parity with root-list
   length. This is finite intersection algebra, not general Weil reciprocity. *)

Theory cryptoPairingReciprocity
Ancestors
  cryptoPairingModel ringLib list arithmetic
Libs
  ringLib

(* Polynomial intersection data, not a postulated divisor or reciprocity
   axiom.  The three equations are the coefficients of the actual cubic
   obtained by substituting y=m*x+c into y^2=x^3+a*x+b.  Repeated roots are
   retained, so tangent and flex intersections are not discarded. *)
Overload "+"[local] = ``ring_add (r:'a Ring)``
Overload "-"[local] = ``\x y. ring_add (r:'a Ring) x (ring_neg r y)``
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

Definition pairing_cubic_split_def:
  pairing_cubic_split (r:'a Ring) a b m c x1 x2 x3 <=>
  x1 + x2 + x3 = m ** 2 /\
  x1 * x2 + x1 * x3 + x2 * x3 = a - (ring_of_num r 2) * m * c /\
  x1 * x2 * x3 = c ** 2 - b
End

Definition pairing_line_product_def:
  pairing_line_product (r:'a Ring) m c n d x1 x2 x3 =
    ((n * x1 + d) - (m * x1 + c)) *
    ((n * x2 + d) - (m * x2 + c)) *
    ((n * x3 + d) - (m * x3 + c))
End

Definition pairing_line_resultant_def:
  pairing_line_resultant (r:'a Ring) a b m c n d =
    (d - c) ** 3 + (n - m) * (d - c) ** 2 * (n ** 2) +
    (n - m) ** 2 * (d - c) * (a - (ring_of_num r 2) * n * d) +
    (n - m) ** 3 * (d ** 2 - b)
End

Theorem pairing_cubic_split_factor:
  !(r:'a Ring) a b m c x1 x2 x3 x.
  EVERY (\z. z IN ring_carrier r) [a;b;m;c;x1;x2;x3;x] /\
  pairing_cubic_split r a b m c x1 x2 x3 ==>
  x ** 3 - m ** 2 * x ** 2 +
    (a - (ring_of_num r 2) * m * c) * x + (b - c ** 2) =
    (x - x1) * (x - x2) * (x - x3)
Proof
  simp[pairing_cubic_split_def, EVERY_DEF] >> ringLib.RING_TAC
QED

Theorem pairing_line_product_resultant:
  !(r:'a Ring) a b m c n d x1 x2 x3.
  EVERY (\z. z IN ring_carrier r) [a;b;m;c;n;d;x1;x2;x3] /\
  pairing_cubic_split r a b n d x1 x2 x3 ==>
  pairing_line_product r m c n d x1 x2 x3 =
    pairing_line_resultant r a b m c n d
Proof
  simp[pairing_cubic_split_def, pairing_line_product_def,
       pairing_line_resultant_def, EVERY_DEF] >>
  ringLib.RING_TAC
QED

Theorem pairing_line_resultant_swap:
  !(r:'a Ring) a b m c n d.
  EVERY (\z. z IN ring_carrier r) [a;b;m;c;n;d] ==>
  pairing_line_resultant r a b m c n d =
    ring_neg r (pairing_line_resultant r a b n d m c)
Proof
  simp[pairing_line_resultant_def, EVERY_DEF] >> ringLib.RING_TAC
QED

(* The affine products have a minus sign, agreeing with the odd/odd
   infinity sign in geometric reciprocity.  The theorem here proves the
   finite polynomial identity itself, without postulating valuations or a
   tame-symbol theorem.  Repeated roots and zero products are allowed. *)
Theorem pairing_line_line_reciprocity:
  !(r:'a Ring) a b m c n d u1 u2 u3 x1 x2 x3.
  EVERY (\z. z IN ring_carrier r)
    [a;b;m;c;n;d;u1;u2;u3;x1;x2;x3] /\
  pairing_cubic_split r a b m c u1 u2 u3 /\
  pairing_cubic_split r a b n d x1 x2 x3 ==>
  pairing_line_product r m c n d x1 x2 x3 =
    ring_neg r (pairing_line_product r n d m c u1 u2 u3)
Proof
  rpt strip_tac >>
  `pairing_line_product r m c n d x1 x2 x3 =
   pairing_line_resultant r a b m c n d` by
    (irule pairing_line_product_resultant >> fs[EVERY_DEF]) >>
  `pairing_line_product r n d m c u1 u2 u3 =
   pairing_line_resultant r a b n d m c` by
    (irule pairing_line_product_resultant >> fs[EVERY_DEF]) >>
  ASM_REWRITE_TAC[] >> irule pairing_line_resultant_swap >> fs[EVERY_DEF]
QED

Theorem pairing_line_vertical_reciprocity:
  !(r:'a Ring) a b m c u1 u2 u3 t v.
  EVERY (\z. z IN ring_carrier r) [a;b;m;c;u1;u2;u3;t;v] /\
  pairing_cubic_split r a b m c u1 u2 u3 /\
  v ** 2 = t ** 3 + a * t + b ==>
  (v - (m * t + c)) * (ring_neg r v - (m * t + c)) =
    (u1 - t) * (u2 - t) * (u3 - t)
Proof
  simp[pairing_cubic_split_def, EVERY_DEF] >> ringLib.RING_TAC
QED

Theorem pairing_vertical_vertical_reciprocity:
  !(r:'a Ring) s t.
  s IN ring_carrier r /\ t IN ring_carrier r ==>
  (s - t) * (s - t) = (t - s) * (t - s)
Proof
  ringLib.RING_TAC
QED

Overload "-"[local] = ``ring_sub (r:'a Ring)``

(* These coefficient data are derived from actual secant/tangent equations,
   rather than assumed for a named curve line. *)
Theorem pairing_secant_cubic_split:
  !(r:'a Ring) u v s t a b m di.
  EVERY (\z. z IN ring_carrier r) [u;v;s;t;a;b;m;di] /\
  ring_pow r v 2 =
    ring_add r (ring_add r (ring_pow r u 3) (ring_mul r a u)) b /\
  ring_pow r t 2 =
    ring_add r (ring_add r (ring_pow r s 3) (ring_mul r a s)) b /\
  ring_mul r (ring_sub r s u) di = ring_1 r /\
  m = ring_mul r (ring_sub r t v) di ==>
  pairing_cubic_split r a b m
    (ring_sub r v (ring_mul r m u)) u s
    (ring_sub r (ring_sub r (ring_pow r m 2) u) s)
Proof
  rpt gen_tac >>
  REWRITE_TAC[pairing_cubic_split_def, EVERY_DEF] >> BETA_TAC >>
  strip_tac >>
  conj_tac >-
    (POP_ASSUM_LIST
       (MAP_EVERY ASSUME_TAC o List.filter (pred_setSyntax.is_in o concl)) >>
     CURVE_RING_TAC) >>
  conj_tac >> CURVE_RING_TAC
QED

Theorem pairing_tangent_cubic_split:
  !(r:'a Ring) u v a b m.
  EVERY (\z. z IN ring_carrier r) [u;v;a;b;m] /\
  v ** 2 = u ** 3 + a * u + b /\
  m * ((ring_of_num r 2) * v) =
    (ring_of_num r 3) * u ** 2 + a ==>
  pairing_cubic_split r a b m (v - m * u) u u
    (m ** 2 - (ring_of_num r 2) * u)
Proof
  simp[pairing_cubic_split_def, EVERY_DEF] >> rpt strip_tac >-
    (POP_ASSUM_LIST
       (MAP_EVERY ASSUME_TAC o List.filter (pred_setSyntax.is_in o concl)) >>
     CURVE_RING_TAC) >-
    (qpat_x_assum `v ** 2 = _` kall_tac >> CURVE_RING_TAC) >>
  CURVE_RING_TAC
QED

Definition pairing_ring_chord_def:
  pairing_ring_chord (r:'a Ring) m u v x y =
    ring_sub r (ring_sub r y v) (ring_mul r m (ring_sub r x u))
End

Theorem pairing_slope_product_coordinates_algebra:
  !(r:'a Ring) u v s t w z a m n l ax ay ib.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;w;z;a;m;n;l;ax;ay;ib] /\
  t - v = m * (s - u) /\ z - t = n * (w - s) /\
  m * (v + t) = u ** 2 + u * s + s ** 2 + a /\
  n * (t + z) = s ** 2 + s * w + w ** 2 + a /\
  ax = m ** 2 - u - s /\ ay = m * (u - ax) - v /\
  l * (w - ax) = z - ay /\ (w - ax) * ib = ring_1 r ==>
  (m - n) * (m + l) = u - w
Proof
  rpt gen_tac >> REWRITE_TAC[EVERY_DEF] >> BETA_TAC >> strip_tac >>
  `(t + t) * m =
   (s - u) * m ** 2 + (u ** 2 + u * s + s ** 2 + a)` by
    USING_RING_TAC
      [``t - v = m * (s - u)``,
       ``m * (v + t) = u ** 2 + u * s + s ** 2 + a``] >>
  `(t + t) * n =
   (s ** 2 + s * w + w ** 2 + a) - (w - s) * n ** 2` by
    USING_RING_TAC
      [``z - t = n * (w - s)``,
       ``n * (t + z) = s ** 2 + s * w + w ** 2 + a``] >>
  `(t + t) * (m - n) =
   (s - u) * m ** 2 + (w - s) * n ** 2 + (u - w) * (u + s + w)` by
    USING_RING_TAC
      [``(t + t) * m =
           (s - u) * m ** 2 + (u ** 2 + u * s + s ** 2 + a)``,
       ``(t + t) * n =
           (s ** 2 + s * w + w ** 2 + a) - (w - s) * n ** 2``] >>
  `(m + l) * (w - ax) = (t + t) + (m + n) * (w - s)` by
    USING_RING_TAC
      [``l * (w - ax) = z - ay``, ``ay = m * (u - ax) - v``,
       ``t - v = m * (s - u)``, ``z - t = n * (w - s)``] >>
  `(m - n) * ((t + t) + (m + n) * (w - s)) =
   (u - w) * (w - ax)` by
    USING_RING_TAC
      [``(t + t) * (m - n) =
           (s - u) * m ** 2 + (w - s) * n ** 2 +
           (u - w) * (u + s + w)``,
       ``ax = m ** 2 - u - s``] >>
  `(m - n) * (m + l) * (w - ax) = (u - w) * (w - ax)` by
    USING_RING_TAC
      [``(m + l) * (w - ax) = (t + t) + (m + n) * (w - s)``,
       ``(m - n) * ((t + t) + (m + n) * (w - s)) =
           (u - w) * (w - ax)``] >>
  USING_RING_TAC
    [``(m - n) * (m + l) * (w - ax) = (u - w) * (w - ax)``,
     ``(w - ax) * ib = ring_1 r``]
QED

(* A geometric slope identity, not a pairing-law premise.  Its hypotheses
   are the secant/tangent equations of the two first chords and the actual
   secant equation at the second addition. *)
Theorem pairing_slope_product_algebra:
  !(r:'a Ring) u v s t w z a m n l ib.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;w;z;a;m;n;l;ib] /\
  t - v = m * (s - u) /\ z - t = n * (w - s) /\
  m * (v + t) = u ** 2 + u * s + s ** 2 + a /\
  n * (t + z) = s ** 2 + s * w + w ** 2 + a /\
  l * (w - (m ** 2 - u - s)) =
    z - (m * (u - (m ** 2 - u - s)) - v) /\
  (w - (m ** 2 - u - s)) * ib = ring_1 r ==>
  (m - n) * (m + l) = u - w
Proof
  rpt gen_tac >> REWRITE_TAC[EVERY_DEF] >> BETA_TAC >> strip_tac >>
  MP_TAC
    (Q.SPECL
      [`r`,`u`,`v`,`s`,`t`,`w`,`z`,`a`,`m`,`n`,`l`,
       `m ** 2 - u - s`, `m * (u - (m ** 2 - u - s)) - v`, `ib`]
      pairing_slope_product_coordinates_algebra) >>
  DISCH_THEN MATCH_MP_TAC >> ASM_SIMP_TAC bool_ss [EVERY_DEF] >>
  RING_DEEP_CLOSURE_TAC
QED

(* A pure polynomial syzygy.  Once the five elementary coordinate
   substitutions are made, the cocycle difference is exactly a multiple
   of the curve-equation residual plus a multiple of the final secant
   residual.  This avoids a large, opaque ideal search. *)
Theorem pairing_cocycle_normal_form:
  !(r:'a Ring) u v s m n l x y w k t a b ax ay bx by.
  EVERY (\q. q IN ring_carrier r) [u;v;s;m;n;l;x;y] /\
  w = u - (m - n) * (m + l) /\
  k = l + m - n /\
  t = v + m * (s - u) /\
  a = m * (v + t) - u ** 2 - u * s - s ** 2 /\
  b = v ** 2 - u ** 3 - a * u /\
  ax = m ** 2 - u - s /\
  ay = m * (u - ax) - v /\
  bx = n ** 2 - s - w /\
  by = n * (s - bx) - t ==>
  pairing_ring_chord r m u v x y *
        pairing_ring_chord r l ax ay x y * (x - bx) -
      pairing_ring_chord r n s t x y *
        pairing_ring_chord r k u v x y * (x - ax) =
      (ax - bx) * (y ** 2 - (x ** 3 + a * x + b)) +
      (x - ax) * pairing_ring_chord r m u v x y *
        (k * (bx - u) - (by - v))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `by = _` SUBST_ALL_TAC >>
  qpat_x_assum `bx = _` SUBST_ALL_TAC >>
  qpat_x_assum `ay = _` SUBST_ALL_TAC >>
  qpat_x_assum `ax = _` SUBST_ALL_TAC >>
  qpat_x_assum `b = _` SUBST_ALL_TAC >>
  qpat_x_assum `a = _` SUBST_ALL_TAC >>
  qpat_x_assum `t = _` SUBST_ALL_TAC >>
  qpat_x_assum `k = _` SUBST_ALL_TAC >>
  qpat_x_assum `w = _` SUBST_ALL_TAC >>
  fs[EVERY_DEF, pairing_ring_chord_def] >> CURVE_RING_TAC
QED

Definition pairing_ring_product_def:
  (pairing_ring_product (r:'a Ring) [] = ring_1 r) /\
  (pairing_ring_product r (h::t) =
     ring_mul r h (pairing_ring_product r t))
End

Theorem pairing_ring_product_carrier:
  !xs. EVERY (\x. x IN ring_carrier r) xs ==>
  pairing_ring_product (r:'a Ring) xs IN ring_carrier r
Proof
  Induct >>
  simp[pairing_ring_product_def, EVERY_DEF, RING_1, RING_MUL]
QED

Theorem pairing_ring_product_units:
  !xs. pairing_ring_product (r:'a Ring) (MAP (\x. ring_1 r) xs) = ring_1 r
Proof
  Induct >> simp[pairing_ring_product_def, RING_MUL_LID, RING_1]
QED

Theorem pairing_ring_product_map_mul:
  !xs. EVERY (\x. f x IN ring_carrier r /\ g x IN ring_carrier r) xs ==>
  pairing_ring_product (r:'a Ring)
    (MAP (\x. ring_mul r (f x) (g x)) xs) =
  ring_mul r (pairing_ring_product r (MAP f xs))
             (pairing_ring_product r (MAP g xs))
Proof
  Induct >-
    simp[pairing_ring_product_def, RING_MUL_LID, RING_1] >>
  rpt strip_tac >> fs[EVERY_DEF] >>
  `pairing_ring_product r (MAP f xs) IN ring_carrier r /\
   pairing_ring_product r (MAP g xs) IN ring_carrier r` by
    (conj_tac >> irule pairing_ring_product_carrier >>
     fs[EVERY_MAP, EVERY_MEM]) >>
  ASM_SIMP_TAC bool_ss [MAP, pairing_ring_product_def] >>
  ringLib.RING_USING_TAC [] >> RING_CLOSURE_TAC
QED

Theorem pairing_ring_chord_carrier:
  !(r:'a Ring) m u v x y.
  EVERY (\q. q IN ring_carrier r) [m;u;v;x;y] ==>
  pairing_ring_chord r m u v x y IN ring_carrier r
Proof
  simp[EVERY_DEF, pairing_ring_chord_def, RING_SUB, RING_MUL]
QED

val PAIRING_CHORD_CLOSURE_TAC =
  REPEAT (FIRST
    [FIRST_ASSUM ACCEPT_TAC,
     MATCH_MP_TAC (SIMP_RULE bool_ss [EVERY_DEF] pairing_ring_chord_carrier),
     MATCH_MP_TAC RING_SUB, MATCH_MP_TAC RING_MUL, MATCH_MP_TAC RING_ADD,
     MATCH_MP_TAC RING_NEG, MATCH_MP_TAC RING_POW,
     MATCH_MP_TAC RING_OF_NUM, CONJ_TAC]);

(* This is the cleared cocycle, derived from a polynomial syzygy and
   low-degree geometric slope identities.  The identities are supplied
   independently by the slope lemmas, not by a pairing-law premise.
   Solved-coordinate equalities are consumed before simplification, so
   their original equations cannot create rewriting cycles. *)
Theorem pairing_nonvertical_cocycle_algebra:
  !(r:'a Ring) u v s t w a b m n k l x y ax ay bx.
  EVERY (\q. q IN ring_carrier r) [u;v;s;t;w;a;b;m;n;k;l;x;y] /\
    v ** 2 = u ** 3 + a * u + b /\ y ** 2 = x ** 3 + a * x + b /\
    t - v = m * (s - u) /\
    m * (v + t) = u ** 2 + u * s + s ** 2 + a /\
    k - l = m - n /\ (m - n) * (m + l) = u - w /\
    k * ((n ** 2 - s - w) - u) =
      (n * (s - (n ** 2 - s - w)) - t) - v /\
  ax = m ** 2 - u - s /\
  ay = m * (u - ax) - v /\
  bx = n ** 2 - s - w ==>
  pairing_ring_chord r m u v x y *
        pairing_ring_chord r l ax ay x y * (x - bx) =
      pairing_ring_chord r n s t x y *
        pairing_ring_chord r k u v x y * (x - ax)
Proof
  rpt gen_tac >> REWRITE_TAC[EVERY_DEF] >> BETA_TAC >> strip_tac >>
  qpat_x_assum `bx = _` SUBST_ALL_TAC >>
  qpat_x_assum `ay = _` SUBST_ALL_TAC >>
  qpat_x_assum `ax = _` SUBST_ALL_TAC >>
  `EVERY (\q. q IN ring_carrier r) [u;v;s;m;n;l;x;y]` by
    ASM_SIMP_TAC bool_ss [EVERY_DEF] >>
  `k = l + m - n` by USING_RING_TAC [``k - l = m - n``] >>
  `w = u - (m - n) * (m + l)` by
    USING_RING_TAC [``(m - n) * (m + l) = u - w``] >>
  `a = m * (v + t) - u ** 2 - u * s - s ** 2` by
    USING_RING_TAC [``m * (v + t) = u ** 2 + u * s + s ** 2 + a``] >>
  `b = v ** 2 - u ** 3 - a * u` by
    USING_RING_TAC [``v ** 2 = u ** 3 + a * u + b``] >>
  `t = v + m * (s - u)` by USING_RING_TAC [``t - v = m * (s - u)``] >>
  MP_TAC
    (MATCH_MP
      (SIMP_RULE bool_ss [] (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
        (Q.SPECL [`r`,`u`,`v`,`s`,`m`,`n`,`l`,`x`,`y`]
          pairing_cocycle_normal_form)))
      (ASSUME ``EVERY (\q. q IN ring_carrier r) [u;v;s;m;n;l;x;y]``)) >>
  PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >>
  qpat_x_assum `t = v + m * (s - u)`
    (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  qpat_x_assum `a = m * (v + t) - u ** 2 - u * s - s ** 2`
    (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  qpat_x_assum `b = v ** 2 - u ** 3 - a * u`
    (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  qpat_x_assum `k = l + m - n`
    (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  qpat_x_assum `w = u - (m - n) * (m + l)`
    (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  PURE_ASM_REWRITE_TAC[] >> USING_RING_TAC [] >> PAIRING_CHORD_CLOSURE_TAC
QED

Theorem pairing_slope_sum_algebra:
  !(r:'a Ring) u v s t w z m n ax ay bx by k l ia.
  EVERY (\q. q IN ring_carrier r)
    [u;v;s;t;w;z;m;n;ax;ay;bx;by;k;l;ia] /\
  t - v = m * (s - u) /\ z - t = n * (w - s) /\
  ax = m ** 2 - u - s /\ ay = m * (u - ax) - v /\
  bx = n ** 2 - s - w /\ by = n * (s - bx) - t /\
  k * (bx - u) = by - v /\ l * (w - ax) = z - ay /\
  (m - n) * (m + l) = u - w /\ (bx - u) * ia = ring_1 r ==>
  k - l = m - n
Proof
  rpt gen_tac >> REWRITE_TAC[EVERY_DEF] >> BETA_TAC >> strip_tac >>
  `(k + n) * (bx - u) = (m + n) * (s - u) - (t + t)` by
    USING_RING_TAC
      [``k * (bx - u) = by - v``, ``by = n * (s - bx) - t``,
       ``t - v = m * (s - u)``] >>
  `(m + l) * (w - ax) = (t + t) + (m + n) * (w - s)` by
    USING_RING_TAC
      [``l * (w - ax) = z - ay``, ``ay = m * (u - ax) - v``,
       ``t - v = m * (s - u)``, ``z - t = n * (w - s)``] >>
  `(bx - u) + (w - ax) = (n - m) * (m + n)` by
    USING_RING_TAC
      [``ax = m ** 2 - u - s``, ``bx = n ** 2 - s - w``] >>
  `(m + l) * ((bx - u) + (w - ax)) = (m + n) * (w - u)` by
    USING_RING_TAC
      [``(bx - u) + (w - ax) = (n - m) * (m + n)``,
       ``(m - n) * (m + l) = u - w``] >>
  `(k - l - (m - n)) * (bx - u) = ring_0 r` by
    USING_RING_TAC
      [``(k + n) * (bx - u) = (m + n) * (s - u) - (t + t)``,
       ``(m + l) * (w - ax) = (t + t) + (m + n) * (w - s)``,
       ``(m + l) * ((bx - u) + (w - ax)) =
           (m + n) * (w - u)``] >>
  USING_RING_TAC
    [``(k - l - (m - n)) * (bx - u) = ring_0 r``,
     ``(bx - u) * ia = ring_1 r``]
QED

(* Concrete finite intersection lists.  A line certificate consists only
   of the three Vieta equations above, not an assumed divisor theorem.
   The vertical list retains both intersections when they coincide. *)
Datatype:
  pairing_intersection =
    PairingLineRoots 'a 'a 'a 'a 'a
  | PairingVerticalRoots 'a 'a
  | PairingUnitRoots
End

Definition pairing_intersection_value_def:
  (pairing_intersection_value (r:'a Ring)
     (PairingLineRoots m c x1 x2 x3) (x,y) = y - (m * x + c)) /\
  (pairing_intersection_value r (PairingVerticalRoots s t) (x,y) = x - s) /\
  (pairing_intersection_value r PairingUnitRoots (x,y) = ring_1 r)
End

Definition pairing_intersection_roots_def:
  (pairing_intersection_roots (r:'a Ring)
     (PairingLineRoots m c x1 x2 x3) =
     [(x1,m * x1 + c); (x2,m * x2 + c); (x3,m * x3 + c)]) /\
  (pairing_intersection_roots r (PairingVerticalRoots s t) =
     [(s,t); (s,ring_neg r t)]) /\
  (pairing_intersection_roots r PairingUnitRoots = [])
End

Definition pairing_intersection_valid_def:
  (pairing_intersection_valid (r:'a Ring) a b
     (PairingLineRoots m c x1 x2 x3) <=>
     EVERY (\q. q IN ring_carrier r) [m;c;x1;x2;x3] /\
     pairing_cubic_split r a b m c x1 x2 x3) /\
  (pairing_intersection_valid r a b (PairingVerticalRoots s t) <=>
     s IN ring_carrier r /\ t IN ring_carrier r /\
     t ** 2 = s ** 3 + a * s + b) /\
  (pairing_intersection_valid r a b PairingUnitRoots <=> T)
End

Definition pairing_intersection_odd_def:
  (pairing_intersection_odd (PairingLineRoots m c x1 x2 x3) <=> T) /\
  (pairing_intersection_odd (PairingVerticalRoots s t) <=> F) /\
  (pairing_intersection_odd PairingUnitRoots <=> F)
End

Definition pairing_intersection_cross_def:
  pairing_intersection_cross (r:'a Ring) f g =
    pairing_ring_product r
      (MAP (pairing_intersection_value r f)
           (pairing_intersection_roots r g))
End

Theorem pairing_intersection_value_carrier:
  pairing_intersection_valid (r:'a Ring) a b d /\
  x IN ring_carrier r /\ y IN ring_carrier r ==>
  pairing_intersection_value r d (x,y) IN ring_carrier r
Proof
  Cases_on `d` >>
  rw[pairing_intersection_valid_def, pairing_intersection_value_def,
     EVERY_DEF] >>
  RING_CLOSURE_TAC >> RING_DEEP_CLOSURE_TAC
QED

Theorem pairing_cubic_split_root_on_curve:
  EVERY (\q. q IN ring_carrier r) [a;b;m;c;x1;x2;x3;x] /\
  pairing_cubic_split (r:'a Ring) a b m c x1 x2 x3 /\
  MEM x [x1;x2;x3] ==>
  (m * x + c) ** 2 = x ** 3 + a * x + b
Proof
  simp[pairing_cubic_split_def, EVERY_DEF, MEM] >>
  rpt strip_tac >> gvs[] >> CURVE_RING_TAC
QED

Theorem pairing_intersection_root_value:
  pairing_intersection_valid (r:'a Ring) a b d /\
  MEM (x,y) (pairing_intersection_roots r d) ==>
  pairing_intersection_value r d (x,y) = ring_0 r
Proof
  Cases_on `d` >>
  rw[pairing_intersection_valid_def, pairing_intersection_roots_def,
     pairing_intersection_value_def, EVERY_DEF, MEM] >>
  USING_RING_TAC []
QED

Theorem pairing_intersection_roots_on_curve:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_intersection_valid (r:'a Ring) a b d /\
  MEM (x,y) (pairing_intersection_roots r d) ==>
  x IN ring_carrier r /\ y IN ring_carrier r /\
  y ** 2 = x ** 3 + a * x + b
Proof
  Cases_on `d` >>
  rw[pairing_intersection_valid_def, pairing_intersection_roots_def,
     EVERY_DEF, MEM, pairing_cubic_split_def] >>
  RING_CLOSURE_TAC >> RING_DEEP_CLOSURE_TAC >> CURVE_RING_TAC
QED

Theorem pairing_ring_product_map_carrier:
  !(r:'a Ring) f xs.
  (!x. MEM x xs ==> f x IN ring_carrier r) ==>
  pairing_ring_product r (MAP f xs) IN ring_carrier r
Proof
  rw[] >> irule pairing_ring_product_carrier >>
  fs[EVERY_MAP, EVERY_MEM]
QED

Theorem pairing_ring_product_interchange:
  !ys xs.
  (!x y. MEM x xs /\ MEM y ys ==> f x y IN ring_carrier r) ==>
  pairing_ring_product (r:'a Ring)
    (MAP (\x. pairing_ring_product r (MAP (f x) ys)) xs) =
  pairing_ring_product r
    (MAP (\y. pairing_ring_product r (MAP (\x. f x y) xs)) ys)
Proof
  Induct >-
    simp[pairing_ring_product_def, pairing_ring_product_units] >>
  rpt strip_tac >>
  `!x y. MEM x xs /\ MEM y ys ==> f x y IN ring_carrier r` by
    metis_tac[MEM] >>
  `pairing_ring_product r
     (MAP (\x. pairing_ring_product r (MAP (f x) ys)) xs) =
   pairing_ring_product r
     (MAP (\y. pairing_ring_product r (MAP (\x. f x y) xs)) ys)` by
    metis_tac[] >>
  ASM_SIMP_TAC bool_ss [MAP, pairing_ring_product_def] >>
  qpat_x_assum
    `pairing_ring_product r
       (MAP (\x. pairing_ring_product r (MAP (f x) ys)) xs) = _`
    (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  HO_MATCH_MP_TAC pairing_ring_product_map_mul >>
  rw[EVERY_MEM] >>
  metis_tac[pairing_ring_product_map_carrier, MEM]
QED

Theorem pairing_intersection_cross_unit_right:
  pairing_intersection_cross (r:'a Ring) f PairingUnitRoots = ring_1 r
Proof
  simp[pairing_intersection_cross_def, pairing_intersection_roots_def,
       pairing_ring_product_def]
QED

Theorem pairing_intersection_cross_unit_left:
  !g. pairing_intersection_cross (r:'a Ring) PairingUnitRoots g = ring_1 r
Proof
  Cases >>
  simp[pairing_intersection_cross_def, pairing_intersection_roots_def,
       pairing_intersection_value_def, pairing_ring_product_def,
       RING_MUL_LID, RING_1]
QED

Theorem pairing_intersection_cross_lines:
  !(r:'a Ring) m c u1 u2 u3 n d x1 x2 x3.
  EVERY (\q. q IN ring_carrier r) [m;c;n;d;x1;x2;x3] ==>
  pairing_intersection_cross r (PairingLineRoots m c u1 u2 u3)
    (PairingLineRoots n d x1 x2 x3) =
  pairing_line_product r m c n d x1 x2 x3
Proof
  simp[pairing_intersection_cross_def, pairing_intersection_roots_def,
       pairing_intersection_value_def, pairing_ring_product_def,
       pairing_line_product_def, EVERY_DEF] >>
  CURVE_RING_TAC
QED

Theorem pairing_intersection_cross_line_vertical:
  !(r:'a Ring) m c u1 u2 u3 s t.
  EVERY (\q. q IN ring_carrier r) [m;c;s;t] ==>
  pairing_intersection_cross r (PairingLineRoots m c u1 u2 u3)
    (PairingVerticalRoots s t) =
  (t - (m * s + c)) * (ring_neg r t - (m * s + c))
Proof
  simp[pairing_intersection_cross_def, pairing_intersection_roots_def,
       pairing_intersection_value_def, pairing_ring_product_def, EVERY_DEF] >>
  CURVE_RING_TAC
QED

Theorem pairing_intersection_cross_vertical_line:
  !(r:'a Ring) s t m c x1 x2 x3.
  EVERY (\q. q IN ring_carrier r) [s;x1;x2;x3] ==>
  pairing_intersection_cross r (PairingVerticalRoots s t)
    (PairingLineRoots m c x1 x2 x3) =
  (x1 - s) * (x2 - s) * (x3 - s)
Proof
  simp[pairing_intersection_cross_def, pairing_intersection_roots_def,
       pairing_intersection_value_def, pairing_ring_product_def, EVERY_DEF] >>
  CURVE_RING_TAC
QED

Theorem pairing_intersection_cross_verticals:
  !(r:'a Ring) s t u v.
  EVERY (\q. q IN ring_carrier r) [s;u] ==>
  pairing_intersection_cross r (PairingVerticalRoots s t)
    (PairingVerticalRoots u v) =
  (u - s) * (u - s)
Proof
  simp[pairing_intersection_cross_def, pairing_intersection_roots_def,
       pairing_intersection_value_def, pairing_ring_product_def, EVERY_DEF] >>
  CURVE_RING_TAC
QED

Theorem pairing_intersection_lines_reciprocity:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_intersection_valid (r:'a Ring) a b
    (PairingLineRoots m c u1 u2 u3) /\
  pairing_intersection_valid r a b (PairingLineRoots n d x1 x2 x3) ==>
  pairing_intersection_cross r (PairingLineRoots m c u1 u2 u3)
    (PairingLineRoots n d x1 x2 x3) =
  ring_neg r (pairing_intersection_cross r
    (PairingLineRoots n d x1 x2 x3) (PairingLineRoots m c u1 u2 u3))
Proof
  simp[pairing_intersection_valid_def, EVERY_DEF] >> rpt strip_tac >>
  ASM_SIMP_TAC bool_ss [pairing_intersection_cross_lines, EVERY_DEF] >>
  MP_TAC (Q.SPECL
    [`r`,`a`,`b`,`m`,`c`,`n`,`d`,`u1`,`u2`,`u3`,`x1`,`x2`,`x3`]
    pairing_line_line_reciprocity) >>
  ASM_SIMP_TAC bool_ss [EVERY_DEF]
QED

Theorem pairing_intersection_line_vertical_reciprocity:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_intersection_valid (r:'a Ring) a b
    (PairingLineRoots m c u1 u2 u3) /\
  pairing_intersection_valid r a b (PairingVerticalRoots s t) ==>
  pairing_intersection_cross r (PairingLineRoots m c u1 u2 u3)
    (PairingVerticalRoots s t) =
  pairing_intersection_cross r (PairingVerticalRoots s t)
    (PairingLineRoots m c u1 u2 u3)
Proof
  simp[pairing_intersection_valid_def, EVERY_DEF] >> rpt strip_tac >>
  ASM_SIMP_TAC bool_ss
    [pairing_intersection_cross_line_vertical,
     pairing_intersection_cross_vertical_line, EVERY_DEF] >>
  PURE_REWRITE_TAC [ringLibTheory.ring_sub] >>
  MP_TAC (Q.SPECL
    [`r`,`a`,`b`,`m`,`c`,`u1`,`u2`,`u3`,`s`,`t`]
    pairing_line_vertical_reciprocity) >>
  ASM_SIMP_TAC bool_ss [EVERY_DEF, ringLibTheory.ring_sub]
QED

Theorem pairing_intersection_verticals_reciprocity:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_intersection_valid (r:'a Ring) a b (PairingVerticalRoots s t) /\
  pairing_intersection_valid r a b (PairingVerticalRoots u v) ==>
  pairing_intersection_cross r (PairingVerticalRoots s t)
    (PairingVerticalRoots u v) =
  pairing_intersection_cross r (PairingVerticalRoots u v)
    (PairingVerticalRoots s t)
Proof
  simp[pairing_intersection_valid_def, EVERY_DEF] >> rpt strip_tac >>
  ASM_SIMP_TAC bool_ss [pairing_intersection_cross_verticals, EVERY_DEF] >>
  MP_TAC (Q.SPECL [`r`,`s`,`u`] pairing_vertical_vertical_reciprocity) >>
  ASM_SIMP_TAC bool_ss [ringLibTheory.ring_sub] >> metis_tac[]
QED

(* A restricted reciprocity theorem for actual affine evaluations at the
   complete finite intersection lists.  The odd/odd sign is proved by
   cubic resultants; neither disjointness nor nonzero values are assumed. *)
Theorem pairing_intersection_reciprocity:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_intersection_valid (r:'a Ring) a b f /\
  pairing_intersection_valid r a b g ==>
  pairing_intersection_cross r f g =
    if pairing_intersection_odd f /\ pairing_intersection_odd g
    then ring_neg r (pairing_intersection_cross r g f)
    else pairing_intersection_cross r g f
Proof
  Cases_on `f` >> Cases_on `g` >>
  simp[pairing_intersection_odd_def, pairing_intersection_cross_unit_right,
       pairing_intersection_cross_unit_left] >>
  metis_tac
    [SIMP_RULE bool_ss [EVERY_DEF] pairing_intersection_lines_reciprocity,
     SIMP_RULE bool_ss [EVERY_DEF] pairing_intersection_line_vertical_reciprocity,
     SIMP_RULE bool_ss [EVERY_DEF] pairing_intersection_verticals_reciprocity]
QED

Theorem pairing_intersection_odd_degree:
  !d. pairing_intersection_odd d =
    ODD (LENGTH (pairing_intersection_roots (r:'a Ring) d))
Proof
  Cases >> simp[pairing_intersection_odd_def, pairing_intersection_roots_def]
QED

Theorem pairing_intersection_cross_carrier:
  EVERY (\q. q IN ring_carrier r) [a;b] /\
  pairing_intersection_valid (r:'a Ring) a b f /\
  pairing_intersection_valid r a b g ==>
  pairing_intersection_cross r f g IN ring_carrier r
Proof
  rw[pairing_intersection_cross_def] >>
  irule pairing_ring_product_map_carrier >>
  Cases >> rpt strip_tac >>
  metis_tac
    [SIMP_RULE bool_ss [EVERY_DEF] pairing_intersection_roots_on_curve,
     pairing_intersection_value_carrier]
QED
