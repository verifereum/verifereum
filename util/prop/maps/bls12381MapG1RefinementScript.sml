(* End-to-end EIP-2537 Fp-to-G1 map refinement.
   bls12381_map_g1_correct constructs the specified subgroup point for
   t< p; bls12381_map_g1_point_unique identifies every specification result
   with that point. bls12381_map_g1_refinement relates the executable SWU,
   isogeny and cofactor pipeline to it. bls12381_map_fp_to_g1_correct proves
   equality of the byte operation and independent specification on all
   inputs, with exact rejection of non-64-byte or noncanonical Fp inputs.
   This is a field-to-curve map, not a hash-to-curve security result. *)

Theory bls12381MapG1Refinement
Ancestors
  bls12381G1ApiCorrectness curvePointBound ringLib
  bls12381G1Correctness bls12381G1Instance bls12381EncodingCorrectness
  shortWeierstrass list rich_list option pair words
  bls12381MapG1Correctness bls12381FieldCorrectness bls12381
  shortWeierstrassGroup shortWeierstrassProjective namedPrimeFields cryptoField
  arithmetic field fieldInstances ring group monoid polynomial polyRoot
  polyRing polyWeak
Libs
  ringLib polynomialCertificateLib cv_transLib certificateComputeLib

fun substitute_equation_premises variables theorem =
  SPEC_ALL (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
    (Q.GENL variables theorem));

(* Fermat controls the actual square-root-division candidate even when its
   verification flag is false.  The field factorization below separates
   this mathematical fact from the executable verification predicate. *)
val bls12381_map_g1_refinement_ring_ops =
  MATCH_MP sw_ring_ops bls12381_base_field_field;

val bls12381_map_g1_field_difference_squares =
  SIMP_RULE std_ss [ringLibTheory.ring_sub, bls12381_map_g1_refinement_ring_ops]
    (ISPEC ``toRing bls12381_base_field`` bls12381_map_g2_square_factor);

Theorem bls12381_map_g1_square_roots[local]:
  x < bls12381p /\ y < bls12381p /\
  bls12381_base_field.prod.op x x = bls12381_base_field.prod.op y y ==>
  x = y \/ y = bls12381_base_field.sum.inv x
Proof
  strip_tac >>
  `x IN bls12381_base_field.carrier /\
   y IN bls12381_base_field.carrier` by simp[bls12381_base_carrier] >>
  mp_tac (Q.SPECL [`x`,`y`] bls12381_map_g1_field_difference_squares) >>
  ONCE_REWRITE_TAC[TWO] >>
  asm_simp_tac std_ss[field_exp_SUC, field_exp_1, bls12381_base_field_field,
    field_mult_element,
    field_add_rneg, field_mult_eq_zero, field_add_element,
    field_neg_element, field_add_eq_zero, field_neg_eq] >>
  metis_tac[]
QED

Theorem bls12381_map_g1_candidate_square_power[local]:
  ((u:num) * (u * v ** 3) ** ((bls12381p - 1) DIV 2)) ** 2 =
  u ** 2 * (u ** (bls12381p - 1) * (v ** (bls12381p - 1)) ** 3)
Proof
  REWRITE_TAC[EXP_BASE_MULT, GSYM EXP_EXP_MULT, bls12381p_def] >>
  CONV_TAC numLib.REDUCE_CONV
QED

Theorem bls12381_sqrt_div_fq_residual_square:
  u < bls12381p /\ v < bls12381p /\ v <> 0 /\
  q = bls12381$fmul
              (bls12381$fmul (SND (sqrt_div_fq u v))
                (SND (sqrt_div_fq u v))) v ==>
  bls12381$fmul q q = bls12381$fmul u u
Proof
  MAP_EVERY Q.SPEC_TAC [(`q`, `q`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  simp_tac std_ss[LET_THM] >> strip_tac >>
  REWRITE_TAC[bls12381_sqrt_div_fq_power] >>
  Cases_on `u = 0` >- simp[bls12381Theory.fmul_def] >>
  `0 < u /\ 0 < v` by decide_tac >>
  `u ** (bls12381p - 1) MOD bls12381p = 1 /\
   v ** (bls12381p - 1) MOD bls12381p = 1` by
    metis_tac[fermat_little, bls12381_moduli_prime] >>
  `((v ** (bls12381p - 1)) ** 3) MOD bls12381p = 1` by
   (ONCE_REWRITE_TAC[GSYM MOD_EXP] >>
    asm_simp_tac std_ss[EXP, MULT_CLAUSES, LESS_MOD,
      bls12381_moduli_positive]) >>
  `(u ** (bls12381p - 1) * (v ** (bls12381p - 1)) ** 3)
      MOD bls12381p = 1` by
   (ONCE_REWRITE_TAC[GSYM MOD_TIMES2] >>
    asm_simp_tac std_ss[MULT_CLAUSES, LESS_MOD,
      bls12381_moduli_positive]) >>
  REWRITE_TAC[bls12381Theory.fmul_def, GSYM EXP_2, MOD_EXP,
    bls12381_map_g1_candidate_square_power] >>
  ONCE_REWRITE_TAC[GSYM crypto_mod_mul_rreduce] >>
  asm_simp_tac std_ss[MULT_CLAUSES]
QED

Theorem bls12381_sqrt_div_fq_residual_dichotomy:
  u < bls12381p /\ v < bls12381p /\ v <> 0 ==>
  bls12381$fmul
    (bls12381$fmul (SND (sqrt_div_fq u v)) (SND (sqrt_div_fq u v))) v = u \/
  bls12381$fmul
    (bls12381$fmul (SND (sqrt_div_fq u v)) (SND (sqrt_div_fq u v))) v =
      bls12381$fneg u
Proof
  strip_tac >>
  qabbrev_tac `q = bls12381$fmul
    (bls12381$fmul (SND (sqrt_div_fq u v)) (SND (sqrt_div_fq u v))) v` >>
  `q < bls12381p` by simp[Abbr `q`, bls12381_field_lt] >>
  `bls12381_base_field.prod.op q q =
   bls12381_base_field.prod.op u u` by
   (mp_tac (substitute_equation_premises [`q`] bls12381_sqrt_div_fq_residual_square) >>
    asm_simp_tac std_ss[LET_THM, GSYM bls12381_fmul_field, Abbr `q`]) >>
  `q = u \/ u = bls12381_base_field.sum.inv q` by
    metis_tac[bls12381_map_g1_square_roots] >>
  metis_tac[bls12381_fneg_field, field_neg_eq_swap,
    bls12381_base_carrier, bls12381_base_field_field]
QED

Theorem bls12381_sqrt_div_fq_nonsquare:
  u < bls12381p /\ v < bls12381p /\ v <> 0 /\
  ~FST (sqrt_div_fq u v) ==>
  bls12381$fmul
    (bls12381$fmul (SND (sqrt_div_fq u v)) (SND (sqrt_div_fq u v))) v =
      bls12381$fneg u
Proof
  metis_tac[bls12381_sqrt_div_fq_residual_dichotomy,
    bls12381_sqrt_div_fq_check]
QED

Theorem bls12381_map_g1_swu_fallback_algebra:
  !(r:'a Ring) y t c z u v.
    y IN ring_carrier r /\ t IN ring_carrier r /\
    c IN ring_carrier r /\ z IN ring_carrier r /\
    u IN ring_carrier r /\ v IN ring_carrier r /\
    ring_mul r (ring_pow r y 2) v = ring_neg r u /\
    ring_pow r c 2 = ring_neg r (ring_pow r z 3) ==>
    ring_mul r
      (ring_pow r
        (ring_mul r (ring_mul r y (ring_pow r t 3)) c) 2) v =
    ring_mul r (ring_pow r (ring_mul r z (ring_pow r t 2)) 3) u
Proof
  rpt gen_tac >> strip_tac >> ringLib.RING_TAC
QED

Overload "+"[local] = ``ring_add (r:'a Ring)``
Overload "*"[local] = ``ring_mul (r:'a Ring)``
Overload "**"[local] = ``ring_pow (r:'a Ring)``

Theorem bls12381_map_g1_swu_second_polynomial:
  !(r:'a Ring) a b q s n d.
  a IN ring_carrier r /\ b IN ring_carrier r /\ q IN ring_carrier r /\
  s = q*q+q /\
  n = b*(s+ring_1 r) /\
  d = ring_neg r (a*s) ==>
  (q*n)**3 + a*(q*n)*d**2 + b*d**3 =
           q**3*(n**3+a*n*d**2+b*d**3)
Proof
  Unwind.UNWIND_FORALL_TAC >>
  simp_tac std_ss[LET_THM] >>
  rpt gen_tac >> strip_tac >> ringLib.RING_TAC
QED

Theorem bls12381_map_g1_swu_projective_chart:
  !(r:'a Ring) y d n a b.
    y IN ring_carrier r /\ d IN ring_carrier r /\
    n IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
    y**2*d**3 = n**3+a*n*d**2+b*d**3 ==>
    (y*d)**2*d = n**3+a*n*d**2+b*d**3
Proof
  rpt gen_tac >> strip_tac >> ringLib.RING_TAC
QED

(* No ordinate on the auxiliary curve is zero.  The certificate checks
   X^p modulo the cubic and a Bezout identity, rather than enumerating
   field elements or assuming an isogeny/cardinality transfer. *)
val bls12381_map_g1_auxiliary_polynomial =
  rhs (concl (EVAL
    ``[bls12381_map_g1_b; bls12381_map_g1_a; 0; 1]``));

val bls12381_map_g1_auxiliary_no_roots_certificate =
  polynomialCertificateLib.NO_ROOTS_RULE
    (REWRITE_RULE [bls12381p_def] (CONJUNCT1 bls12381_moduli_prime))
    bls12381_map_g1_auxiliary_polynomial;

Theorem bls12381_map_g1_auxiliary_no_roots:
  poly_roots bls12381_base_field
    [bls12381_map_g1_b; bls12381_map_g1_a; 0; 1] = {}
Proof
  REWRITE_TAC[bls12381_fields, bls12381p_def,
    bls12381_map_g1_a_def, bls12381_map_g1_b_def] >>
  ACCEPT_TAC bls12381_map_g1_auxiliary_no_roots_certificate
QED

Theorem bls12381_map_g1_swu_fallback_multiplications[local]:
  !(r:'a Ring) y t c z u v yy q.
  y IN ring_carrier r /\ t IN ring_carrier r /\
      c IN ring_carrier r /\ z IN ring_carrier r /\
      u IN ring_carrier r /\ v IN ring_carrier r /\
      (y * y) * v = ring_neg r u /\
      c * c = ring_neg r (z * (z * z)) /\
  yy = (y * ((t * t) * t)) * c /\
  q = z * (t * t) ==>
  (yy * yy) * v = (q * (q * q)) * u
Proof
  Unwind.UNWIND_FORALL_TAC >>
  simp_tac std_ss[LET_THM] >>
  rpt gen_tac >> strip_tac >> ringLib.RING_TAC
QED

val bls12381_map_g1_swu_fallback_field =
  SIMP_RULE std_ss[bls12381_map_g1_refinement_ring_ops]
    (ISPEC ``toRing bls12381_base_field``
      (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) bls12381_map_g1_swu_fallback_multiplications));

Theorem bls12381_map_g1_adjusted_root:
  u < bls12381p /\ v < bls12381p /\ t < bls12381p /\ v <> 0 /\
    ~FST (sqrt_div_fq u v) /\
  y = bls12381$fmul
              (bls12381$fmul (SND (sqrt_div_fq u v))
                (bls12381$fmul (bls12381$fmul t t) t))
              sqrt_minus_11_cubed /\
  q = bls12381$fmul 11 (bls12381$fmul t t) ==>
  bls12381$fmul (bls12381$fmul y y) v =
         bls12381$fmul (bls12381$fmul q (bls12381$fmul q q)) u
Proof
  MAP_EVERY Q.SPEC_TAC [(`q`, `q`), (`y`, `y`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >>
  `11 < bls12381p` by simp[bls12381p_def] >>
  mp_tac (Q.SPECL
    [`SND (sqrt_div_fq u v)`, `t`, `sqrt_minus_11_cubed`,
     `11`, `u`, `v`] bls12381_map_g1_swu_fallback_field) >>
  asm_simp_tac std_ss[LET_THM, bls12381_base_carrier,
    GSYM bls12381_fmul_field, GSYM bls12381_fneg_field,
    bls12381_field_lt, bls12381_sqrt_div_fq_closed,
    bls12381_map_g1_adjustment_square, bls12381_sqrt_div_fq_nonsquare]
QED

fun bls12381_map_g1_natural_ring_tac (asl,w) =
  let
    val th = Grobner.NUM_RING w
  in
    ACCEPT_TAC (if aconv (concl th) w then th else EQT_ELIM th) (asl,w)
  end;

Theorem bls12381_map_g1_auxiliary_eval:
  poly_eval bls12381_base_field
    [bls12381_map_g1_b; bls12381_map_g1_a; 0; 1] x =
      bls12381_map_g1_rhs x
Proof
  simp[poly_eval_def, bls12381_map_g1_rhs_def,
    bls12381_base_exp_residue, bls12381_fields, GF_eval,
    crypto_mod_add_lreduce, crypto_mod_add_rreduce,
    crypto_mod_mul_lreduce, crypto_mod_mul_rreduce,
    bls12381_moduli_positive] >>
  AP_THM_TAC >> AP_TERM_TAC >> bls12381_map_g1_natural_ring_tac
QED

Theorem bls12381_map_g1_auxiliary_rhs_nonzero:
  x < bls12381p ==> bls12381_map_g1_rhs x <> 0
Proof
  strip_tac >>
  `~(x IN poly_roots bls12381_base_field
      [bls12381_map_g1_b; bls12381_map_g1_a; 0; 1])` by
    simp[bls12381_map_g1_auxiliary_no_roots] >>
  fs[poly_roots_member, poly_root_def, bls12381_base_carrier,
    bls12381_map_g1_auxiliary_eval, bls12381_fields, GF_eval]
QED

Theorem bls12381_sswu_g1_exception_root:
  d = bls12381$fmul sswu_z_g1 iso_11_a /\
  n = iso_11_b /\
  d2 = bls12381$fmul d d /\
  v = bls12381$fmul d2 d /\
  u = bls12381$fadd (bls12381$fmul (bls12381$fmul n n) n)
              (bls12381$fadd
                (bls12381$fmul iso_11_a (bls12381$fmul n d2))
                (bls12381$fmul iso_11_b v)) ==>
  FST (sqrt_div_fq u v)
Proof
  MAP_EVERY Q.SPEC_TAC [(`u`, `u`), (`v`, `v`), (`d2`, `d2`), (`n`, `n`), (`d`, `d`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  CONV_TAC cv_transLib.cv_eval
QED

Theorem bls12381_map_g1_second_multiplications[local]:
  !(r:'a Ring) a b q s n d nn d2 v.
  a IN ring_carrier r /\ b IN ring_carrier r /\ q IN ring_carrier r /\
  s = q + q * q /\
  n = b * (s + ring_1 r) /\
  d = ring_neg r (a * s) /\
  nn = n * q /\
  d2 = d * d /\
  v = d2 * d ==>
  (nn * nn) * nn + (a * (nn * d2) + b * v) =
           (q * (q * q)) * ((n * n) * n + (a * (n * d2) + b * v))
Proof
  Unwind.UNWIND_FORALL_TAC >>
  simp_tac std_ss[LET_THM] >>
  rpt gen_tac >> strip_tac >> ringLib.RING_TAC
QED

val bls12381_map_g1_second_field =
  SIMP_RULE std_ss[bls12381_map_g1_refinement_ring_ops]
    (ISPEC ``toRing bls12381_base_field``
      (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) bls12381_map_g1_second_multiplications));

Theorem bls12381_map_g1_second_actual[local]:
  q < bls12381p /\
  s = bls12381$fadd q (bls12381$fmul q q) /\
  n = bls12381$fmul iso_11_b (bls12381$fadd s 1) /\
  d = bls12381$fneg (bls12381$fmul iso_11_a s) /\
  nn = bls12381$fmul n q /\
  d2 = bls12381$fmul d d /\
  v = bls12381$fmul d2 d ==>
  bls12381$fadd (bls12381$fmul (bls12381$fmul nn nn) nn)
         (bls12381$fadd
           (bls12381$fmul iso_11_a (bls12381$fmul nn d2))
           (bls12381$fmul iso_11_b v)) =
       bls12381$fmul (bls12381$fmul q (bls12381$fmul q q))
         (bls12381$fadd (bls12381$fmul (bls12381$fmul n n) n)
           (bls12381$fadd
             (bls12381$fmul iso_11_a (bls12381$fmul n d2))
             (bls12381$fmul iso_11_b v)))
Proof
  MAP_EVERY Q.SPEC_TAC
    [(`v`, `v`), (`d2`, `d2`), (`nn`, `nn`), (`d`, `d`), (`n`, `n`), (`s`, `s`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >>
  mp_tac (Q.SPECL [`iso_11_a`,`iso_11_b`,`q`]
    bls12381_map_g1_second_field) >>
  asm_simp_tac std_ss[LET_THM, bls12381_g1_identities,
    bls12381_base_carrier, GSYM bls12381_fmul_field,
    GSYM bls12381_fadd_field, GSYM bls12381_fneg_field,
    bls12381_field_lt,
    bls12381_map_g1_parameter_bounds]
QED

Theorem bls12381_map_g1_scale_ordinate[local]:
  bls12381$fmul
    (bls12381$fmul (bls12381$fmul y d) (bls12381$fmul y d)) d =
  bls12381$fmul (bls12381$fmul y y)
    (bls12381$fmul (bls12381$fmul d d) d)
Proof
  simp_tac std_ss[bls12381Theory.fmul_def,
    crypto_mod_mul_lreduce, crypto_mod_mul_rreduce] >>
  AP_THM_TAC >> AP_TERM_TAC >> bls12381_map_g1_natural_ring_tac
QED

Theorem bls12381_map_g1_negative_square[local]:
  y < bls12381p ==>
  bls12381$fmul (bls12381$fneg y) (bls12381$fneg y) = bls12381$fmul y y
Proof
  strip_tac >>
  mp_tac (Q.SPEC `y`
    (MATCH_MP field_neg_square bls12381_base_field_field)) >>
  asm_simp_tac std_ss[bls12381_base_carrier, field_exp_small,
    bls12381_base_field_field, field_neg_element,
    GSYM bls12381_fmul_field, GSYM bls12381_fneg_field]
QED

Theorem bls12381_map_g1_signed_square[local]:
  y < bls12381p ==>
  bls12381$fmul (if b then bls12381$fneg y else y)
    (if b then bls12381$fneg y else y) = bls12381$fmul y y
Proof
  Cases_on `b` >> simp[bls12381_map_g1_negative_square]
QED

Theorem bls12381_map_g1_product_nonzero[local]:
  x < bls12381p /\ y < bls12381p /\ x <> 0 /\ y <> 0 ==>
  bls12381$fmul x y <> 0
Proof
  metis_tac[bls12381_fmul_field, bls12381_base_carrier,
    bls12381_base_field_field, field_mult_eq_zero,
    bls12381_g1_identities]
QED

Theorem bls12381_map_g1_negation_zero[local]:
  x < bls12381p ==> (bls12381$fneg x = 0 <=> x = 0)
Proof
  rw[bls12381Theory.fneg_def] >> decide_tac
QED

Theorem bls12381_sswu_g1_homogeneous:
  t < bls12381p /\
  x = FST (sswu_g1 t) /\
  y = FST (SND (sswu_g1 t)) /\
  z = SND (SND (sswu_g1 t)) ==>
  bls12381$fmul (bls12381$fmul y y) z =
      bls12381$fadd (bls12381$fmul (bls12381$fmul x x) x)
        (bls12381$fadd
          (bls12381$fmul iso_11_a (bls12381$fmul x (bls12381$fmul z z)))
          (bls12381$fmul iso_11_b
            (bls12381$fmul (bls12381$fmul z z) z)))
Proof
  MAP_EVERY Q.SPEC_TAC [(`z`, `z`), (`y`, `y`), (`x`, `x`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >>
  `let (x,y,z) = sswu_g1 t in
    bls12381$fmul (bls12381$fmul y y) z =
    bls12381$fadd (bls12381$fmul (bls12381$fmul x x) x)
      (bls12381$fadd
        (bls12381$fmul iso_11_a (bls12381$fmul x (bls12381$fmul z z)))
        (bls12381$fmul iso_11_b
          (bls12381$fmul (bls12381$fmul z z) z)))`
    suffices_by simp_tac std_ss [LET_THM, pairTheory.ELIM_UNCURRY] >>
  simp_tac std_ss[sswu_g1_def, LET_THM, sswu_z_g1_def] >>
  pairarg_tac >> fs[] >>
  qabbrev_tac `q = bls12381$fmul 11 (bls12381$fmul t t)` >>
  qabbrev_tac `s = bls12381$fadd q (bls12381$fmul q q)` >>
  qabbrev_tac `n = bls12381$fmul iso_11_b (bls12381$fadd s 1)` >>
  qabbrev_tac `d = if bls12381$fneg (bls12381$fmul iso_11_a s) = 0
    then bls12381$fmul 11 iso_11_a
    else bls12381$fneg (bls12381$fmul iso_11_a s)` >>
  qabbrev_tac `v = bls12381$fmul (bls12381$fmul d d) d` >>
  qabbrev_tac `u = bls12381$fadd (bls12381$fmul (bls12381$fmul n n) n)
    (bls12381$fadd
      (bls12381$fmul iso_11_a (bls12381$fmul n (bls12381$fmul d d)))
      (bls12381$fmul iso_11_b v))` >>
  pairarg_tac >> fs[] >>
  rename1 `bls12381$sqrt_div_fq u v = (is_root,y_cand)` >>
  `q < bls12381p /\ s < bls12381p /\ n < bls12381p /\
   u < bls12381p /\ v < bls12381p` by
    simp[Abbr `q`, Abbr `s`, Abbr `n`, Abbr `u`, Abbr `v`,
      bls12381_field_lt] >>
  `d < bls12381p` by
   (rw[Abbr `d`] >> simp[bls12381_field_lt]) >>
  `bls12381$fmul 11 iso_11_a <> 0` by CONV_TAC cv_transLib.cv_eval >>
  `d <> 0` by (rw[Abbr `d`] >> fs[]) >>
  `v <> 0` by
    metis_tac[bls12381_map_g1_product_nonzero,
      bls12381_field_lt, Abbr `v`] >>
  `y_cand < bls12381p` by
   (mp_tac (Q.INST [`u` |-> `u`, `v` |-> `v`]
      bls12381_sqrt_div_fq_closed) >>
    asm_simp_tac std_ss[]) >>
  Cases_on `is_root` >> fs[]
  >- (qpat_x_assum `n = x` (fn th => SUBST_ALL_TAC (SYM th)) >>
      qpat_x_assum
        `bls12381$fmul
           (if bls12381$fsgn0 t <> bls12381$fsgn0 y_cand
            then bls12381$fneg y_cand else y_cand) d = y`
        (fn th => SUBST_ALL_TAC (SYM th)) >>
      qpat_x_assum `d = z` (fn th => SUBST_ALL_TAC (SYM th)) >>
      `bls12381$fmul (bls12381$fmul y_cand y_cand) v = u` by
       (mp_tac (Q.INST [`u` |-> `u`, `v` |-> `v`]
          bls12381_sqrt_div_fq_check) >>
        asm_simp_tac std_ss[]) >>
      asm_simp_tac std_ss[bls12381_map_g1_scale_ordinate,
        bls12381_map_g1_signed_square] >>
      fs[Abbr `u`, Abbr `v`]) >>
  (* Name the nonsquare branch's adjusted ordinate before substituting the
     three output coordinates; each equation then has a fixed role. *)
  qabbrev_tac `yy = bls12381$fmul
    (bls12381$fmul y_cand (bls12381$fmul (bls12381$fmul t t) t))
    sqrt_minus_11_cubed` >>
  qpat_x_assum `bls12381$fmul n q = x`
    (fn th => SUBST_ALL_TAC (SYM th)) >>
  qpat_x_assum
    `bls12381$fmul
       (if bls12381$fsgn0 t <> bls12381$fsgn0 yy
        then bls12381$fneg yy else yy) d = y`
    (fn th => SUBST_ALL_TAC (SYM th)) >>
  qpat_x_assum `d = z` (fn th => SUBST_ALL_TAC (SYM th)) >>
  `yy < bls12381p` by simp[Abbr `yy`, bls12381_field_lt] >>
  Cases_on `bls12381$fneg (bls12381$fmul iso_11_a s) = 0`
  >- (`bls12381$fmul iso_11_a s = 0` by
        metis_tac[bls12381_map_g1_negation_zero, bls12381_field_lt] >>
      `0 < iso_11_a /\ iso_11_a < bls12381p` by
        simp[bls12381_map_g1_parameter_bounds] >>
      `s = 0` by
        metis_tac[bls12381_map_g1_product_nonzero,
          DECIDE ``(0:num) < a ==> a <> 0``] >>
      `n = iso_11_b` by
        fs[Abbr `n`, bls12381Theory.fmul_def, bls12381Theory.fadd_def,
          bls12381_map_g1_parameter_bounds,
          bls12381_moduli_positive, LESS_MOD] >>
      `d = bls12381$fmul 11 iso_11_a` by fs[Abbr `d`] >>
      qpat_x_assum `n = iso_11_b` SUBST_ALL_TAC >>
      qpat_x_assum `d = bls12381$fmul 11 iso_11_a` SUBST_ALL_TAC >>
      mp_tac (substitute_equation_premises [`d`, `n`, `d2`, `v`, `u`] bls12381_sswu_g1_exception_root) >>
      fs[LET_THM, sswu_z_g1_def, Abbr `u`, Abbr `v`] >>
      qpat_x_assum `(F,y_cand) = bls12381$sqrt_div_fq _ _`
        (fn th => mp_tac (AP_TERM ``FST : bool # num -> bool`` th)) >>
      simp_tac std_ss[]) >>
  `bls12381$fmul (bls12381$fmul yy yy) v =
   bls12381$fmul (bls12381$fmul q (bls12381$fmul q q)) u` by
   (mp_tac (Q.INST [`u` |-> `u`, `v` |-> `v`, `t` |-> `t`]
      (substitute_equation_premises [`y`, `q`] bls12381_map_g1_adjusted_root)) >>
    asm_simp_tac std_ss[LET_THM, Abbr `q`, Abbr `yy`]) >>
  `bls12381$fadd
     (bls12381$fmul
       (bls12381$fmul (bls12381$fmul n q) (bls12381$fmul n q))
       (bls12381$fmul n q))
     (bls12381$fadd
       (bls12381$fmul iso_11_a
         (bls12381$fmul (bls12381$fmul n q) (bls12381$fmul d d)))
       (bls12381$fmul iso_11_b v)) =
     bls12381$fmul (bls12381$fmul q (bls12381$fmul q q)) u` by
   (mp_tac (Q.INST [`q` |-> `q`] (substitute_equation_premises
        [`s`, `n`, `d`, `nn`, `d2`, `v`]
        bls12381_map_g1_second_actual)) >>
    asm_simp_tac std_ss
      [LET_THM, Abbr `s`, Abbr `n`, Abbr `d`, Abbr `u`, Abbr `v`]) >>
  asm_simp_tac std_ss[bls12381_map_g1_scale_ordinate,
    bls12381_map_g1_signed_square] >>
  fs[Abbr `v`]
QED

Theorem bls12381_map_g1_rational_ring[local]:
!r:'a Ring.
      y IN ring_carrier r /\ xn IN ring_carrier r /\
      xd IN ring_carrier r /\ yn IN ring_carrier r /\
      yd IN ring_carrier r /\ ix IN ring_carrier r /\
      iy IN ring_carrier r /\ c IN ring_carrier r /\
      xd * ix = ring_1 r /\ yd * iy = ring_1 r /\
      (y ** 2 * yn ** 2) * xd ** 3 =
        (xn ** 3 + c * xd ** 3) * yd ** 2 ==>
      (y * yn * iy) ** 2 = (xn * ix) ** 3 + c
Proof
rpt strip_tac >> ringLib.RING_TAC
QED

Theorem bls12381_map_g1_cubic_horner_ring[local]:
!r:'a Ring.
      a IN ring_carrier r /\ b IN ring_carrier r /\
      x IN ring_carrier r ==>
      b + (a + (ring_0 r + (ring_1 r + ring_0 r * x) * x) * x) * x =
        x ** 3 + a * x + b
Proof
rpt strip_tac >> ringLib.RING_TAC
QED


val bls12381_map_g1_base_ring = MATCH_MP field_is_ring bls12381_base_field_field;

Theorem bls12381_map_g1_isogeny_last_nonzero[local]:
LAST bls12381_map_g1_x_num <> 0 /\
    LAST bls12381_map_g1_x_den <> 0 /\
    LAST bls12381_map_g1_y_num <> 0 /\
    LAST bls12381_map_g1_y_den <> 0
Proof
CONV_TAC (certificateComputeLib.EVAL_CONV ())
QED

Theorem bls12381_map_g1_isogeny_polynomials[local]:
Poly bls12381_base_field bls12381_map_g1_x_num /\
    Poly bls12381_base_field bls12381_map_g1_x_den /\
    Poly bls12381_base_field bls12381_map_g1_y_num /\
    Poly bls12381_base_field bls12381_map_g1_y_den
Proof
mp_tac bls12381_map_g1_coefficients_canonical >>
  simp_tac std_ss [listTheory.EVERY_APPEND, poly_def_alt, weak_def_alt,
    bls12381_base_carrier, bls12381_g1_identities, bls12381_map_g1_isogeny_last_nonzero]
QED

Theorem bls12381_map_g1_isogeny_constants[local]:
bls12381_map_g1_a IN bls12381_base_field.carrier /\
    bls12381_map_g1_b IN bls12381_base_field.carrier /\
    0 IN bls12381_base_field.carrier /\
    1 IN bls12381_base_field.carrier /\
    4 IN bls12381_base_field.carrier
Proof
mp_tac bls12381_map_g1_auxiliary_curve >>
  simp[ShortWeierstrassCurve_def, bls12381_base_carrier,
    bls12381Theory.bls12381p_def]
QED

Theorem bls12381_map_g1_cubic_poly[local]:
Poly bls12381_base_field
      [bls12381_map_g1_b; bls12381_map_g1_a; 0; 1]
Proof
simp[poly_def_alt, weak_def_alt, bls12381_map_g1_isogeny_constants, bls12381_g1_identities]
QED

Theorem bls12381_map_g1_cubic_eval[local]:
x IN bls12381_base_field.carrier ==>
    poly_eval bls12381_base_field
      [bls12381_map_g1_b; bls12381_map_g1_a; 0; 1] x =
    sw_curve_rhs bls12381_base_field
      bls12381_map_g1_a bls12381_map_g1_b x
Proof
strip_tac >> rewrite_tac[poly_eval_def, sw_curve_rhs_def] >>
  rewrite_tac (map GSYM (CONJUNCTS bls12381_g1_identities)) >>
  rewrite_tac (map GSYM (CONJUNCTS bls12381_map_g1_refinement_ring_ops)) >>
  irule bls12381_map_g1_cubic_horner_ring >> fs[bls12381_map_g1_refinement_ring_ops, bls12381_map_g1_isogeny_constants]
QED

Theorem bls12381_map_g1_isogeny_evaluated:
  x IN bls12381_base_field.carrier /\
  xn = poly_eval bls12381_base_field bls12381_map_g1_x_num x /\
  xd = poly_eval bls12381_base_field bls12381_map_g1_x_den x /\
  yn = poly_eval bls12381_base_field bls12381_map_g1_y_num x /\
  yd = poly_eval bls12381_base_field bls12381_map_g1_y_den x ==>
  bls12381_base_field.prod.op
          (bls12381_base_field.prod.op
            (sw_curve_rhs bls12381_base_field
              bls12381_map_g1_a bls12381_map_g1_b x)
            (bls12381_base_field.prod.exp yn 2))
          (bls12381_base_field.prod.exp xd 3) =
        bls12381_base_field.prod.op
          (bls12381_base_field.sum.op
            (bls12381_base_field.prod.exp xn 3)
            (bls12381_base_field.prod.op 4
              (bls12381_base_field.prod.exp xd 3)))
          (bls12381_base_field.prod.exp yd 2)
Proof
  MAP_EVERY Q.SPEC_TAC [(`yd`, `yd`), (`yn`, `yn`), (`xd`, `xd`), (`xn`, `xn`)] >>
  Unwind.UNWIND_FORALL_TAC >>
strip_tac >>
  mp_tac (AP_TERM ``\p. poly_eval bls12381_base_field p x``
    (SIMP_RULE std_ss [LET_THM] (substitute_equation_premises
        [`R`, `g`]
        bls12381_map_g1_isogeny_polynomial))) >>
  asm_simp_tac std_ss [LET_THM, bls12381_map_g1_base_ring, bls12381_map_g1_isogeny_polynomials,
    bls12381_map_g1_cubic_poly, bls12381_map_g1_isogeny_constants, poly_exp_poly, poly_mult_poly,
    poly_add_poly, poly_cmult_poly, poly_eval_mult, poly_eval_add,
    poly_eval_exp, poly_eval_cmult, bls12381_map_g1_cubic_eval]
QED

val bls12381_map_g1_rational_field =
  SIMP_RULE std_ss [bls12381_map_g1_refinement_ring_ops, bls12381_g1_identities]
    (ISPEC ``toRing bls12381_base_field`` bls12381_map_g1_rational_ring);

Theorem bls12381_map_g1_inv0_nonzero:
d IN bls12381_base_field.carrier /\ d <> 0 ==>
    bls12381_map_g1_inv0 d IN bls12381_base_field.carrier /\
    bls12381_base_field.prod.op d (bls12381_map_g1_inv0 d) = 1
Proof
rw[bls12381_map_g1_inv0_def] >>
  metis_tac[field_inv_element, field_mult_rinv, field_nonzero_eq,
    bls12381_base_field_field, bls12381_g1_identities]
QED

Theorem bls12381_map_g1_rational_member[local]:
y IN bls12381_base_field.carrier /\
    xn IN bls12381_base_field.carrier /\
    xd IN bls12381_base_field.carrier /\
    yn IN bls12381_base_field.carrier /\
    yd IN bls12381_base_field.carrier /\ xd <> 0 /\ yd <> 0 /\
    bls12381_base_field.prod.op
      (bls12381_base_field.prod.op
        (bls12381_base_field.prod.exp y 2)
        (bls12381_base_field.prod.exp yn 2))
      (bls12381_base_field.prod.exp xd 3) =
    bls12381_base_field.prod.op
      (bls12381_base_field.sum.op
        (bls12381_base_field.prod.exp xn 3)
        (bls12381_base_field.prod.op 4
          (bls12381_base_field.prod.exp xd 3)))
      (bls12381_base_field.prod.exp yd 2) ==>
    ECAffine
      (bls12381_base_field.prod.op xn (bls12381_map_g1_inv0 xd))
      (bls12381_base_field.prod.op
        (bls12381_base_field.prod.op y yn) (bls12381_map_g1_inv0 yd))
      IN bls12381_g1_group.carrier
Proof
strip_tac >>
  `bls12381_map_g1_inv0 xd IN bls12381_base_field.carrier /\
   bls12381_map_g1_inv0 yd IN bls12381_base_field.carrier /\
   bls12381_base_field.prod.op xd (bls12381_map_g1_inv0 xd) = 1 /\
   bls12381_base_field.prod.op yd (bls12381_map_g1_inv0 yd) = 1`
    by metis_tac[bls12381_map_g1_inv0_nonzero] >>
  `bls12381_base_field.prod.op xn (bls12381_map_g1_inv0 xd)
      IN bls12381_base_field.carrier /\
   bls12381_base_field.prod.op
      (bls12381_base_field.prod.op y yn) (bls12381_map_g1_inv0 yd)
      IN bls12381_base_field.carrier`
    by metis_tac[field_mult_element, bls12381_base_field_field] >>
  asm_simp_tac std_ss [bls12381_g1_group_def, sw_group_carrier,
    sw_points_member, sw_on_curve_def, sw_curve_rhs_def,
    bls12381_g1_a_def, bls12381_g1_b_def] >>
  `bls12381_base_field.prod.op 0
      (bls12381_base_field.prod.op xn (bls12381_map_g1_inv0 xd)) = 0`
    by metis_tac[field_mult_lzero, bls12381_base_field_field,
      bls12381_g1_identities] >>
  `bls12381_base_field.prod.exp
      (bls12381_base_field.prod.op xn (bls12381_map_g1_inv0 xd)) 3
      IN bls12381_base_field.carrier`
    by metis_tac[field_exp_element, bls12381_base_field_field] >>
  `bls12381_base_field.sum.op
      (bls12381_base_field.prod.exp
        (bls12381_base_field.prod.op xn (bls12381_map_g1_inv0 xd)) 3) 0 =
   bls12381_base_field.prod.exp
      (bls12381_base_field.prod.op xn (bls12381_map_g1_inv0 xd)) 3`
    by metis_tac[field_add_rzero, bls12381_base_field_field,
      bls12381_g1_identities] >>
  asm_rewrite_tac[] >> irule bls12381_map_g1_rational_field >>
  asm_rewrite_tac[bls12381_map_g1_isogeny_constants] >>
  qexistsl_tac [`xd`,`yd`] >> asm_rewrite_tac[]
QED

Theorem bls12381_map_g1_isogeny_evaluations[local]:
x IN bls12381_base_field.carrier ==>
    poly_eval bls12381_base_field bls12381_map_g1_x_num x
      IN bls12381_base_field.carrier /\
    poly_eval bls12381_base_field bls12381_map_g1_x_den x
      IN bls12381_base_field.carrier /\
    poly_eval bls12381_base_field bls12381_map_g1_y_num x
      IN bls12381_base_field.carrier /\
    poly_eval bls12381_base_field bls12381_map_g1_y_den x
      IN bls12381_base_field.carrier
Proof
metis_tac[poly_eval_element, bls12381_map_g1_base_ring, bls12381_map_g1_isogeny_polynomials]
QED

Theorem bls12381_map_g1_isogeny_member:
sw_on_curve bls12381_base_field
      bls12381_map_g1_a bls12381_map_g1_b Q ==>
    bls12381_map_g1_isogeny Q IN bls12381_g1_group.carrier
Proof
Cases_on `Q`
  >- simp[bls12381_map_g1_isogeny_def, bls12381_g1_group_def,
       sw_group_carrier, sw_points_member, sw_on_curve_def] >>
  rename1 `ECAffine x y` >> strip_tac >> fs[sw_on_curve_def] >>
  simp_tac std_ss [bls12381_map_g1_isogeny_def, LET_THM] >>
  IF_CASES_TAC
  >- simp[bls12381_g1_group_def, sw_group_carrier,
       sw_points_member, sw_on_curve_def] >>
  irule bls12381_map_g1_rational_member >> imp_res_tac bls12381_map_g1_isogeny_evaluations >>
  imp_res_tac (substitute_equation_premises
        [`xn`, `xd`, `yn`, `yd`]
        bls12381_map_g1_isogeny_evaluated) >> fs[LET_THM]
QED

Theorem bls12381_sswu_g1_rep:
  t < bls12381p ==>
  sw_projective_rep bls12381_base_field
    bls12381_map_g1_a bls12381_map_g1_b (sswu_g1 t)
    (sw_projective_to_point bls12381_base_field (sswu_g1 t))
Proof
  strip_tac >>
  Cases_on `sswu_g1 t` >>
  rename1 `sswu_g1 t = (x,yz)` >> Cases_on `yz` >>
  rename1 `sswu_g1 t = (x,y,z)` >>
  `x < bls12381p /\ y < bls12381p /\ z < bls12381p /\ z <> 0` by
   (mp_tac (Q.INST [`t` |-> `t`] bls12381_sswu_g1_closed) >>
    mp_tac (Q.INST [`t` |-> `t`] bls12381_sswu_g1_denominator_nonzero) >>
    asm_simp_tac std_ss[]) >>
  `bls12381_map_g1_a IN bls12381_base_field.carrier /\
   bls12381_map_g1_b IN bls12381_base_field.carrier` by
   (mp_tac bls12381_map_g1_auxiliary_curve >>
    simp[ShortWeierstrassCurve_def]) >>
  `bls12381$fmul (bls12381$fmul y y) z =
   bls12381$fadd (bls12381$fmul (bls12381$fmul x x) x)
     (bls12381$fadd
       (bls12381$fmul iso_11_a (bls12381$fmul x (bls12381$fmul z z)))
       (bls12381$fmul iso_11_b
         (bls12381$fmul (bls12381$fmul z z) z)))` by
   (mp_tac (substitute_equation_premises [`x`, `y`, `z`] bls12381_sswu_g1_homogeneous) >>
    asm_simp_tac std_ss[LET_THM]) >>
  `sw_projective_valid bls12381_base_field (x,y,z)` by
    simp[sw_projective_valid_def, bls12381_base_carrier,
      bls12381_g1_identities] >>
  `sw_projective_on_curve bls12381_base_field
      bls12381_map_g1_a bls12381_map_g1_b (x,y,z)` by
   (asm_simp_tac std_ss[sw_projective_on_curve_def] >>
    fs[bls12381_fmul_field, bls12381_fadd_field,
      bls12381_map_g1_literal_parameters] >>
    fs[field_exp_small, field_mult_assoc, field_add_assoc,
      field_mult_element, field_exp_element, field_add_element,
      bls12381_base_field_field, bls12381_base_carrier]) >>
  `sw_on_curve bls12381_base_field
      bls12381_map_g1_a bls12381_map_g1_b
      (sw_projective_to_point bls12381_base_field (x,y,z))` by
    metis_tac[sw_projective_finite_chart, bls12381_base_field_field,
      bls12381_base_carrier, bls12381_g1_identities] >>
  simp[sw_projective_rep_def, bls12381_g1_identities]
QED

Theorem bls_horner_carrier[local]:
x IN ring_carrier (toRing bls12381_base_field) <=> x < bls12381p
Proof
  simp[bls12381_map_g1_refinement_ring_ops, bls12381_base_carrier]
QED
Theorem bls_horner_zero[local]:
ring_0 (toRing bls12381_base_field) = 0
Proof
  simp[bls12381_map_g1_refinement_ring_ops, bls12381_fields, fieldInstancesTheory.GF_eval]
QED
(* RING_RULE expects its ring argument to be a variable, so instantiate only
   after constructing the generic ring theorem. *)
val bls_horner_ring_tac =
  W (fn (_,w) =>
    let
      val rt = ``toRing bls12381_base_field``
      val rv = mk_var("horner_ring", type_of rt)
      val th = INST [rv |-> rt]
        (ringLib.RING_RULE (subst [rt |-> rv] w))
    in MATCH_MP_TAC th >> asm_rewrite_tac[] end);
Definition bls_horner_z_powers_def:
  bls_horner_z_powers z =
    let z2 = bls12381$fmul z z;
        z3 = bls12381$fmul z2 z;
        z4 = bls12381$fmul z2 z2;
        z5 = bls12381$fmul z4 z;
        z6 = bls12381$fmul z3 z3;
        z7 = bls12381$fmul z6 z;
        z8 = bls12381$fmul z4 z4;
        z9 = bls12381$fmul z8 z;
        z10 = bls12381$fmul z5 z5;
        z11 = bls12381$fmul z10 z;
        z12 = bls12381$fmul z6 z6;
        z13 = bls12381$fmul z12 z;
        z14 = bls12381$fmul z7 z7;
        z15 = bls12381$fmul z14 z
    in [z;z2;z3;z4;z5;z6;z7;z8;z9;z10;z11;z12;z13;z14;z15]
End

val bls_horner_z_powers_expanded =
  SIMP_RULE std_ss[LET_THM] bls_horner_z_powers_def;
fun bls_horner_fixed n =
  let
    val cs = List.tabulate(n+1, fn i => "c" ^ Int.toString i)
    val coeffs = "[" ^ String.concatWith ";" cs ^ "]"
    val desc = "[" ^ String.concatWith ";" (rev (List.take(cs,n))) ^ "]"
    val statement =
      "a < bls12381p /\\ z < bls12381p /\\ EVERY (\\c. c < bls12381p) " ^ coeffs ^
      " ==> eval_iso_poly c" ^ Int.toString n ^ " " ^ desc ^
      " (bls_horner_z_powers z) (bls12381_base_field.prod.op z a) = " ^
      "bls12381_base_field.prod.op (bls12381_base_field.prod.exp z " ^ Int.toString n ^ ") " ^
      "(poly_eval bls12381_base_field " ^ coeffs ^ " a)"
  in prove(Parse.Term [QUOTE statement],
    strip_tac >> fs[listTheory.EVERY_DEF] >>
    rewrite_tac[bls_horner_z_powers_expanded, eval_iso_poly_def,
      polynomialTheory.poly_eval_def, bls12381_fadd_field, bls12381_fmul_field] >>
    rewrite_tac(map GSYM (CONJUNCTS bls12381_map_g1_refinement_ring_ops)) >>
    rewrite_tac[GSYM bls_horner_zero] >>
    fs[GSYM bls_horner_carrier] >>
    bls_horner_ring_tac)
  end;
val bls_horner_10 = bls_horner_fixed 10;
val bls_horner_11 = bls_horner_fixed 11;
val bls_horner_15 = bls_horner_fixed 15;

(* Instantiate the exact executable order; closed list work uses kernel CV. *)
fun bls_horner_table table independent n fixed =
  let
    val literal = certificateComputeLib.EVAL_CONV () table
    val coeffs = fst (listSyntax.dest_list (rhs (concl literal)))
    val inst = INST (ListPair.map
      (fn (i,c) => mk_var("c" ^ Int.toString i, ``:num``) |-> c)
      (List.tabulate(n+1, fn i => i),coeffs)) fixed
    val canonical = EQT_ELIM (certificateComputeLib.EVAL_CONV ()
      (mk_comb(``EVERY (\c:num. c < bls12381p)``,rhs(concl literal))))
    val inst = SIMP_RULE bool_ss [canonical] inst
    val nt = numSyntax.term_of_int n
    val head = certificateComputeLib.EVAL_CONV ()
      (listSyntax.mk_el(nt,table))
    val tail = certificateComputeLib.EVAL_CONV ()
      (mk_comb(``REVERSE:num list -> num list``,
        listSyntax.mk_take(nt,table)))
    val params = CONJUNCTS bls12381_map_g1_literal_parameters
    val independent_literal = REWRITE_CONV
      (map GSYM params @ [literal]) independent
    val result = REWRITE_RULE
      [GSYM head, GSYM tail, GSYM independent_literal] inst
  in result end;
val bls_horner_x_num = bls_horner_table ``iso_11_x_num``
  ``bls12381_map_g1_x_num`` 11 bls_horner_11;
val bls_horner_x_den = bls_horner_table ``iso_11_x_den``
  ``bls12381_map_g1_x_den`` 10 bls_horner_10;
val bls_horner_y_num = bls_horner_table ``iso_11_y_num``
  ``bls12381_map_g1_y_num`` 15 bls_horner_15;
val bls_horner_y_den = bls_horner_table ``iso_11_y_den``
  ``bls12381_map_g1_y_den`` 15 bls_horner_15;

Theorem bls_horner_poly_closed[local]:
!cs a. poly_eval bls12381_base_field cs a < bls12381p
Proof
  Cases >> simp[poly_eval_def, GSYM bls12381_fadd_field,
    bls12381_field_lt, bls12381_fields, fieldInstancesTheory.GF_eval,
    bls12381_moduli_positive]
QED

(* The degree corrections in iso_map_g1 make all three output coordinates
   share z^27. This equality does not assume curve membership. *)
Theorem bls_horner_iso_polynomial[local]:
  a < bls12381p /\ b < bls12381p /\ z < bls12381p /\
  xn = poly_eval bls12381_base_field bls12381_map_g1_x_num a /\
  xd = poly_eval bls12381_base_field bls12381_map_g1_x_den a /\
  yn = poly_eval bls12381_base_field bls12381_map_g1_y_num a /\
  yd = poly_eval bls12381_base_field bls12381_map_g1_y_den a /\
  k = bls12381_base_field.prod.exp z 27 ==>
  iso_map_g1 (bls12381_base_field.prod.op z a,
                  bls12381_base_field.prod.op z b,z) = (bls12381_base_field.prod.op k
            (bls12381_base_field.prod.op xn yd),
          bls12381_base_field.prod.op k
            (bls12381_base_field.prod.op (bls12381_base_field.prod.op b yn) xd),
          bls12381_base_field.prod.op k
            (bls12381_base_field.prod.op xd yd))
Proof
  MAP_EVERY Q.SPEC_TAC
    [(`k`, `k`), (`yd`, `yd`), (`yn`, `yn`), (`xd`, `xd`), (`xn`, `xn`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  strip_tac >>
  simp_tac std_ss [iso_map_g1_def, LET_THM] >>
  rewrite_tac[GSYM bls_horner_z_powers_expanded] >>
  asm_simp_tac std_ss
    [bls_horner_x_num, bls_horner_x_den, bls_horner_y_num, bls_horner_y_den] >>
  rewrite_tac[bls12381_fmul_field, pairTheory.PAIR_EQ] >>
  rpt conj_tac >>
  rewrite_tac(map GSYM (CONJUNCTS bls12381_map_g1_refinement_ring_ops)) >>
  fs[GSYM bls_horner_carrier] >>
  bls_horner_ring_tac >>
  simp[bls_horner_carrier, bls_horner_poly_closed]
QED

val bls_horner_iso_polynomial_substituted =
  substitute_equation_premises [`xn`, `xd`, `yn`, `yd`, `k`] bls_horner_iso_polynomial;

Theorem bls_horner_mul_zero[local]:
x < bls12381p /\ y < bls12381p ==>
    (bls12381_base_field.prod.op x y = 0 <=> x = 0 \/ y = 0)
Proof
  metis_tac[field_mult_eq_zero, bls12381_base_field_field,
    bls12381_base_carrier, bls12381_g1_identities]
QED
Theorem bls_horner_inverse[local]:
x < bls12381p /\ x <> 0 ==>
    (Invertibles bls12381_base_field.prod).inv x < bls12381p /\
    bls12381_base_field.prod.op x
      ((Invertibles bls12381_base_field.prod).inv x) = 1
Proof
  metis_tac[field_inv_element, field_mult_rinv, field_nonzero_eq,
    bls12381_base_field_field, bls12381_base_carrier, bls12381_g1_identities]
QED
Theorem bls_horner_power[local]:
z < bls12381p /\ z <> 0 ==>
    bls12381_base_field.prod.exp z 27 < bls12381p /\
    bls12381_base_field.prod.exp z 27 <> 0
Proof
  metis_tac[field_exp_element, field_exp_eq_zero, bls12381_base_field_field,
    bls12381_base_carrier, bls12381_g1_identities]
QED

val bls_horner_quotient_field = SIMP_RULE std_ss
  [bls12381_map_g1_refinement_ring_ops, bls12381_base_carrier, bls12381_g1_identities]
  (ISPEC ``toRing bls12381_base_field`` bls12381_map_g2_product_shuffle);
(* Zero denominators are represented by infinity with unrestricted numerators. *)
Theorem bls_horner_fraction_rep[local]:
x < bls12381p /\ y < bls12381p /\
    d < bls12381p /\ e < bls12381p /\
    (if d = 0 \/ e = 0 then ECInfinity else
      ECAffine
        (bls12381_base_field.prod.op x
          ((Invertibles bls12381_base_field.prod).inv d))
        (bls12381_base_field.prod.op y
          ((Invertibles bls12381_base_field.prod).inv e)))
      IN bls12381_g1_group.carrier ==>
    bls12381_g1_rep
      (bls12381_base_field.prod.op x e,
       bls12381_base_field.prod.op y d,
       bls12381_base_field.prod.op d e)
      (if d = 0 \/ e = 0 then ECInfinity else
        ECAffine
          (bls12381_base_field.prod.op x
            ((Invertibles bls12381_base_field.prod).inv d))
          (bls12381_base_field.prod.op y
            ((Invertibles bls12381_base_field.prod).inv e)))
Proof
  strip_tac >>
  Cases_on `d = 0` >>
  Cases_on `e = 0` >>
  fs[bls12381_g1_rep_infinity, bls_horner_mul_zero] >>
  `bls12381_base_field.prod.op d e <> 0` by
    metis_tac[bls_horner_mul_zero] >>
  `(Invertibles bls12381_base_field.prod).inv d < bls12381p /\
   bls12381_base_field.prod.op d
     ((Invertibles bls12381_base_field.prod).inv d) = 1 /\
   (Invertibles bls12381_base_field.prod).inv e < bls12381p /\
   bls12381_base_field.prod.op e
     ((Invertibles bls12381_base_field.prod).inv e) = 1 /\
   (Invertibles bls12381_base_field.prod).inv
     (bls12381_base_field.prod.op d e) < bls12381p /\
   bls12381_base_field.prod.op (bls12381_base_field.prod.op d e)
     ((Invertibles bls12381_base_field.prod).inv
       (bls12381_base_field.prod.op d e)) = 1` by
    metis_tac[bls_horner_inverse, bls12381_g1_field_mul_closed] >>
  asm_simp_tac std_ss
    [bls12381_g1_rep_affine, bls12381_g1_field_mul_closed] >>
  conj_tac
  >- (asm_simp_tac std_ss
       [field_inv_mult, bls12381_base_field_field, field_nonzero_eq,
        bls12381_base_carrier, bls12381_g1_identities] >>
      mp_tac (Q.SPECL
        [`x`,`e`,`(Invertibles bls12381_base_field.prod).inv d`,
         `(Invertibles bls12381_base_field.prod).inv e`]
        bls_horner_quotient_field) >>
      asm_simp_tac std_ss
        [field_mult_rone, bls12381_base_field_field,
         bls12381_base_carrier, bls12381_g1_identities,
         bls12381_g1_field_mul_closed, bls12381_g1_mul_one] >>
      metis_tac[]) >>
  asm_simp_tac std_ss
    [field_inv_mult_comm, bls12381_base_field_field, field_nonzero_eq,
     bls12381_base_carrier, bls12381_g1_identities] >>
  mp_tac (Q.SPECL
    [`y`,`d`,`(Invertibles bls12381_base_field.prod).inv e`,
     `(Invertibles bls12381_base_field.prod).inv d`]
    bls_horner_quotient_field) >>
  asm_simp_tac std_ss
    [field_mult_rone, bls12381_base_field_field,
     bls12381_base_carrier, bls12381_g1_identities,
     bls12381_g1_field_mul_closed, bls12381_g1_mul_one] >>
  metis_tac[]
QED

Theorem bls_horner_isogeny_fraction[local]:
  xn = poly_eval bls12381_base_field bls12381_map_g1_x_num a /\
  xd = poly_eval bls12381_base_field bls12381_map_g1_x_den a /\
  yn = poly_eval bls12381_base_field bls12381_map_g1_y_num a /\
  yd = poly_eval bls12381_base_field bls12381_map_g1_y_den a ==>
  bls12381_map_g1_isogeny (ECAffine a b) = if xd = 0 \/ yd = 0 then ECInfinity else
        ECAffine
          (bls12381_base_field.prod.op xn
            ((Invertibles bls12381_base_field.prod).inv xd))
          (bls12381_base_field.prod.op (bls12381_base_field.prod.op b yn)
            ((Invertibles bls12381_base_field.prod).inv yd))
Proof
  MAP_EVERY Q.SPEC_TAC [(`yd`, `yd`), (`yn`, `yn`), (`xd`, `xd`), (`xn`, `xn`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  rw[bls12381_map_g1_isogeny_def, bls12381_map_g1_inv0_def, LET_THM]
QED

(* INTERNAL chart refinement: the independent isogeny mathematics supplies
   the membership premise. No on-curve assertion is inferred from coordinates. *)
val bls_horner_scale_coordinates = REWRITE_RULE
  [shortWeierstrassProjectiveTheory.sw_projective_scale_def]
  (Q.INST [`p` |-> `(u,v,w)`] bls12381_g1_scale_rep);

Theorem bls_horner_iso_scaled_rep[local]:
a < bls12381p /\ b < bls12381p /\ z < bls12381p /\ z <> 0 /\
    bls12381_map_g1_isogeny (ECAffine a b)
      IN bls12381_g1_group.carrier ==>
    bls12381_g1_rep
      (iso_map_g1 (bls12381_base_field.prod.op z a,
                   bls12381_base_field.prod.op z b,z))
      (bls12381_map_g1_isogeny (ECAffine a b))
Proof
  strip_tac >>
  `bls12381_g1_rep
     (bls12381_base_field.prod.op
        (poly_eval bls12381_base_field bls12381_map_g1_x_num a)
        (poly_eval bls12381_base_field bls12381_map_g1_y_den a),
      bls12381_base_field.prod.op
        (bls12381_base_field.prod.op b
          (poly_eval bls12381_base_field bls12381_map_g1_y_num a))
        (poly_eval bls12381_base_field bls12381_map_g1_x_den a),
      bls12381_base_field.prod.op
        (poly_eval bls12381_base_field bls12381_map_g1_x_den a)
        (poly_eval bls12381_base_field bls12381_map_g1_y_den a))
     (bls12381_map_g1_isogeny (ECAffine a b))` by
   (fs[(substitute_equation_premises [`xn`, `xd`, `yn`, `yd`] bls_horner_isogeny_fraction), LET_THM] >>
    irule bls_horner_fraction_rep >>
    asm_simp_tac std_ss
      [bls_horner_poly_closed, bls12381_g1_field_mul_closed]) >>
  mp_tac bls_horner_iso_polynomial_substituted >>
  asm_simp_tac std_ss [LET_THM] >>
  disch_then SUBST1_TAC >>
  irule bls_horner_scale_coordinates >>
  asm_simp_tac std_ss [bls_horner_power]
QED

Theorem bls_horner_unscale[local]:
x < bls12381p /\ z < bls12381p /\ z <> 0 ==>
    bls12381_base_field.prod.op x
      ((Invertibles bls12381_base_field.prod).inv z) < bls12381p /\
    bls12381_base_field.prod.op z
      (bls12381_base_field.prod.op x
        ((Invertibles bls12381_base_field.prod).inv z)) = x
Proof
  strip_tac >>
  `(Invertibles bls12381_base_field.prod).inv z < bls12381p` by
    metis_tac[bls_horner_inverse] >>
  simp[bls12381_g1_field_mul_closed] >>
  metis_tac[field_mult_linv_assoc, field_mult_comm,
    bls12381_base_field_field, field_nonzero_eq,
    bls12381_base_carrier, bls12381_g1_identities]
QED

Theorem bls_horner_iso_map_rep:
x < bls12381p /\ y < bls12381p /\ z < bls12381p /\ z <> 0 /\
    bls12381_map_g1_isogeny
      (ECAffine
        (bls12381_base_field.prod.op x
          ((Invertibles bls12381_base_field.prod).inv z))
        (bls12381_base_field.prod.op y
          ((Invertibles bls12381_base_field.prod).inv z)))
      IN bls12381_g1_group.carrier ==>
    bls12381_g1_rep (iso_map_g1 (x,y,z))
      (bls12381_map_g1_isogeny
        (ECAffine
          (bls12381_base_field.prod.op x
            ((Invertibles bls12381_base_field.prod).inv z))
          (bls12381_base_field.prod.op y
            ((Invertibles bls12381_base_field.prod).inv z))))
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`a` |-> `bls12381_base_field.prod.op x
                ((Invertibles bls12381_base_field.prod).inv z)`,
     `b` |-> `bls12381_base_field.prod.op y
                ((Invertibles bls12381_base_field.prod).inv z)`]
    bls_horner_iso_scaled_rep) >>
  asm_simp_tac std_ss [bls_horner_unscale]
QED

Theorem bls_horner_iso_scaled_kernel[local]:
a < bls12381p /\ b < bls12381p /\ z < bls12381p /\ z <> 0 ==>
    (SND (SND (iso_map_g1
      (bls12381_base_field.prod.op z a,
       bls12381_base_field.prod.op z b,z))) = 0 <=>
     poly_eval bls12381_base_field bls12381_map_g1_x_den a = 0 \/
     poly_eval bls12381_base_field bls12381_map_g1_y_den a = 0)
Proof
  strip_tac >>
  mp_tac bls_horner_iso_polynomial_substituted >>
  asm_simp_tac std_ss [LET_THM] >>
  disch_then SUBST1_TAC >>
  asm_simp_tac std_ss
    [pairTheory.SND, bls_horner_mul_zero, bls_horner_poly_closed,
     bls12381_g1_field_mul_closed, bls_horner_power]
QED

Theorem bls_horner_iso_map_kernel:
x < bls12381p /\ y < bls12381p /\ z < bls12381p /\ z <> 0 ==>
    (SND (SND (iso_map_g1 (x,y,z))) = 0 <=>
     poly_eval bls12381_base_field bls12381_map_g1_x_den
       (bls12381_base_field.prod.op x
         ((Invertibles bls12381_base_field.prod).inv z)) = 0 \/
     poly_eval bls12381_base_field bls12381_map_g1_y_den
       (bls12381_base_field.prod.op x
         ((Invertibles bls12381_base_field.prod).inv z)) = 0)
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`a` |-> `bls12381_base_field.prod.op x
                ((Invertibles bls12381_base_field.prod).inv z)`,
     `b` |-> `bls12381_base_field.prod.op y
                ((Invertibles bls12381_base_field.prod).inv z)`]
    bls_horner_iso_scaled_kernel) >>
  asm_simp_tac std_ss [bls_horner_unscale]
QED

Theorem bls_horner_rep_infinity_projection[local]:
!p. bls12381_g1_rep p ECInfinity <=> SND (SND p) = 0
Proof
  gen_tac >> PairCases_on `p` >>
  simp[bls12381_g1_rep_infinity]
QED

(* No image-membership premise is needed for either denominator-kernel case. *)
Theorem bls_horner_iso_map_kernel_rep:
x < bls12381p /\ y < bls12381p /\ z < bls12381p /\ z <> 0 ==>
    (bls12381_g1_rep (iso_map_g1 (x,y,z)) ECInfinity <=>
     bls12381_map_g1_isogeny
       (ECAffine
         (bls12381_base_field.prod.op x
           ((Invertibles bls12381_base_field.prod).inv z))
         (bls12381_base_field.prod.op y
           ((Invertibles bls12381_base_field.prod).inv z))) = ECInfinity)
Proof
  strip_tac >>
  asm_simp_tac std_ss
    [bls_horner_rep_infinity_projection, bls_horner_iso_map_kernel,
     bls12381_map_g1_isogeny_def, LET_THM] >>
  rw[]
QED

(* The candidate here is before parity selection and final projective
   multiplication. Both sqrt-division flags and denominator repair remain
   unrestricted; canonicality comes from the actual executable candidate. *)
Theorem bls12381_sswu_g1_signed_shape[local]:
!t. ?n d c. c < bls12381p /\
    sswu_g1 t =
      (n, bls12381$fmul
        (if bls12381$fsgn0 t <> bls12381$fsgn0 c
         then bls12381$fneg c else c) d, d)
Proof
  gen_tac >> simp_tac std_ss[sswu_g1_def, LET_THM] >>
  pairarg_tac >> fs[] >> Cases_on `is_root` >> fs[] >>
  metis_tac[bls12381_sqrt_div_fq_closed, bls12381_field_lt,
    pairTheory.SND]
QED


(* Cancel only the final denominator multiplication, using the explicit
   representation premise to obtain the denominator's carrier membership. *)
Theorem bls12381_map_g1_signed_normalize[local]:
c < bls12381p /\ d <> 0 /\
    sw_projective_rep bls12381_base_field
      bls12381_map_g1_a bls12381_map_g1_b
      (n,bls12381$fmul c d,d) P ==>
    ?x. P = ECAffine x c /\ x < bls12381p /\
      sw_on_curve bls12381_base_field
        bls12381_map_g1_a bls12381_map_g1_b (ECAffine x c)
Proof
  strip_tac >>
  `d IN bls12381_base_field.carrier` by
    fs[sw_projective_rep_def, sw_projective_valid_def] >>
  `bls12381_base_field.prod.op
     (bls12381_base_field.prod.op c d)
     ((Invertibles bls12381_base_field.prod).inv d) = c` by
    metis_tac[field_mult_rinv_assoc, bls12381_base_field_field,
      bls12381_base_carrier, bls12381_g1_identities,
      field_nonzero_eq] >>
  fs[sw_projective_rep_def, sw_projective_to_point_def,
    bls12381_g1_identities, bls12381_fmul_field] >>
  metis_tac[sw_on_curve_def, bls12381_base_carrier]
QED

(* The checked cubic no-root certificate rules out a zero affine ordinate.
   Associativity explicitly bridges the two RHS parenthesizations. *)
Theorem bls12381_map_g1_auxiliary_ordinate_nonzero:
sw_on_curve bls12381_base_field
      bls12381_map_g1_a bls12381_map_g1_b (ECAffine x y) ==>
    y <> 0
Proof
  strip_tac >>
  `x < bls12381p` by fs[sw_on_curve_def, bls12381_base_carrier] >>
  `bls12381_map_g1_rhs x <> 0` by
    metis_tac[bls12381_map_g1_auxiliary_rhs_nonzero] >>
  fs[sw_on_curve_def, sw_curve_rhs_def, bls12381_map_g1_rhs_def] >>
  CCONTR_TAC >> fs[] >>
  `bls12381_map_g1_a IN bls12381_base_field.carrier /\
   bls12381_map_g1_b IN bls12381_base_field.carrier` by
    metis_tac[bls12381_map_g1_parameter_bounds,
      bls12381_map_g1_literal_parameters, bls12381_base_carrier] >>
  fs[field_add_assoc, field_mult_element, field_exp_element,
    bls12381_base_field_field,
    GSYM (CONJUNCT1 bls12381_g1_identities), field_zero_exp] >>
  mp_tac (Q.SPECL
    [`bls12381_base_field.prod.exp x 3`,
     `bls12381_base_field.prod.op bls12381_map_g1_a x`,
     `bls12381_map_g1_b`]
    (MATCH_MP field_add_assoc bls12381_base_field_field)) >>
  asm_simp_tac std_ss[field_exp_element, field_mult_element,
    bls12381_base_field_field]
QED

(* RFC 9380 sgn0 is parity, not compressed-point lexicographic sign. *)
Theorem bls12381_map_g1_parity_select[local]:
c < bls12381p /\ c <> 0 ==>
    (if bls12381$fsgn0 t <> bls12381$fsgn0 c
     then bls12381$fneg c else c) MOD 2 = t MOD 2
Proof
  strip_tac >>
  mp_tac (Q.INST [`y` |-> `c`] bls12381_map_g1_sign_negation) >>
  rw[bls12381Theory.fsgn0_def] >> Omega.OMEGA_TAC
QED

(* No root, flag, denominator, or nonzero-ordinate premises survive.
   In particular t = 0 and the repaired-denominator cases are included. *)
Theorem bls12381_sswu_g1_affine_parity:
t < bls12381p /\
    sw_projective_rep bls12381_base_field
      bls12381_map_g1_a bls12381_map_g1_b (sswu_g1 t) P ==>
    ?x y. P = ECAffine x y /\ y MOD 2 = t MOD 2
Proof
  strip_tac >>
  qx_choose_then `n` (qx_choose_then `d`
    (qx_choose_then `c` strip_assume_tac))
    (Q.SPEC `t` bls12381_sswu_g1_signed_shape) >>
  `d <> 0` by
    metis_tac[bls12381_sswu_g1_denominator_nonzero, pairTheory.SND] >>
  qabbrev_tac
    `s = if bls12381$fsgn0 t <> bls12381$fsgn0 c
         then bls12381$fneg c else c` >>
  `s < bls12381p` by
    (simp[Abbr `s`] >> metis_tac[bls12381_field_lt]) >>
  `?x. P = ECAffine x s /\ x < bls12381p /\
    sw_on_curve bls12381_base_field
      bls12381_map_g1_a bls12381_map_g1_b (ECAffine x s)` by
    metis_tac[bls12381_map_g1_signed_normalize] >>
  `s <> 0` by
    metis_tac[bls12381_map_g1_auxiliary_ordinate_nonzero] >>
  `c <> 0` by
    (CCONTR_TAC >> fs[Abbr `s`, bls12381Theory.fneg_def]) >>
  metis_tac[bls12381_map_g1_parity_select]
QED

Theorem bls12381_iso_map_g1_rep:
  sw_projective_rep bls12381_base_field
    bls12381_map_g1_a bls12381_map_g1_b p P ==>
  bls12381_g1_rep (iso_map_g1 p) (bls12381_map_g1_isogeny P)
Proof
  PairCases_on `p` >>
  rename1 `sw_projective_rep bls12381_base_field
    bls12381_map_g1_a bls12381_map_g1_b (x,y,z) P` >>
  strip_tac >> Cases_on `z = 0`
  >- (`P = ECInfinity` by
        fs[sw_projective_rep_def, sw_projective_to_point_def,
          bls12381_g1_identities] >>
      asm_simp_tac std_ss[bls12381_map_g1_isogeny_def,
        iso_map_g1_def, LET_THM, bls12381Theory.fmul_def,
        bls12381_g1_rep_infinity]) >>
  fs[sw_projective_rep_def, sw_projective_valid_def,
    sw_projective_to_point_def, bls12381_base_carrier,
    bls12381_g1_identities] >>
  metis_tac[bls_horner_iso_map_rep, bls12381_map_g1_isogeny_member]
QED

Theorem bls12381_map_g1_swu_params[local]:
bls12381_map_g1_a < bls12381p /\
  bls12381_map_g1_a <> 0 /\ bls12381_map_g1_b < bls12381p /\
  bls12381_map_g1_z = 11 /\ 11 < bls12381p
Proof
  EVAL_TAC
QED

val bls12381_map_g1_swu_inverse_chart_field = SIMP_RULE std_ss [bls12381_map_g1_refinement_ring_ops]
  (Q.GENL [`a`, `b`, `s`, `ia`, `iss`, `idd`]
    (Q.SPECL [`a`, `s`, `b`, `ia`, `iss`, `idd`]
      (ISPEC ``toRing bls12381_base_field`` bls12381_map_g2_swu_inverse_chart)));

Theorem bls12381_map_g1_swu_ratio_chart[local]:
!(r:'a Ring) n d i a b.
  n IN ring_carrier r /\ d IN ring_carrier r /\ i IN ring_carrier r /\
  a IN ring_carrier r /\ b IN ring_carrier r /\
  ring_mul r d i = ring_1 r ==>
  ring_mul r
    (ring_add r (ring_pow r (ring_mul r n i) 3)
      (ring_add r (ring_mul r a (ring_mul r n i)) b))
    (ring_mul r (ring_mul r d d) d) =
  ring_add r (ring_mul r (ring_mul r n n) n)
    (ring_add r (ring_mul r a (ring_mul r n (ring_mul r d d)))
      (ring_mul r b (ring_mul r (ring_mul r d d) d)))
Proof
  rpt gen_tac >> strip_tac >> ringLib.RING_TAC
QED
val bls12381_map_g1_swu_ratio_chart_field = SIMP_RULE std_ss [bls12381_map_g1_refinement_ring_ops]
  (ISPEC ``toRing bls12381_base_field`` bls12381_map_g1_swu_ratio_chart);

Theorem bls12381_map_g1_swu_zero_product[local]:
x < bls12381p /\ y < bls12381p ==>
  (bls12381$fmul x y = 0 <=> x = 0 \/ y = 0)
Proof
  simp[bls12381_fmul_field,GSYM bls12381_g1_identities,
    GSYM bls12381_base_carrier,field_mult_eq_zero,
    bls12381_base_field_field]
QED
Theorem bls12381_map_g1_swu_exp2[local]:
bls12381_base_field.prod.exp t 2 =
  bls12381$fmul t t
Proof
  REWRITE_TAC[bls12381_base_exp_residue,arithmeticTheory.EXP_2,
    bls12381Theory.fmul_def]
QED
val bls12381_map_g1_swu_x1_unfold = SIMP_RULE std_ss
  [LET_THM,bls12381_map_g1_swu_params,bls12381_map_g1_swu_exp2,GSYM bls12381_fmul_field,
   GSYM bls12381_fadd_field,GSYM bls12381_fneg_field]
  bls12381_map_g1_x1_def;

val bls12381_map_g1_swu_inverse_mul =
  REWRITE_RULE [GSYM bls12381_fmul_field] bls_horner_inverse;
Theorem bls12381_map_g1_swu_fneg_mul[local]:
x < bls12381p /\ y < bls12381p ==>
  bls12381$fneg (bls12381$fmul x y) =
  bls12381$fmul (bls12381$fneg x) y
Proof
  strip_tac >>
  asm_simp_tac std_ss[bls12381_fneg_field,bls12381_field_lt] >>
  REWRITE_TAC[bls12381_fmul_field] >>
  metis_tac[field_mult_lneg,bls12381_base_carrier,
    bls12381_base_field_field]
QED

Theorem bls12381_map_g1_swu_x1:
  t < bls12381p /\
  q = bls12381$fmul 11 (bls12381$fmul t t) /\
  s = bls12381$fadd q (bls12381$fmul q q) /\
  d0 = bls12381$fneg (bls12381$fmul bls12381_map_g1_a s) /\
  n = bls12381$fmul bls12381_map_g1_b (bls12381$fadd s 1) /\
  d = (if d0 = 0 then bls12381$fmul 11 bls12381_map_g1_a else d0) ==>
  d <> 0 /\ bls12381_map_g1_x1 t =
     bls12381$fmul n ((Invertibles bls12381_base_field.prod).inv d)
Proof
  MAP_EVERY Q.SPEC_TAC [(`d`, `d`), (`n`, `n`), (`d0`, `d0`), (`s`, `s`), (`q`, `q`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  simp_tac std_ss[LET_THM] >> strip_tac >>
 qabbrev_tac `q = bls12381$fmul 11 (bls12381$fmul t t)` >>
 qabbrev_tac `s = bls12381$fadd q (bls12381$fmul q q)` >>
 `q < bls12381p /\ s < bls12381p` by
   simp[Abbr `q`,Abbr `s`,bls12381_field_lt,bls12381_field_lt] >>
 `bls12381$fneg (bls12381$fmul bls12381_map_g1_a s) = 0 <=> s = 0` by
   simp[bls12381_map_g1_negation_zero,bls12381_map_g1_swu_zero_product,bls12381_map_g1_swu_params,bls12381_field_lt] >>
 `bls12381$fmul 11 bls12381_map_g1_a <> 0` by
   simp[bls12381_map_g1_swu_zero_product,bls12381_map_g1_swu_params] >>
 `bls12381_map_g1_x1 t =
   if s = 0 then bls12381$fmul bls12381_map_g1_b
     (bls12381_map_g1_inv0 (bls12381$fmul 11 bls12381_map_g1_a))
   else bls12381$fmul
     (bls12381_base_field.sum.inv
       (bls12381$fmul bls12381_map_g1_b
         (bls12381_map_g1_inv0 bls12381_map_g1_a)))
     (bls12381$fadd 1 (bls12381_map_g1_inv0 s))` by
   (simp_tac std_ss[bls12381_map_g1_swu_x1_unfold] >> simp[Abbr `s`,Abbr `q`]) >>
 Cases_on `s = 0` >> asm_simp_tac std_ss[]
 >- (`1 < bls12381p` by (mp_tac bls12381_map_g1_swu_params >> decide_tac) >>
     asm_simp_tac std_ss[bls12381_map_g1_inv0_def,
       bls12381Theory.fadd_def,bls12381Theory.fmul_def,ADD,MOD_0,
       LESS_MOD,bls12381_map_g1_swu_params,MULT_CLAUSES]) >>
 asm_simp_tac std_ss[bls12381_map_g1_inv0_def,bls12381_map_g1_swu_params] >>
 `bls12381$fneg (bls12381$fmul bls12381_map_g1_a s) <> 0` by metis_tac[] >>
 mp_tac (Q.SPECL
   [`bls12381_map_g1_a`,`bls12381_map_g1_b`,`s`,
    `(Invertibles bls12381_base_field.prod).inv bls12381_map_g1_a`,
    `(Invertibles bls12381_base_field.prod).inv s`,
    `(Invertibles bls12381_base_field.prod).inv
       (bls12381$fneg (bls12381$fmul bls12381_map_g1_a s))`]
   bls12381_map_g1_swu_inverse_chart_field) >>
 asm_simp_tac std_ss[bls12381_base_carrier,bls12381_map_g1_swu_params,bls12381_g1_identities,
   bls_horner_inverse,bls12381_field_lt,bls12381_field_lt,
   GSYM bls12381_fmul_field,GSYM bls12381_fadd_field,
   GSYM bls12381_fneg_field] >>
 asm_simp_tac std_ss[bls12381_map_g1_swu_inverse_mul,bls12381_field_lt] >>
 asm_simp_tac std_ss[bls12381_map_g1_swu_fneg_mul,bls12381_map_g1_swu_params,bls_horner_inverse] >>
 metis_tac[]
QED

Theorem bls12381_map_g1_swu_cancel[local]:
v < bls12381p /\ v <> 0 /\
  y < bls12381p /\ z < bls12381p ==>
  (bls12381$fmul y v = bls12381$fmul z v <=> y = z)
Proof
  REWRITE_TAC[bls12381_fmul_field] >>
  metis_tac[field_mult_rcancel,field_nonzero_eq,
    bls12381_base_carrier,bls12381_g1_identities,bls12381_base_field_field]
QED
Theorem bls12381_map_g1_swu_rhs_closed[local]:
bls12381_map_g1_rhs x < bls12381p
Proof
  simp_tac std_ss[bls12381_map_g1_rhs_def,
    GSYM bls12381_fadd_field,bls12381_field_lt]
QED

Theorem bls12381_map_g1_swu_square_ratio:
  n < bls12381p /\ d < bls12381p /\ d <> 0 /\
  v = bls12381$fmul (bls12381$fmul d d) d /\
  u = bls12381$fadd (bls12381$fmul (bls12381$fmul n n) n)
         (bls12381$fadd
           (bls12381$fmul bls12381_map_g1_a
             (bls12381$fmul n (bls12381$fmul d d)))
           (bls12381$fmul bls12381_map_g1_b v)) ==>
  (FST (sqrt_div_fq u v) <=> bls12381_map_g1_square
     (bls12381_map_g1_rhs
       (bls12381$fmul n ((Invertibles bls12381_base_field.prod).inv d))))
Proof
  MAP_EVERY Q.SPEC_TAC [(`u`, `u`), (`v`, `v`)] >>
  Unwind.UNWIND_FORALL_TAC >>
  simp_tac std_ss[LET_THM] >> strip_tac >>
 qabbrev_tac `v = bls12381$fmul (bls12381$fmul d d) d` >>
 qabbrev_tac `u = bls12381$fadd (bls12381$fmul (bls12381$fmul n n) n)
   (bls12381$fadd (bls12381$fmul bls12381_map_g1_a
     (bls12381$fmul n (bls12381$fmul d d)))
     (bls12381$fmul bls12381_map_g1_b v))` >>
 qabbrev_tac `x =
   bls12381$fmul n ((Invertibles bls12381_base_field.prod).inv d)` >>
 `u < bls12381p /\ v < bls12381p /\ x < bls12381p` by
   simp[Abbr `u`,Abbr `v`,Abbr `x`,
     bls12381_field_lt,bls12381_field_lt] >>
 `v <> 0` by simp[Abbr `v`,bls12381_map_g1_swu_zero_product,bls12381_field_lt] >>
 `bls12381$fmul (bls12381_map_g1_rhs x) v = u` by
   (mp_tac (Q.SPECL
      [`n`,`d`,`(Invertibles bls12381_base_field.prod).inv d`,
       `bls12381_map_g1_a`,`bls12381_map_g1_b`] bls12381_map_g1_swu_ratio_chart_field) >>
    asm_simp_tac std_ss
      [bls12381_base_carrier,bls12381_map_g1_swu_params,bls_horner_inverse,bls12381_g1_identities] >>
    simp_tac std_ss[bls12381_map_g1_rhs_def,
      Abbr `x`,Abbr `u`,Abbr `v`,
      GSYM bls12381_fmul_field,GSYM bls12381_fadd_field]) >>
 asm_simp_tac std_ss[bls12381_sqrt_div_fq_complete,
   bls12381_map_g1_square_def,bls12381_base_carrier,
   GSYM bls12381_fmul_field] >>
 eq_tac >> strip_tac >> qexists_tac `y` >> asm_simp_tac std_ss[]
 >- metis_tac[bls12381_map_g1_swu_cancel,bls12381_map_g1_swu_rhs_closed,bls12381_field_lt] >>
 metis_tac[]
QED

Theorem bls12381_map_g1_swu_shuffle_ring[local]:
!(r:'a Ring) n q i.
  n IN ring_carrier r /\ q IN ring_carrier r /\ i IN ring_carrier r ==>
  ring_mul r (ring_mul r n q) i = ring_mul r q (ring_mul r n i)
Proof
  rpt gen_tac >> strip_tac >> ringLib.RING_TAC
QED
val bls12381_map_g1_swu_shuffle_field = SIMP_RULE std_ss[bls12381_map_g1_refinement_ring_ops]
  (ISPEC ``toRing bls12381_base_field`` bls12381_map_g1_swu_shuffle_ring);

Theorem bls12381_map_g1_swu_selected_x:
t < bls12381p ==>
 bls12381$fmul (FST (sswu_g1 t))
   ((Invertibles bls12381_base_field.prod).inv
     (SND (SND (sswu_g1 t)))) =
 if bls12381_map_g1_square
      (bls12381_map_g1_rhs (bls12381_map_g1_x1 t))
 then bls12381_map_g1_x1 t
 else bls12381$fmul (bls12381$fmul 11 (bls12381$fmul t t))
   (bls12381_map_g1_x1 t)
Proof
  strip_tac >>
 simp_tac std_ss[sswu_g1_def,LET_THM,sswu_z_g1_def,
   bls12381_map_g1_literal_parameters] >>
 pairarg_tac >> fs[] >>
 qabbrev_tac `q = bls12381$fmul 11 (bls12381$fmul t t)` >>
 qabbrev_tac `s = bls12381$fadd q (bls12381$fmul q q)` >>
 qabbrev_tac `n = bls12381$fmul bls12381_map_g1_b (bls12381$fadd s 1)` >>
 qabbrev_tac `d =
   if bls12381$fneg (bls12381$fmul bls12381_map_g1_a s) = 0
   then bls12381$fmul 11 bls12381_map_g1_a
   else bls12381$fneg (bls12381$fmul bls12381_map_g1_a s)` >>
 qabbrev_tac `v = bls12381$fmul (bls12381$fmul d d) d` >>
 qabbrev_tac `u = bls12381$fadd (bls12381$fmul (bls12381$fmul n n) n)
   (bls12381$fadd (bls12381$fmul bls12381_map_g1_a
     (bls12381$fmul n (bls12381$fmul d d)))
     (bls12381$fmul bls12381_map_g1_b v))` >>
 pairarg_tac >> fs[] >>
 `n < bls12381p /\ q < bls12381p` by
   simp[Abbr `n`,Abbr `q`,bls12381_field_lt,bls12381_field_lt] >>
 `d < bls12381p` by
   (rw[Abbr `d`] >> simp[bls12381_field_lt,bls12381_field_lt]) >>
 `d <> 0 /\ bls12381_map_g1_x1 t =
    bls12381$fmul n ((Invertibles bls12381_base_field.prod).inv d)` by
   (mp_tac (Q.INST [`t` |-> `t`] (substitute_equation_premises
        [`q`, `s`, `d0`, `n`, `d`]
        bls12381_map_g1_swu_x1)) >>
    asm_simp_tac std_ss[LET_THM,Abbr `d`,Abbr `n`,Abbr `s`,Abbr `q`]) >>
 `is_root <=> bls12381_map_g1_square
    (bls12381_map_g1_rhs (bls12381_map_g1_x1 t))` by
   (mp_tac (Q.INST [`n` |-> `n`,`d` |-> `d`] (substitute_equation_premises
        [`v`, `u`]
        bls12381_map_g1_swu_square_ratio)) >>
    fs[LET_THM,Abbr `u`,Abbr `v`]) >>
 Cases_on `is_root` >> fs[] >>
 qpat_x_assum `bls12381$fmul n q = numer`
   (fn th => SUBST_ALL_TAC (SYM th)) >>
 mp_tac (Q.SPECL
   [`n`,`q`,`(Invertibles bls12381_base_field.prod).inv d`]
   bls12381_map_g1_swu_shuffle_field) >>
 asm_simp_tac std_ss[bls12381_base_carrier,bls_horner_inverse,
   GSYM bls12381_fmul_field]
QED

Theorem bls12381_map_g1_swu_rhs_bridge[local]:
x < bls12381p ==>
 sw_curve_rhs bls12381_base_field bls12381_map_g1_a bls12381_map_g1_b x =
 bls12381_map_g1_rhs x
Proof
  REWRITE_TAC[sw_curve_rhs_def,bls12381_map_g1_rhs_def] >> strip_tac >>
 `x IN bls12381_base_field.carrier /\
  bls12381_map_g1_a IN bls12381_base_field.carrier /\
  bls12381_map_g1_b IN bls12381_base_field.carrier` by
   simp[bls12381_base_carrier,bls12381_map_g1_swu_params] >>
 asm_simp_tac std_ss[field_add_assoc,field_exp_element,
   field_mult_element,bls12381_base_field_field]
QED

Theorem bls12381_sswu_g1_spec_from_rep_sign:

 t < bls12381p /\
 sw_projective_rep bls12381_base_field bls12381_map_g1_a
   bls12381_map_g1_b (sswu_g1 t) P /\
 (!x y. P = ECAffine x y ==> y MOD 2 = t MOD 2) ==>
 bls12381_map_g1_swu_spec t P
Proof
  strip_tac >>
 qabbrev_tac `xyz = sswu_g1 t` >> PairCases_on `xyz` >>
 `sswu_g1 t = (xyz0,xyz1,xyz2)` by fs[markerTheory.Abbrev_def] >>
 `xyz2 <> 0` by
   (mp_tac (Q.INST [`t` |-> `t`]
      bls12381_sswu_g1_denominator_nonzero) >>
    asm_simp_tac std_ss[]) >>
 Cases_on `P` >>
 fs[sw_projective_rep_infinity,bls12381_g1_identities,
   bls12381_base_field_field] >>
 rename1 `ECAffine x y` >>
 fs[sw_projective_rep_affine,sw_on_curve_def,bls12381_base_carrier,
   bls12381_map_g1_swu_exp2,GSYM bls12381_fmul_field,bls12381_map_g1_swu_rhs_bridge] >>
 asm_simp_tac std_ss[bls12381_map_g1_swu_spec_def,
   bls12381_base_carrier,bls12381_map_g1_swu_exp2,bls12381_map_g1_swu_params,GSYM bls12381_fmul_field] >>
 `x = (if bls12381_map_g1_square
      (bls12381_map_g1_rhs (bls12381_map_g1_x1 t))
    then bls12381_map_g1_x1 t
    else bls12381$fmul (bls12381$fmul 11 (bls12381$fmul t t))
      (bls12381_map_g1_x1 t))` by
   (mp_tac (Q.INST [`t` |-> `t`] bls12381_map_g1_swu_selected_x) >>
    asm_simp_tac std_ss[] >> metis_tac[]) >>
 qexists_tac `y` >> metis_tac[bls12381_map_g1_swu_rhs_bridge]
QED

Theorem bls12381_map_g1_signed_roots_unique:
  x < bls12381p /\ y < bls12381p /\
  bls12381$fmul x x = bls12381$fmul y y /\
  bls12381$fsgn0 x = bls12381$fsgn0 y ==> x = y
Proof
  strip_tac >>
  `x = y \/ y = bls12381_base_field.sum.inv x` by
    metis_tac[bls12381_map_g1_square_roots, bls12381_fmul_field] >>
  `y = bls12381$fneg x` by metis_tac[bls12381_fneg_field] >>
  Cases_on `x = 0` >- fs[bls12381Theory.fneg_def] >>
  metis_tac[bls12381_map_g1_sign_negation]
QED

Theorem bls12381_map_g1_swu_spec_unique:
  bls12381_map_g1_swu_spec u P /\
  bls12381_map_g1_swu_spec u Q ==> P = Q
Proof
  rw[bls12381_map_g1_swu_spec_def] >> fs[] >>
  metis_tac[bls12381_map_g1_signed_roots_unique,
    bls12381_base_carrier, bls12381_fmul_field,
    bls12381Theory.fsgn0_def]
QED

Theorem bls12381_map_g1_spec_unique:
  bls12381_map_g1_spec u P /\ bls12381_map_g1_spec u Q ==> P = Q
Proof
  rw[bls12381_map_g1_spec_def] >>
  metis_tac[bls12381_map_g1_swu_spec_unique]
QED

Theorem bls12381_sswu_g1_correct:
  t < bls12381p /\
  sw_projective_rep bls12381_base_field
    bls12381_map_g1_a bls12381_map_g1_b (sswu_g1 t) P ==>
  bls12381_map_g1_swu_spec t P
Proof
  strip_tac >>
  `?x y. P = ECAffine x y /\ y MOD 2 = t MOD 2` by
    metis_tac[bls12381_sswu_g1_affine_parity] >>
  match_mp_tac bls12381_sswu_g1_spec_from_rep_sign >> fs[]
QED

Theorem bls12381_sswu_g1_total:
  t < bls12381p ==>
  ?P. bls12381_map_g1_swu_spec t P /\
      sw_projective_rep bls12381_base_field
        bls12381_map_g1_a bls12381_map_g1_b (sswu_g1 t) P
Proof
  metis_tac[bls12381_sswu_g1_rep, bls12381_sswu_g1_correct]
QED

Theorem bls12381_map_g1_correct:
  t < bls12381p ==>
  ?P. bls12381_map_g1_spec t P /\
      bls12381_g1_rep
        (g1_mul (iso_map_g1 (sswu_g1 t)) bls12381_map_g1_h_eff) P /\
      P IN bls12381_g1_subgroup.carrier
Proof
  strip_tac >>
  qx_choose_then `Q` strip_assume_tac
    (MATCH_MP bls12381_sswu_g1_total (ASSUME ``t < bls12381p``)) >>
  `bls12381_g1_rep (iso_map_g1 (sswu_g1 t))
     (bls12381_map_g1_isogeny Q)` by
    metis_tac[bls12381_iso_map_g1_rep] >>
  qexists_tac `bls12381_g1_group.exp (bls12381_map_g1_isogeny Q)
    bls12381_map_g1_h_eff` >>
  metis_tac[bls12381_map_g1_clear_rep, bls12381_map_g1_spec_def]
QED

(* This choice is over the independent rational-map relation, not the
   executable program.  The preceding totality and uniqueness theorems
   make it a mathematical function on precisely the canonical field. *)
Definition bls12381_map_g1_point_def:
  bls12381_map_g1_point t = @P. bls12381_map_g1_spec t P
End

Theorem bls12381_map_g1_point_spec:
  t < bls12381p ==> bls12381_map_g1_spec t (bls12381_map_g1_point t)
Proof
  rw[bls12381_map_g1_point_def] >> SELECT_ELIM_TAC >>
  metis_tac[bls12381_map_g1_correct]
QED

Theorem bls12381_map_g1_point_unique:
  t < bls12381p /\ bls12381_map_g1_spec t P ==>
  P = bls12381_map_g1_point t
Proof
  metis_tac[bls12381_map_g1_point_spec, bls12381_map_g1_spec_unique]
QED

Theorem bls12381_map_g1_refinement:
  t < bls12381p ==>
  bls12381_g1_rep
    (g1_mul (iso_map_g1 (sswu_g1 t)) bls12381_map_g1_h_eff)
    (bls12381_map_g1_point t) /\
  bls12381_map_g1_point t IN bls12381_g1_subgroup.carrier
Proof
  metis_tac[bls12381_map_g1_correct, bls12381_map_g1_point_unique]
QED

(* EIP-2537 MAP_FP_TO_G1 consumes one canonical 64-byte field element.
   There is no message expansion, domain-separation tag, or byte-hash
   operation in this API.  Its output is the independent G1 wire codec. *)
Definition bls12381_map_fp_to_g1_spec_def:
  bls12381_map_fp_to_g1_spec (input:word8 list) =
    if LENGTH input = 64 /\
       num_of_be_bytes input IN bls12381_base_field.carrier
    then SOME (bls12381_g1_bytes
      (bls12381_map_g1_point (num_of_be_bytes input)))
    else NONE
End

Theorem bls12381_map_fp_to_g1_correct:
  bls12381$bls_map_fp_to_g1 input = bls12381_map_fp_to_g1_spec input
Proof
  simp_tac std_ss[bls12381_map_fp_to_g1_spec_def] >>
  IF_CASES_TAC
  >- (fs[] >>
      `bls12381$decode_fq input = SOME (num_of_be_bytes input)` by
        metis_tac[decode_fq_success] >>
      `num_of_be_bytes input < bls12381p` by
        fs[bls12381_base_carrier] >>
      `bls12381_g1_rep
         (g1_mul (iso_map_g1 (sswu_g1 (num_of_be_bytes input)))
           bls12381_map_g1_h_eff)
         (bls12381_map_g1_point (num_of_be_bytes input))` by
        metis_tac[bls12381_map_g1_refinement] >>
      asm_simp_tac std_ss[bls12381Theory.bls_map_fp_to_g1_def, LET_THM,
        GSYM bls12381_map_g1_h_eff_def] >>
      metis_tac[bls12381_encode_g1_correct]) >>
  fs[bls12381_map_fp_to_g1_rejection]
QED

Theorem bls12381_map_fp_to_g1_spec_rejection:
  bls12381_map_fp_to_g1_spec input = NONE <=>
  LENGTH input <> 64 \/
  ~(num_of_be_bytes input IN bls12381_base_field.carrier)
Proof
  metis_tac[bls12381_map_fp_to_g1_correct,
    bls12381_map_fp_to_g1_rejection]
QED
