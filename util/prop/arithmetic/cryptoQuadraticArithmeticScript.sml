(* Pair arithmetic for the quadratic quotient GF p[X]/(X ** 2 + 1).
   fp2_of_pair_mult and fp2_karatsuba justify coefficient multiplication.
   fp2_of_pair_inv gives the conjugate-over-norm inverse for canonical
   coefficients, prime p, a field quotient and a nonzero represented element.
   fp2_exp_half proves the odd/even binary-power step for any ring member. *)

Theory cryptoQuadraticArithmetic
Ancestors
  cryptoQuadraticField cryptoField pairingQuadraticFields
  polynomial polyWeak polyRing polyMonic polyDivision polyModuloRing
  fieldInstances field ring ringLib arithmetic
Libs
  ringLib

Theorem fp2_of_pair_add_polynomial:
  prime p /\ a < p /\ b < p /\ c < p /\ d < p ==>
  (PolyRing (GF p)).sum.op (fp2_of_pair p (a,b)) (fp2_of_pair p (c,d)) =
  fp2_of_pair p ((a+c) MOD p,(b+d) MOD p)
Proof
  rpt strip_tac >>
  `Ring (GF p)` by metis_tac[GF_field, field_is_ring] >>
  `Weak (GF p) [a;b] /\ Weak (GF p) [c;d]` by
    simp[Weak_def, GF_eval] >>
  PURE_REWRITE_TAC[fp2_of_pair_def, poly_add_def] >>
  irule EQ_TRANS >>
  qexists_tac `poly_chop (GF p) (weak_add (GF p) [a;b] [c;d])` >>
  conj_tac
  >- (irule EQ_SYM >> irule poly_chop_add_chop >> simp[]) >>
  simp_tac bool_ss [weak_add_def, GF_add]
QED

Theorem fp2_of_pair_add:
  prime p /\ a < p /\ b < p /\ c < p /\ d < p ==>
  (PolyModRing (GF p) [1;0;1]).sum.op
    (fp2_of_pair p (a,b)) (fp2_of_pair p (c,d)) =
  fp2_of_pair p ((a+c) MOD p,(b+d) MOD p)
Proof
  rpt strip_tac >>
  `Ring (GF p) /\ 0 < p` by
    metis_tac[crypto_prime_field, field_is_ring,
              DECIDE ``(0:num) < 1``, LESS_TRANS] >>
  `fp2_of_pair p (a,b) IN (PolyModRing (GF p) [1;0;1]).carrier /\
   fp2_of_pair p (c,d) IN (PolyModRing (GF p) [1;0;1]).carrier /\
   fp2_of_pair p ((a+c) MOD p,(b+d) MOD p)
     IN (PolyModRing (GF p) [1;0;1]).carrier` by
    simp[fp2_of_pair_carrier, MOD_LESS] >>
  `Poly (GF p) (fp2_of_pair p ((a+c) MOD p,(b+d) MOD p)) /\
   poly_deg (GF p) (fp2_of_pair p ((a+c) MOD p,(b+d) MOD p)) < 2` by
    fs[poly_mod_ring_element, poly_deg_def] >>
  `poly_mod (GF p) (fp2_of_pair p ((a+c) MOD p,(b+d) MOD p)) [1;0;1] =
   fp2_of_pair p ((a+c) MOD p,(b+d) MOD p)` by
    metis_tac[poly_mod_less, poly_monic_ulead,
              prime_3mod4_quadratic_monic, prime_3mod4_quadratic_degree] >>
  asm_simp_tac bool_ss [poly_mod_ring_add, fp2_of_pair_add_polynomial]
QED

Theorem fp2_of_pair_neg:
  prime p /\ a < p /\ b < p ==>
  fp2_of_pair p ((GF p).sum.inv a,(GF p).sum.inv b) =
    (PolyModRing (GF p) [1;0;1]).sum.inv (fp2_of_pair p (a,b))
Proof
  rpt strip_tac >>
  `Field (GF p) /\ Ring (GF p)` by
    metis_tac[GF_field, field_is_ring] >>
  `Ring (PolyModRing (GF p) [1;0;1])` by
    metis_tac[poly_mod_ring_ring, poly_monic_ulead,
              prime_3mod4_quadratic_monic] >>
  `(GF p).sum.inv a < p /\ (GF p).sum.inv b < p` by
    metis_tac[field_neg_element, GF_element] >>
  `fp2_of_pair p (a,b) IN (PolyModRing (GF p) [1;0;1]).carrier /\
   fp2_of_pair p ((GF p).sum.inv a,(GF p).sum.inv b)
     IN (PolyModRing (GF p) [1;0;1]).carrier` by
    simp[fp2_of_pair_carrier] >>
  `(a + (GF p).sum.inv a) MOD p = 0 /\
   (b + (GF p).sum.inv b) MOD p = 0` by
    metis_tac[field_add_rneg, GF_add, GF_zero, GF_element] >>
  `(PolyModRing (GF p) [1;0;1]).sum.op
     (fp2_of_pair p (a,b))
     (fp2_of_pair p ((GF p).sum.inv a,(GF p).sum.inv b)) =
   (PolyModRing (GF p) [1;0;1]).sum.id` by
    asm_simp_tac bool_ss [fp2_of_pair_add, fp2_of_pair_identities] >>
  metis_tac[ring_add_eq_zero]
QED

Theorem fp2_of_pair_sub:
  prime p /\ a < p /\ b < p /\ c < p /\ d < p ==>
  fp2_of_pair p ((GF p).sum.op a ((GF p).sum.inv c),
                (GF p).sum.op b ((GF p).sum.inv d)) =
  (PolyModRing (GF p) [1;0;1]).sum.op
    (fp2_of_pair p (a,b))
    ((PolyModRing (GF p) [1;0;1]).sum.inv (fp2_of_pair p (c,d)))
Proof
  rpt strip_tac >>
  `(GF p).sum.inv c < p /\ (GF p).sum.inv d < p` by
    metis_tac[field_neg_element, GF_element, GF_field] >>
  `fp2_of_pair p ((GF p).sum.inv c,(GF p).sum.inv d) =
   (PolyModRing (GF p) [1;0;1]).sum.inv (fp2_of_pair p (c,d))` by
    metis_tac[fp2_of_pair_neg] >>
  metis_tac[fp2_of_pair_add, GF_add]
QED

Theorem fp2_product_polynomial[local]:
  prime p /\ a < p /\ b < p /\ c < p /\ d < p ==>
  (PolyRing (GF p)).prod.op
    (fp2_of_pair p (a,b)) (fp2_of_pair p (c,d)) =
  poly_chop (GF p)
    [(GF p).prod.op a c;
     (GF p).sum.op ((GF p).prod.op a d) ((GF p).prod.op b c);
     (GF p).prod.op b d]
Proof
  rpt strip_tac >>
  `Ring (GF p)` by metis_tac[GF_field, field_is_ring] >>
  `Weak (GF p) [a;b] /\ Weak (GF p) [c;d]` by
    simp[Weak_def, GF_eval] >>
  PURE_REWRITE_TAC[fp2_of_pair_def, poly_mult_def] >>
  asm_simp_tac bool_ss [GSYM poly_chop_mult_chop] >>
  asm_simp_tac (bool_ss ++ listSimps.LIST_ss)
    [weak_mult_def, weak_cmult_def, weak_add_def, poly_shift_1,
     poly_zero, GF_zero, GF_element, ring_add_rzero, ring_add_lzero,
     ring_mult_element] >>
  simp_tac bool_ss [GF_add, GF_mult, ADD_0, MOD_MOD]
QED

Theorem fp2_reduce_quadratic[local]:
  prime p /\ x < p /\ y < p /\ z < p ==>
  poly_mod (GF p) (poly_chop (GF p) [x;y;z]) [1;0;1] =
  fp2_of_pair p ((GF p).sum.op x ((GF p).sum.inv z),y)
Proof
  rpt strip_tac >>
  `Ring (GF p)` by metis_tac[GF_field, field_is_ring] >>
  `1 < p /\ 0 < p` by metis_tac[crypto_prime_field, LESS_TRANS,
                               DECIDE ``(0:num) < 1``] >>
  `(GF p).sum.op x ((GF p).sum.inv z) < p` by
    metis_tac[GF_field, field_add_element, field_neg_element, GF_element] >>
  `Poly (GF p) (fp2_of_pair p ((GF p).sum.op x ((GF p).sum.inv z),y)) /\
   poly_deg (GF p) (fp2_of_pair p ((GF p).sum.op x ((GF p).sum.inv z),y)) < 2`
    by (mp_tac (Q.INST
          [`a` |-> `(GF p).sum.op x ((GF p).sum.inv z)`, `b` |-> `y`]
          fp2_of_pair_carrier) >>
        simp[poly_mod_ring_element, poly_deg_def]) >>
  `poly_monic (GF p) [1;0;1]` by
    metis_tac[prime_3mod4_quadratic_monic] >>
  `Poly (GF p) [1;0;1] /\ Unit (GF p) (Lead (GF p) [1;0;1])` by
    metis_tac[poly_monic_ulead] >>
  `Poly (GF p) (poly_chop (GF p) [x;y;z])` by
    (irule poly_chop_weak_poly >> simp[Weak_def, GF_eval]) >>
  irule poly_mod_unique >>
  asm_simp_tac bool_ss [GSYM poly_deg_def, prime_3mod4_quadratic_degree] >>
  qexists_tac `poly_chop (GF p) [z]` >>
  conj_tac
  >- (
    `Weak (GF p) [z] /\ Weak (GF p) [1;0;1] /\
     Weak (GF p) [(GF p).sum.op x ((GF p).sum.inv z);y] /\
     Weak (GF p) [z;0;z]` by simp[Weak_def, GF_eval] >>
    `x IN (GF p).carrier /\ z IN (GF p).carrier /\
     (GF p).sum.inv z IN (GF p).carrier` by
      metis_tac[GF_element, field_neg_element, GF_field] >>
    `(GF p).sum.op z ((GF p).sum.op x ((GF p).sum.inv z)) = x` by
      (asm_simp_tac bool_ss
         [GSYM ringTheory.ring_sub_def, GSYM ring_add_sub_assoc,
          ring_add_sub_comm]) >>
    PURE_REWRITE_TAC[fp2_of_pair_def] >>
    asm_simp_tac bool_ss [GSYM poly_mult_weak_right] >>
    PURE_REWRITE_TAC[poly_mult_def] >>
    asm_simp_tac (bool_ss ++ listSimps.LIST_ss)
      [weak_mult_def, weak_cmult_def, weak_add_def, poly_shift_1,
       poly_zero, GF_mult, GF_add, GF_zero, LESS_MOD, ADD_0,
       MULT_CLAUSES] >>
    PURE_REWRITE_TAC[GSYM GF_add, poly_add_def] >>
    asm_simp_tac bool_ss [GSYM poly_chop_add_chop] >>
    simp_tac (bool_ss ++ listSimps.LIST_ss) [weak_add_def] >>
    asm_simp_tac bool_ss [GF_add, ADD, LESS_MOD]) >>
  irule poly_chop_weak_poly >> simp[Weak_def, GF_eval]
QED

Theorem fp2_of_pair_mult:
  prime p /\ a < p /\ b < p /\ c < p /\ d < p ==>
  (PolyModRing (GF p) [1;0;1]).prod.op
    (fp2_of_pair p (a,b)) (fp2_of_pair p (c,d)) =
  fp2_of_pair p
    ((GF p).sum.op ((GF p).prod.op a c)
       ((GF p).sum.inv ((GF p).prod.op b d)),
     (GF p).sum.op ((GF p).prod.op a d) ((GF p).prod.op b c))
Proof
  rpt strip_tac >>
  `fp2_of_pair p (a,b) IN (PolyModRing (GF p) [1;0;1]).carrier /\
   fp2_of_pair p (c,d) IN (PolyModRing (GF p) [1;0;1]).carrier` by
    simp[fp2_of_pair_carrier] >>
  asm_simp_tac bool_ss [poly_mod_ring_mult, fp2_product_polynomial] >>
  irule fp2_reduce_quadratic >>
  metis_tac[GF_field, GF_element, field_add_element, field_mult_element]
QED

Theorem fp2_ring_ops[local]:
  Field (r:'a ring) ==>
  (ring_carrier (toRing r) = r.carrier) /\
  (ring_0 (toRing r) = r.sum.id) /\
  (ring_1 (toRing r) = r.prod.id) /\
  (ring_add (toRing r) = r.sum.op) /\
  (ring_mul (toRing r) = r.prod.op) /\
  (ring_neg (toRing r) = r.sum.inv)
Proof
  simp[ring_carrier_def, ring_0_def, ring_1_def, ring_add_def,
       ring_mul_def, ring_neg_def, from_toRing, field_is_ring]
QED

(* Keep coefficient identities in the field, not in natural subtraction. *)
fun fp2_coefficient_tac g =
  (rpt strip_tac >>
   rewrite_tac (map GSYM (CONJUNCTS
     (MATCH_MP fp2_ring_ops (ASSUME ``Field (r:'a ring)``)))) >>
   fs[GSYM (CONJUNCT1
     (MATCH_MP fp2_ring_ops (ASSUME ``Field (r:'a ring)``)))] >>
   qabbrev_tac `rr = toRing r` >>
   rpt conj_tac >> ringLib.RING_TAC) g;

Theorem fp2_karatsuba:
  Field (r:'a ring) /\
  a IN r.carrier /\ b IN r.carrier /\ c IN r.carrier /\ d IN r.carrier ==>
  r.sum.op (r.prod.op (r.sum.op a b) (r.sum.op c d))
    (r.sum.inv (r.sum.op (r.prod.op a c) (r.prod.op b d))) =
  r.sum.op (r.prod.op a d) (r.prod.op b c)
Proof
  fp2_coefficient_tac
QED

Theorem fp2_square_coefficients:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier ==>
  r.prod.op (r.sum.op a b) (r.sum.op a (r.sum.inv b)) =
    r.sum.op (r.prod.op a a) (r.sum.inv (r.prod.op b b)) /\
  r.prod.op (r.sum.op a a) b =
    r.sum.op (r.prod.op a b) (r.prod.op b a)
Proof
  fp2_coefficient_tac
QED

Theorem fp2_conjugate_coefficients:
  Field (r:'a ring) /\ a IN r.carrier /\ b IN r.carrier ==>
  r.sum.op (r.prod.op a a) (r.sum.inv (r.prod.op b (r.sum.inv b))) =
    r.sum.op (r.prod.op a a) (r.prod.op b b) /\
  r.sum.op (r.prod.op a (r.sum.inv b)) (r.prod.op b a) = r.sum.id
Proof
  fp2_coefficient_tac
QED

Theorem fp2_inverse_coefficients:
  Field (r:'a ring) /\
  a IN r.carrier /\ b IN r.carrier /\ k IN r.carrier ==>
  r.sum.op (r.prod.op a (r.prod.op a k))
    (r.sum.inv (r.prod.op b (r.sum.inv (r.prod.op b k)))) =
    r.prod.op (r.sum.op (r.prod.op a a) (r.prod.op b b)) k /\
  r.sum.op (r.prod.op a (r.sum.inv (r.prod.op b k)))
    (r.prod.op b (r.prod.op a k)) = r.sum.id
Proof
  fp2_coefficient_tac
QED

Theorem fp2_norm_nonzero:
  prime p /\ Field (PolyModRing (GF p) [1;0;1]) /\
  a < p /\ b < p /\
  fp2_of_pair p (a,b) <> (PolyModRing (GF p) [1;0;1]).sum.id ==>
  (GF p).sum.op ((GF p).prod.op a a) ((GF p).prod.op b b) <> 0
Proof
  rpt strip_tac >>
  `Field (GF p)` by metis_tac[GF_field] >>
  `(GF p).sum.inv b < p` by metis_tac[field_neg_element, GF_element] >>
  `(PolyModRing (GF p) [1;0;1]).prod.op
     (fp2_of_pair p (a,b)) (fp2_of_pair p (a,(GF p).sum.inv b)) =
   (PolyModRing (GF p) [1;0;1]).sum.id` by
    (asm_simp_tac std_ss
       [fp2_of_pair_mult, fp2_conjugate_coefficients, GF_element,
        GF_zero, GSYM fp2_of_pair_identities]) >>
  `fp2_of_pair p (a,b) IN (PolyModRing (GF p) [1;0;1]).carrier /\
   fp2_of_pair p (a,(GF p).sum.inv b)
     IN (PolyModRing (GF p) [1;0;1]).carrier` by
    simp[fp2_of_pair_carrier] >>
  `fp2_of_pair p (a,(GF p).sum.inv b) =
   (PolyModRing (GF p) [1;0;1]).sum.id` by
    metis_tac[field_mult_eq_zero] >>
  `a = 0 /\ (GF p).sum.inv b = 0` by
    metis_tac[fp2_of_pair_injective, fp2_of_pair_identities] >>
  `b = 0` by metis_tac[field_neg_eq_zero, GF_element, GF_zero] >>
  metis_tac[fp2_of_pair_identities]
QED

Theorem fp2_of_pair_inverse_witness:
  prime p /\ Field (PolyModRing (GF p) [1;0;1]) /\
  a < p /\ b < p /\ k < p /\
  fp2_of_pair p (a,b) <> (PolyModRing (GF p) [1;0;1]).sum.id /\
  (GF p).prod.op
    ((GF p).sum.op ((GF p).prod.op a a) ((GF p).prod.op b b)) k = 1 ==>
  fp2_of_pair p
    ((GF p).prod.op a k, (GF p).sum.inv ((GF p).prod.op b k)) =
  (Invertibles (PolyModRing (GF p) [1;0;1]).prod).inv
    (fp2_of_pair p (a,b))
Proof
  rpt strip_tac >>
  `Field (GF p)` by metis_tac[GF_field] >>
  `(GF p).prod.op a k < p /\ (GF p).prod.op b k < p /\
   (GF p).sum.inv ((GF p).prod.op b k) < p` by
    metis_tac[field_mult_element, field_neg_element, GF_element] >>
  `fp2_of_pair p (a,b) IN (PolyModRing (GF p) [1;0;1]).carrier /\
   fp2_of_pair p ((GF p).prod.op a k,
                 (GF p).sum.inv ((GF p).prod.op b k))
     IN (PolyModRing (GF p) [1;0;1]).carrier` by
    simp[fp2_of_pair_carrier] >>
  irule ring_unit_rinv_unique >>
  asm_simp_tac std_ss
    [GSYM field_nonzero_unit, field_nonzero_eq, field_is_ring,
     fp2_of_pair_mult, fp2_inverse_coefficients, GF_element, GF_zero,
     GSYM fp2_of_pair_identities]
QED

Theorem fp2_of_pair_scale:
  prime p /\ a < p /\ b < p /\ s < p ==>
  (PolyModRing (GF p) [1;0;1]).prod.op
    (fp2_of_pair p (a,b)) (fp2_of_pair p (s,0)) =
  fp2_of_pair p ((GF p).prod.op a s, (GF p).prod.op b s)
Proof
  rpt strip_tac >>
  `0 < p` by metis_tac[crypto_prime_field, LESS_TRANS,
                       DECIDE ``(0:num) < 1``] >>
  `(GF p).sum.inv 0 = 0` by
    metis_tac[GF_field, field_neg_zero, GF_zero] >>
  asm_simp_tac std_ss
    [fp2_of_pair_mult, GF_add, GF_mult, LESS_MOD, ADD_0]
QED

Theorem fp2_inverse_order:
  Field (r:'a ring) /\
  a IN r.carrier /\ b IN r.carrier /\ k IN r.carrier ==>
  r.prod.op k a = r.prod.op a k /\
  r.prod.op k (r.sum.inv b) = r.sum.inv (r.prod.op b k)
Proof
  fp2_coefficient_tac
QED

Theorem fp2_of_pair_inv:
  prime p /\ Field (PolyModRing (GF p) [1;0;1]) /\
  a < p /\ b < p /\
  fp2_of_pair p (a,b) <> (PolyModRing (GF p) [1;0;1]).sum.id /\
  n = (GF p).sum.op ((GF p).prod.op a a) ((GF p).prod.op b b) /\
  k = (Invertibles (GF p).prod).inv n ==>
  fp2_of_pair p
    ((GF p).prod.op a k, (GF p).sum.inv ((GF p).prod.op b k)) =
  (Invertibles (PolyModRing (GF p) [1;0;1]).prod).inv
    (fp2_of_pair p (a,b))
Proof
  strip_tac >>
  qpat_x_assum `k = _` SUBST_ALL_TAC >>
  qpat_x_assum `n = _` SUBST_ALL_TAC >>
  irule fp2_of_pair_inverse_witness >>
  `Field (GF p)` by metis_tac[GF_field] >>
  `(GF p).sum.op ((GF p).prod.op a a) ((GF p).prod.op b b)
     IN ring_nonzero (GF p)` by
    metis_tac[field_nonzero_eq, field_add_element, field_mult_element,
              GF_element, fp2_norm_nonzero, GF_zero] >>
  metis_tac[field_inv_element, field_mult_rinv, GF_element, GF_one]
QED

Theorem fp2_exp_half:
  Ring (r:'a ring) /\ x IN r.carrier ==>
  r.prod.exp x e =
    if ODD e then
      r.prod.op x (r.prod.exp (r.prod.op x x) (e DIV 2))
    else r.prod.exp (r.prod.op x x) (e DIV 2)
Proof
  rpt strip_tac >>
  `(r:'a ring).prod.op x x = r.prod.exp x 2` by
    metis_tac[ring_exp_small] >>
  Cases_on `ODD e`
  >- (fs[ODD_EXISTS] >>
      asm_simp_tac std_ss
        [ADD1, DIV_MULT, ring_exp_SUC, GSYM ring_exp_mult] >>
      asm_simp_tac std_ss [TIMES2, ring_exp_add]) >>
  fs[GSYM EVEN_ODD, EVEN_EXISTS] >>
  asm_simp_tac std_ss
    [MULT_DIV_2, GSYM ring_exp_mult, MULT_COMM, ODD_MULT] >>
  metis_tac[ring_exp_add, TIMES2, MULT_COMM]
QED
