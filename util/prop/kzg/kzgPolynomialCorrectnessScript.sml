(* Abstract algebraic completeness of honest KZG openings.
   kzg_quotient_identity proves f - f(z) = (X-z)q over a field;
   kzg_quotient_evaluation evaluates that factorization without dividing by
   tau-z. kzg_honest_polynomial_equation and kzg_honest_construction derive
   the public pairing cancellation under scalar homomorphism/pairing laws
   and carrier hypotheses. Zero and constant polynomials and tau=z are
   included. These are honest completeness results, not security or binding. *)

Theory kzgPolynomialCorrectness
Ancestors
  field ring group polynomial polyWeak polyRing polyDivision polyRoot

(* Mathematical completeness for honest KZG constructions.  Polynomials,
   evaluation, factors and division are the upstream algebra operations; no
   production commitment, witness or pairing algorithm occurs in this theory.

   The scalar-pairing hypothesis below is deliberately explicit.  Instantiating
   it for BLS requires additive scalar-action homomorphisms into the actual
   source subgroups and target group, and an independently proved pairing law.
   In particular this theory does not establish that the geometric BLS Ate
   model satisfies that law, or identify its positive-parameter convention
   with the production pairing.  Neither acceptance-to-evaluation soundness,
   binding, nondegeneracy nor secrecy/honest generation of setup is asserted. *)

Definition kzg_quotient_def:
  kzg_quotient (r:'a ring) f z =
    poly_div r
      (poly_sub r f (poly_cmult r (poly_eval r f z) (poly_one r)))
      (poly_factor r z)
End

(* This is the actual polynomial quotient by X-z, with zero remainder. *)
Theorem kzg_quotient_identity:
  Field (r:'a ring) /\ Poly r f /\ z IN r.carrier ==>
  Poly r (kzg_quotient r f z) /\
  poly_sub r f (poly_cmult r (poly_eval r f z) (poly_one r)) =
    poly_mult r (kzg_quotient r f z) (poly_factor r z)
Proof
  strip_tac >>
  `Ring r /\ r.prod.id <> r.sum.id`
    by metis_tac[field_is_ring, field_one_ne_zero] >>
  `poly_eval r f z IN r.carrier` by metis_tac[poly_eval_element] >>
  `Poly r (poly_sub r f (poly_cmult r (poly_eval r f z) (poly_one r)))`
    by simp[poly_sub_poly, poly_cmult_poly, poly_one_poly] >>
  `poly_eval r
     (poly_sub r f (poly_cmult r (poly_eval r f z) (poly_one r))) z =
     r.sum.id`
    by simp[poly_eval_sub, poly_eval_cmult, poly_eval_one,
            ring_mult_rone, ring_sub_eq_zero] >>
  `poly_mod r
     (poly_sub r f (poly_cmult r (poly_eval r f z) (poly_one r)))
     (poly_factor r z) = poly_zero r`
    by simp[poly_factor_thm, poly_chop_const_zero] >>
  `pmonic (poly_factor r z)` by simp[poly_factor_pmonic] >>
  mp_tac (Q.SPECL
    [`r`, `poly_sub r f (poly_cmult r (poly_eval r f z) (poly_one r))`,
     `poly_factor r z`] poly_division_all) >>
  asm_simp_tac std_ss[kzg_quotient_def] >> strip_tac >>
  qpat_x_assum `poly_sub r f _ = _` mp_tac >>
  asm_simp_tac std_ss[poly_add_rzero, poly_mult_poly]
QED

(* No division by tau-z is performed: tau=z is included. *)
Theorem kzg_quotient_evaluation:
  Field (r:'a ring) /\ Poly r f /\
  z IN r.carrier /\ tau IN r.carrier ==>
  r.sum.op (poly_eval r f tau) (r.sum.inv (poly_eval r f z)) =
  r.prod.op (poly_eval r (kzg_quotient r f z) tau)
    (r.sum.op tau (r.sum.inv z))
Proof
  strip_tac >>
  `Ring r /\ r.prod.id <> r.sum.id`
    by metis_tac[field_is_ring, field_one_ne_zero] >>
  `poly_eval r f z IN r.carrier` by metis_tac[poly_eval_element] >>
  `Poly r (poly_factor r z)` by simp[poly_factor_poly] >>
  (* Keep quotient closure and its factorization together until evaluation;
     do not select an arbitrary subtraction equality from the context. *)
  mp_tac (Q.INST [`r` |-> `r:'a ring`, `f` |-> `f`, `z` |-> `z`]
    kzg_quotient_identity) >>
  asm_rewrite_tac[] >>
  disch_then (fn factorization =>
    assume_tac (CONJUNCT1 factorization) >>
    mp_tac (AP_TERM ``\p. poly_eval (r:'a ring) p tau``
      (CONJUNCT2 factorization))) >>
  BETA_TAC >>
  asm_simp_tac std_ss
    [poly_eval_sub, poly_eval_cmult, poly_eval_one, poly_eval_mult,
     poly_eval_factor, ring_sub_def, ring_mult_rone,
     poly_cmult_poly, poly_one_poly]
QED

Theorem kzg_quotient_constant:
  Field (r:'a ring) /\ c IN r.carrier /\ z IN r.carrier ==>
  kzg_quotient r (poly_cmult r c (poly_one r)) z = poly_zero r
Proof
  strip_tac >>
  `Ring r /\ r.prod.id <> r.sum.id`
    by metis_tac[field_is_ring, field_one_ne_zero] >>
  `pmonic (poly_factor r z)` by simp[poly_factor_pmonic] >>
  asm_simp_tac std_ss
    [kzg_quotient_def, poly_eval_cmult, poly_eval_one, poly_one_poly,
     ring_mult_rone, poly_sub_eq, poly_cmult_poly, poly_zero_div_mod]
QED

Theorem kzg_quotient_zero:
  Field (r:'a ring) /\ z IN r.carrier ==>
  kzg_quotient r (poly_zero r) z = poly_zero r
Proof
  strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  mp_tac (Q.INST [`c` |-> `r.sum.id`] kzg_quotient_constant) >>
  asm_simp_tac std_ss
    [ring_zero_element, poly_cmult_lzero, poly_one_poly]
QED

(* s1 and s2 denote scalar multiples of the selected generators; st denotes
   scalar powers of their target pairing.  Their homomorphism laws include
   zero and additive inverses.  The last conjunct is cyclic bilinearity in
   the mathematical scalar field.  The argument order is G2 first. *)
Definition kzg_scalar_pairing_def:
  kzg_scalar_pairing (r:'a ring) (g1:'b group) (g2:'c group)
    (gt:'d group) s1 s2 st pairing <=>
  Field r /\ Group g1 /\ Group g2 /\ Group gt /\
  GroupHomo s1 r.sum g1 /\ GroupHomo s2 r.sum g2 /\
  GroupHomo st r.sum gt /\
  (!a b. a IN r.carrier /\ b IN r.carrier ==>
    pairing (s2 b) (s1 a) = st (r.prod.op a b))
End

Theorem kzg_scalar_pairing_zero:
  kzg_scalar_pairing (r:'a ring) (g1:'b group) (g2:'c group)
    (gt:'d group) s1 s2 st pairing ==>
  s1 r.sum.id = g1.id /\ s2 r.sum.id = g2.id /\
  st r.sum.id = gt.id /\
  (!a. a IN r.carrier ==>
    pairing (s2 r.sum.id) (s1 a) = gt.id /\
    pairing (s2 a) (s1 r.sum.id) = gt.id)
Proof
  strip_tac >> fs[kzg_scalar_pairing_def] >>
  `Ring r` by metis_tac[field_is_ring] >>
  `Group r.sum` by simp[ring_add_group] >>
  `s1 r.sum.id = g1.id /\ s2 r.sum.id = g2.id /\
   st r.sum.id = gt.id` by metis_tac[group_homo_id] >>
  asm_simp_tac std_ss[] >> rpt strip_tac >>
  `r.sum.id IN r.carrier` by simp[] >>
  metis_tac[ring_mult_lzero, ring_mult_rzero]
QED

Theorem kzg_homo_sub[local]:
  Ring (r:'a ring) /\ Group g /\ GroupHomo s r.sum g /\
  a IN r.carrier /\ b IN r.carrier ==>
  g.op (s a) (g.inv (s b)) = s (r.sum.op a (r.sum.inv b))
Proof
  strip_tac >>
  `Group r.sum /\ r.sum.carrier = r.carrier` by simp[ring_add_group] >>
  `s (r.sum.inv b) = g.inv (s b)` by metis_tac[group_homo_inv] >>
  metis_tac[GroupHomo_def, ring_neg_element]
QED

Theorem kzg_homo_inv[local]:
  Ring (r:'a ring) /\ Group g /\ GroupHomo s r.sum g /\
  a IN r.carrier ==> g.inv (s a) = s (r.sum.inv a)
Proof
  metis_tac[ring_add_group, group_homo_inv]
QED

Theorem kzg_scalar_numeral:
  Ring (r:'a ring) /\ Group g /\ GroupHomo s r.sum g ==>
  s (r.sum.exp r.prod.id n) = g.exp (s r.prod.id) n
Proof
  metis_tac[ring_add_group, ring_one_element, group_homo_exp]
QED

Theorem kzg_scalar_cancellation:
  kzg_scalar_pairing (r:'a ring) (g1:'b group) (g2:'c group)
    (gt:'d group) s1 s2 st pairing /\
  a IN r.carrier /\ y IN r.carrier /\ b IN r.carrier /\
  tau IN r.carrier /\ z IN r.carrier /\
  r.sum.op a (r.sum.inv y) =
    r.prod.op b (r.sum.op tau (r.sum.inv z)) ==>
  gt.op
    (pairing (g2.inv (s2 r.prod.id))
      (g1.op (s1 a) (g1.inv (s1 y))))
    (pairing (g2.op (s2 tau) (g2.inv (s2 z))) (s1 b)) = gt.id
Proof
  strip_tac >> fs[kzg_scalar_pairing_def] >>
  `Ring r` by metis_tac[field_is_ring] >>
  `r.prod.id IN r.carrier /\ r.sum.inv r.prod.id IN r.carrier /\
   r.sum.op a (r.sum.inv y) IN r.carrier /\
   r.sum.op tau (r.sum.inv z) IN r.carrier`
    by simp[ring_add_element, ring_neg_element] >>
  sg `g2.inv (s2 r.prod.id) = s2 (r.sum.inv r.prod.id)`
  >- (irule kzg_homo_inv >> simp[]) >>
  sg `g1.op (s1 a) (g1.inv (s1 y)) = s1 (r.sum.op a (r.sum.inv y))`
  >- (irule kzg_homo_sub >> simp[]) >>
  sg `g2.op (s2 tau) (g2.inv (s2 z)) =
      s2 (r.sum.op tau (r.sum.inv z))`
  >- (irule kzg_homo_sub >> simp[]) >>
  asm_rewrite_tac[] >> asm_simp_tac std_ss[] >>
  `r.prod.op b (r.sum.op tau (r.sum.inv z)) IN r.carrier`
    by simp[ring_mult_element] >>
  asm_simp_tac std_ss[ring_mult_rneg, ring_mult_rone] >>
  `st (r.sum.inv (r.prod.op b (r.sum.op tau (r.sum.inv z)))) =
     gt.inv (st (r.prod.op b (r.sum.op tau (r.sum.inv z))))`
    by metis_tac[kzg_homo_inv] >>
  `st (r.prod.op b (r.sum.op tau (r.sum.inv z))) IN gt.carrier`
    by metis_tac[group_homo_element, ring_carriers] >>
  asm_simp_tac std_ss[group_linv]
QED

Theorem kzg_honest_polynomial_equation:
  kzg_scalar_pairing (r:'a ring) (g1:'b group) (g2:'c group)
    (gt:'d group) s1 s2 st pairing /\
  Poly r f /\ z IN r.carrier /\ tau IN r.carrier ==>
  gt.op
    (pairing (g2.inv (s2 r.prod.id))
      (g1.op (s1 (poly_eval r f tau))
        (g1.inv (s1 (poly_eval r f z)))))
    (pairing (g2.op (s2 tau) (g2.inv (s2 z)))
      (s1 (poly_eval r (kzg_quotient r f z) tau))) = gt.id
Proof
  strip_tac >> `Field r` by fs[kzg_scalar_pairing_def] >>
  `Ring r` by metis_tac[field_is_ring] >>
  `Poly r (kzg_quotient r f z)` by metis_tac[kzg_quotient_identity] >>
  irule kzg_scalar_cancellation >>
  asm_simp_tac std_ss[poly_eval_element, kzg_quotient_evaluation] >>
  qexists_tac `st` >> asm_rewrite_tac[]
QED

(* The public inputs use natural scalars.  ##n = r.sum.exp #1 n is the
   canonical map into the scalar field.  The hypotheses state exactly which
   evaluation, setup and honest commitment/witness these public values encode.
   There is no nonzero restriction on f, its evaluations, q, z or tau-z. *)
Theorem kzg_honest_construction:
  kzg_scalar_pairing (r:'a ring) (g1:'b group) (g2:'c group)
    (gt:'d group) s1 s2 st pairing /\
  Poly r f /\ z IN r.carrier /\ tau IN r.carrier /\
  generator1 = s1 r.prod.id /\ generator2 = s2 r.prod.id /\
  setup = s2 tau /\ commitment = s1 (poly_eval r f tau) /\
  witness = s1 (poly_eval r (kzg_quotient r f z) tau) /\
  z = r.sum.exp r.prod.id zn /\
  poly_eval r f z = r.sum.exp r.prod.id yn ==>
  gt.op
    (pairing (g2.inv generator2)
      (g1.op commitment (g1.inv (g1.exp generator1 yn))))
    (pairing (g2.op setup (g2.inv (g2.exp generator2 zn))) witness) =
  gt.id
Proof
  strip_tac >>
  `Field r /\ Group g1 /\ Group g2 /\
   GroupHomo s1 r.sum g1 /\ GroupHomo s2 r.sum g2`
    by fs[kzg_scalar_pairing_def] >>
  `Ring r` by metis_tac[field_is_ring] >>
  `g1.exp generator1 yn = s1 (poly_eval r f z)`
    by metis_tac[kzg_scalar_numeral] >>
  `g2.exp generator2 zn = s2 z` by metis_tac[kzg_scalar_numeral] >>
  metis_tac[kzg_honest_polynomial_equation]
QED
