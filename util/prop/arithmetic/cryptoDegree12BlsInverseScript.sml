(* BLS12-381 degree-12 inversion via polynomial Euclidean invariants.
   bls_inverse_loop_invariant tracks the inverse computation.
   bls12381_poly12_inv_rep identifies executable inversion with the quotient
   field inverse for a represented nonzero element;
   bls12381_poly12_div_rep refines division of represented tuples when the
   denominator is nonzero. No field-inverse claim is made for zero. *)

Theory cryptoDegree12BlsInverse
Ancestors
  cryptoDegree12Field cryptoDegree12Arithmetic cryptoDegree12Division cryptoField
  cryptoDegree12Multiplication
  bls12381 bls12381FieldCorrectness pairingDegree12Fields
  bls12381Degree12Certificate
  namedPrimes namedPrimeFields
  polynomial polyWeak polyRing polyMonic polyDivision polyModuloRing
  polyGCD polyIrreducible polyDivides polyFieldDivision
  fieldInstances field ring list arithmetic

Theorem bls_inverse_base_ring[local]:
  Ring (GF bls12381_p)
Proof
  simp[GF_ring, bls12381_p_def]
QED

Theorem bls_inverse_fsub[local]:
  x < bls12381_p /\ y < bls12381_p ==>
  bls12381$fsub x y =
    (GF bls12381_p).sum.op x ((GF bls12381_p).sum.inv y) /\
  bls12381$fsub x y < bls12381_p
Proof
  metis_tac[bls12381_fsub_field, bls12381_fsub_closed,
            bls12381_moduli, namedPrimeFieldsTheory.bls12381_base_field_def]
QED

Theorem bls_inverse_list_sub_same:
  !xs ys. LENGTH xs = LENGTH ys /\
    EVERY (\c. c < bls12381_p) xs /\
    EVERY (\c. c < bls12381_p) ys ==>
  EVERY (\c. c < bls12381_p) (bls12381$poly_sub_same xs ys) /\
  bls12381$poly_sub_same xs ys =
    weak_add (GF bls12381_p) xs (weak_neg (GF bls12381_p) ys)
Proof
  Induct >> Cases_on `ys` >>
  simp[bls12381Theory.poly_sub_same_def, weak_add_def, weak_neg_def,
       bls_inverse_fsub] >>
  rpt strip_tac >> metis_tac[bls_inverse_fsub]
QED

Theorem bls_inverse_every_replicate[local]:
  !n. EVERY P (REPLICATE n x) <=> n = 0 \/ P x
Proof
  Induct >> simp[]
QED

Theorem bls_inverse_list_sub:
  !xs ys.
    EVERY (\c. c < bls12381_p) xs /\
    EVERY (\c. c < bls12381_p) ys ==>
  EVERY (\c. c < bls12381_p) (bls12381$poly_sub xs ys) /\
  poly_chop (GF bls12381_p) (bls12381$poly_sub xs ys) =
    poly_sub (GF bls12381_p) (poly_chop (GF bls12381_p) xs)
      (poly_chop (GF bls12381_p) ys)
Proof
  ho_match_mp_tac bls12381Theory.poly_sub_ind >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  ONCE_REWRITE_TAC[bls12381Theory.poly_sub_def] >>
  simp_tac std_ss[LET_THM] >> rpt IF_CASES_TAC
  >- (`0 < bls12381_p` by simp[bls12381_p_def] >>
      fs[EVERY_APPEND, bls_inverse_every_replicate, fp12_chop_padding])
  >- (`0 < bls12381_p` by simp[bls12381_p_def] >>
      fs[EVERY_APPEND, bls_inverse_every_replicate, fp12_chop_padding]) >>
  `LENGTH xs = LENGTH ys` by decide_tac >>
  asm_simp_tac bool_ss[bls_inverse_list_sub_same, fp12_chop_sub,
                       bls_inverse_base_ring]
QED

Theorem bls_inverse_loop_measure:
  bls12381$poly_normalize_asc low <> [] ==>
  LENGTH (bls12381$poly_normalize_asc
    (bls12381$poly_mod_via_desc high low)) <
  LENGTH (bls12381$poly_normalize_asc low)
Proof
  strip_tac >>
  irule LESS_EQ_LESS_TRANS >>
  qexists_tac `LENGTH (bls12381$poly_mod_via_desc high low)` >>
  metis_tac[bls12381Theory.poly_normalize_asc_length_le,
            bls12381Theory.poly_mod_via_desc_length]
QED

Theorem bls_inverse_chop_zero_cons[local]:
  poly_chop (GF p) (0::xs) =
    poly_shift (GF p) (poly_chop (GF p) xs) 1
Proof
  Cases_on `xs`
  >- simp[poly_shift_def, poly_chop_def, zero_poly_def, GF_eval] >>
  metis_tac[poly_chop_shift, poly_shift_1_cons, GF_zero]
QED

Theorem bls_inverse_list_scale:
  EVERY (\c. c < bls12381_p) xs /\ s < bls12381_p ==>
  EVERY (\c. c < bls12381_p) (bls12381$poly_scale s xs) /\
  poly_chop (GF bls12381_p) (bls12381$poly_scale s xs) =
    poly_cmult (GF bls12381_p) s (poly_chop (GF bls12381_p) xs)
Proof
  strip_tac >>
  `Weak (GF bls12381_p) xs /\ s IN (GF bls12381_p).carrier` by
    fs[weak_def_alt, GF_element] >>
  `Weak (GF bls12381_p) (weak_cmult (GF bls12381_p) s xs)` by
    metis_tac[weak_cmult_weak, bls_inverse_base_ring] >>
  rewrite_tac[fp12_bls_list_scale] >>
  conj_tac
  >- fs[weak_def_alt, GF_element] >>
  rewrite_tac[poly_cmult_def] >>
  metis_tac[poly_chop_cmult, bls_inverse_base_ring]
QED

Theorem bls_inverse_list_mul:
  !xs ys.
    EVERY (\c. c < bls12381_p) xs /\
    EVERY (\c. c < bls12381_p) ys ==>
  EVERY (\c. c < bls12381_p) (bls12381$poly_mul_simple xs ys) /\
  poly_chop (GF bls12381_p) (bls12381$poly_mul_simple xs ys) =
    poly_mult (GF bls12381_p) (poly_chop (GF bls12381_p) xs)
      (poly_chop (GF bls12381_p) ys)
Proof
  Induct >> Cases_on `ys` >>
  simp_tac std_ss
    [bls12381Theory.poly_mul_simple_def, EVERY_DEF,
     poly_chop_of_zero, poly_mult_of_zero] >>
  rpt strip_tac >>
  qpat_x_assum `!ys. _` (qspec_then `h::t` mp_tac) >>
  asm_simp_tac std_ss [EVERY_DEF] >> strip_tac >>
  mp_tac (Q.INST [`xs` |-> `h::t`, `s` |-> `h'`]
    bls_inverse_list_scale) >>
  asm_simp_tac std_ss [EVERY_DEF] >> strip_tac >>
  `0 < bls12381_p` by simp[bls12381_p_def] >>
  `EVERY (\c. c < bls12381_p)
     (0::bls12381$poly_mul_simple xs (h::t))` by simp[] >| [
    metis_tac[fp12_bls_list_add],
    `Weak (GF bls12381_p) (h'::xs) /\
     Weak (GF bls12381_p) (h::t) /\
     Weak (GF bls12381_p) xs` by simp[weak_def_alt, GF_element] >>
    asm_simp_tac std_ss
      [fp12_bls_list_add, bls_inverse_chop_zero_cons,
       bls_inverse_list_scale] >>
    asm_simp_tac bool_ss
      [GSYM poly_mult_weak, bls_inverse_base_ring, poly_mult_cons,
       GSYM poly_cmult_weak, GF_element]
  ]
QED

Theorem bls_inverse_extract:
  1 < p /\ EVERY (\c. c < p) xs /\
  poly_deg (GF p) (poly_chop (GF p) xs) < 12 ==>
  fp12_rep p (bls12381$list_to_poly12 xs) (poly_chop (GF p) xs)
Proof
  rpt strip_tac >>
  `Weak (GF p) xs` by fs[weak_def_alt, GF_element] >>
  `Poly (GF p) (poly_chop (GF p) xs)` by
    metis_tac[poly_chop_weak_poly] >>
  `!k. k < 12 ==>
     bls12381$safe_el k xs =
     bls12381$safe_el k (fp12_coeffs (bls12381$list_to_poly12 xs))` by
    metis_tac[fp12_decode_coeff_iff] >>
  asm_simp_tac std_ss [fp12_rep_coeff_iff] >>
  metis_tac[poly_coeff_chop, fp12_safe_el_coeff]
QED

Theorem bls_inverse_initial_coprime:
  !(r:'a ring) z a.
    Field r /\ IPoly r z /\ Poly r a /\ a <> [] /\
    poly_deg r a < poly_deg r z ==>
    pcoprime z a /\ pcoprime a z
Proof
  rpt strip_tac >>
  `Poly r z` by metis_tac[poly_irreducible_poly] >>
  `~(poly_divides r z a)` by
    (strip_tac >>
     `poly_deg r z <= poly_deg r a` by
       metis_tac[poly_field_divides_deg_le, poly_zero] >>
     decide_tac) >>
  metis_tac[poly_irreducible_gcd, poly_coprime_sym]
QED

Theorem bls_inverse_remainder_sub:
  !(r:'a ring) high low.
    Field r /\ Poly r high /\ Poly r low /\ low <> [] ==>
    poly_sub r high (poly_mult r (poly_div r high low) low) =
      poly_mod r high low
Proof
  rpt strip_tac >>
  `Poly r (poly_div r high low) /\
   Poly r (poly_mod r high low) /\
   high = poly_add r (poly_mult r (poly_div r high low) low)
                     (poly_mod r high low)` by
    metis_tac[poly_field_div_mod_all_def, poly_zero] >>
  metis_tac[poly_sub_eq_add, poly_mult_poly, field_is_ring]
QED

Theorem bls_inverse_coprime_update:
  !(r:'a ring) high low q.
    Field r /\ Poly r high /\ Poly r low /\ Poly r q ==>
    (pcoprime low high <=> pcoprime (poly_sub r high (poly_mult r low q)) low)
Proof
  rpt strip_tac >>
  `Ring r /\ Poly r (poly_mult r low q) /\
   Poly r (poly_sub r high (poly_mult r low q))` by
    metis_tac[field_is_ring, poly_mult_poly, poly_sub_poly] >>
  `poly_mult r low q = poly_mult r q low` by metis_tac[poly_mult_comm] >>
  `pgcd low high ~~ pgcd low (poly_sub r high (poly_mult r low q))` by
    metis_tac[poly_gcd_reduction] >>
  `mpgcd low high = mpgcd low (poly_sub r high (poly_mult r low q))` by
    metis_tac[poly_gcd_unit_eq_monic_gcd_eq] >>
  metis_tac[poly_monic_gcd_one_coprime, poly_coprime_sym]
QED

Theorem bls_inverse_remainder_coprime:
  !(r:'a ring) high low.
    Field r /\ Poly r high /\ Poly r low /\ low <> [] ==>
    (pcoprime low high <=> pcoprime (poly_mod r high low) low)
Proof
  rpt strip_tac >>
  `Poly r (poly_div r high low)` by
    metis_tac[poly_field_div_mod_all_def, poly_zero] >>
  metis_tac[bls_inverse_coprime_update, bls_inverse_remainder_sub,
            poly_mult_comm, field_is_ring]
QED

Theorem bls_inverse_zero_exclusion:
  !(r:'a ring) high.
    Field r /\ Poly r high /\ 0 < poly_deg r high ==>
    ~pcoprime [] high
Proof
  rpt strip_tac >>
  `poly_gcd r [] high = high` by
    metis_tac[poly_gcd_zero, poly_zero] >>
  `poly_deg r high = 0` by metis_tac[poly_field_unit_deg] >>
  decide_tac
QED

Theorem bls_inverse_modular_update:
  !(r:'a ring) a lm hm q low high z.
    Ring r /\ poly a /\ poly lm /\ poly hm /\ poly q /\
    poly low /\ poly high /\ ulead z /\
    (a * lm) % z = low % z /\
    (a * hm) % z = high % z ==>
    (a * (hm - lm * q)) % z = (high - q * low) % z
Proof
  rpt strip_tac >>
  `poly (a * lm) /\ poly (a * hm) /\ poly (lm * q) /\ poly (low * q)` by
    metis_tac[poly_mult_poly] >>
  `((a * lm) * q) % z = (low * q) % z` by
    metis_tac[poly_mod_mult] >>
  `a * (hm - lm * q) = a * hm - (a * lm) * q` by
    metis_tac[poly_mult_rsub, poly_mult_assoc] >>
  `poly ((a * lm) * q)` by metis_tac[poly_mult_poly] >>
  `q * low = low * q` by metis_tac[poly_mult_comm] >>
  metis_tac[poly_mod_sub]
QED

Theorem bls_inverse_degree_step:
  !(r:'a ring) lm hm q low high n.
    Ring r /\ poly lm /\ poly hm /\ poly q /\
    deg low <= deg high /\
    deg q <= deg high - deg low /\
    deg lm + deg high <= n /\
    deg hm + deg low <= n ==>
    deg (hm - lm * q) + deg low <= n
Proof
  rpt strip_tac >>
  `poly (lm * q)` by metis_tac[poly_mult_poly] >>
  `deg (lm * q) <= deg lm + deg q` by metis_tac[poly_deg_mult] >>
  `deg (hm - lm * q) <= MAX (deg hm) (deg (lm * q))` by
    metis_tac[poly_deg_sub] >>
  fs[MAX_DEF] >> decide_tac
QED

(* Scale a modular product to one, then identify the quotient-field inverse.
   The executable scaling and tuple/list extraction stay with each curve. *)
Theorem bls_inverse_modular_scale:
  !(r:'a ring) z (s:'a list ring) a b k c.
    Field r /\ ulead z /\ 0 < deg z /\ s = PolyModRing r z /\ Field s /\
    poly a /\ poly b /\ k IN R /\ c IN R /\ r.prod.op k c = r.prod.id /\
    a IN s.carrier /\ a <> s.sum.id /\ poly_cmult r k b IN s.carrier /\
    poly_mod r (poly_mult r a b) z = [c] ==>
    poly_cmult r k b = (Invertibles s.prod).inv a
Proof
  rpt strip_tac >>
  `Ring r /\ r.prod.id <> r.sum.id` by
    metis_tac[field_is_ring, field_one_ne_zero] >>
  `poly_one r = [r.prod.id] /\ Poly r [r.prod.id] /\
   poly_chop r [r.prod.id] = [r.prod.id]` by
    metis_tac[poly_one_alt, poly_one_poly, poly_chop_poly] >>
  `poly_cmult r k [c] = [r.prod.id]` by metis_tac[poly_cmult_const] >>
  `Poly r (poly_mult r a b)` by metis_tac[poly_mult_poly] >>
  `poly_mult r a (poly_cmult r k b) = poly_cmult r k (poly_mult r a b)` by
    metis_tac[poly_mult_cmult, poly_cmult_mult] >>
  `poly_mod r (poly_cmult r k (poly_mult r a b)) z =
   poly_mod r (poly_cmult r k (poly_mod r (poly_mult r a b) z)) z` by
    metis_tac[poly_mod_cmult] >>
  `poly_mod r [r.prod.id] z = [r.prod.id]` by
    metis_tac[poly_mod_less, poly_deg_one] >>
  `poly_mod r (poly_mult r a (poly_cmult r k b)) z = [r.prod.id]` by
    metis_tac[] >>
  `s.prod.id = [r.prod.id]` by simp[poly_mod_ring_ids] >>
  `s.prod.op a (poly_cmult r k b) =
   poly_mod r (poly_mult r a (poly_cmult r k b)) z` by
    metis_tac[poly_mod_ring_mult] >>
  irule ring_unit_rinv_unique >>
  asm_simp_tac std_ss
    [GSYM field_nonzero_unit, field_nonzero_eq, field_is_ring]
QED

Overload br[local] = ``GF bls12381_p``
Overload cp[local] = ``poly_chop (GF bls12381_p)``
Overload bz[local] = ``bls12381_fp12_poly``

Theorem bls_inverse_field[local]:
  Field br
Proof
  simp[GF_field, bls12381_p_prime]
QED

Theorem bls_inverse_modulus[local]:
  IPoly br bz /\ Poly br bz /\ poly_monic br bz /\
  poly_deg br bz = 12 /\ Unit br (poly_lead br bz) /\ bz <> []
Proof
  metis_tac[bls12381_fp12_irreducible, bls12381_fp12_poly_monic,
            bls12381_fp12_poly_degree, poly_irreducible_poly,
            poly_monic_ulead, bls_inverse_base_ring, poly_deg_zero,
            poly_zero, DECIDE ``~((12:num) = 0)``]
QED

Theorem bls_inverse_chop_poly:
  EVERY (\c. c < bls12381_p) xs ==> Poly br (cp xs)
Proof
  strip_tac >> irule poly_chop_weak_poly >> fs[weak_def_alt, GF_element]
QED

(* Congruences follow the executable Bezout coefficients.  The degree bounds
   justify the implementation's final extraction of the first twelve limbs. *)
Definition bls_inverse_state_def:
  bls_inverse_state (a:num list) lm hm low high <=>
  EVERY (\c. c < bls12381_p) lm /\
  EVERY (\c. c < bls12381_p) hm /\
  EVERY (\c. c < bls12381_p) low /\
  EVERY (\c. c < bls12381_p) high /\
  Poly br a /\
  poly_gcd br (cp low) (cp high)
    IN (Invertibles (PolyRing br).prod).carrier /\
  0 < poly_deg br (cp high) /\
  poly_deg br (cp low) < poly_deg br (cp high) /\
  poly_deg br (cp lm) + poly_deg br (cp high) <= 12 /\
  poly_deg br (cp hm) + poly_deg br (cp low) <= 12 /\
  poly_mod br (poly_mult br a (cp lm)) bz = poly_mod br (cp low) bz /\
  poly_mod br (poly_mult br a (cp hm)) bz = poly_mod br (cp high) bz
End

Theorem bls_inverse_state_nonzero:
  bls_inverse_state a lm hm low high ==> cp low <> []
Proof
  strip_tac >>
  `Poly br (cp high)` by
    (irule bls_inverse_chop_poly >> fs[bls_inverse_state_def]) >>
  metis_tac[bls_inverse_state_def, bls_inverse_field,
            bls_inverse_zero_exclusion]
QED

Theorem bls_inverse_list_get_coeff:
  !xs k. bls12381$list_get xs k = poly_coeff (GF p) xs k
Proof
  Induct >> Cases_on `k` >>
  simp[bls12381Theory.list_get_def, poly_coeff_SUC,
       poly_coeff_0_cons, GF_eval]
QED

Theorem bls_inverse_one[local]:
  (PolyRing br).prod.id = [1]
Proof
  simp[poly_one, GF_eval]
QED

Theorem bls_inverse_initial_lists[local]:
  cp (1::REPLICATE 12 0) = [1] /\ cp (REPLICATE 13 0) = []
Proof
  mp_tac (Q.INST
    [`p` |-> `bls12381_p`, `xs` |-> `[1]`, `n` |-> `12`]
    fp12_chop_padding) >>
  mp_tac (Q.INST
    [`p` |-> `bls12381_p`, `xs` |-> `[]`, `n` |-> `13`]
    fp12_chop_padding) >>
  simp[poly_chop_def, zero_poly_def, GF_eval]
QED

Theorem bls_inverse_terminal:
  bls_inverse_state a lm hm low high /\ cp low = [c] ==>
  EVERY (\x. x < bls12381_p) lm /\
  EVERY (\x. x < bls12381_p) low /\
  c < bls12381_p /\ c <> 0 /\ poly_deg br (cp lm) < 12 /\
  poly_mod br (poly_mult br a (cp lm)) bz = [c] /\
  bls12381$list_get low 0 = c
Proof
  strip_tac >>
  `Poly br (cp low)` by
    (irule bls_inverse_chop_poly >> fs[bls_inverse_state_def]) >>
  `c IN br.carrier /\ c <> br.sum.id` by
    metis_tac[poly_nonzero_element_poly] >>
  `poly_deg br (cp lm) < 12` by
    (fs[bls_inverse_state_def] >> decide_tac) >>
  `poly_mod br (cp low) bz = [c]` by
    (PURE_ONCE_REWRITE_TAC[ASSUME ``cp low = [c]``] >>
     irule poly_mod_less >>
     fs[bls_inverse_modulus, bls_inverse_base_ring, poly_deg_def]) >>
  `bls12381$list_get low 0 = c` by
    (rewrite_tac
       [Q.INST [`p` |-> `bls12381_p`] bls_inverse_list_get_coeff] >>
     `Weak br low` by
       fs[bls_inverse_state_def, weak_def_alt, GF_element] >>
     `poly_coeff br (cp low) 0 = c` by simp[poly_coeff_0_cons] >>
     metis_tac[poly_coeff_chop]) >>
  fs[bls_inverse_state_def, GF_element, GF_zero]
QED

Theorem bls_inverse_step:
  bls_inverse_state a lm hm low high /\ 0 < poly_deg br (cp low) ==>
  bls_inverse_state a
    (bls12381$poly_sub hm
      (bls12381$poly_mul_simple lm (bls12381$poly_div_via_desc high low)))
    lm (bls12381$poly_mod_via_desc high low) low
Proof
  strip_tac >>
  `cp low <> []` by metis_tac[bls_inverse_state_nonzero] >>
  qpat_x_assum `bls_inverse_state _ _ _ _ _`
    (mp_tac o REWRITE_RULE[bls_inverse_state_def]) >>
  strip_tac >>
  mp_tac (Q.INST [`xs` |-> `high:num list`, `ys` |-> `low:num list`]
    fp12_bls_div_mod_via_desc) >>
  asm_simp_tac std_ss [] >> strip_tac >>
  mp_tac (Q.INST [`xs` |-> `high:num list`, `ys` |-> `low:num list`]
    fp12_bls_div_mod_via_desc_equation) >>
  asm_simp_tac std_ss [] >> strip_tac >>
  mp_tac (Q.INST [`xs` |-> `high:num list`, `ys` |-> `low:num list`]
    fp12_bls_div_via_desc_degree) >>
  asm_simp_tac std_ss [] >> strip_tac >>
  qabbrev_tac `q = bls12381$poly_div_via_desc high low` >>
  qabbrev_tac `rr = bls12381$poly_mod_via_desc high low` >>
  mp_tac (Q.SPECL [`lm:num list`, `q:num list`] bls_inverse_list_mul) >>
  asm_simp_tac std_ss [] >> strip_tac >>
  mp_tac (Q.SPECL
    [`hm:num list`, `bls12381$poly_mul_simple lm q`] bls_inverse_list_sub) >>
  asm_simp_tac std_ss [] >> strip_tac >>
  qabbrev_tac `nm = bls12381$poly_sub hm (bls12381$poly_mul_simple lm q)` >>
  `Poly br (cp lm) /\ Poly br (cp hm) /\ Poly br (cp low) /\
   Poly br (cp high) /\ Poly br (cp q) /\ Poly br (cp rr) /\
   Poly br (cp nm)` by metis_tac[bls_inverse_chop_poly] >>
  `cp rr = poly_sub br (cp high) (poly_mult br (cp q) (cp low))` by
    metis_tac[bls_inverse_remainder_sub, bls_inverse_field] >>
  `poly_deg br (cp low) <= poly_deg br (cp high)` by decide_tac >>
  `poly_deg br (cp nm) + poly_deg br (cp low) <= 12` by
    (mp_tac (ISPECL
       [``br``, ``cp lm``, ``cp hm``, ``cp q``, ``cp low``,
        ``cp high``, ``12:num``] bls_inverse_degree_step) >>
     asm_simp_tac std_ss [bls_inverse_base_ring]) >>
  asm_simp_tac std_ss [bls_inverse_state_def] >>
  rpt conj_tac >| [
    mp_tac (ISPECL [``br``, ``cp high``, ``cp low``]
      bls_inverse_remainder_coprime) >>
    asm_simp_tac std_ss
      [bls_inverse_field, bls_inverse_remainder_sub],
    asm_simp_tac std_ss
      [bls_inverse_remainder_sub, bls_inverse_field],
    asm_simp_tac std_ss
      [bls_inverse_remainder_sub, bls_inverse_field] >>
    decide_tac,
    mp_tac (ISPECL
      [``br``, ``a:num list``, ``cp lm``, ``cp hm``, ``cp q``,
       ``cp low``, ``cp high``, ``bz``] bls_inverse_modular_update) >>
    asm_simp_tac std_ss
      [bls_inverse_base_ring, bls_inverse_modulus,
       bls_inverse_field, bls_inverse_remainder_sub]
  ]
QED

Theorem bls_inverse_initial:
  Poly br a /\ EVERY (\c. c < bls12381_p) low /\
  cp low = a /\ a <> [] /\ poly_deg br a < 12 ==>
  bls_inverse_state a (1::REPLICATE 12 0) (REPLICATE 13 0) low bz
Proof
  strip_tac >>
  `1 < bls12381_p /\ 0 < bls12381_p` by simp[bls12381_p_def] >>
  `Weak br bz` by metis_tac[poly_is_weak, bls_inverse_modulus] >>
  `EVERY (\c. c < bls12381_p) bz` by fs[weak_def_alt, GF_element] >>
  `cp bz = bz` by metis_tac[poly_chop_poly, bls_inverse_modulus] >>
  `poly_gcd br a bz IN (Invertibles (PolyRing br).prod).carrier` by
    metis_tac[bls_inverse_initial_coprime, bls_inverse_modulus,
              bls_inverse_field] >>
  `poly_mult br a [1] = a` by
    metis_tac[poly_mult_rone, bls_inverse_base_ring, bls_inverse_one] >>
  `poly_mod br bz bz = []` by
    metis_tac[poly_div_mod_id, bls_inverse_modulus,
              bls_inverse_base_ring, poly_zero] >>
  `poly_mod br [] bz = []` by
    metis_tac[poly_zero_mod, bls_inverse_modulus,
              bls_inverse_base_ring, poly_zero] >>
  `poly_deg br [1] = 0 /\ poly_deg br [] = 0` by simp[poly_deg_def] >>
  asm_simp_tac std_ss
    [bls_inverse_state_def, bls_inverse_initial_lists, EVERY_DEF,
     bls_inverse_every_replicate, bls_inverse_modulus, poly_mult_of_zero] >>
  decide_tac
QED

Definition bls_inverse_result_def:
  bls_inverse_result (a:num list) (out,l) <=>
  EVERY (\c. c < bls12381_p) out /\
  0 < bls12381$list_get l 0 /\
  bls12381$list_get l 0 < bls12381_p /\
  poly_deg br (cp out) < 12 /\
  poly_mod br (poly_mult br a (cp out)) bz = [bls12381$list_get l 0]
End

Theorem bls_inverse_loop_invariant:
  !lm hm low high.
    bls_inverse_state a lm hm low high ==>
    bls_inverse_result a (bls12381$poly_inv_loop lm hm low high)
Proof
  ho_match_mp_tac bls12381Theory.poly_inv_loop_ind >>
  (* Retain the recursive invariant itself, independently of assumption
     order and of the generated names in the induction theorem. *)
  rpt gen_tac >> disch_then (fn loop_ih => strip_tac >>
  Cases_on `bls12381$poly_normalize_asc low`
  >- metis_tac[bls_inverse_state_nonzero,
       Q.INST [`p` |-> `bls12381_p`] fp12_bls_normalize_asc] >>
  rename1 `bls12381$poly_normalize_asc low = c::tail` >>
  Cases_on `tail`
  >- (
    (* A singleton normalized remainder is the terminal Euclidean state. *)
    `cp low = [c]` by
      metis_tac[Q.INST [`p` |-> `bls12381_p`] fp12_bls_normalize_asc] >>
    mp_tac (Q.INST
      [`a` |-> `a`, `lm` |-> `lm`, `hm` |-> `hm`, `low` |-> `low`,
       `high` |-> `high`, `c` |-> `c`] bls_inverse_terminal) >>
    asm_simp_tac std_ss [] >> strip_tac >>
    ONCE_REWRITE_TAC[bls12381Theory.poly_inv_loop_def] >>
    asm_simp_tac std_ss [list_case_def, bls_inverse_result_def] >>
    decide_tac) >>
  rename1 `bls12381$poly_normalize_asc low = c::d::rest` >>
  `cp low = c::d::rest` by
    metis_tac[Q.INST [`p` |-> `bls12381_p`] fp12_bls_normalize_asc] >>
  `0 < poly_deg br (cp low)` by simp[poly_deg_def] >>
  (* For a longer remainder, establish the next state before applying IH. *)
  `bls_inverse_state a
     (bls12381$poly_sub hm
       (bls12381$poly_mul_simple lm (bls12381$poly_div_via_desc high low)))
     lm (bls12381$poly_mod_via_desc high low) low` by
    (irule bls_inverse_step >> simp[]) >>
  ONCE_REWRITE_TAC[bls12381Theory.poly_inv_loop_def] >>
  asm_simp_tac std_ss [list_case_def, LET_THM] >>
  mp_tac (Q.SPECL
      [`c`, `d::rest`, `d`, `rest`,
       `bls12381$poly_div_via_desc high low`,
       `bls12381$poly_sub hm
         (bls12381$poly_mul_simple lm (bls12381$poly_div_via_desc high low))`,
       `bls12381$poly_mod_via_desc high low`] loop_ih) >>
  asm_simp_tac std_ss [])
QED

Theorem bls_inverse_one_mod[local]:
  poly_mod br [1] bz = [1]
Proof
  irule poly_mod_less >>
  metis_tac[bls_inverse_base_ring, bls_inverse_modulus, poly_one_poly,
            bls_inverse_one, poly_deg_one, DECIDE ``(0:num) < 12``]
QED

Theorem bls_inverse_finish:
  a IN bls12381_fp12.carrier /\ a <> bls12381_fp12.sum.id /\
  EVERY (\x. x < bls12381_p) out /\ poly_deg br (cp out) < 12 /\
  0 < c /\ c < bls12381_p /\
  poly_mod br (poly_mult br a (cp out)) bz = [c] ==>
  fp12_rep bls12381_p
    (bls12381$list_to_poly12
      (bls12381$poly_scale (bls12381$finv c) out))
    ((Invertibles bls12381_fp12.prod).inv a)
Proof
  strip_tac >>
  `1 < bls12381_p /\ 0 < bls12381_p` by simp[bls12381_p_def] >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, FiniteField_def] >>
  `Poly br a` by fs[bls12381_fp12_carrier] >>
  qabbrev_tac `k = bls12381$finv c` >>
  `k < bls12381_p /\ (c*k) MOD bls12381_p = 1` by
    metis_tac[bls12381_finv_product, bls12381_moduli] >>
  `k IN br.carrier /\ c IN br.carrier` by simp[GF_element] >>
  `Poly br (cp out)` by metis_tac[bls_inverse_chop_poly] >>
  mp_tac (Q.INST [`xs` |-> `out:num list`, `s` |-> `k:num`]
    bls_inverse_list_scale) >>
  asm_simp_tac std_ss [] >> strip_tac >>
  `poly_deg br (cp (bls12381$poly_scale k out)) < 12` by
    metis_tac[poly_deg_cmult, bls_inverse_base_ring, LESS_EQ_LESS_TRANS] >>
  `fp12_rep bls12381_p
     (bls12381$list_to_poly12 (bls12381$poly_scale k out))
     (cp (bls12381$poly_scale k out))` by
    (irule bls_inverse_extract >> simp[]) >>
  `cp (bls12381$poly_scale k out) IN bls12381_fp12.carrier` by
    metis_tac[fp12_rep_bls12381_iff] >>
  `br.prod.op k c = 1` by fs[GF_mult, MULT_COMM] >>
  `poly_cmult br k (cp out) = (Invertibles bls12381_fp12.prod).inv a` by
    (match_mp_tac (Q.ISPECL
       [`br`, `bz`, `bls12381_fp12`, `a:num list`, `cp out`, `k:num`, `c:num`]
       bls_inverse_modular_scale) >>
     asm_simp_tac std_ss
       [bls_inverse_field, bls_inverse_modulus, GF_eval,
        GSYM bls12381_fp12_def] >>
     metis_tac[MULT_COMM]) >>
  metis_tac[]
QED

Theorem bls12381_poly12_inv_rep:
  fp12_rep bls12381_p t a /\ a <> bls12381_fp12.sum.id ==>
  fp12_rep bls12381_p (bls12381$poly12_inv t)
    ((Invertibles bls12381_fp12.prod).inv a)
Proof
  strip_tac >>
  `0 < bls12381_p` by simp[bls12381_p_def] >>
  `a IN bls12381_fp12.carrier` by fs[fp12_rep_bls12381_iff] >>
  `Poly br a /\ poly_deg br a < 12` by fs[bls12381_fp12_carrier] >>
  `a <> []` by fs[bls12381_fp12_def, poly_mod_ring_ids] >>
  `EVERY (\c. c < bls12381_p) (fp12_coeffs t) /\
   a = cp (fp12_coeffs t)` by fs[fp12_rep_def, fp12_of_tuple_def] >>
  `EVERY (\c. c < bls12381_p) (bls12381$poly12_to_list t)` by
    simp[fp12_bls_padded_list, EVERY_APPEND, EVERY_DEF] >>
  `cp (bls12381$poly12_to_list t) = a` by
    simp[fp12_bls_padded_list, GSYM SNOC_APPEND, fp12_chop_snoc_zero] >>
  `bls_inverse_state a (1::REPLICATE 12 0) (REPLICATE 13 0)
     (bls12381$poly12_to_list t) bz` by
    (irule bls_inverse_initial >> simp[]) >>
  Cases_on
    `bls12381$poly_inv_loop (1::REPLICATE 12 0) (REPLICATE 13 0)
       (bls12381$poly12_to_list t) bz` >>
  rename1 `bls12381$poly_inv_loop _ _ _ _ = (out,l)` >>
  mp_tac (Q.SPECL
    [`1::REPLICATE 12 0`, `REPLICATE 13 0`,
     `bls12381$poly12_to_list t`, `bz`] bls_inverse_loop_invariant) >>
  asm_simp_tac std_ss [] >> strip_tac >>
  fs[bls_inverse_result_def] >>
  `fp12_rep bls12381_p
     (bls12381$list_to_poly12
       (bls12381$poly_scale (bls12381$finv (bls12381$list_get l 0)) out))
     ((Invertibles bls12381_fp12.prod).inv a)` by
    (irule bls_inverse_finish >> simp[]) >>
  asm_simp_tac std_ss
    [bls12381Theory.poly12_inv_def, LET_THM, fp12_bls12381_modulus] >>
  metis_tac[]
QED

Theorem bls12381_poly12_div_rep:
  fp12_rep bls12381_p t a /\ fp12_rep bls12381_p u b /\
  b <> bls12381_fp12.sum.id ==>
  fp12_rep bls12381_p (bls12381$poly12_div t u)
    (field_div bls12381_fp12 a b)
Proof
  strip_tac >>
  REWRITE_TAC[bls12381Theory.poly12_div_def, field_div_def] >>
  irule fp12_rep_bls12381_mul >>
  metis_tac[bls12381_poly12_inv_rep]
QED
