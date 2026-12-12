(* Additive refinement and polynomial bookkeeping for degree-12 extensions.
   fp12_bn_add, fp12_bls_add, fp12_bn_sub and fp12_bls_sub preserve fp12_rep
   and realize the corresponding quotient-field operations on represented
   canonical tuples. fp13_rounded_div_degree bounds the executable BN254
   13-coefficient quotient degree by the difference of the input degrees. *)

Theory cryptoDegree12Arithmetic
Ancestors
  cryptoDegree12Field cryptoField bn254FieldCorrectness bls12381FieldCorrectness
  pairingDegree12Fields bn254Degree12Certificate bls12381Degree12Certificate
  polynomial polyWeak polyRing polyMonic polyDivision polyModuloRing
  fieldInstances field ring arithmetic list namedPrimes

Theorem fp12_bn_base_ring[local]:
  Ring (GF bn254_p)
Proof
  simp[GF_ring, bn254_p_def]
QED

Theorem fp12_bls_base_ring[local]:
  Ring (GF bls12381_p)
Proof
  simp[GF_ring, bls12381_p_def]
QED

Theorem fp12_chop_add:
  Ring (GF p) /\ EVERY (\c. c < p) xs /\ EVERY (\c. c < p) ys ==>
  poly_add (GF p) (poly_chop (GF p) xs) (poly_chop (GF p) ys) =
  poly_chop (GF p) (weak_add (GF p) xs ys)
Proof
  strip_tac >>
  `Weak (GF p) xs /\ Weak (GF p) ys` by
    fs[weak_def_alt, GF_eval] >>
  REWRITE_TAC[poly_add_def] >> metis_tac[poly_chop_add_chop]
QED

Theorem fp12_quotient_add:
  Ring r /\ poly_monic r z /\ 0 < poly_deg r z /\
  p IN (PolyModRing r z).carrier /\ q IN (PolyModRing r z).carrier ==>
  (PolyModRing r z).sum.op p q = poly_add r p q
Proof
  strip_tac >>
  `Poly r p /\ Poly r q /\ poly_deg r p < poly_deg r z /\
   poly_deg r q < poly_deg r z` by
    (fs[poly_mod_ring_element] >> gvs[]) >>
  `poly_deg r (poly_add r p q) < poly_deg r z` by
    (imp_res_tac poly_deg_add >> fs[MAX_DEF]) >>
  metis_tac[poly_mod_ring_add, poly_mod_less, poly_monic_ulead,
            poly_add_poly]
QED

Theorem fp12_bn_add_polynomial:
  EVERY (\c. c < bn254_p) (fp12_coeffs t) /\
  EVERY (\c. c < bn254_p) (fp12_coeffs u) ==>
  fp12_of_tuple bn254_p (bn254$poly12_add t u) =
    poly_add (GF bn254_p) (fp12_of_tuple bn254_p t)
      (fp12_of_tuple bn254_p u)
Proof
  strip_tac >> REWRITE_TAC[fp12_of_tuple_def] >>
  asm_simp_tac bool_ss[fp12_chop_add, fp12_bn_base_ring] >>
  PairCases_on `t` >> PairCases_on `u` >>
  REWRITE_TAC[fp12_coeffs_def, bn254Theory.poly12_add_def,
    weak_add_def, GF_eval, bn254Theory.fadd_def,
    bn254Theory.bn254p_def, bn254_p_def]
QED

Theorem fp12_bls_add_polynomial:
  EVERY (\c. c < bls12381_p) (fp12_coeffs t) /\
  EVERY (\c. c < bls12381_p) (fp12_coeffs u) ==>
  fp12_of_tuple bls12381_p (bls12381$poly12_add t u) =
    poly_add (GF bls12381_p) (fp12_of_tuple bls12381_p t)
      (fp12_of_tuple bls12381_p u)
Proof
  strip_tac >> REWRITE_TAC[fp12_of_tuple_def] >>
  asm_simp_tac bool_ss[fp12_chop_add, fp12_bls_base_ring] >>
  PairCases_on `t` >> PairCases_on `u` >>
  REWRITE_TAC[fp12_coeffs_def, bls12381Theory.poly12_add_def,
    weak_add_def, GF_eval, bls12381Theory.fadd_def,
    bls12381Theory.bls12381p_def, bls12381_p_def]
QED

Theorem fp12_bn_add:
  fp12_rep bn254_p t a /\ fp12_rep bn254_p u b ==>
  fp12_rep bn254_p (bn254$poly12_add t u) (bn254_fp12.sum.op a b)
Proof
  strip_tac >>
  `a IN bn254_fp12.carrier /\ b IN bn254_fp12.carrier` by
    fs[fp12_rep_bn254_iff] >>
  `bn254_fp12.sum.op a b = poly_add (GF bn254_p) a b` by
   (REWRITE_TAC[bn254_fp12_def] >> irule fp12_quotient_add >>
    asm_simp_tac bool_ss[fp12_bn_base_ring, bn254_fp12_poly_monic,
      bn254_fp12_poly_degree, GSYM bn254_fp12_def] >> decide_tac) >>
  fs[fp12_rep_def, fp12_bn_add_polynomial] >>
  PairCases_on `t` >> PairCases_on `u` >>
  simp[fp12_coeffs_def, bn254Theory.poly12_add_def,
       bn254Theory.fadd_def, bn254Theory.bn254p_def, bn254_p_def]
QED

Theorem fp12_bls_add:
  fp12_rep bls12381_p t a /\ fp12_rep bls12381_p u b ==>
  fp12_rep bls12381_p (bls12381$poly12_add t u)
    (bls12381_fp12.sum.op a b)
Proof
  strip_tac >>
  `a IN bls12381_fp12.carrier /\ b IN bls12381_fp12.carrier` by
    fs[fp12_rep_bls12381_iff] >>
  `bls12381_fp12.sum.op a b = poly_add (GF bls12381_p) a b` by
   (REWRITE_TAC[bls12381_fp12_def] >> irule fp12_quotient_add >>
    asm_simp_tac bool_ss[fp12_bls_base_ring, bls12381_fp12_poly_monic,
      bls12381_fp12_poly_degree, GSYM bls12381_fp12_def] >> decide_tac) >>
  fs[fp12_rep_def, fp12_bls_add_polynomial] >>
  PairCases_on `t` >> PairCases_on `u` >>
  simp[fp12_coeffs_def, bls12381Theory.poly12_add_def,
       bls12381Theory.fadd_def, bls12381Theory.bls12381p_def, bls12381_p_def]
QED

Theorem fp12_chop_neg:
  Ring (GF p) /\ EVERY (\c. c < p) xs ==>
  poly_neg (GF p) (poly_chop (GF p) xs) =
    poly_chop (GF p) (weak_neg (GF p) xs)
Proof
  strip_tac >>
  `Weak (GF p) xs` by fs[weak_def_alt, GF_eval] >>
  metis_tac[poly_neg_def, poly_chop_weak_poly, poly_chop_neg]
QED

Theorem fp12_chop_sub:
  Ring (GF p) /\ EVERY (\c. c < p) xs /\ EVERY (\c. c < p) ys ==>
  poly_sub (GF p) (poly_chop (GF p) xs) (poly_chop (GF p) ys) =
    poly_chop (GF p) (weak_add (GF p) xs (weak_neg (GF p) ys))
Proof
  strip_tac >>
  `Weak (GF p) xs /\ Weak (GF p) ys` by fs[weak_def_alt, GF_eval] >>
  `Weak (GF p) (weak_neg (GF p) ys)` by metis_tac[weak_neg_weak] >>
  REWRITE_TAC[poly_sub_def] >>
  asm_simp_tac bool_ss[fp12_chop_neg, poly_add_def] >>
  metis_tac[poly_chop_add_chop]
QED

Theorem fp12_quotient_neg:
  Ring r /\ poly_monic r z /\ 0 < poly_deg r z /\
  p IN (PolyModRing r z).carrier ==>
  (PolyModRing r z).sum.inv p = poly_neg r p
Proof
  strip_tac >>
  `Poly r p /\ poly_deg r p < poly_deg r z` by
    (fs[poly_mod_ring_element] >> gvs[]) >>
  metis_tac[poly_mod_ring_neg, poly_mod_less, poly_monic_ulead,
            poly_neg_poly, poly_deg_neg]
QED

Theorem fp12_quotient_sub:
  Ring r /\ poly_monic r z /\ 0 < poly_deg r z /\
  p IN (PolyModRing r z).carrier /\ q IN (PolyModRing r z).carrier ==>
  (PolyModRing r z).sum.op p ((PolyModRing r z).sum.inv q) =
    poly_sub r p q
Proof
  strip_tac >>
  `Ring (PolyModRing r z)` by
    metis_tac[poly_mod_ring_ring, poly_monic_ulead] >>
  `(PolyModRing r z).sum.inv q IN (PolyModRing r z).carrier` by
    metis_tac[ring_neg_element] >>
  asm_simp_tac bool_ss[fp12_quotient_add, fp12_quotient_neg, poly_sub_def]
QED

Theorem fp12_bn_fsub[local]:
  x < bn254_p /\ y < bn254_p ==>
  bn254$fsub x y =
    (GF bn254_p).sum.op x ((GF bn254_p).sum.inv y) /\
  bn254$fsub x y < bn254_p
Proof
  `0 < bn254_p` by simp[bn254_p_def] >>
  `bn254$bn254p = bn254_p` by
    simp[bn254Theory.bn254p_def, bn254_p_def] >>
  simp[bn254Theory.fsub_def, crypto_field_sub,
       crypto_field_sub_closed, GF_eval]
QED

Theorem fp12_bls_fsub[local]:
  x < bls12381_p /\ y < bls12381_p ==>
  bls12381$fsub x y =
    (GF bls12381_p).sum.op x ((GF bls12381_p).sum.inv y) /\
  bls12381$fsub x y < bls12381_p
Proof
  `0 < bls12381_p` by simp[bls12381_p_def] >>
  `bls12381$bls12381p = bls12381_p` by
    simp[bls12381Theory.bls12381p_def, bls12381_p_def] >>
  simp[bls12381Theory.fsub_def, crypto_field_sub,
       crypto_field_sub_closed, GF_eval]
QED

Theorem fp12_bn_sub_polynomial:
  EVERY (\c. c < bn254_p) (fp12_coeffs t) /\
  EVERY (\c. c < bn254_p) (fp12_coeffs u) ==>
  fp12_of_tuple bn254_p (bn254$poly12_sub t u) =
    poly_sub (GF bn254_p) (fp12_of_tuple bn254_p t)
      (fp12_of_tuple bn254_p u)
Proof
  strip_tac >> REWRITE_TAC[fp12_of_tuple_def] >>
  asm_simp_tac bool_ss[fp12_chop_sub, fp12_bn_base_ring] >>
  PairCases_on `t` >> PairCases_on `u` >>
  FULL_SIMP_TAC bool_ss[fp12_coeffs_def, EVERY_DEF] >>
  REWRITE_TAC[bn254Theory.poly12_sub_def, fp12_coeffs_def,
              weak_add_def, weak_neg_def] >>
  asm_simp_tac bool_ss[fp12_bn_fsub]
QED

Theorem fp12_bls_sub_polynomial:
  EVERY (\c. c < bls12381_p) (fp12_coeffs t) /\
  EVERY (\c. c < bls12381_p) (fp12_coeffs u) ==>
  fp12_of_tuple bls12381_p (bls12381$poly12_sub t u) =
    poly_sub (GF bls12381_p) (fp12_of_tuple bls12381_p t)
      (fp12_of_tuple bls12381_p u)
Proof
  strip_tac >> REWRITE_TAC[fp12_of_tuple_def] >>
  asm_simp_tac bool_ss[fp12_chop_sub, fp12_bls_base_ring] >>
  PairCases_on `t` >> PairCases_on `u` >>
  FULL_SIMP_TAC bool_ss[fp12_coeffs_def, EVERY_DEF] >>
  REWRITE_TAC[bls12381Theory.poly12_sub_def, fp12_coeffs_def,
              weak_add_def, weak_neg_def] >>
  asm_simp_tac bool_ss[fp12_bls_fsub]
QED

Theorem fp12_bn_sub:
  fp12_rep bn254_p t a /\ fp12_rep bn254_p u b ==>
  fp12_rep bn254_p (bn254$poly12_sub t u)
    (bn254_fp12.sum.op a (bn254_fp12.sum.inv b))
Proof
  strip_tac >>
  `a IN bn254_fp12.carrier /\ b IN bn254_fp12.carrier` by
    fs[fp12_rep_bn254_iff] >>
  `bn254_fp12.sum.op a (bn254_fp12.sum.inv b) =
   poly_sub (GF bn254_p) a b` by
   (REWRITE_TAC[bn254_fp12_def] >> irule fp12_quotient_sub >>
    asm_simp_tac bool_ss[fp12_bn_base_ring, bn254_fp12_poly_monic,
      bn254_fp12_poly_degree, GSYM bn254_fp12_def] >> decide_tac) >>
  fs[fp12_rep_def, fp12_bn_sub_polynomial] >>
  PairCases_on `t` >> PairCases_on `u` >>
  FULL_SIMP_TAC bool_ss[fp12_coeffs_def, EVERY_DEF] >>
  REWRITE_TAC[bn254Theory.poly12_sub_def, fp12_coeffs_def, EVERY_DEF] >>
  asm_simp_tac bool_ss[fp12_bn_fsub]
QED

Theorem fp12_bls_sub:
  fp12_rep bls12381_p t a /\ fp12_rep bls12381_p u b ==>
  fp12_rep bls12381_p (bls12381$poly12_sub t u)
    (bls12381_fp12.sum.op a (bls12381_fp12.sum.inv b))
Proof
  strip_tac >>
  `a IN bls12381_fp12.carrier /\ b IN bls12381_fp12.carrier` by
    fs[fp12_rep_bls12381_iff] >>
  `bls12381_fp12.sum.op a (bls12381_fp12.sum.inv b) =
   poly_sub (GF bls12381_p) a b` by
   (REWRITE_TAC[bls12381_fp12_def] >> irule fp12_quotient_sub >>
    asm_simp_tac bool_ss[fp12_bls_base_ring, bls12381_fp12_poly_monic,
      bls12381_fp12_poly_degree, GSYM bls12381_fp12_def] >> decide_tac) >>
  fs[fp12_rep_def, fp12_bls_sub_polynomial] >>
  PairCases_on `t` >> PairCases_on `u` >>
  FULL_SIMP_TAC bool_ss[fp12_coeffs_def, EVERY_DEF] >>
  REWRITE_TAC[bls12381Theory.poly12_sub_def, fp12_coeffs_def, EVERY_DEF] >>
  asm_simp_tac bool_ss[fp12_bls_fsub]
QED

Theorem fp12_bls_neg_sub[local]:
  bls12381$poly12_neg t =
    bls12381$poly12_sub bls12381$poly12_zero t
Proof
  `!x. bls12381$fneg x = bls12381$fsub 0 x` by
   (gen_tac >> Cases_on `x = 0` >>
    simp[bls12381Theory.fneg_def, bls12381Theory.fsub_def]) >>
  PairCases_on `t` >>
  REWRITE_TAC[bls12381Theory.poly12_neg_def, bls12381Theory.poly12_sub_def,
              bls12381Theory.poly12_zero_def] >>
  asm_rewrite_tac[]
QED

Theorem fp12_bn_neg:
  fp12_rep bn254_p t a ==>
  fp12_rep bn254_p (bn254$poly12_sub bn254$poly12_zero t)
    (bn254_fp12.sum.inv a)
Proof
  strip_tac >>
  `a IN bn254_fp12.carrier` by fs[fp12_rep_bn254_iff] >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `fp12_rep bn254_p (bn254$poly12_sub bn254$poly12_zero t)
    (bn254_fp12.sum.op bn254_fp12.sum.id (bn254_fp12.sum.inv a))` by
    metis_tac[fp12_bn_sub, fp12_bn254_identities] >>
  metis_tac[field_add_lzero, field_neg_element]
QED

Theorem fp12_bls_neg:
  fp12_rep bls12381_p t a ==>
  fp12_rep bls12381_p (bls12381$poly12_neg t)
    (bls12381_fp12.sum.inv a)
Proof
  strip_tac >>
  `a IN bls12381_fp12.carrier` by fs[fp12_rep_bls12381_iff] >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `fp12_rep bls12381_p
    (bls12381$poly12_sub bls12381$poly12_zero t)
    (bls12381_fp12.sum.op bls12381_fp12.sum.id
      (bls12381_fp12.sum.inv a))` by
    metis_tac[fp12_bls_sub, fp12_bls12381_identities] >>
  metis_tac[field_add_lzero, field_neg_element, fp12_bls_neg_sub]
QED

Theorem fp12_every_replicate[local]:
  !n. EVERY P (REPLICATE n x) <=> n = 0 \/ P x
Proof
  Induct >> simp[]
QED

Theorem fp12_chop_padding:
  poly_chop (GF p) (xs ++ REPLICATE n 0) = poly_chop (GF p) xs
Proof
  irule fp12_chop_trailing_zeros >> simp[fp12_every_replicate]
QED

Theorem fp12_bls_normalize_desc:
  !xs. bls12381$poly_normalize_desc xs =
    REVERSE (poly_chop (GF p) (REVERSE xs))
Proof
  Induct >> simp[bls12381Theory.poly_normalize_desc_def] >>
  gen_tac >> Cases_on `h = 0`
  >- simp[GSYM SNOC_APPEND, fp12_chop_snoc_zero] >>
  `poly_chop (GF p) (SNOC h (REVERSE xs)) = SNOC h (REVERSE xs)` by
   (REWRITE_TAC[poly_chop_eq] >> simp[poly_lead_def, GF_eval]) >>
  simp[GSYM SNOC_APPEND]
QED

Theorem fp12_bls_normalize_asc:
  bls12381$poly_normalize_asc xs = poly_chop (GF p) xs
Proof
  REWRITE_TAC[bls12381Theory.poly_normalize_asc_def] >>
  metis_tac[fp12_bls_normalize_desc, REVERSE_REVERSE]
QED

Theorem fp12_bls_list_add_same:
  !xs ys. LENGTH xs = LENGTH ys ==>
  bls12381$poly_add_same xs ys = weak_add (GF bls12381_p) xs ys
Proof
  Induct >> Cases_on `ys` >>
  simp[bls12381Theory.poly_add_same_def, weak_add_def,
       bls12381Theory.fadd_def, GF_eval,
       bls12381Theory.bls12381p_def, bls12381_p_def]
QED

Theorem fp12_bls_list_scale:
  !xs s. bls12381$poly_scale s xs = weak_cmult (GF bls12381_p) s xs
Proof
  Induct >>
  simp[bls12381Theory.poly_scale_def, weak_cmult_def,
       bls12381Theory.fmul_def, GF_eval,
       bls12381Theory.bls12381p_def, bls12381_p_def]
QED

Theorem fp12_bls_list_add:
  !xs ys.
  EVERY (\c. c < bls12381_p) xs /\ EVERY (\c. c < bls12381_p) ys ==>
  EVERY (\c. c < bls12381_p) (bls12381$poly_add xs ys) /\
  poly_chop (GF bls12381_p) (bls12381$poly_add xs ys) =
    poly_add (GF bls12381_p) (poly_chop (GF bls12381_p) xs)
      (poly_chop (GF bls12381_p) ys)
Proof
  ho_match_mp_tac bls12381Theory.poly_add_ind >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  ONCE_REWRITE_TAC[bls12381Theory.poly_add_def] >>
  simp_tac std_ss[LET_THM] >> rpt IF_CASES_TAC
  >- (`0 < bls12381_p` by simp[bls12381_p_def] >>
      fs[EVERY_APPEND, fp12_every_replicate, fp12_chop_padding])
  >- (`0 < bls12381_p` by simp[bls12381_p_def] >>
      fs[EVERY_APPEND, fp12_every_replicate, fp12_chop_padding]) >>
  `LENGTH xs = LENGTH ys` by decide_tac >>
  `Weak (GF bls12381_p) xs /\ Weak (GF bls12381_p) ys` by
    fs[weak_def_alt, GF_eval] >>
  `Weak (GF bls12381_p) (weak_add (GF bls12381_p) xs ys)` by
    metis_tac[weak_add_weak, fp12_bls_base_ring] >>
  asm_simp_tac bool_ss[fp12_bls_list_add_same, fp12_chop_add,
                       fp12_bls_base_ring] >>
  fs[weak_def_alt, GF_eval]
QED

Theorem fp13_list_exact:
  LENGTH xs = 13 ==>
  bn254$poly13_to_list (bn254$list_to_poly13 xs) = xs
Proof
  strip_tac >> REWRITE_TAC[fp12_bn_list_coefficients] >>
  `GENLIST (\k. bls12381$safe_el k xs) 13 =
   xs ++ GENLIST (K 0) (13 - LENGTH xs)` by
    metis_tac[fp12_safe_el_padding, LESS_EQ_REFL] >>
  fs[]
QED

Theorem fp13_set_list:
  bn254$poly13_to_list (bn254$poly13_set t i v) =
    LUPDATE v i (bn254$poly13_to_list t)
Proof
  REWRITE_TAC[bn254Theory.poly13_set_def] >>
  irule fp13_list_exact >> simp[bn254Theory.poly13_to_list_length]
QED

Theorem fp13_get_set:
  k < 13 ==>
  bn254$poly13_get (bn254$poly13_set t i v) k =
    if k = i then v else bn254$poly13_get t k
Proof
  strip_tac >> Cases_on `k = i` >>
  simp[bn254Theory.poly13_get_def, fp13_set_list, EL_LUPDATE,
       bn254Theory.poly13_to_list_length]
QED

Theorem fp13_closed_iff:
  EVERY (\c. c < (p:num)) (bn254$poly13_to_list t) <=>
  !k. k < 13 ==> bn254$poly13_get t k < p
Proof
  simp[EVERY_EL, bn254Theory.poly13_to_list_length,
       bn254Theory.poly13_get_def]
QED

Theorem fp13_get_closed:
  EVERY (\c. c < (p:num)) (bn254$poly13_to_list t) /\ k < 13 ==>
  bn254$poly13_get t k < p
Proof
  simp[bn254Theory.poly13_get_def, EVERY_EL,
       bn254Theory.poly13_to_list_length]
QED

Theorem fp13_set_closed:
  EVERY (\c. c < (p:num)) (bn254$poly13_to_list t) /\ v < p ==>
  EVERY (\c. c < p) (bn254$poly13_to_list (bn254$poly13_set t i v))
Proof
  simp[fp13_set_list, EVERY_EL, EL_LUPDATE] >> metis_tac[]
QED

(* A single inner sweep changes each selected coefficient exactly once.
   The coefficient formula is unconditional on scalar bounds; closure is
   stated separately, on the actual conditional-subtraction domain. *)
Theorem fp13_mulsub_inner_coefficients:
  !out a b i j. i <= 12 ==>
  !k. k < 13 ==>
  bn254$poly13_get (bn254$poly13_mulsub_inner out a b i j) k =
    if i+j <= k then
      bn254$fsub (bn254$poly13_get out k)
        (bn254$fmul a (bn254$poly13_get b (k-i)))
    else bn254$poly13_get out k
Proof
  ho_match_mp_tac bn254Theory.poly13_mulsub_inner_ind >>
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC[bn254Theory.poly13_mulsub_inner_def] >>
  simp_tac std_ss[LET_THM] >> IF_CASES_TAC
  >- (`~(i+j <= k)` by decide_tac >> simp[]) >>
  fs[] >> asm_simp_tac bool_ss[fp13_get_set] >>
  rpt IF_CASES_TAC >> fs[] >>
  TRY (`k-i = j` by decide_tac >> simp[]) >> decide_tac
QED

Theorem fp13_fmul_closed[local]:
  bn254$fmul a b < bn254_p
Proof
  simp[bn254Theory.fmul_def, bn254Theory.bn254p_def, bn254_p_def]
QED

Theorem fp13_mulsub_inner_closed:
  i <= 12 /\
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list out) ==>
  EVERY (\c. c < bn254_p)
    (bn254$poly13_to_list (bn254$poly13_mulsub_inner out a b i j))
Proof
  strip_tac >> REWRITE_TAC[fp13_closed_iff] >> rpt strip_tac >>
  asm_simp_tac bool_ss[fp13_mulsub_inner_coefficients] >>
  rpt IF_CASES_TAC >>
  metis_tac[fp12_bn_fsub, fp13_fmul_closed, fp13_get_closed]
QED

Theorem fp13_mulsub_outer_closed:
  !out a b i.
  EVERY (\c. c < bn254_p) (bn254$poly13_to_list out) ==>
  EVERY (\c. c < bn254_p)
    (bn254$poly13_to_list (bn254$poly13_mulsub_outer out a b i))
Proof
  ho_match_mp_tac bn254Theory.poly13_mulsub_outer_ind >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  ONCE_REWRITE_TAC[bn254Theory.poly13_mulsub_outer_def] >>
  simp_tac std_ss[LET_THM] >> IF_CASES_TAC >> fs[] >>
  metis_tac[fp13_mulsub_inner_closed,
            DECIDE ``~((i:num) > 12) ==> i <= 12``]
QED

Theorem fp13_div_outer_preserves_high:
  !temp o_acc b degb dega i k.
  k < 13 /\ dega-degb-i < k ==>
  bn254$poly13_get
    (bn254$poly13_rounded_div_outer temp o_acc b degb dega i) k =
  bn254$poly13_get o_acc k
Proof
  ho_match_mp_tac bn254Theory.poly13_rounded_div_outer_ind >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC[bn254Theory.poly13_rounded_div_outer_def] >>
  simp_tac std_ss[LET_THM] >> IF_CASES_TAC >- simp[] >>
  `dega-degb-(i+1) < k /\ ~(k = dega-degb-i)` by decide_tac >>
  fs[fp13_get_set]
QED

Theorem fp13_div_outer_done:
  i > dega-degb ==>
  bn254$poly13_rounded_div_outer temp o_acc b degb dega i = o_acc
Proof
  ONCE_REWRITE_TAC[bn254Theory.poly13_rounded_div_outer_def] >>
  simp_tac bool_ss[]
QED

Theorem fp13_div_outer_leading:
  degb <= dega /\ dega <= 12 ==>
  bn254$poly13_get
    (bn254$poly13_rounded_div_outer temp bn254$poly13_zero b degb dega 0)
    (dega-degb) =
  bn254$fdiv (bn254$poly13_get temp dega) (bn254$poly13_get b degb)
Proof
  strip_tac >>
  ONCE_REWRITE_TAC[bn254Theory.poly13_rounded_div_outer_def] >>
  simp_tac std_ss[LET_THM] >>
  `dega-degb < 13 /\ degb + (dega-degb) = dega` by decide_tac >>
  Cases_on `dega = degb` >>
  fs[fp13_div_outer_done, fp13_get_set, bn254Theory.poly13_get_zero,
     fp13_div_outer_preserves_high, bn254Theory.fadd_def,
     bn254Theory.fdiv_def, bn254Theory.fmul_def, bn254Theory.bn254p_def] >>
  `dega-degb-1 < dega-degb` by decide_tac >>
  fs[fp13_div_outer_preserves_high, fp13_get_set,
     bn254Theory.poly13_get_zero, bn254Theory.fadd_def,
     bn254Theory.fdiv_def, bn254Theory.fmul_def, bn254Theory.bn254p_def]
QED

(* This is the actual algorithm's quotient contract: its leading
   coefficient and support suffice for cancellation in the EEA.  It does
   not assert textbook Euclidean division for the intermediate quotient. *)
Theorem fp13_rounded_div_leading:
  bn254$poly13_deg b <= bn254$poly13_deg a ==>
  bn254$poly13_get (bn254$poly13_rounded_div a b)
    (bn254$poly13_deg a - bn254$poly13_deg b) =
  bn254$fdiv (bn254$poly13_get a (bn254$poly13_deg a))
    (bn254$poly13_get b (bn254$poly13_deg b))
Proof
  strip_tac >>
  `~(bn254$poly13_deg b > bn254$poly13_deg a)` by decide_tac >>
  REWRITE_TAC[bn254Theory.poly13_rounded_div_def] >>
  simp[LET_THM, fp13_div_outer_leading, bn254Theory.poly13_deg_le_12]
QED

Theorem fp13_rounded_div_support:
  k < 13 /\ bn254$poly13_deg a - bn254$poly13_deg b < k ==>
  bn254$poly13_get (bn254$poly13_rounded_div a b) k = 0
Proof
  strip_tac >> `k <= 12` by decide_tac >>
  REWRITE_TAC[bn254Theory.poly13_rounded_div_def] >>
  simp_tac std_ss[LET_THM] >> IF_CASES_TAC
  >- simp[bn254Theory.poly13_get_zero] >>
  `bn254$poly13_get
    (bn254$poly13_rounded_div_outer a bn254$poly13_zero b
      (bn254$poly13_deg b) (bn254$poly13_deg a) 0) k =
   bn254$poly13_get bn254$poly13_zero k` by
   (irule fp13_div_outer_preserves_high >> simp[]) >>
  simp[bn254Theory.poly13_get_zero]
QED

Theorem fp13_leading_nonzero:
  0 < bn254$poly13_deg t ==>
  bn254$poly13_get t (bn254$poly13_deg t) <> 0
Proof
  PairCases_on `t` >> REWRITE_TAC[bn254Theory.poly13_deg_def] >>
  rpt (IF_CASES_TAC >> ASM_REWRITE_TAC[]) >>
  CONV_TAC EVAL >> ASM_REWRITE_TAC[]
QED

Theorem fp13_degree_le_from_support:
  (!k. n < k /\ k < 13 ==> bn254$poly13_get t k = 0) ==>
  bn254$poly13_deg t <= n
Proof
  strip_tac >> Cases_on `bn254$poly13_deg t <= n` >- simp[] >>
  `0 < bn254$poly13_deg t /\ n < bn254$poly13_deg t /\
   bn254$poly13_deg t < 13` by
   (mp_tac (ISPEC
      ``t:num#num#num#num#num#num#num#num#num#num#num#num#num``
      bn254Theory.poly13_deg_le_12) >> decide_tac) >>
  metis_tac[fp13_leading_nonzero]
QED

Theorem fp13_rounded_div_degree:
  bn254$poly13_deg (bn254$poly13_rounded_div a b) <=
    bn254$poly13_deg a - bn254$poly13_deg b
Proof
  irule fp13_degree_le_from_support >>
  metis_tac[fp13_rounded_div_support]
QED
