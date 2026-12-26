(* Concrete embeddings into the existing degree-twelve quotient fields.
   extension_const_carrier places chopped constants in polynomial quotients;
   bn254_twist_frobenius_sixth and bls12381_twist_frobenius_sixth prove
   sixth-Frobenius negates embedded points of the full twist groups, while
   the base_frobenius_sixth results fix canonical base-field constants. *)

Theory cryptoExtensionEmbedding
Ancestors
  cryptoDegree12Field cryptoDegree12Multiplication cryptoQuadraticField cryptoField
  pairingFieldEmbeddings pairingTwistMorphisms pairingTwistInstances
  namedPrimes namedPrimeFields pairingQuadraticFields pairingDegree12Fields
  bn254Degree12Certificate bls12381Degree12Certificate
  polyEval polyDivision polyMonic polyModuloRing polyRing polyWeak polynomial
  fieldInstances fieldMap field ring group monoid list arithmetic
  ellipticMorphisms ellipticScaling shortWeierstrass shortWeierstrassGroup
  shortWeierstrassProjective
Libs
  pairingFieldCertificateLib pairingCurveCertificateLib certificateComputeLib

(* Constants are chopped polynomial representatives: the constant zero is [],
   not [0]. These lemmas share the actual quotient's operations, rather than
   installing a second extension-field model. *)
Theorem extension_const_degree:
  !r c. poly_deg r (poly_chop r [c]) = 0
Proof
  rpt gen_tac >> Cases_on `c = r.sum.id` >>
  simp[poly_chop_def, zero_poly_def, poly_deg_def]
QED

Theorem extension_const_carrier:
  !r m c.
    Ring r /\ poly_monic r m /\ 0 < poly_deg r m /\ c IN r.carrier ==>
    poly_chop r [c] IN (PolyModRing r m).carrier
Proof
  rpt strip_tac >> `poly_deg r m <> 0` by decide_tac >>
  `Weak r [c]` by simp[Weak_def] >>
  `Poly r (poly_chop r [c])` by metis_tac[poly_chop_weak_poly] >>
  ASM_SIMP_TAC std_ss [poly_mod_ring_element, extension_const_degree]
QED

Theorem extension_const_mod:
  !r m c.
    Ring r /\ poly_monic r m /\ 0 < poly_deg r m /\ c IN r.carrier ==>
    poly_mod r (poly_chop r [c]) m = poly_chop r [c]
Proof
  rpt strip_tac >> `pmonic m` by metis_tac[poly_monic_pmonic] >>
  `Weak r [c]` by simp[Weak_def] >>
  `Poly r (poly_chop r [c])` by metis_tac[poly_chop_weak_poly] >>
  metis_tac[poly_mod_less, extension_const_degree]
QED

Theorem extension_const_add:
  !r m a b.
    Ring r /\ poly_monic r m /\ 0 < poly_deg r m /\
    a IN r.carrier /\ b IN r.carrier ==>
    (PolyModRing r m).sum.op (poly_chop r [a]) (poly_chop r [b]) =
      poly_chop r [r.sum.op a b]
Proof
  rpt strip_tac >>
  `poly_chop r [a] IN (PolyModRing r m).carrier /\
   poly_chop r [b] IN (PolyModRing r m).carrier` by
    metis_tac[extension_const_carrier] >>
  ASM_SIMP_TAC std_ss
    [poly_mod_ring_add, poly_add_const_const, extension_const_mod,
     ring_add_element]
QED

Theorem extension_const_mul:
  !r m a b.
    Ring r /\ poly_monic r m /\ 0 < poly_deg r m /\
    a IN r.carrier /\ b IN r.carrier ==>
    (PolyModRing r m).prod.op (poly_chop r [a]) (poly_chop r [b]) =
      poly_chop r [r.prod.op a b]
Proof
  rpt strip_tac >>
  `poly_chop r [a] IN (PolyModRing r m).carrier /\
   poly_chop r [b] IN (PolyModRing r m).carrier` by
    metis_tac[extension_const_carrier] >>
  ASM_SIMP_TAC std_ss
    [poly_mod_ring_mult, poly_mult_const_const, extension_const_mod,
     ring_mult_element]
QED

Theorem extension_constant_homo:
  !r m. Ring r /\ poly_monic r m /\ 0 < poly_deg r m ==>
    RingHomo (\c. poly_chop r [c]) r (PolyModRing r m)
Proof
  rpt strip_tac >> `poly_deg r m <> 0` by decide_tac >>
  ASM_SIMP_TAC std_ss
    [RingHomo_def, groupTheory.GroupHomo_def, monoidTheory.MonoidHomo_def,
     ring_carriers, poly_mod_ring_carriers, extension_const_carrier,
     extension_const_add, extension_const_mul, poly_mod_ring_ids,
     poly_chop_const_zero] >>
  simp[poly_one, poly_chop_def, zero_poly_def]
QED

Theorem extension_singleton_peval:
  !r c i. Ring r /\ c IN r.carrier /\ Poly r i ==>
    poly_peval r [c] i = poly_chop r [c]
Proof
  rpt strip_tac >> Cases_on `c = r.sum.id` >>
  simp[poly_chop_def, zero_poly_def, poly_peval_const] >>
  metis_tac[poly_mult_lzero, poly_zero]
QED

Theorem extension_linear_peval:
  !r a b i. Ring r /\ a IN r.carrier /\ b IN r.carrier /\ Poly r i ==>
    poly_peval r (poly_chop r [a;b]) i =
      (PolyRing r).sum.op (poly_chop r [a]) (poly_cmult r b i)
Proof
  rpt strip_tac >> `Weak r [a;b]` by simp[Weak_def] >>
  `poly_peval r (poly_chop r [a;b]) i = poly_peval r [a;b] i` by
    metis_tac[weak_peval_chop] >>
  `poly_peval r [b] i = poly_chop r [b]` by
    metis_tac[extension_singleton_peval] >>
  `(PolyRing r).prod.op (poly_chop r [b]) i = poly_cmult r b i` by
    metis_tac[poly_mult_const, poly_mult_lconst] >>
  ONCE_ASM_REWRITE_TAC[] >> ONCE_REWRITE_TAC[poly_peval_def] >>
  ASM_SIMP_TAC std_ss [poly_cmult_one] >>
  ASM_SIMP_TAC std_ss [poly_ring_ids, poly_chop_def, zero_poly_def]
QED

Theorem extension_GF_numeral:
  !p m n.
    1 < p /\ poly_monic (GF p) m /\ 0 < poly_deg (GF p) m ==>
    (PolyModRing (GF p) m).sum.exp (PolyModRing (GF p) m).prod.id n =
      poly_chop (GF p) [n MOD p]
Proof
  rpt strip_tac >> `0 < p` by decide_tac >>
  `Ring (GF p) /\ Ring (PolyModRing (GF p) m) /\
   RingHomo (\c. poly_chop (GF p) [c]) (GF p) (PolyModRing (GF p) m)` by
    metis_tac[extension_constant_homo, GF_ring,
              poly_mod_ring_ring, poly_monic_ulead] >>
  mp_tac (Q.ISPECL
    [`GF p`, `PolyModRing (GF p) m`, `\c. poly_chop (GF p) [c]`]
    ring_homo_num) >>
  ASM_SIMP_TAC std_ss [] >>
  disch_then (qspec_then `n` mp_tac) >>
  ASM_SIMP_TAC std_ss [GF_property, GF_one, groupTheory.add_mod_exp] >>
  metis_tac[]
QED

Theorem extension_chop_degree_bound:
  !r xs n.
    0 < n /\ LENGTH xs <= n ==> poly_deg r (poly_chop r xs) < n
Proof
  rpt strip_tac >>
  `LENGTH (poly_chop r xs) <= LENGTH xs` by metis_tac[poly_chop_length] >>
  `LENGTH (poly_chop r xs) <= n` by decide_tac >>
  Cases_on `poly_chop r xs = []`
  >- ASM_SIMP_TAC std_ss [poly_deg_of_zero] >>
  metis_tac[poly_deg_less_length, poly_zero, NOT_LESS]
QED

Theorem extension_short_mod:
  !r m xs.
    Ring r /\ poly_monic r m /\ 0 < poly_deg r m /\
    Weak r xs /\ LENGTH xs <= poly_deg r m ==>
    poly_mod r (poly_chop r xs) m = poly_chop r xs
Proof
  rpt strip_tac >>
  `Poly r (poly_chop r xs)` by metis_tac[poly_chop_weak_poly] >>
  `poly_deg r (poly_chop r xs) < poly_deg r m` by
    metis_tac[extension_chop_degree_bound] >>
  metis_tac[poly_mod_less, poly_monic_ulead]
QED

Theorem extension_substitution_coeff:
  1 < p /\ a < p /\ b < p /\ 0 < k /\ k < p ==>
  (if a < (k*b) MOD p then a+p-(k*b) MOD p
   else (a-(k*b) MOD p) MOD p) = (a + b*(p-k)) MOD p
Proof
  strip_tac >> `0 < p` by decide_tac >>
  qabbrev_tac `c = if a < (k*b) MOD p then a+p-(k*b) MOD p
                  else (a-(k*b) MOD p) MOD p` >>
  qabbrev_tac `d = (a+b*(p-k)) MOD p` >>
  `(k*b) MOD p < p /\ d < p` by simp[Abbr `d`, MOD_LESS] >>
  `c < p` by
    (Cases_on `a < (k*b) MOD p` >>
     ASM_SIMP_TAC std_ss [Abbr `c`, MOD_LESS] >> decide_tac) >>
  `(c+(k*b) MOD p) MOD p = a` by
    (simp_tac std_ss [Abbr `c`] >>
     match_mp_tac crypto_residue_sub_add >> ASM_REWRITE_TAC[]) >>
  `p-k+k=p` by decide_tac >>
  `a+b*(p-k)+k*b = a+b*p` by
    metis_tac[LEFT_ADD_DISTRIB, ADD_ASSOC, MULT_COMM] >>
  `(d+(k*b) MOD p) MOD p = a` by
    (simp_tac std_ss
       [Abbr `d`, crypto_mod_add_lreduce, crypto_mod_add_rreduce] >>
     asm_rewrite_tac[] >> simp[MOD_PLUS, MOD_TIMES, LESS_MOD]) >>
  `c MOD p = d MOD p` by metis_tac[ADD_MOD] >>
  metis_tac[crypto_field_reduce_eq]
QED

Theorem extension_base_tuple:
  fp12_of_tuple p (a,0,0,0,0,0,0,0,0,0,0,0) = poly_chop (GF p) [a]
Proof
  simp[fp12_of_tuple_def, fp12_coeffs_def,
       poly_chop_def, zero_poly_def, GF_eval]
QED

Theorem extension_base_rep:
  1 < p /\ poly_monic (GF p) m /\ poly_deg (GF p) m = 12 /\ a < p ==>
  fp12_rep p (a,0,0,0,0,0,0,0,0,0,0,0)
    ((PolyModRing (GF p) m).sum.exp (PolyModRing (GF p) m).prod.id a)
Proof
  strip_tac >> `0 < p /\ 0 < poly_deg (GF p) m` by decide_tac >>
  ASM_SIMP_TAC std_ss
    [fp12_rep_def, fp12_coeffs_def, EVERY_DEF, extension_GF_numeral,
     extension_base_tuple, LESS_MOD]
QED

Theorem extension_short_carrier:
  !r m xs.
    Ring r /\ poly_monic r m /\ 0 < poly_deg r m /\
    Weak r xs /\ LENGTH xs <= poly_deg r m ==>
    poly_chop r xs IN (PolyModRing r m).carrier
Proof
  rpt strip_tac >>
  `Poly r (poly_chop r xs)` by metis_tac[poly_chop_weak_poly] >>
  `poly_deg r (poly_chop r xs) < poly_deg r m` by
    metis_tac[extension_chop_degree_bound] >>
  `poly_deg r m <> 0` by decide_tac >>
  ASM_SIMP_TAC std_ss [poly_mod_ring_element]
QED

Theorem extension_scalar_product:
  !r m c xs.
    Ring r /\ poly_monic r m /\ 0 < poly_deg r m /\
    c IN r.carrier /\ Weak r xs /\ LENGTH xs <= poly_deg r m ==>
    (PolyModRing r m).prod.op (poly_chop r [c]) (poly_chop r xs) =
      poly_chop r (weak_cmult r c xs)
Proof
  rpt strip_tac >>
  `Poly r (poly_chop r xs)` by metis_tac[poly_chop_weak_poly] >>
  `(PolyRing r).prod.op (poly_chop r [c]) (poly_chop r xs) =
   poly_cmult r c (poly_chop r xs)` by
    metis_tac[poly_mult_const, poly_mult_lconst] >>
  `poly_cmult r c (poly_chop r xs) =
   poly_chop r (weak_cmult r c xs)` by
    (REWRITE_TAC[poly_cmult_def] >> metis_tac[poly_chop_cmult]) >>
  `Weak r (weak_cmult r c xs) /\
   LENGTH (weak_cmult r c xs) <= poly_deg r m` by
    metis_tac[weak_cmult_weak, weak_cmult_length] >>
  `poly_chop r [c] IN (PolyModRing r m).carrier /\
   poly_chop r xs IN (PolyModRing r m).carrier` by
    metis_tac[extension_const_carrier, extension_short_carrier] >>
  ASM_SIMP_TAC std_ss [poly_mod_ring_mult] >>
  ASM_REWRITE_TAC[] >>
  match_mp_tac extension_short_mod >> ASM_REWRITE_TAC[]
QED

Theorem extension_bn_scale_coeffs:
  fp12_coeffs (bn254$poly12_scale n t) =
    weak_cmult (GF bn254_p) n (fp12_coeffs t)
Proof
  PairCases_on `t` >>
  simp[bn254Theory.poly12_scale_def, fp12_coeffs_def, weak_cmult_def,
       bn254Theory.fmul_def, GF_eval, bn254Theory.bn254p_def, bn254_p_def]
QED

Theorem extension_bls_scale_coeffs:
  fp12_coeffs (bls12381$poly12_scale n t) =
    weak_cmult (GF bls12381_p) n (fp12_coeffs t)
Proof
  PairCases_on `t` >>
  simp_tac std_ss
    [bls12381Theory.poly12_scale_def, fp12_coeffs_def, weak_cmult_def,
     bls12381Theory.fmul_def, GF_eval,
     bls12381Theory.bls12381p_def, bls12381_p_def]
QED

Theorem extension_GF_scale:
  !p m n t.
    1 < p /\ poly_monic (GF p) m /\ poly_deg (GF p) m = 12 /\ n < p /\
    EVERY (\x. x < p) (fp12_coeffs t) ==>
    EVERY (\x. x < p) (weak_cmult (GF p) n (fp12_coeffs t)) /\
    poly_chop (GF p) (weak_cmult (GF p) n (fp12_coeffs t)) =
      (PolyModRing (GF p) m).prod.op
        ((PolyModRing (GF p) m).sum.exp (PolyModRing (GF p) m).prod.id n)
        (fp12_of_tuple p t)
Proof
  rpt gen_tac >> strip_tac >>
  `Ring (GF p) /\ n IN (GF p).carrier /\ Weak (GF p) (fp12_coeffs t)` by
    simp[GF_ring, GF_eval, weak_def_alt] >>
  `Weak (GF p) (weak_cmult (GF p) n (fp12_coeffs t))` by
    metis_tac[weak_cmult_weak] >>
  conj_tac >- fs[weak_def_alt, GF_eval] >>
  `(PolyModRing (GF p) m).sum.exp (PolyModRing (GF p) m).prod.id n =
   poly_chop (GF p) [n]` by
    (mp_tac (Q.SPECL [`p`, `m`, `n`] extension_GF_numeral) >>
     ASM_SIMP_TAC std_ss [LESS_MOD]) >>
  sym_tac >> ASM_REWRITE_TAC[fp12_of_tuple_def] >>
  match_mp_tac extension_scalar_product >>
  ASM_SIMP_TAC std_ss [fp12_coeffs_length]
QED

Theorem fp12_rep_bn254_scale:
  n < bn254_p /\ fp12_rep bn254_p t x ==>
  fp12_rep bn254_p (bn254$poly12_scale n t)
    (bn254_fp12.prod.op (bn254_fp12.sum.exp bn254_fp12.prod.id n) x)
Proof
  strip_tac >> `1 < bn254_p` by simp[bn254_p_def] >>
  `EVERY (\a. a < bn254_p) (fp12_coeffs t) /\
   x = fp12_of_tuple bn254_p t` by fs[fp12_rep_def] >>
  mp_tac (Q.SPECL [`bn254_p`, `bn254_fp12_poly`, `n`, `t`]
                 extension_GF_scale) >>
  ASM_SIMP_TAC std_ss
    [bn254Degree12CertificateTheory.bn254_fp12_poly_monic,
     bn254Degree12CertificateTheory.bn254_fp12_poly_degree,
     GSYM pairingDegree12FieldsTheory.bn254_fp12_def,
     fp12_rep_def, fp12_of_tuple_def, extension_bn_scale_coeffs] >>
  metis_tac[]
QED

Theorem fp12_rep_bls12381_scale:
  n < bls12381_p /\ fp12_rep bls12381_p t x ==>
  fp12_rep bls12381_p (bls12381$poly12_scale n t)
    (bls12381_fp12.prod.op
      (bls12381_fp12.sum.exp bls12381_fp12.prod.id n) x)
Proof
  strip_tac >> `1 < bls12381_p` by simp[bls12381_p_def] >>
  `EVERY (\a. a < bls12381_p) (fp12_coeffs t) /\
   x = fp12_of_tuple bls12381_p t` by fs[fp12_rep_def] >>
  mp_tac (Q.SPECL [`bls12381_p`, `bls12381_fp12_poly`, `n`, `t`]
                 extension_GF_scale) >>
  ASM_SIMP_TAC std_ss
    [bls12381Degree12CertificateTheory.bls12381_fp12_poly_monic,
     bls12381Degree12CertificateTheory.bls12381_fp12_poly_degree,
     GSYM pairingDegree12FieldsTheory.bls12381_fp12_def,
     fp12_rep_def, fp12_of_tuple_def, extension_bls_scale_coeffs] >>
  metis_tac[]
QED

Theorem extension_sparse_linear_image:
  !p a b k.
    1 < p /\ a < p /\ b < p /\ 0 < k /\ k < p ==>
    poly_peval (GF p) (fp2_of_pair p (a,b)) [p-k;0;0;0;0;0;1] =
      poly_chop (GF p) [(a+b*(p-k)) MOD p;0;0;0;0;0;b]
Proof
  rpt strip_tac >> `0 < p /\ p-k < p` by decide_tac >>
  qabbrev_tac `i = [p-k;0;0;0;0;0;1]` >>
  `Ring (GF p) /\ a IN (GF p).carrier /\ b IN (GF p).carrier /\
   Weak (GF p) [a] /\ Weak (GF p) i /\ Poly (GF p) i` by
    simp[Abbr `i`, GF_ring, GF_eval, Weak_def, Poly_def, zero_poly_def] >>
  `Weak (GF p) (weak_cmult (GF p) b i)` by metis_tac[weak_cmult_weak] >>
  `poly_peval (GF p) (fp2_of_pair p (a,b)) i =
   (PolyRing (GF p)).sum.op
     (poly_chop (GF p) [a]) (poly_cmult (GF p) b i)` by
    metis_tac[extension_linear_peval, fp2_of_pair_def] >>
  `(PolyRing (GF p)).sum.op
     (poly_chop (GF p) [a]) (poly_cmult (GF p) b i) =
   poly_chop (GF p) (weak_add (GF p) [a] (weak_cmult (GF p) b i))` by
    (REWRITE_TAC[poly_add_def, poly_cmult_def] >>
     metis_tac[poly_chop_add_chop]) >>
  irule EQ_TRANS >>
  qexists_tac `poly_chop (GF p)
                (weak_add (GF p) [a] (weak_cmult (GF p) b i))` >>
  conj_tac >- metis_tac[] >>
  ASM_SIMP_TAC std_ss
    [Abbr `i`, weak_add_def, weak_cmult_def, GF_eval,
     LESS_MOD, crypto_mod_add_rreduce]
QED

Theorem extension_quotient_ops:
  !r m x y.
    (PolyModRing r m).sum.op x y =
      poly_mod r ((PolyRing r).sum.op x y) m /\
    (PolyModRing r m).prod.op x y =
      poly_mod r ((PolyRing r).prod.op x y) m
Proof
  simp[poly_mod_ring_def]
QED

Theorem extension_bn_fp2_image:
  a < bn254_p /\ b < bn254_p ==>
  bn254_fp2_to_fp12 (fp2_of_pair bn254_p (a,b)) =
    poly_chop (GF bn254_p)
      [(a+b*(bn254_p-9)) MOD bn254_p;0;0;0;0;0;b]
Proof
  strip_tac >>
  `0 < bn254_p /\ 1 < bn254_p /\ 9 < bn254_p` by simp[bn254_p_def] >>
  ASM_SIMP_TAC std_ss
    [bn254_fp2_to_fp12_def, bn254_fp12_i_def, extension_sparse_linear_image] >>
  match_mp_tac extension_short_mod >>
  ASM_SIMP_TAC std_ss
    [GF_ring, bn254Degree12CertificateTheory.bn254_fp12_poly_monic,
     bn254Degree12CertificateTheory.bn254_fp12_poly_degree,
     weak_def_alt, EVERY_DEF, GF_eval, MOD_LESS, LENGTH]
QED

Theorem extension_bls_fp2_image:
  a < bls12381_p /\ b < bls12381_p ==>
  bls12381_fp2_to_fp12 (fp2_of_pair bls12381_p (a,b)) =
    poly_chop (GF bls12381_p)
      [(a+b*(bls12381_p-1)) MOD bls12381_p;0;0;0;0;0;b]
Proof
  strip_tac >> `0 < bls12381_p /\ 1 < bls12381_p` by simp[bls12381_p_def] >>
  ASM_SIMP_TAC std_ss
    [bls12381_fp2_to_fp12_def, bls12381_fp12_i_def,
     extension_sparse_linear_image] >>
  match_mp_tac extension_short_mod >>
  ASM_SIMP_TAC std_ss
    [GF_ring, bls12381Degree12CertificateTheory.bls12381_fp12_poly_monic,
     bls12381Degree12CertificateTheory.bls12381_fp12_poly_degree,
     weak_def_alt, EVERY_DEF, GF_eval, MOD_LESS, LENGTH]
QED

Theorem extension_bn_substitution_coeff:
  a < bn254_p /\ b < bn254_p ==>
  bn254$fsub a (bn254$fmul 9 b) =
    (a+b*(bn254_p-9)) MOD bn254_p
Proof
  strip_tac >>
  REWRITE_TAC
    [bn254Theory.fsub_def, bn254Theory.fmul_def,
     bn254Theory.bn254p_def, GSYM bn254_p_def] >>
  match_mp_tac extension_substitution_coeff >>
  ASM_SIMP_TAC std_ss [bn254_p_def]
QED

Theorem extension_bls_substitution_coeff:
  a < bls12381_p /\ b < bls12381_p ==>
  bls12381$fsub a b = (a+b*(bls12381_p-1)) MOD bls12381_p
Proof
  strip_tac >> `1 < bls12381_p` by simp[bls12381_p_def] >>
  mp_tac (Q.INST [`p` |-> `bls12381_p`, `k` |-> `1`]
                 extension_substitution_coeff) >>
  ASM_SIMP_TAC std_ss
    [bls12381Theory.fsub_def, bls12381Theory.bls12381p_def,
     GSYM bls12381_p_def, LESS_MOD]
QED

Theorem fp12_rep_bn254_embed_fq:
  a < bn254_p ==>
  fp12_rep bn254_p (bn254$poly12_embed_fq a)
    (bn254_fp12.sum.exp bn254_fp12.prod.id a)
Proof
  strip_tac >>
  REWRITE_TAC[bn254Theory.poly12_embed_fq_def,
              pairingDegree12FieldsTheory.bn254_fp12_def] >>
  match_mp_tac extension_base_rep >>
  ASM_SIMP_TAC std_ss
    [bn254Degree12CertificateTheory.bn254_fp12_poly_monic,
     bn254Degree12CertificateTheory.bn254_fp12_poly_degree, bn254_p_def]
QED

Theorem extension_bls_base_rep:
  a < bls12381_p ==>
  fp12_rep bls12381_p (a,0,0,0,0,0,0,0,0,0,0,0)
    (bls12381_fp12.sum.exp bls12381_fp12.prod.id a)
Proof
  strip_tac >> REWRITE_TAC[pairingDegree12FieldsTheory.bls12381_fp12_def] >>
  match_mp_tac extension_base_rep >>
  ASM_SIMP_TAC std_ss
    [bls12381Degree12CertificateTheory.bls12381_fp12_poly_monic,
     bls12381Degree12CertificateTheory.bls12381_fp12_poly_degree, bls12381_p_def]
QED

Theorem fp12_rep_bls12381_cast_g1:
  x < bls12381_p /\ y < bls12381_p /\ z < bls12381_p /\
  bls12381$cast_g1_to_fq12 (x,y,z) = (tx,ty,tz) ==>
  fp12_rep bls12381_p tx (bls12381_fp12.sum.exp bls12381_fp12.prod.id x) /\
  fp12_rep bls12381_p ty (bls12381_fp12.sum.exp bls12381_fp12.prod.id y) /\
  fp12_rep bls12381_p tz (bls12381_fp12.sum.exp bls12381_fp12.prod.id z)
Proof
  strip_tac >> fs[bls12381Theory.cast_g1_to_fq12_def] >>
  metis_tac[extension_bls_base_rep]
QED

val extension_bn_numeric_prime = REWRITE_RULE [bn254_p_def] bn254_p_prime;
val extension_bn_modulus = rhs (concl (EVAL ``bn254_fp12_poly``));
val extension_bn_quotient = pairingFieldCertificateLib.QUOTIENT_CONV
  extension_bn_numeric_prime extension_bn_modulus;
(* After the initial zero-power goal, each checked operation is an
   implication from the preceding operation. Leave the final equality for
   the next chunk or its residual conversion. *)
fun extension_power_step_tac step (goal as (_, conclusion)) context =
  if is_imp conclusion then step goal context else ALL_TAC goal context;

val extension_bn_fp2_field = REWRITE_RULE
  [bn254_fp2_def, bn254_fp2_poly_def, bn254_p_def]
  (CONJUNCT1 (MATCH_MP finite_field_is_field bn254_fp2_finite_field));
val extension_bn_fp2_conv = pairingCurveCertificateLib.FIELD_CONV
  extension_bn_numeric_prime extension_bn_fp2_field;
fun extension_bn_power_tac goal = pairingCurveCertificateLib.POWER_CERTIFICATE_TAC
  extension_bn_numeric_prime extension_bn_fp2_field goal;
val extension_bn_power_step_tac = extension_power_step_tac
  (pairingCurveCertificateLib.POWER_STEP_TAC
    extension_bn_numeric_prime extension_bn_fp2_field);

(* Computing in the quadratic subfield keeps the certificate small; the
   degree-twelve result is transported by the certified embedding. *)
Theorem extension_bn_fp2_sixth_power:
  bn254_fp2.prod.exp [9;1] ((bn254_p-1) DIV 6) =
    [(bn254$frob1_a 1 + 9 * bn254$frob1_b 1) MOD bn254_p;bn254$frob1_b 1]
Proof
  REWRITE_TAC
    [bn254_fp2_def, bn254_fp2_poly_def, bn254_p_def,
     bn254Theory.frob1_a_def, bn254Theory.frob1_b_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  extension_bn_power_tac
  >- CONV_TAC extension_bn_fp2_conv >>
  extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  CONV_TAC extension_bn_fp2_conv
QED

Theorem extension_bn_fp2_nine_i:
  bn254_fp2_to_fp12 [9;1] = bn254_fp12.prod.exp bn254_fp12_w 6
Proof
  REWRITE_TAC
    [bn254_fp2_to_fp12_def, bn254_fp12_i_def,
     pairingDegree12FieldsTheory.bn254_fp12_def, bn254_fp12_w_def,
     bn254Degree12CertificateTheory.bn254_fp12_poly_def, bn254_p_def] >>
  CONV_TAC extension_bn_quotient
QED

Theorem extension_bn_w_frobenius:
  bn254_fp12.prod.exp bn254_fp12_w bn254_p =
    [0;bn254$frob1_a 1;0;0;0;0;0;bn254$frob1_b 1]
Proof
  `Ring bn254_fp2 /\ Ring bn254_fp12 /\
   RingHomo bn254_fp2_to_fp12 bn254_fp2 bn254_fp12` by
    metis_tac[FiniteField_def, field_is_ring,
              bn254_fp2_finite_field, bn254_fp12_finite_field,
              bn254_fp2_to_fp12_field_homo, fieldMapTheory.FieldHomo_def] >>
  `[9;1] IN bn254_fp2.carrier` by
    simp[bn254_fp2_carrier, Poly_def, Weak_def,
         zero_poly_def, poly_deg_def, GF_eval, bn254_p_def] >>
  `bn254_fp12_w IN bn254_fp12.carrier` by metis_tac[bn254_fp12_w_member] >>
  `bn254_p = 1+6*((bn254_p-1) DIV 6)` by EVAL_TAC >>
  `bn254_fp12.prod.exp bn254_fp12_w bn254_p =
   bn254_fp12.prod.op bn254_fp12_w
     (bn254_fp12.prod.exp (bn254_fp12.prod.exp bn254_fp12_w 6)
                         ((bn254_p-1) DIV 6))` by
    metis_tac[ring_exp_add, ring_exp_mult, ring_exp_1] >>
  `bn254_fp2_to_fp12 (bn254_fp2.prod.exp [9;1] ((bn254_p-1) DIV 6)) =
   bn254_fp12.prod.exp (bn254_fp2_to_fp12 [9;1]) ((bn254_p-1) DIV 6)` by
    metis_tac[ring_homo_exp] >>
  irule EQ_TRANS >>
  qexists_tac `bn254_fp12.prod.op bn254_fp12_w
    (bn254_fp2_to_fp12
      [(bn254$frob1_a 1+9*bn254$frob1_b 1) MOD bn254_p;bn254$frob1_b 1])` >>
  conj_tac >- metis_tac[extension_bn_fp2_nine_i, extension_bn_fp2_sixth_power] >>
  REWRITE_TAC
    [bn254_fp2_to_fp12_def, bn254_fp12_i_def,
     pairingDegree12FieldsTheory.bn254_fp12_def, bn254_fp12_w_def,
     bn254Degree12CertificateTheory.bn254_fp12_poly_def, bn254_p_def,
     bn254Theory.frob1_a_def, bn254Theory.frob1_b_def] >>
  CONV_TAC extension_bn_quotient
QED

Theorem extension_quotient_peval:
  !r m xs x.
    Ring r /\ poly_monic r m /\ 0 < poly_deg r m /\
    Weak r xs /\ Poly r x ==>
    poly_eval (PolyModRing r m) (MAP (\c. poly_chop r [c]) xs)
      (poly_mod r x m) =
    poly_mod r (poly_peval r xs x) m
Proof
  gen_tac >> gen_tac >> Induct_on `xs` >> rpt strip_tac
  >- (`pmonic m` by metis_tac[poly_monic_pmonic] >>
      ASM_SIMP_TAC std_ss
        [MAP, poly_eval_def, poly_peval_def,
         poly_mod_ring_ids, poly_zero_mod, poly_zero] >>
      metis_tac[poly_zero_mod, poly_zero]) >>
  `h IN r.carrier /\ Weak r xs` by fs[weak_cons] >>
  `ulead m` by metis_tac[poly_monic_ulead] >>
  `Poly r (poly_peval r xs x) /\ Poly r (poly_chop r [h])` by
    metis_tac[weak_peval_poly, poly_chop_weak_poly, weak_const] >>
  `Poly r ((PolyRing r).prod.op (poly_peval r xs x) x)` by
    metis_tac[poly_mult_poly] >>
  `poly_eval (PolyModRing r m) (MAP (\c. poly_chop r [c]) xs)
     (poly_mod r x m) = poly_mod r (poly_peval r xs x) m` by metis_tac[] >>
  `poly_mod r
     ((PolyRing r).prod.op (poly_mod r (poly_peval r xs x) m)
                          (poly_mod r x m)) m =
   poly_mod r ((PolyRing r).prod.op (poly_peval r xs x) x) m` by
    metis_tac[poly_mod_mult] >>
  `poly_mod r (poly_chop r [h]) m = poly_chop r [h]` by
    metis_tac[extension_const_mod] >>
  `poly_mod r
     ((PolyRing r).sum.op (poly_chop r [h])
       (poly_mod r ((PolyRing r).prod.op (poly_peval r xs x) x) m)) m =
   poly_mod r
     ((PolyRing r).sum.op (poly_chop r [h])
       ((PolyRing r).prod.op (poly_peval r xs x) x)) m` by
    metis_tac[poly_mod_add] >>
  ASM_SIMP_TAC std_ss
    [MAP, poly_eval_def, poly_peval_def,
     extension_quotient_ops, poly_cmult_one] >>
  ASM_SIMP_TAC std_ss [poly_ring_ids, poly_chop_def, zero_poly_def]
QED

Theorem extension_shift_length_bound:
  !r xs n. LENGTH (poly_shift r xs n) <= LENGTH xs+n
Proof
  rpt gen_tac >> Cases_on `xs = []`
  >- simp[poly_shift_of_zero] >>
  metis_tac[poly_shift_length, poly_zero, LESS_EQ_REFL]
QED

Theorem extension_shift_product:
  !r m xs n.
    Ring r /\ r.prod.id <> r.sum.id /\ poly_monic r m /\
    1 < poly_deg r m /\ Weak r xs /\
    LENGTH xs+n <= poly_deg r m /\ n < poly_deg r m ==>
    (PolyModRing r m).prod.op (poly_chop r xs)
      ((PolyModRing r m).prod.exp X n) =
    poly_shift r (poly_chop r xs) n
Proof
  rpt strip_tac >>
  `0 < poly_deg r m /\ poly_deg r m <> 0` by decide_tac >>
  `ulead m` by metis_tac[poly_monic_ulead] >>
  `Poly r X /\ Poly r (poly_chop r xs) /\
   Poly r ((PolyRing r).prod.exp X n)` by
    metis_tac[poly_X, poly_chop_weak_poly, poly_X_exp] >>
  `X IN (PolyModRing r m).carrier` by
    ASM_SIMP_TAC std_ss [poly_mod_ring_element, poly_deg_X] >>
  `(PolyModRing r m).prod.exp X n = (PolyRing r).prod.exp X n` by
    metis_tac[poly_mod_ring_exp, poly_mod_less, poly_deg_X_exp] >>
  `(PolyRing r).prod.op (poly_chop r xs) ((PolyRing r).prod.exp X n) =
   poly_shift r (poly_chop r xs) n` by
    metis_tac[poly_X_exp_n, poly_mult_shift, poly_mult_rone,
              poly_one, poly_one_poly] >>
  `Weak r (poly_shift r xs n) /\
   LENGTH (poly_shift r xs n) <= poly_deg r m` by
    metis_tac[poly_shift_weak, extension_shift_length_bound, LESS_EQ_TRANS] >>
  ASM_SIMP_TAC std_ss [extension_quotient_ops] >>
  ONCE_REWRITE_TAC[GSYM poly_chop_shift] >>
  match_mp_tac extension_short_mod >> ASM_REWRITE_TAC[]
QED

Theorem extension_const_frobenius:
  !p m c.
    prime p /\ poly_monic (GF p) m /\ 0 < poly_deg (GF p) m /\ c < p ==>
    (PolyModRing (GF p) m).prod.exp (poly_chop (GF p) [c]) p =
      poly_chop (GF p) [c]
Proof
  rpt strip_tac >> `1 < p` by metis_tac[dividesTheory.ONE_LT_PRIME] >>
  `Ring (GF p) /\ Ring (PolyModRing (GF p) m) /\
   RingHomo (\c. poly_chop (GF p) [c]) (GF p) (PolyModRing (GF p) m)` by
    metis_tac[extension_constant_homo, GF_ring,
              poly_mod_ring_ring, poly_monic_ulead] >>
  `c IN (GF p).carrier /\ FiniteField (GF p) /\
   CARD (GF p).carrier = p` by simp[GF_eval, GF_finite_field, GF_card] >>
  `(GF p).prod.exp c p = c` by metis_tac[finite_field_fermat_thm] >>
  mp_tac (Q.ISPECL
    [`GF p`, `PolyModRing (GF p) m`, `\c. poly_chop (GF p) [c]`]
    ring_homo_exp) >>
  ASM_SIMP_TAC std_ss [] >>
  disch_then (qspec_then `c` mp_tac) >> ASM_SIMP_TAC std_ss [] >>
  disch_then (qspec_then `p` mp_tac) >> ASM_SIMP_TAC std_ss [] >>
  metis_tac[]
QED

Theorem extension_weak_eval_homo:
  !r s f xs x.
    Ring r /\ Ring s /\ RingHomo f r s /\ Weak r xs /\ x IN r.carrier ==>
    f (poly_eval r xs x) = poly_eval s (MAP f xs) (f x)
Proof
  gen_tac >> gen_tac >> gen_tac >> Induct_on `xs` >> rpt strip_tac
  >- ASM_SIMP_TAC std_ss [MAP, poly_eval_def, ring_homo_zero] >>
  `h IN r.carrier /\ Weak r xs` by fs[weak_cons] >>
  `poly_eval r xs x IN r.carrier` by metis_tac[weak_eval_element] >>
  `r.prod.op (poly_eval r xs x) x IN r.carrier` by
    metis_tac[ring_mult_element] >>
  ASM_SIMP_TAC std_ss [MAP, poly_eval_def, ring_homo_add, ring_homo_mult] >>
  metis_tac[ring_homo_add, ring_homo_mult]
QED

Theorem extension_eval_twelve:
  !r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 w.
    Ring r /\
    EVERY (\c. c IN r.carrier) [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11] /\
    w IN r.carrier ==>
    poly_eval r [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11] w =
    FOLDL r.sum.op c0
      [r.prod.op c1 w;
       r.prod.op c2 (r.prod.exp w 2);
       r.prod.op c3 (r.prod.exp w 3);
       r.prod.op c4 (r.prod.exp w 4);
       r.prod.op c5 (r.prod.exp w 5);
       r.prod.op c6 (r.prod.exp w 6);
       r.prod.op c7 (r.prod.exp w 7);
       r.prod.op c8 (r.prod.exp w 8);
       r.prod.op c9 (r.prod.exp w 9);
       r.prod.op c10 (r.prod.exp w 10);
       r.prod.op c11 (r.prod.exp w 11)]
Proof
  rpt strip_tac >>
  `c0 IN r.carrier /\ c1 IN r.carrier /\ c2 IN r.carrier /\
   c3 IN r.carrier /\ c4 IN r.carrier /\ c5 IN r.carrier /\
   c6 IN r.carrier /\ c7 IN r.carrier /\ c8 IN r.carrier /\
   c9 IN r.carrier /\ c10 IN r.carrier /\ c11 IN r.carrier` by fs[EVERY_DEF] >>
  CONV_TAC
    (LAND_CONV (RATOR_CONV (RAND_CONV (REWRITE_CONV [GSYM SNOC])))) >>
  ASM_SIMP_TAC std_ss
    [weak_eval_snoc, weak_snoc, Weak_def, LENGTH_SNOC, LENGTH,
     poly_eval_def, FOLDL, ring_exp_0, ring_exp_1,
     ring_mult_rone, ring_add_lzero]
QED

Theorem extension_sum_chops:
  !r m xs ys.
    Ring r /\ poly_monic r m /\ 0 < poly_deg r m /\
    Weak r xs /\ Weak r ys /\
    LENGTH xs <= poly_deg r m /\ LENGTH ys <= poly_deg r m ==>
    (PolyModRing r m).sum.op (poly_chop r xs) (poly_chop r ys) =
      poly_chop r (weak_add r xs ys)
Proof
  rpt strip_tac >>
  `Weak r (weak_add r xs ys)` by metis_tac[weak_add_weak] >>
  `LENGTH (weak_add r xs ys) <= poly_deg r m` by
    (ASM_SIMP_TAC std_ss [weak_add_length, MAX_DEF] >>
     COND_CASES_TAC >> ASM_REWRITE_TAC[]) >>
  `poly_chop r (weak_add r (poly_chop r xs) (poly_chop r ys)) =
   poly_chop r (weak_add r xs ys)` by metis_tac[poly_chop_add_chop] >>
  ASM_SIMP_TAC std_ss [extension_quotient_ops, poly_add_def] >>
  match_mp_tac extension_short_mod >> ASM_REWRITE_TAC[]
QED

Theorem extension_bounded_decode_rep:
  !p xs.
    1 < p /\ Weak (GF p) xs /\ LENGTH xs <= 12 ==>
    fp12_rep p (bls12381$list_to_poly12 xs) (poly_chop (GF p) xs)
Proof
  rpt strip_tac >>
  `Poly (GF p) (poly_chop (GF p) xs) /\
   poly_deg (GF p) (poly_chop (GF p) xs) < 12` by
    metis_tac[poly_chop_weak_poly, extension_chop_degree_bound,
              DECIDE ``(0:num) < 12``] >>
  `fp12_of_tuple p (bls12381$list_to_poly12 xs) = poly_chop (GF p) xs` by
    metis_tac[fp12_of_list_to_poly12] >>
  `EVERY (\c. c < p) (fp12_coeffs (bls12381$list_to_poly12 xs))` by
    metis_tac[fp12_of_tuple_canonical_iff] >>
  ASM_SIMP_TAC std_ss [fp12_rep_def]
QED

Theorem extension_sparse_shift_product:
  !p m a b n.
    1 < p /\ poly_monic (GF p) m /\ poly_deg (GF p) m = 12 /\
    a < p /\ b < p /\ n <= 5 ==>
    (PolyModRing (GF p) m).prod.op
      (poly_chop (GF p) [a;0;0;0;0;0;b])
      ((PolyModRing (GF p) m).prod.exp [0;1] n) =
    poly_shift (GF p) (poly_chop (GF p) [a;0;0;0;0;0;b]) n
Proof
  rpt strip_tac >> `0 < p /\ 7+n <= 12 /\ n < 12` by decide_tac >>
  `Ring (GF p) /\ (GF p).prod.id <> (GF p).sum.id` by
    simp[GF_ring, GF_eval, GF_one] >>
  mp_tac (Q.ISPECL
    [`GF p`, `m:num list`, `[a:num;0;0;0;0;0;b]`, `n:num`]
    extension_shift_product) >>
  ASM_SIMP_TAC std_ss
    [poly_X_def, GF_eval, GF_one, weak_def_alt, EVERY_DEF, LENGTH]
QED

Theorem extension_sparse_rep:
  !p m a b n.
    1 < p /\ poly_monic (GF p) m /\ poly_deg (GF p) m = 12 /\
    a < p /\ b < p /\ n <= 5 ==>
    fp12_rep p
      (bls12381$list_to_poly12 (poly_shift (GF p) [a;0;0;0;0;0;b] n))
      ((PolyModRing (GF p) m).prod.op
        (poly_chop (GF p) [a;0;0;0;0;0;b])
        ((PolyModRing (GF p) m).prod.exp [0;1] n))
Proof
  rpt strip_tac >> `0 < p /\ 7+n <= 12` by decide_tac >>
  `Ring (GF p) /\ Weak (GF p) [a;0;0;0;0;0;b]` by
    simp[GF_ring, weak_def_alt, GF_eval] >>
  `Weak (GF p) (poly_shift (GF p) [a;0;0;0;0;0;b] n) /\
   LENGTH (poly_shift (GF p) [a;0;0;0;0;0;b] n) <= 12` by
    (conj_tac >- metis_tac[poly_shift_weak] >>
     `LENGTH [a:num;0;0;0;0;0;b] = 7` by simp_tac std_ss [LENGTH] >>
     metis_tac[extension_shift_length_bound, LESS_EQ_TRANS]) >>
  `fp12_rep p
     (bls12381$list_to_poly12 (poly_shift (GF p) [a;0;0;0;0;0;b] n))
     (poly_chop (GF p) (poly_shift (GF p) [a;0;0;0;0;0;b] n))` by
    metis_tac[extension_bounded_decode_rep] >>
  metis_tac[extension_sparse_shift_product, poly_chop_shift]
QED

Theorem extension_map_constant_frobenius:
  !p m xs.
    prime p /\ poly_monic (GF p) m /\ 0 < poly_deg (GF p) m /\
    EVERY (\c. c < p) xs ==>
    MAP (\x. (PolyModRing (GF p) m).prod.exp x p)
      (MAP (\c. poly_chop (GF p) [c]) xs) =
    MAP (\c. poly_chop (GF p) [c]) xs
Proof
  gen_tac >> gen_tac >> Induct_on `xs` >> rpt strip_tac
  >- simp_tac std_ss [MAP] >>
  `h < p /\ EVERY (\c. c < p) xs` by fs[EVERY_DEF] >>
  ASM_SIMP_TAC std_ss [MAP, extension_const_frobenius] >>
  metis_tac[]
QED

Theorem extension_sparse_decode_small:
  bls12381$list_to_poly12 (poly_shift (GF p) [a;0;0;0;0;0;b] 0) =
    (a,0,0,0,0,0,b,0,0,0,0,0) /\
  bls12381$list_to_poly12 (poly_shift (GF p) [a;0;0;0;0;0;b] 1) =
    (0,a,0,0,0,0,0,b,0,0,0,0) /\
  bls12381$list_to_poly12 (poly_shift (GF p) [a;0;0;0;0;0;b] 2) =
    (0,0,a,0,0,0,0,0,b,0,0,0) /\
  bls12381$list_to_poly12 (poly_shift (GF p) [a;0;0;0;0;0;b] 3) =
    (0,0,0,a,0,0,0,0,0,b,0,0)
Proof
  EVAL_TAC
QED

val extension_GF_X = ``poly_shift (GF p) (PolyRing (GF p)).prod.id 1``;

Theorem extension_fp12_horner:
  !p m t.
    1 < p /\ poly_monic (GF p) m /\ poly_deg (GF p) m = 12 /\
    EVERY (\c. c < p) (fp12_coeffs t) ==>
    poly_eval (PolyModRing (GF p) m)
      (MAP (\c. poly_chop (GF p) [c]) (fp12_coeffs t)) [0;1] =
    fp12_of_tuple p t
Proof
  rpt strip_tac >>
  `Ring (GF p) /\ (GF p).prod.id <> (GF p).sum.id /\
   Weak (GF p) (fp12_coeffs t)` by simp[GF_ring, GF_eval, GF_one, weak_def_alt] >>
  `^extension_GF_X = [0;1]` by
    ASM_SIMP_TAC std_ss [poly_X_def, GF_eval, GF_one] >>
  `Poly (GF p) ^extension_GF_X /\
   Poly (GF p) (poly_chop (GF p) (fp12_coeffs t))` by
    metis_tac[poly_X, poly_chop_weak_poly] >>
  `poly_peval (GF p) (fp12_coeffs t) ^extension_GF_X =
   poly_chop (GF p) (fp12_coeffs t)` by
    metis_tac[weak_peval_chop, poly_peval_by_X] >>
  `0 < poly_deg (GF p) m` by decide_tac >>
  `Weak (GF p) [0;1] /\ poly_chop (GF p) [0;1] = [0;1]` by
    metis_tac[poly_is_weak, poly_chop_poly] >>
  `poly_mod (GF p) (poly_chop (GF p) [0;1]) m =
   poly_chop (GF p) [0;1]` by
    (match_mp_tac extension_short_mod >> ASM_SIMP_TAC std_ss [LENGTH]) >>
  `poly_mod (GF p) ^extension_GF_X m = ^extension_GF_X` by metis_tac[] >>
  `poly_mod (GF p) (poly_chop (GF p) (fp12_coeffs t)) m =
   poly_chop (GF p) (fp12_coeffs t)` by
    (match_mp_tac extension_short_mod >>
     ASM_SIMP_TAC std_ss [fp12_coeffs_length]) >>
  mp_tac (ISPECL
    [``GF p``, ``m:num list``, ``fp12_coeffs t``, extension_GF_X]
    extension_quotient_peval) >>
  ASM_SIMP_TAC std_ss [fp12_of_tuple_def]
QED

Theorem extension_constant_list_weak:
  !p m xs.
    1 < p /\ poly_monic (GF p) m /\ 0 < poly_deg (GF p) m /\
    EVERY (\c. c < p) xs ==>
    Weak (PolyModRing (GF p) m) (MAP (\c. poly_chop (GF p) [c]) xs)
Proof
  rpt strip_tac >> `Ring (GF p)` by simp[GF_ring] >>
  REWRITE_TAC[weak_def_alt, EVERY_MAP, EVERY_MEM] >>
  qx_gen_tac `c` >> strip_tac >> BETA_TAC >>
  match_mp_tac extension_const_carrier >>
  ASM_SIMP_TAC std_ss [GF_eval] >> fs[EVERY_MEM]
QED

(* Coordinate scaling under Frobenius uses only the field inclusion and
   the scale's power equation; BN's direct-W and BLS's inverse-W twists
   instantiate the same calculation with their own certified scales. *)
Theorem extension_scale_frobenius_coordinate:
  !(r:'a ring) (s:'b ring) f u v x p n.
    Field r /\ Field s /\ FieldHomo f r s /\
    u IN r.carrier /\ v IN s.carrier /\ x IN r.carrier /\
    s.prod.exp v p = s.prod.op v (f u) ==>
    s.prod.op (s.prod.exp v n)
      (f (r.prod.op (r.prod.exp u n) (r.prod.exp x p))) =
    s.prod.exp (s.prod.op (s.prod.exp v n) (f x)) p
Proof
  rpt strip_tac >>
  `f u IN s.carrier /\ f x IN s.carrier` by
    metis_tac[field_homo_element] >>
  `Ring r /\ Ring s` by metis_tac[field_is_ring] >>
  map_every (assume_tac o Q.SPECL [`r`, `s`, `f`])
    [field_homo_mult, field_homo_exp] >>
  ASM_SIMP_TAC std_ss [field_exp_element, ring_mult_exp] >>
  `s.prod.exp (s.prod.exp v n) p = s.prod.exp (s.prod.exp v p) n` by
    ASM_SIMP_TAC std_ss [GSYM ring_exp_mult, MULT_COMM] >>
  ASM_REWRITE_TAC[] >>
  ASM_SIMP_TAC std_ss [ring_mult_exp, field_mult_assoc, field_exp_element]
QED

(* Images of actual curve-group embeddings supply the closed sources used
   by both pairing families.  Closure is inherited, not reproved from the
   coordinate formula of each embedding. *)
Theorem extension_curve_image_closed:
  ShortWeierstrassCurve (r:'a ring) a b /\ Group g /\
  GroupHomo E g (sw_group r a b) ==>
  (!P. P IN IMAGE E g.carrier ==> sw_on_curve r a b P) /\
  (!P Q. P IN IMAGE E g.carrier /\ Q IN IMAGE E g.carrier ==>
    sw_add r a b P Q IN IMAGE E g.carrier) /\
  (!P. P IN IMAGE E g.carrier ==> sw_neg r P IN IMAGE E g.carrier)
Proof
  strip_tac >>
  `Group (sw_group r a b)` by metis_tac[short_weierstrass_group] >>
  `!P. P IN g.carrier ==> E P IN sw_points r a b` by
    metis_tac[group_homo_element, sw_group_carrier] >>
  `!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    E (g.op P Q) = sw_add r a b (E P) (E Q)` by
    metis_tac[GroupHomo_def, sw_group_op] >>
  `!P. P IN g.carrier ==> E (g.inv P) = sw_neg r (E P)` by
    metis_tac[group_homo_inv, sw_group_inv] >>
  rw[pred_setTheory.IN_IMAGE] >>
  metis_tac[sw_points_member, group_op_element, group_inv_element]
QED

(* Projective decoding commutes with field maps and nonzero rescaling.
   The zero denominator remains the existing infinity convention. *)
Theorem extension_projective_map_decode:
  !r s f x y z.
    Field r /\ Field s /\ FieldHomo f r s /\
    x IN r.carrier /\ y IN r.carrier /\ z IN r.carrier ==>
    sw_projective_to_point s (f x,f y,f z) =
    sw_map_point f (sw_projective_to_point r (x,y,z))
Proof
  rpt strip_tac >>
  `(f z = s.sum.id) <=> (z = r.sum.id)` by
    metis_tac[fieldMapTheory.field_homo_eq_zero] >>
  Cases_on `z = r.sum.id`
  >- ASM_SIMP_TAC std_ss [sw_projective_to_point_def, sw_map_point_def] >>
  `z IN ring_nonzero r` by ASM_SIMP_TAC std_ss [field_nonzero_eq] >>
  `(Invertibles r.prod).inv z IN r.carrier` by metis_tac[field_inv_element] >>
  `f ((Invertibles r.prod).inv z) = (Invertibles s.prod).inv (f z)` by
    metis_tac[fieldMapTheory.field_homo_inv] >>
  `f (r.prod.op x ((Invertibles r.prod).inv z)) =
     s.prod.op (f x) ((Invertibles s.prod).inv (f z)) /\
   f (r.prod.op y ((Invertibles r.prod).inv z)) =
     s.prod.op (f y) ((Invertibles s.prod).inv (f z))` by
    metis_tac[fieldMapTheory.field_homo_mult] >>
  ASM_SIMP_TAC std_ss [sw_projective_to_point_def, sw_map_point_def]
QED

Theorem extension_projective_point_scale_decode:
  !r u x y z.
    Field r /\ u IN r.carrier /\
    x IN r.carrier /\ y IN r.carrier /\ z IN r.carrier ==>
    sw_projective_to_point r
      (r.prod.op (r.prod.exp u 2) x,r.prod.op (r.prod.exp u 3) y,z) =
    sw_scale_point r u (sw_projective_to_point r (x,y,z))
Proof
  rpt strip_tac >> Cases_on `z = r.sum.id`
  >- ASM_SIMP_TAC std_ss [sw_projective_to_point_def, sw_scale_point_def] >>
  `z IN ring_nonzero r` by ASM_SIMP_TAC std_ss [field_nonzero_eq] >>
  `(Invertibles r.prod).inv z IN r.carrier /\
   r.prod.exp u 2 IN r.carrier /\ r.prod.exp u 3 IN r.carrier` by
    metis_tac[field_inv_element, field_exp_element] >>
  ASM_SIMP_TAC std_ss
    [sw_projective_to_point_def, sw_scale_point_def, field_mult_assoc]
QED

Theorem extension_fp12_frobenius_horner:
  !p m t.
    prime p /\ poly_monic (GF p) m /\ poly_deg (GF p) m = 12 /\
    char (PolyModRing (GF p) m) = p /\
    [0;1] IN (PolyModRing (GF p) m).carrier /\
    EVERY (\c. c < p) (fp12_coeffs t) ==>
    (PolyModRing (GF p) m).prod.exp (fp12_of_tuple p t) p =
    poly_eval (PolyModRing (GF p) m)
      (MAP (\c. poly_chop (GF p) [c]) (fp12_coeffs t))
      ((PolyModRing (GF p) m).prod.exp [0;1] p)
Proof
  rpt strip_tac >> `1 < p` by metis_tac[dividesTheory.ONE_LT_PRIME] >>
  `0 < p /\ 0 < poly_deg (GF p) m /\ poly_deg (GF p) m <> 0` by decide_tac >>
  `Ring (PolyModRing (GF p) m)` by
    metis_tac[poly_mod_ring_ring, poly_monic_ulead, GF_ring] >>
  `RingHomo (\x. (PolyModRing (GF p) m).prod.exp x p)
     (PolyModRing (GF p) m) (PolyModRing (GF p) m)` by
    metis_tac[ring_char_prime_endo, RingEndo_def] >>
  `Weak (PolyModRing (GF p) m)
     (MAP (\c. poly_chop (GF p) [c]) (fp12_coeffs t))` by
    metis_tac[extension_constant_list_weak] >>
  mp_tac (Q.ISPECL
    [`PolyModRing (GF p) m`, `PolyModRing (GF p) m`,
     `\x. (PolyModRing (GF p) m).prod.exp x p`,
     `MAP (\c. poly_chop (GF p) [c]) (fp12_coeffs t)`, `[0n;1]`]
    extension_weak_eval_homo) >>
  ASM_SIMP_TAC std_ss [extension_fp12_horner, extension_map_constant_frobenius]
QED

Theorem fp12_rep_bn254_twist_x:
  fp2_rep bn254_p (a,b) q ==>
  fp12_rep bn254_p (bn254$poly12_twist_x (a,b))
    (bn254_fp12.prod.op (bn254_fp2_to_fp12 q)
      (bn254_fp12.prod.exp bn254_fp12_w 2))
Proof
  strip_tac >>
  `a < bn254_p /\ b < bn254_p /\ q = fp2_of_pair bn254_p (a,b)` by
    fs[fp2_rep_def] >>
  `0 < bn254_p /\ 1 < bn254_p` by simp[bn254_p_def] >>
  `bn254$fsub a (bn254$fmul 9 b) =
   (a+b*(bn254_p-9)) MOD bn254_p` by
    metis_tac[extension_bn_substitution_coeff] >>
  `bn254_fp2_to_fp12 q =
   poly_chop (GF bn254_p) [(a+b*(bn254_p-9)) MOD bn254_p;0;0;0;0;0;b]` by
    metis_tac[extension_bn_fp2_image] >>
  mp_tac (Q.SPECL
    [`bn254_p`, `bn254_fp12_poly`, `(a+b*(bn254_p-9)) MOD bn254_p`, `b`, `2n`]
    extension_sparse_rep) >>
  ASM_SIMP_TAC std_ss
    [bn254Degree12CertificateTheory.bn254_fp12_poly_monic,
     bn254Degree12CertificateTheory.bn254_fp12_poly_degree, MOD_LESS,
     bn254Theory.poly12_twist_x_def, LET_THM, extension_sparse_decode_small,
     pairingDegree12FieldsTheory.bn254_fp12_def, bn254_fp12_w_def]
QED

Theorem fp12_rep_bn254_twist_y:
  fp2_rep bn254_p (a,b) q ==>
  fp12_rep bn254_p (bn254$poly12_twist_y (a,b))
    (bn254_fp12.prod.op (bn254_fp2_to_fp12 q)
      (bn254_fp12.prod.exp bn254_fp12_w 3))
Proof
  strip_tac >>
  `a < bn254_p /\ b < bn254_p /\ q = fp2_of_pair bn254_p (a,b)` by
    fs[fp2_rep_def] >>
  `0 < bn254_p /\ 1 < bn254_p` by simp[bn254_p_def] >>
  `bn254$fsub a (bn254$fmul 9 b) =
   (a+b*(bn254_p-9)) MOD bn254_p` by
    metis_tac[extension_bn_substitution_coeff] >>
  `bn254_fp2_to_fp12 q =
   poly_chop (GF bn254_p) [(a+b*(bn254_p-9)) MOD bn254_p;0;0;0;0;0;b]` by
    metis_tac[extension_bn_fp2_image] >>
  mp_tac (Q.SPECL
    [`bn254_p`, `bn254_fp12_poly`, `(a+b*(bn254_p-9)) MOD bn254_p`, `b`, `3n`]
    extension_sparse_rep) >>
  ASM_SIMP_TAC std_ss
    [bn254Degree12CertificateTheory.bn254_fp12_poly_monic,
     bn254Degree12CertificateTheory.bn254_fp12_poly_degree, MOD_LESS,
     bn254Theory.poly12_twist_y_def, LET_THM, extension_sparse_decode_small,
     pairingDegree12FieldsTheory.bn254_fp12_def, bn254_fp12_w_def]
QED

Theorem extension_projective_scale_decode:
  !r k x y z.
    Field r /\ k IN r.carrier /\ k <> r.sum.id /\
    x IN r.carrier /\ y IN r.carrier /\ z IN r.carrier ==>
    sw_projective_to_point r (sw_projective_scale r k (x,y,z)) =
    sw_projective_to_point r (x,y,z)
Proof
  rpt strip_tac >> Cases_on `z = r.sum.id`
  >- ASM_SIMP_TAC std_ss
       [sw_projective_scale_def, sw_projective_to_point_def, field_mult_rzero] >>
  `k IN ring_nonzero r /\ z IN ring_nonzero r` by
    ASM_SIMP_TAC std_ss [field_nonzero_eq] >>
  `r.prod.op k z <> r.sum.id` by metis_tac[field_mult_eq_zero] >>
  `r.prod.op (r.prod.op k x) ((Invertibles r.prod).inv (r.prod.op k z)) =
     r.prod.op x ((Invertibles r.prod).inv z) /\
   r.prod.op (r.prod.op k y) ((Invertibles r.prod).inv (r.prod.op k z)) =
     r.prod.op y ((Invertibles r.prod).inv z)` by
    metis_tac[field_div_cancel, field_div_def] >>
  ASM_SIMP_TAC std_ss [sw_projective_scale_def, sw_projective_to_point_def]
QED

Theorem extension_projective_inverse_twist_decode:
  !r u x y z.
    Field r /\ u IN r.carrier /\ u <> r.sum.id /\
    x IN r.carrier /\ y IN r.carrier /\ z IN r.carrier ==>
    sw_projective_to_point r (r.prod.op x u,y,r.prod.op z (r.prod.exp u 3)) =
    sw_scale_point r (r.prod.inv u) (sw_projective_to_point r (x,y,z))
Proof
  rpt strip_tac >>
  `u IN ring_nonzero r` by ASM_SIMP_TAC std_ss [field_nonzero_eq] >>
  `(Invertibles r.prod).inv u = r.prod.inv u` by
    metis_tac[shortWeierstrassGroupTheory.sw_field_prod_inv_eq] >>
  `r.prod.inv u IN r.carrier /\ r.prod.op u (r.prod.inv u) = r.prod.id` by
    metis_tac[field_inv_element, field_mult_rinv] >>
  `r.prod.exp u 2 IN r.carrier /\ r.prod.exp u 3 IN r.carrier /\
   r.prod.exp (r.prod.inv u) 2 IN r.carrier /\
   r.prod.exp (r.prod.inv u) 3 IN r.carrier` by metis_tac[field_exp_element] >>
  `r.prod.op (r.prod.exp u 2) (r.prod.exp (r.prod.inv u) 2) = r.prod.id /\
   r.prod.op (r.prod.exp u 3) (r.prod.exp (r.prod.inv u) 3) = r.prod.id` by
    metis_tac[field_mult_exp, field_one_exp] >>
  `r.prod.exp u 3 = r.prod.op u (r.prod.exp u 2)` by metis_tac[field_exp_small] >>
  `r.prod.op (r.prod.exp u 3) (r.prod.exp (r.prod.inv u) 2) = u` by
    metis_tac[field_mult_assoc, field_mult_rone] >>
  `r.prod.op (r.prod.exp u 3)
     (r.prod.op (r.prod.exp (r.prod.inv u) 2) x) = r.prod.op x u` by
    metis_tac[field_mult_assoc, field_mult_comm] >>
  `r.prod.op (r.prod.exp u 3)
     (r.prod.op (r.prod.exp (r.prod.inv u) 3) y) = y` by
    metis_tac[field_mult_assoc, field_mult_lone] >>
  `r.prod.op (r.prod.exp u 3) z = r.prod.op z (r.prod.exp u 3)` by
    metis_tac[field_mult_comm] >>
  `sw_projective_scale r (r.prod.exp u 3)
     (r.prod.op (r.prod.exp (r.prod.inv u) 2) x,
      r.prod.op (r.prod.exp (r.prod.inv u) 3) y,z) =
   (r.prod.op x u,y,r.prod.op z (r.prod.exp u 3))` by
    ASM_SIMP_TAC std_ss [sw_projective_scale_def] >>
  `r.prod.exp u 3 <> r.sum.id` by
    metis_tac[field_exp_nonzero, field_nonzero_eq] >>
  `r.prod.op (r.prod.exp (r.prod.inv u) 2) x IN r.carrier /\
   r.prod.op (r.prod.exp (r.prod.inv u) 3) y IN r.carrier` by
    metis_tac[field_mult_element] >>
  irule EQ_TRANS >>
  qexists_tac `sw_projective_to_point r
    (r.prod.op (r.prod.exp (r.prod.inv u) 2) x,
     r.prod.op (r.prod.exp (r.prod.inv u) 3) y,z)` >>
  conj_tac
  >- (qpat_x_assum `sw_projective_scale _ _ _ = _` (SUBST1_TAC o SYM) >>
      match_mp_tac extension_projective_scale_decode >> ASM_REWRITE_TAC[]) >>
  match_mp_tac extension_projective_point_scale_decode >> ASM_REWRITE_TAC[]
QED

Theorem extension_bls_component_rep:
  !a b q n.
    fp2_rep bls12381_p (a,b) q /\ n <= 5 ==>
    fp12_rep bls12381_p
      (bls12381$list_to_poly12
        (poly_shift (GF bls12381_p) [bls12381$fsub a b;0;0;0;0;0;b] n))
      (bls12381_fp12.prod.op (bls12381_fp2_to_fp12 q)
        (bls12381_fp12.prod.exp bls12381_fp12_w n))
Proof
  rpt strip_tac >>
  `a < bls12381_p /\ b < bls12381_p /\
   q = fp2_of_pair bls12381_p (a,b)` by fs[fp2_rep_def] >>
  `0 < bls12381_p /\ 1 < bls12381_p` by simp[bls12381_p_def] >>
  `bls12381$fsub a b = (a+b*(bls12381_p-1)) MOD bls12381_p` by
    metis_tac[extension_bls_substitution_coeff] >>
  `bls12381_fp2_to_fp12 q = poly_chop (GF bls12381_p)
    [(a+b*(bls12381_p-1)) MOD bls12381_p;0;0;0;0;0;b]` by
    metis_tac[extension_bls_fp2_image] >>
  mp_tac (Q.SPECL
    [`bls12381_p`, `bls12381_fp12_poly`,
     `(a+b*(bls12381_p-1)) MOD bls12381_p`, `b`, `n`]
    extension_sparse_rep) >>
  ASM_SIMP_TAC std_ss
    [bls12381Degree12CertificateTheory.bls12381_fp12_poly_monic,
     bls12381Degree12CertificateTheory.bls12381_fp12_poly_degree,
     MOD_LESS, pairingDegree12FieldsTheory.bls12381_fp12_def,
     bls12381_fp12_w_def]
QED

Theorem extension_bls_fp2_zero:
  fp2_rep bls12381_p (a,b) q ==>
  (((a,b) = bls12381$f2zero) <=> q = bls12381_fp2.sum.id)
Proof
  rw[fp2_rep_def, bls12381Theory.f2zero_def, bls12381_fp2_def,
     poly_mod_ring_ids, poly_zero] >>
  metis_tac[fp2_of_pair_injective, fp2_of_pair_zero]
QED

Theorem fp12_rep_bls12381_twist_coordinates:
  fp2_rep bls12381_p (x0,x1) x /\ fp2_rep bls12381_p (y0,y1) y /\
  fp2_rep bls12381_p (z0,z1) z /\
  bls12381$twist ((x0,x1),(y0,y1),(z0,z1)) = (tx,ty,tz) ==>
  if z = bls12381_fp2.sum.id then
    tx = bls12381$poly12_zero /\ ty = bls12381$poly12_zero /\
    tz = bls12381$poly12_zero
  else
    fp12_rep bls12381_p tx
      (bls12381_fp12.prod.op (bls12381_fp2_to_fp12 x) bls12381_fp12_w) /\
    fp12_rep bls12381_p ty (bls12381_fp2_to_fp12 y) /\
    fp12_rep bls12381_p tz
      (bls12381_fp12.prod.op (bls12381_fp2_to_fp12 z)
        (bls12381_fp12.prod.exp bls12381_fp12_w 3))
Proof
  strip_tac >>
  `Field bls12381_fp2 /\ Field bls12381_fp12 /\ Ring bls12381_fp12` by
    metis_tac[FiniteField_def, field_is_ring,
              bls12381_fp2_finite_field, bls12381_fp12_finite_field] >>
  `x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier /\
   z IN bls12381_fp2.carrier` by metis_tac[fp2_rep_bls12381_carrier] >>
  `bls12381_fp2_to_fp12 x IN bls12381_fp12.carrier /\
   bls12381_fp2_to_fp12 y IN bls12381_fp12.carrier /\
   bls12381_fp2_to_fp12 z IN bls12381_fp12.carrier` by
    metis_tac[fieldMapTheory.field_homo_element,
              bls12381_fp2_to_fp12_field_homo] >>
  `bls12381_fp12_w IN bls12381_fp12.carrier` by
    metis_tac[bls12381_fp12_w_member] >>
  `((z0,z1) = bls12381$f2zero) <=> z = bls12381_fp2.sum.id` by
    metis_tac[extension_bls_fp2_zero] >>
  Cases_on `z = bls12381_fp2.sum.id`
  >- fs[bls12381Theory.twist_def, LET_THM] >>
  fs[bls12381Theory.twist_def, LET_THM] >>
  mp_tac (Q.SPECL [`x0:num`, `x1:num`, `x:num list`, `1n`]
                 extension_bls_component_rep) >>
  mp_tac (Q.SPECL [`y0:num`, `y1:num`, `y:num list`, `0n`]
                 extension_bls_component_rep) >>
  mp_tac (Q.SPECL [`z0:num`, `z1:num`, `z:num list`, `3n`]
                 extension_bls_component_rep) >>
  ASM_SIMP_TAC std_ss
    [extension_sparse_decode_small, ring_exp_0, ring_exp_1, ring_mult_rone] >>
  metis_tac[]
QED

(* The executable infinity branch is an all-zero triple. It decodes to
   infinity, but it is not a valid native projective representative. *)
Theorem fp12_rep_bls12381_twist:
  fp2_rep bls12381_p (x0,x1) x /\ fp2_rep bls12381_p (y0,y1) y /\
  fp2_rep bls12381_p (z0,z1) z /\
  bls12381$twist ((x0,x1),(y0,y1),(z0,z1)) = (tx,ty,tz) ==>
  ?X Y Z.
    fp12_rep bls12381_p tx X /\ fp12_rep bls12381_p ty Y /\
    fp12_rep bls12381_p tz Z /\
    sw_projective_to_point bls12381_fp12 (X,Y,Z) =
      bls12381_twist_embedding (sw_projective_to_point bls12381_fp2 (x,y,z))
Proof
  strip_tac >>
  `Field bls12381_fp2 /\ Field bls12381_fp12` by
    metis_tac[FiniteField_def, bls12381_fp2_finite_field,
              bls12381_fp12_finite_field] >>
  `x IN bls12381_fp2.carrier /\ y IN bls12381_fp2.carrier /\
   z IN bls12381_fp2.carrier` by metis_tac[fp2_rep_bls12381_carrier] >>
  `bls12381_fp2_to_fp12 x IN bls12381_fp12.carrier /\
   bls12381_fp2_to_fp12 y IN bls12381_fp12.carrier /\
   bls12381_fp2_to_fp12 z IN bls12381_fp12.carrier` by
    metis_tac[fieldMapTheory.field_homo_element,
              bls12381_fp2_to_fp12_field_homo] >>
  `bls12381_fp12_w IN bls12381_fp12.carrier /\
   bls12381_fp12_w <> bls12381_fp12.sum.id` by
    metis_tac[bls12381_fp12_w_member] >>
  `if z = bls12381_fp2.sum.id then
     tx = bls12381$poly12_zero /\ ty = bls12381$poly12_zero /\
     tz = bls12381$poly12_zero
   else
     fp12_rep bls12381_p tx
       (bls12381_fp12.prod.op (bls12381_fp2_to_fp12 x) bls12381_fp12_w) /\
     fp12_rep bls12381_p ty (bls12381_fp2_to_fp12 y) /\
     fp12_rep bls12381_p tz
       (bls12381_fp12.prod.op (bls12381_fp2_to_fp12 z)
         (bls12381_fp12.prod.exp bls12381_fp12_w 3))` by
    metis_tac[fp12_rep_bls12381_twist_coordinates] >>
  Cases_on `z = bls12381_fp2.sum.id`
  >- (fs[] >>
      MAP_EVERY qexists_tac
        [`bls12381_fp12.sum.id`, `bls12381_fp12.sum.id`,
         `bls12381_fp12.sum.id`] >>
      ASM_SIMP_TAC std_ss
        [fp12_bls12381_identities, sw_projective_to_point_def,
         bls12381_twist_embedding_def, combinTheory.o_THM,
         sw_map_point_def, sw_scale_point_def]) >>
  fs[] >>
  MAP_EVERY qexists_tac
    [`bls12381_fp12.prod.op (bls12381_fp2_to_fp12 x) bls12381_fp12_w`,
     `bls12381_fp2_to_fp12 y`,
     `bls12381_fp12.prod.op (bls12381_fp2_to_fp12 z)
       (bls12381_fp12.prod.exp bls12381_fp12_w 3)`] >>
  ASM_REWRITE_TAC[] >>
  `sw_projective_to_point bls12381_fp12
     (bls12381_fp2_to_fp12 x,bls12381_fp2_to_fp12 y,bls12381_fp2_to_fp12 z) =
   sw_map_point bls12381_fp2_to_fp12
     (sw_projective_to_point bls12381_fp2 (x,y,z))` by
    metis_tac[extension_projective_map_decode,
              bls12381_fp2_to_fp12_field_homo] >>
  REWRITE_TAC[bls12381_twist_embedding_def, combinTheory.o_THM] >>
  metis_tac[extension_projective_inverse_twist_decode]
QED

Theorem fp12_rep_bn254_twist_point:
  fp2_rep bn254_p ax x /\ fp2_rep bn254_p ay y ==>
  bn254_twist_embedding (ECAffine x y) =
    ECAffine (fp12_of_tuple bn254_p (bn254$poly12_twist_x ax))
             (fp12_of_tuple bn254_p (bn254$poly12_twist_y ay))
Proof
  PairCases_on `ax` >> PairCases_on `ay` >> strip_tac >>
  `Field bn254_fp2 /\ Field bn254_fp12` by
    metis_tac[FiniteField_def, bn254_fp2_finite_field, bn254_fp12_finite_field] >>
  `x IN bn254_fp2.carrier /\ y IN bn254_fp2.carrier` by
    metis_tac[fp2_rep_bn254_carrier] >>
  `bn254_fp2_to_fp12 x IN bn254_fp12.carrier /\
   bn254_fp2_to_fp12 y IN bn254_fp12.carrier` by
    metis_tac[fieldMapTheory.field_homo_element,
              bn254_fp2_to_fp12_field_homo] >>
  `bn254_fp12_w IN bn254_fp12.carrier` by metis_tac[bn254_fp12_w_member] >>
  `bn254_fp12.prod.exp bn254_fp12_w 2 IN bn254_fp12.carrier /\
   bn254_fp12.prod.exp bn254_fp12_w 3 IN bn254_fp12.carrier` by
    metis_tac[field_exp_element] >>
  `fp12_of_tuple bn254_p (bn254$poly12_twist_x (ax0,ax1)) =
     bn254_fp12.prod.op (bn254_fp2_to_fp12 x)
       (bn254_fp12.prod.exp bn254_fp12_w 2) /\
   fp12_of_tuple bn254_p (bn254$poly12_twist_y (ay0,ay1)) =
     bn254_fp12.prod.op (bn254_fp2_to_fp12 y)
       (bn254_fp12.prod.exp bn254_fp12_w 3)` by
    metis_tac[fp12_rep_bn254_twist_x, fp12_rep_bn254_twist_y, fp12_rep_def] >>
  `bn254_fp12.prod.op (bn254_fp12.prod.exp bn254_fp12_w 2)
     (bn254_fp2_to_fp12 x) =
     bn254_fp12.prod.op (bn254_fp2_to_fp12 x)
       (bn254_fp12.prod.exp bn254_fp12_w 2) /\
   bn254_fp12.prod.op (bn254_fp12.prod.exp bn254_fp12_w 3)
     (bn254_fp2_to_fp12 y) =
     bn254_fp12.prod.op (bn254_fp2_to_fp12 y)
       (bn254_fp12.prod.exp bn254_fp12_w 3)` by
    metis_tac[field_mult_comm] >>
  ASM_SIMP_TAC std_ss
    [bn254_twist_embedding_def, combinTheory.o_THM,
     sw_map_point_def, sw_scale_point_def]
QED

Theorem fp12_bn254_twist_infinity:
  bn254_twist_embedding ECInfinity = ECInfinity /\
  bn254$poly12_twist_x (0,0) = bn254$poly12_zero /\
  bn254$poly12_twist_y (0,0) = bn254$poly12_zero
Proof
  simp[bn254_twist_embedding_def, combinTheory.o_THM,
       sw_map_point_def, sw_scale_point_def,
       bn254Theory.poly12_twist_x_def, bn254Theory.poly12_twist_y_def,
       LET_THM, bn254Theory.fsub_def, bn254Theory.fmul_def,
       bn254Theory.poly12_zero_def]
QED

Theorem extension_neg_one:
  !p m.
    1 < p /\ poly_monic (GF p) m /\ 0 < poly_deg (GF p) m ==>
    (PolyModRing (GF p) m).sum.inv (PolyModRing (GF p) m).prod.id =
      poly_chop (GF p) [p-1]
Proof
  rpt strip_tac >> `0 < p /\ p-1 < p` by decide_tac >>
  `Ring (GF p) /\ Ring (PolyModRing (GF p) m) /\
   RingHomo (\c. poly_chop (GF p) [c]) (GF p) (PolyModRing (GF p) m)` by
    metis_tac[extension_constant_homo, GF_ring,
              poly_mod_ring_ring, poly_monic_ulead] >>
  `1 IN (GF p).carrier` by ASM_SIMP_TAC std_ss [GF_eval] >>
  `(GF p).sum.inv 1 = p-1` by metis_tac[crypto_field_neg_reduce, LESS_MOD] >>
  `poly_chop (GF p) [1] = (PolyModRing (GF p) m).prod.id` by
    (mp_tac (Q.ISPECL
      [`GF p`, `PolyModRing (GF p) m`, `\c. poly_chop (GF p) [c]`]
      ring_homo_one) >>
     ASM_SIMP_TAC std_ss [GF_one]) >>
  mp_tac (Q.ISPECL
    [`GF p`, `PolyModRing (GF p) m`, `\c. poly_chop (GF p) [c]`]
    ring_homo_neg) >>
  ASM_SIMP_TAC std_ss [] >>
  disch_then (qspec_then `1n` mp_tac) >> ASM_SIMP_TAC std_ss [] >>
  metis_tac[]
QED

(* Sixth-Frobenius certificates: first reduce a nonzero quadratic-field
   power, then transport the resulting minus one through its actual field
   inclusion.  The concrete Euler computations remain curve-specific. *)
Theorem extension_sixth_power_negate:
  !r s f w q n k.
    Ring r /\ Ring s /\ RingHomo f r s /\
    w IN s.carrier /\ q IN r.carrier /\ n = 1+6*k /\
    f q = s.prod.exp w 6 /\ r.prod.exp q k = r.sum.inv r.prod.id ==>
    s.prod.exp w n = s.sum.inv w
Proof
  rpt strip_tac >>
  `f (r.sum.inv r.prod.id) = s.sum.inv s.prod.id` by
    metis_tac[ring_homo_neg, ring_homo_one, ring_one_element] >>
  `s.prod.exp w n = s.prod.op w (s.prod.exp (s.prod.exp w 6) k)` by
    metis_tac[ring_exp_add, ring_exp_mult, ring_exp_1] >>
  `f (r.prod.exp q k) = s.prod.exp (f q) k` by metis_tac[ring_homo_exp] >>
  metis_tac[ring_mult_rneg, ring_mult_rone, ring_one_element]
QED

Theorem extension_finite_field_sixth_power_negate:
  !r s f w q n k.
    FiniteField r /\ Field s /\ FieldHomo f r s /\
    w IN s.carrier /\ q IN r.carrier /\ q <> r.sum.id /\
    n = 1+6*k /\ f q = s.prod.exp w 6 /\
    r.prod.exp q (k MOD (CARD r.carrier - 1)) = r.sum.inv r.prod.id ==>
    s.prod.exp w n = s.sum.inv w
Proof
  rpt strip_tac >>
  `Ring r /\ Ring s /\ RingHomo f r s /\ q IN ring_nonzero r /\
   CARD (ring_nonzero r) = CARD r.carrier - 1` by
    metis_tac[finite_field_is_field, field_is_ring,
      field_homo_is_ring_homo, field_nonzero_eq,
      finite_field_nonzero_carrier_card] >>
  `r.prod.exp q k = r.sum.inv r.prod.id` by
    metis_tac[finite_field_exp_mod] >>
  metis_tac[extension_sixth_power_negate]
QED

Theorem extension_bn_fp2_euler:
  bn254_fp2.prod.exp [9;1] ((bn254_p ** 2-1) DIV 2) = [bn254_p-1]
Proof
  REWRITE_TAC[bn254_fp2_def, bn254_fp2_poly_def, bn254_p_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  extension_bn_power_tac
  >- CONV_TAC extension_bn_fp2_conv >>
  extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  extension_bn_power_tac >> extension_bn_power_step_tac >>
  CONV_TAC extension_bn_fp2_conv
QED

val extension_bls_numeric_prime = REWRITE_RULE [bls12381_p_def] bls12381_p_prime;
val extension_bls_modulus = rhs (concl (EVAL ``bls12381_fp12_poly``));
val extension_bls_quotient = pairingFieldCertificateLib.QUOTIENT_CONV
  extension_bls_numeric_prime extension_bls_modulus;
val extension_bls_fp2_field = REWRITE_RULE
  [bls12381_fp2_def, bls12381_fp2_poly_def, bls12381_p_def]
  (CONJUNCT1 (MATCH_MP finite_field_is_field bls12381_fp2_finite_field));
val extension_bls_fp2_conv = pairingCurveCertificateLib.FIELD_CONV
  extension_bls_numeric_prime extension_bls_fp2_field;
fun extension_bls_power_tac goal = pairingCurveCertificateLib.POWER_CERTIFICATE_TAC
  extension_bls_numeric_prime extension_bls_fp2_field goal;
val extension_bls_power_step_tac = extension_power_step_tac
  (pairingCurveCertificateLib.POWER_STEP_TAC
    extension_bls_numeric_prime extension_bls_fp2_field);

Theorem extension_bls_fp2_euler:
  bls12381_fp2.prod.exp [1;1] ((bls12381_p ** 2-1) DIV 2) = [bls12381_p-1]
Proof
  REWRITE_TAC[bls12381_fp2_def, bls12381_fp2_poly_def, bls12381_p_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >>
  extension_bls_power_tac
  >- CONV_TAC extension_bls_fp2_conv >>
  extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  extension_bls_power_tac >> extension_bls_power_step_tac >>
  CONV_TAC extension_bls_fp2_conv
QED

Theorem extension_bls_fp2_one_i:
  bls12381_fp2_to_fp12 [1;1] = bls12381_fp12.prod.exp bls12381_fp12_w 6
Proof
  REWRITE_TAC
    [bls12381_fp2_to_fp12_def, bls12381_fp12_i_def,
     pairingDegree12FieldsTheory.bls12381_fp12_def, bls12381_fp12_w_def,
     bls12381Degree12CertificateTheory.bls12381_fp12_poly_def, bls12381_p_def] >>
  CONV_TAC extension_bls_quotient
QED

Theorem extension_projective_decode_rep:
  !r a b x y z P.
    Field r /\ x IN r.carrier /\ y IN r.carrier /\ z IN r.carrier /\
    P IN sw_points r a b /\ sw_projective_to_point r (x,y,z) = P ==>
    sw_projective_rep r a b
      (if z = r.sum.id then (r.sum.id,r.prod.id,r.sum.id) else (x,y,z)) P
Proof
  rpt strip_tac >> Cases_on `z = r.sum.id`
  >- (`P = ECInfinity` by metis_tac[sw_projective_to_point_def] >>
      `sw_point_to_projective r P = (r.sum.id,r.prod.id,r.sum.id)` by
        ASM_SIMP_TAC std_ss [sw_point_to_projective_def] >>
      metis_tac[sw_point_to_projective_rep]) >>
  `sw_on_curve r a b P` by fs[sw_points_def] >>
  ASM_SIMP_TAC std_ss [sw_projective_rep_def, sw_projective_valid_def]
QED

(* Only the representation of infinity is normalized here. The executable
   all-zero triple remains unchanged and is not asserted projectively valid. *)
Theorem fp12_rep_bls12381_twist_projective:
  fp2_rep bls12381_p (x0,x1) x /\ fp2_rep bls12381_p (y0,y1) y /\
  fp2_rep bls12381_p (z0,z1) z /\ P IN bls12381_g2_group.carrier /\
  sw_projective_to_point bls12381_fp2 (x,y,z) = P /\
  bls12381$twist ((x0,x1),(y0,y1),(z0,z1)) = (tx,ty,tz) ==>
  ?X Y Z.
    fp12_rep bls12381_p tx X /\ fp12_rep bls12381_p ty Y /\
    fp12_rep bls12381_p tz Z /\
    sw_projective_rep bls12381_fp12 [] [4]
      (if Z = bls12381_fp12.sum.id then
         (bls12381_fp12.sum.id,bls12381_fp12.prod.id,bls12381_fp12.sum.id)
       else (X,Y,Z))
      (bls12381_twist_embedding P)
Proof
  strip_tac >> `Field bls12381_fp12` by
    metis_tac[FiniteField_def, bls12381_fp12_finite_field] >>
  `bls12381_twist_embedding P IN bls12381_fp12_curve_group.carrier` by
    metis_tac[bls12381_twist_embedding_group_homo, groupTheory.GroupHomo_def] >>
  `bls12381_twist_embedding P IN sw_points bls12381_fp12 [] [4]` by
    fs[bls12381_fp12_curve_group_def,
       shortWeierstrassGroupTheory.sw_group_carrier] >>
  mp_tac fp12_rep_bls12381_twist >> ASM_REWRITE_TAC[] >>
  disch_then (qx_choose_then `xx`
    (qx_choose_then `yy` (qx_choose_then `zz` strip_assume_tac))) >>
  `xx IN bls12381_fp12.carrier /\ yy IN bls12381_fp12.carrier /\
   zz IN bls12381_fp12.carrier` by metis_tac[fp12_rep_bls12381_iff] >>
  MAP_EVERY qexists_tac [`xx:num list`, `yy:num list`, `zz:num list`] >>
  ASM_REWRITE_TAC[] >> match_mp_tac extension_projective_decode_rep >>
  ASM_REWRITE_TAC[]
QED

Theorem extension_bn_sixth_exponents:
  bn254_p ** 6 = 1+6*((bn254_p ** 6-1) DIV 6) /\
  ((bn254_p ** 6-1) DIV 6) MOD (bn254_p ** 2-1) =
    (bn254_p ** 2-1) DIV 2 /\
  (bn254_p ** 2) ** 3 = bn254_p ** 6
Proof
  REWRITE_TAC[bn254_p_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >> REWRITE_TAC[]
QED

Theorem extension_bls_sixth_exponents:
  bls12381_p ** 6 = 1+6*((bls12381_p ** 6-1) DIV 6) /\
  ((bls12381_p ** 6-1) DIV 6) MOD (bls12381_p ** 2-1) =
    (bls12381_p ** 2-1) DIV 2 /\
  (bls12381_p ** 2) ** 3 = bls12381_p ** 6
Proof
  REWRITE_TAC[bls12381_p_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >> REWRITE_TAC[]
QED

Theorem extension_bn_fp2_neg_one:
  bn254_fp2.sum.inv bn254_fp2.prod.id = [bn254_p-1]
Proof
  REWRITE_TAC[bn254_fp2_def] >>
  mp_tac (Q.SPECL [`bn254_p`, `bn254_fp2_poly`] extension_neg_one) >>
  `1 < bn254_p` by
    (REWRITE_TAC[bn254_p_def] >> CONV_TAC certificateComputeLib.NAT_CONV) >>
  `poly_chop (GF bn254_p) [bn254_p-1] = [bn254_p-1]` by EVAL_TAC >>
  ASM_SIMP_TAC std_ss [bn254_fp2_poly_monic, bn254_fp2_poly_degree]
QED

Theorem extension_bls_fp2_neg_one:
  bls12381_fp2.sum.inv bls12381_fp2.prod.id = [bls12381_p-1]
Proof
  REWRITE_TAC[bls12381_fp2_def] >>
  mp_tac (Q.SPECL [`bls12381_p`, `bls12381_fp2_poly`] extension_neg_one) >>
  `1 < bls12381_p` by
    (REWRITE_TAC[bls12381_p_def] >> CONV_TAC certificateComputeLib.NAT_CONV) >>
  `poly_chop (GF bls12381_p) [bls12381_p-1] = [bls12381_p-1]` by EVAL_TAC >>
  ASM_SIMP_TAC std_ss [bls12381_fp2_poly_monic, bls12381_fp2_poly_degree]
QED

Theorem bn254_fp12_w_frobenius_sixth:
  bn254_fp12.prod.exp bn254_fp12_w (bn254_p ** 6) =
    bn254_fp12.sum.inv bn254_fp12_w
Proof
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `[9;1] IN bn254_fp2.carrier` by
    simp[bn254_fp2_carrier, Poly_def, Weak_def,
         zero_poly_def, poly_deg_def, GF_eval, bn254_p_def] >>
  `[9;1] <> bn254_fp2.sum.id` by
    simp[bn254_fp2_def, poly_mod_ring_ids, poly_zero] >>
  `bn254_fp12_w IN bn254_fp12.carrier` by metis_tac[bn254_fp12_w_member] >>
  match_mp_tac (Q.ISPECL
    [`bn254_fp2`, `bn254_fp12`, `bn254_fp2_to_fp12`, `bn254_fp12_w`,
     `[9n;1]`, `bn254_p ** 6`, `(bn254_p ** 6-1) DIV 6`]
    extension_finite_field_sixth_power_negate) >>
  ASM_SIMP_TAC std_ss
    [bn254_fp2_finite_field, bn254_fp2_to_fp12_field_homo, bn254_fp2_card,
     extension_bn_sixth_exponents, extension_bn_fp2_nine_i,
     extension_bn_fp2_euler, extension_bn_fp2_neg_one]
QED

Theorem bls12381_fp12_w_frobenius_sixth:
  bls12381_fp12.prod.exp bls12381_fp12_w (bls12381_p ** 6) =
    bls12381_fp12.sum.inv bls12381_fp12_w
Proof
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `[1;1] IN bls12381_fp2.carrier` by
    simp[bls12381_fp2_carrier, Poly_def, Weak_def,
         zero_poly_def, poly_deg_def, GF_eval, bls12381_p_def] >>
  `[1;1] <> bls12381_fp2.sum.id` by
    simp[bls12381_fp2_def, poly_mod_ring_ids, poly_zero] >>
  `bls12381_fp12_w IN bls12381_fp12.carrier` by metis_tac[bls12381_fp12_w_member] >>
  match_mp_tac (Q.ISPECL
    [`bls12381_fp2`, `bls12381_fp12`, `bls12381_fp2_to_fp12`, `bls12381_fp12_w`,
     `[1n;1]`, `bls12381_p ** 6`, `(bls12381_p ** 6-1) DIV 6`]
    extension_finite_field_sixth_power_negate) >>
  ASM_SIMP_TAC std_ss
    [bls12381_fp2_finite_field, bls12381_fp2_to_fp12_field_homo,
     bls12381_fp2_card, extension_bls_sixth_exponents,
     extension_bls_fp2_one_i, extension_bls_fp2_euler, extension_bls_fp2_neg_one]
QED

Theorem bn254_fp2_embedding_frobenius_sixth:
  !q. q IN bn254_fp2.carrier ==>
    bn254_fp12.prod.exp (bn254_fp2_to_fp12 q) (bn254_p ** 6) =
      bn254_fp2_to_fp12 q
Proof
  rpt strip_tac >>
  `Ring bn254_fp2 /\ Ring bn254_fp12 /\
   RingHomo bn254_fp2_to_fp12 bn254_fp2 bn254_fp12` by
    metis_tac[FiniteField_def, field_is_ring,
              bn254_fp2_finite_field, bn254_fp12_finite_field,
              bn254_fp2_to_fp12_field_homo, fieldMapTheory.FieldHomo_def] >>
  `(bn254_p ** 2) ** 3 = bn254_p ** 6` by
    metis_tac[extension_bn_sixth_exponents] >>
  `bn254_fp2.prod.exp q ((bn254_p ** 2) ** 3) = q` by
    metis_tac[finite_field_fermat_all, bn254_fp2_finite_field, bn254_fp2_card] >>
  `bn254_fp2_to_fp12 (bn254_fp2.prod.exp q (bn254_p ** 6)) =
   bn254_fp12.prod.exp (bn254_fp2_to_fp12 q) (bn254_p ** 6)` by
    metis_tac[ring_homo_exp] >>
  metis_tac[]
QED

Theorem bls12381_fp2_embedding_frobenius_sixth:
  !q. q IN bls12381_fp2.carrier ==>
    bls12381_fp12.prod.exp (bls12381_fp2_to_fp12 q) (bls12381_p ** 6) =
      bls12381_fp2_to_fp12 q
Proof
  rpt strip_tac >>
  `Ring bls12381_fp2 /\ Ring bls12381_fp12 /\
   RingHomo bls12381_fp2_to_fp12 bls12381_fp2 bls12381_fp12` by
    metis_tac[FiniteField_def, field_is_ring,
              bls12381_fp2_finite_field, bls12381_fp12_finite_field,
              bls12381_fp2_to_fp12_field_homo, fieldMapTheory.FieldHomo_def] >>
  `(bls12381_p ** 2) ** 3 = bls12381_p ** 6` by
    metis_tac[extension_bls_sixth_exponents] >>
  `bls12381_fp2.prod.exp q ((bls12381_p ** 2) ** 3) = q` by
    metis_tac[finite_field_fermat_all, bls12381_fp2_finite_field,
              bls12381_fp2_card] >>
  `bls12381_fp2_to_fp12 (bls12381_fp2.prod.exp q (bls12381_p ** 6)) =
   bls12381_fp12.prod.exp (bls12381_fp2_to_fp12 q) (bls12381_p ** 6)` by
    metis_tac[ring_homo_exp] >>
  metis_tac[]
QED

Theorem extension_affine_twist_frobenius_negate:
  !r u x y n.
    Field r /\ u IN r.carrier /\ x IN r.carrier /\ y IN r.carrier /\
    r.prod.exp u n = r.sum.inv u /\
    r.prod.exp x n = x /\ r.prod.exp y n = y ==>
    sw_map_point (\z. r.prod.exp z n)
      (sw_scale_point r u (ECAffine x y)) =
    sw_neg r (sw_scale_point r u (ECAffine x y))
Proof
  rpt strip_tac >>
  `EVEN (2:num) /\ ~EVEN (3:num)` by EVAL_TAC >>
  `r.prod.exp u 2 IN r.carrier /\ r.prod.exp u 3 IN r.carrier` by
    metis_tac[field_exp_element] >>
  `r.prod.exp (r.prod.exp u 2) n = r.prod.exp (r.prod.exp u n) 2 /\
   r.prod.exp (r.prod.exp u 3) n = r.prod.exp (r.prod.exp u n) 3` by
    metis_tac[field_exp_mult_comm] >>
  `r.prod.exp (r.prod.exp u 2) n = r.prod.exp u 2 /\
   r.prod.exp (r.prod.exp u 3) n = r.sum.inv (r.prod.exp u 3)` by
    ASM_SIMP_TAC std_ss [field_neg_exp] >>
  `r.prod.exp (r.prod.op (r.prod.exp u 2) x) n =
     r.prod.op (r.prod.exp u 2) x /\
   r.prod.exp (r.prod.op (r.prod.exp u 3) y) n =
     r.sum.inv (r.prod.op (r.prod.exp u 3) y)` by
    ASM_SIMP_TAC std_ss [field_mult_exp, field_mult_lneg] >>
  ASM_SIMP_TAC std_ss
    [sw_map_point_def, sw_scale_point_def, shortWeierstrassGroupTheory.sw_neg_def]
QED

Theorem bls12381_fp12_inverse_w_frobenius_sixth:
  bls12381_fp12.prod.exp
    (bls12381_fp12.prod.inv bls12381_fp12_w) (bls12381_p ** 6) =
  bls12381_fp12.sum.inv (bls12381_fp12.prod.inv bls12381_fp12_w)
Proof
  `Field bls12381_fp12` by
    metis_tac[FiniteField_def, bls12381_fp12_finite_field] >>
  `bls12381_fp12_w IN ring_nonzero bls12381_fp12` by
    (ASM_SIMP_TAC std_ss [field_nonzero_eq] >>
     metis_tac[bls12381_fp12_w_member]) >>
  `bls12381_fp12.prod.inv bls12381_fp12_w =
   (Invertibles bls12381_fp12.prod).inv bls12381_fp12_w` by
    metis_tac[shortWeierstrassGroupTheory.sw_field_prod_inv_eq,
              bls12381_fp12_w_member] >>
  metis_tac[field_exp_inv, field_inv_neg, bls12381_fp12_w_frobenius_sixth]
QED

Theorem bn254_twist_frobenius_sixth:
  !point. point IN bn254_g2_group.carrier ==>
    sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
      (bn254_twist_embedding point) =
    sw_neg bn254_fp12 (bn254_twist_embedding point)
Proof
  gen_tac >> Cases_on `point`
  >- simp[bn254_twist_embedding_def, combinTheory.o_THM,
          sw_map_point_def, sw_scale_point_def,
          shortWeierstrassGroupTheory.sw_neg_def] >>
  rename1 `ECAffine xx yy` >> strip_tac >>
  `xx IN bn254_fp2.carrier /\ yy IN bn254_fp2.carrier` by
    fs[pairingTwistInstancesTheory.bn254_g2_group_def,
       shortWeierstrassGroupTheory.sw_group_carrier,
       sw_points_def, sw_on_curve_def] >>
  `Field bn254_fp2 /\ Field bn254_fp12` by
    metis_tac[FiniteField_def, bn254_fp2_finite_field, bn254_fp12_finite_field] >>
  `bn254_fp2_to_fp12 xx IN bn254_fp12.carrier /\
   bn254_fp2_to_fp12 yy IN bn254_fp12.carrier` by
    metis_tac[fieldMapTheory.field_homo_element, bn254_fp2_to_fp12_field_homo] >>
  REWRITE_TAC[bn254_twist_embedding_def, combinTheory.o_THM, sw_map_point_def] >>
  match_mp_tac extension_affine_twist_frobenius_negate >>
  metis_tac[bn254_fp12_w_member, bn254_fp12_w_frobenius_sixth,
            bn254_fp2_embedding_frobenius_sixth]
QED

Theorem bls12381_twist_frobenius_sixth:
  !point. point IN bls12381_g2_group.carrier ==>
    sw_map_point (\z. bls12381_fp12.prod.exp z (bls12381_p ** 6))
      (bls12381_twist_embedding point) =
    sw_neg bls12381_fp12 (bls12381_twist_embedding point)
Proof
  gen_tac >> Cases_on `point`
  >- simp[bls12381_twist_embedding_def, combinTheory.o_THM,
          sw_map_point_def, sw_scale_point_def,
          shortWeierstrassGroupTheory.sw_neg_def] >>
  rename1 `ECAffine xx yy` >> strip_tac >>
  `xx IN bls12381_fp2.carrier /\ yy IN bls12381_fp2.carrier` by
    fs[pairingTwistInstancesTheory.bls12381_g2_group_def,
       shortWeierstrassGroupTheory.sw_group_carrier,
       sw_points_def, sw_on_curve_def] >>
  `Field bls12381_fp2 /\ Field bls12381_fp12` by
    metis_tac[FiniteField_def, bls12381_fp2_finite_field,
              bls12381_fp12_finite_field] >>
  `bls12381_fp2_to_fp12 xx IN bls12381_fp12.carrier /\
   bls12381_fp2_to_fp12 yy IN bls12381_fp12.carrier` by
    metis_tac[fieldMapTheory.field_homo_element,
              bls12381_fp2_to_fp12_field_homo] >>
  `bls12381_fp12.prod.inv bls12381_fp12_w IN bls12381_fp12.carrier` by
    metis_tac[shortWeierstrassGroupTheory.sw_field_prod_inv,
              bls12381_fp12_w_member] >>
  REWRITE_TAC[bls12381_twist_embedding_def, combinTheory.o_THM, sw_map_point_def] >>
  match_mp_tac extension_affine_twist_frobenius_negate >>
  metis_tac[bls12381_fp12_inverse_w_frobenius_sixth,
            bls12381_fp2_embedding_frobenius_sixth]
QED

Theorem bn254_base_frobenius_sixth:
  !a. a < bn254_p ==>
    bn254_fp12.prod.exp
      (bn254_fp12.sum.exp bn254_fp12.prod.id a) (bn254_p ** 6) =
    bn254_fp12.sum.exp bn254_fp12.prod.id a
Proof
  rpt strip_tac >>
  `0 < bn254_p` by simp[bn254_p_def] >>
  `fp2_of_pair bn254_p (a,0) IN bn254_fp2.carrier` by
    metis_tac[fp2_rep_bn254_carrier, fp2_rep_def] >>
  `bn254_fp12.sum.exp bn254_fp12.prod.id a =
   poly_chop (GF bn254_p) [a]` by
    (mp_tac fp12_rep_bn254_embed_fq >>
     ASM_SIMP_TAC std_ss
       [bn254Theory.poly12_embed_fq_def, fp12_rep_def, extension_base_tuple] >>
     metis_tac[]) >>
  `poly_chop (GF bn254_p) [a] = if a = 0 then [] else [a]` by
    simp[poly_chop_def, GF_eval] >>
  `bn254_fp2_to_fp12 (fp2_of_pair bn254_p (a,0)) =
   bn254_fp12.sum.exp bn254_fp12.prod.id a` by
    (REWRITE_TAC[fp2_of_pair_cases] >>
     metis_tac[bn254_fp2_to_fp12_constant]) >>
  metis_tac[bn254_fp2_embedding_frobenius_sixth]
QED

Theorem bls12381_base_frobenius_sixth:
  !a. a < bls12381_p ==>
    bls12381_fp12.prod.exp
      (bls12381_fp12.sum.exp bls12381_fp12.prod.id a) (bls12381_p ** 6) =
    bls12381_fp12.sum.exp bls12381_fp12.prod.id a
Proof
  rpt strip_tac >>
  `0 < bls12381_p` by simp[bls12381_p_def] >>
  `fp2_of_pair bls12381_p (a,0) IN bls12381_fp2.carrier` by
    metis_tac[fp2_rep_bls12381_carrier, fp2_rep_def] >>
  `bls12381_fp12.sum.exp bls12381_fp12.prod.id a =
   poly_chop (GF bls12381_p) [a]` by
    (mp_tac extension_bls_base_rep >>
     ASM_SIMP_TAC std_ss [fp12_rep_def, extension_base_tuple] >>
     metis_tac[]) >>
  `poly_chop (GF bls12381_p) [a] = if a = 0 then [] else [a]` by
    simp[poly_chop_def, GF_eval] >>
  `bls12381_fp2_to_fp12 (fp2_of_pair bls12381_p (a,0)) =
   bls12381_fp12.sum.exp bls12381_fp12.prod.id a` by
    (REWRITE_TAC[fp2_of_pair_cases] >>
     metis_tac[bls12381_fp2_to_fp12_constant]) >>
  metis_tac[bls12381_fp2_embedding_frobenius_sixth]
QED
