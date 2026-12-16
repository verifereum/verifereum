(* Interpret ascending canonical pairs (a,b) as a + b*i in quadratic fields.
   fp2_of_pair_coefficients and fp2_of_pair_injective recover coefficients
   without ambiguity; fp2_rep_reconstruct recovers a represented polynomial.
   fp2_rep_bn254_iff and fp2_rep_bls12381_iff characterize representation
   exactly by membership in the named Fp2 field and equality of coefficients
   zero and one. Arithmetic refinements are proved in separate theories. *)

Theory cryptoQuadraticField
Ancestors
  cryptoField pairingQuadraticFields namedPrimes fieldInstances
  polynomial polyModuloRing

(* Ascending coefficients a+b*i, with i^2=-1. HOL quotient elements are
   chopped polynomial lists: [] is zero, not [0;0]. *)
Definition fp2_of_pair_def:
  fp2_of_pair p (a:num,b:num) = poly_chop (GF p) [a;b]
End

Definition fp2_rep_def:
  fp2_rep p (a:num,b:num) q <=>
    a < p /\ b < p /\ q = fp2_of_pair p (a,b)
End

Theorem fp2_of_pair_cases:
  fp2_of_pair p (a,b) =
    if b = 0 then (if a = 0 then [] else [a]) else [a;b]
Proof
  rw[fp2_of_pair_def, poly_chop_def, zero_poly_def, GF_eval]
QED

Theorem fp2_of_pair_zero[simp]:
  fp2_of_pair p (0,0) = []
Proof
  simp[fp2_of_pair_cases]
QED

Theorem fp2_of_pair_one[simp]:
  fp2_of_pair p (1,0) = [1]
Proof
  simp[fp2_of_pair_cases]
QED

Theorem fp2_of_pair_identities:
  fp2_of_pair p (0,0) = (PolyModRing (GF p) [1;0;1]).sum.id /\
  fp2_of_pair p (1,0) = (PolyModRing (GF p) [1;0;1]).prod.id
Proof
  simp[poly_mod_ring_ids, poly_deg_def, poly_zero, poly_one, GF_eval]
QED

Theorem fp2_of_pair_coefficients:
  poly_coeff (GF p) (fp2_of_pair p (a,b)) 0 = a /\
  poly_coeff (GF p) (fp2_of_pair p (a,b)) 1 = b
Proof
  rw[fp2_of_pair_cases, poly_coeff_def, poly_deg_def, GF_eval]
QED

Theorem fp2_of_pair_injective:
  fp2_of_pair p (a,b) = fp2_of_pair p (c,d) <=> a = c /\ b = d
Proof
  metis_tac[fp2_of_pair_coefficients]
QED

Theorem fp2_of_pair_carrier:
  a < p /\ b < p ==>
  fp2_of_pair p (a,b) IN (PolyModRing (GF p) [1;0;1]).carrier
Proof
  rw[fp2_of_pair_cases, poly_mod_ring_element, poly_deg_def,
     Poly_def, zero_poly_def, GF_eval]
QED

Theorem fp2_rep_coefficients:
  fp2_rep p (a,b) q ==>
  poly_coeff (GF p) q 0 = a /\ poly_coeff (GF p) q 1 = b
Proof
  metis_tac[fp2_rep_def, fp2_of_pair_coefficients]
QED

Theorem fp2_rep_unique:
  fp2_rep p ab q /\ fp2_rep p ab r ==> q = r
Proof
  PairCases_on `ab` >> simp[fp2_rep_def]
QED

Theorem fp2_rep_pair_unique:
  fp2_rep p ab q /\ fp2_rep p cd q ==> ab = cd
Proof
  PairCases_on `ab` >> PairCases_on `cd` >>
  metis_tac[fp2_rep_def, fp2_of_pair_injective, pairTheory.PAIR_EQ]
QED

Theorem fp2_rep_bn254_carrier:
  fp2_rep bn254_p ab q ==> q IN bn254_fp2.carrier
Proof
  PairCases_on `ab` >>
  simp[fp2_rep_def, bn254_fp2_def, bn254_fp2_poly_def,
       fp2_of_pair_carrier]
QED

Theorem fp2_rep_bls12381_carrier:
  fp2_rep bls12381_p ab q ==> q IN bls12381_fp2.carrier
Proof
  PairCases_on `ab` >>
  simp[fp2_rep_def, bls12381_fp2_def, bls12381_fp2_poly_def,
       fp2_of_pair_carrier]
QED

Theorem fp2_rep_reconstruct:
  0 < p /\ q IN (PolyModRing (GF p) [1;0;1]).carrier ==>
  fp2_rep p (poly_coeff (GF p) q 0, poly_coeff (GF p) q 1) q
Proof
  Cases_on `q`
  >- simp[fp2_rep_def, poly_coeff_def, GF_eval] >>
  rename1 `h::t` >>
  Cases_on `t`
  >- rw[poly_mod_ring_element, poly_deg_def, Poly_def, zero_poly_def,
        GF_eval, fp2_rep_def, fp2_of_pair_cases, poly_coeff_def] >>
  rename1 `h::k::rest` >>
  Cases_on `rest` >>
  rw[poly_mod_ring_element, poly_deg_def, Poly_def, zero_poly_def,
     GF_eval, fp2_rep_def, fp2_of_pair_cases, poly_coeff_def]
QED

Theorem fp2_rep_bn254_iff:
  fp2_rep bn254_p (a,b) q <=>
  q IN bn254_fp2.carrier /\
  poly_coeff (GF bn254_p) q 0 = a /\
  poly_coeff (GF bn254_p) q 1 = b
Proof
  eq_tac
  >- metis_tac[fp2_rep_bn254_carrier, fp2_rep_coefficients] >>
  strip_tac >>
  `0 < bn254_p` by simp[bn254_p_def] >>
  `q IN (PolyModRing (GF bn254_p) [1;0;1]).carrier` by
    fs[bn254_fp2_def, bn254_fp2_poly_def] >>
  metis_tac[fp2_rep_reconstruct]
QED

Theorem fp2_rep_bls12381_iff:
  fp2_rep bls12381_p (a,b) q <=>
  q IN bls12381_fp2.carrier /\
  poly_coeff (GF bls12381_p) q 0 = a /\
  poly_coeff (GF bls12381_p) q 1 = b
Proof
  eq_tac
  >- metis_tac[fp2_rep_bls12381_carrier, fp2_rep_coefficients] >>
  strip_tac >>
  `0 < bls12381_p` by simp[bls12381_p_def] >>
  `q IN (PolyModRing (GF bls12381_p) [1;0;1]).carrier` by
    fs[bls12381_fp2_def, bls12381_fp2_poly_def] >>
  metis_tac[fp2_rep_reconstruct]
QED
