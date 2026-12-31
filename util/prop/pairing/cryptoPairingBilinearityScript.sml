(* Concrete bilinearity of the G2-first mathematical pairings.
   bls12381_math_pair_bilinear uses the named G2 and G1 prime subgroups;
   bn254_math_pair_bilinear uses the G2 subgroup and full cofactor-one G1
   group. Both assert homomorphism laws in each source into the target. *)

Theory cryptoPairingBilinearity
Ancestors
  cryptoPairingNondegeneracy bls12381PairingSecondSource
  bn254PairingFirstSource bn254PairingSecondSource

Theorem bls12381_math_pair_bilinear:
  pairing_bilinear bls12381_g2_subgroup bls12381_g1_subgroup
    bls12381_pairing_target bls12381_math_pair
Proof
  REWRITE_TAC [pairing_bilinear_def] >>
  ACCEPT_TAC bls12381_math_pair_source_homos
QED

Theorem bn254_math_pair_bilinear:
  pairing_bilinear bn254_g2_subgroup bn254_g1_group
    bn254_pairing_target bn254_math_pair
Proof
  REWRITE_TAC [pairing_bilinear_def] >> conj_tac >-
    ACCEPT_TAC bn254_math_pair_h2_homo >>
  ACCEPT_TAC bn254_math_pair_h1_homo
QED
