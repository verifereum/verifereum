(* Executable final exponentiation refines the named degree-twelve field
   power. bn254_final_exponentiation_correct and
   bls12381_final_exponentiation_correct hold for represented inputs,
   including zero; their final_exponentiation_target results require
   nonzero mathematical inputs to obtain roots-of-unity membership. *)

Theory cryptoFinalExponentiation
Ancestors
  cryptoDegree12Field cryptoDegree12Multiplication cryptoPairingGroups
  bn254 bls12381 pairingDegree12Fields namedPrimes

Theorem bn254_final_exponent_value:
  bn254$final_exp_exp = (bn254_p ** 12 - 1) DIV bn254_n
Proof
  simp[bn254Theory.final_exp_exp_def, bn254_final_exponent_literal]
QED

Theorem bls12381_final_exponent_value:
  bls12381$final_exp = (bls12381_p ** 12 - 1) DIV bls12381_n
Proof
  simp[bls12381Theory.final_exp_def, bls12381_final_exponent_literal]
QED

Theorem bn254_final_exponentiation_correct:
  fp12_rep bn254_p t x ==>
  fp12_rep bn254_p (bn254$final_exponentiation t) (bn254_pairing_final x)
Proof
  strip_tac >> drule fp12_rep_bn254_final_exponentiation >>
  simp[bn254_final_exponent_value, bn254_pairing_final_quotient]
QED

Theorem bls12381_final_exponentiation_correct:
  fp12_rep bls12381_p t x ==>
  fp12_rep bls12381_p (bls12381$final_exponentiation t)
    (bls12381_pairing_final x)
Proof
  strip_tac >> drule fp12_rep_bls12381_final_exponentiation >>
  simp[bls12381_final_exponent_value, bls12381_pairing_final_quotient]
QED

(* Membership in the roots-of-unity group requires a nonzero input. The
   field-power refinements above also specify zero, without treating it as
   a multiplicative-group element. *)
Theorem bn254_final_exponentiation_target:
  fp12_rep bn254_p t x /\ x <> bn254_fp12.sum.id ==>
  fp12_rep bn254_p (bn254$final_exponentiation t) (bn254_pairing_final x) /\
  bn254_pairing_final x IN bn254_pairing_target.carrier
Proof
  metis_tac[bn254_final_exponentiation_correct, bn254_pairing_final_target,
            fp12_rep_bn254_iff]
QED

Theorem bls12381_final_exponentiation_target:
  fp12_rep bls12381_p t x /\ x <> bls12381_fp12.sum.id ==>
  fp12_rep bls12381_p (bls12381$final_exponentiation t)
    (bls12381_pairing_final x) /\
  bls12381_pairing_final x IN bls12381_pairing_target.carrier
Proof
  metis_tac[bls12381_final_exponentiation_correct,
            bls12381_pairing_final_target, fp12_rep_bls12381_iff]
QED

Theorem bn254_final_exponentiation_is_one:
  fp12_rep bn254_p t x ==>
  (bn254$final_exponentiation t = bn254$poly12_one <=>
   bn254_pairing_final x = bn254_fp12.prod.id)
Proof
  metis_tac[bn254_final_exponentiation_correct, fp12_bn254_identities,
            fp12_rep_unique, fp12_rep_tuple_unique]
QED

Theorem bls12381_final_exponentiation_is_one:
  fp12_rep bls12381_p t x ==>
  (bls12381$final_exponentiation t = bls12381$poly12_one <=>
   bls12381_pairing_final x = bls12381_fp12.prod.id)
Proof
  metis_tac[bls12381_final_exponentiation_correct, fp12_bls12381_identities,
            fp12_rep_unique, fp12_rep_tuple_unique]
QED
