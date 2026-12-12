(* BN254 base-field subtraction, negation and Euclidean inversion refinement.
   bn254_fsub_field requires canonical operands; bn254_finv_gcd proves the
   modular gcd invariant and canonical output for every natural input.
   bn254_finv_correct identifies the field inverse for 0 < t < bn254p;
   bn254_finv_zero separately records inversion of zero as zero. *)

Theory bn254FieldCorrectness
Ancestors
  cryptoField bn254 primeField arithmetic gcd number namedPrimeFields
  field fieldInstances ring

Theorem bn254_inverse_modulus_positive[local]:
  0 < bn254p /\ 1 < bn254p
Proof
  simp[bn254p_def]
QED

Theorem bn254_inverse_modulus_prime:
  prime bn254p
Proof
  REWRITE_TAC [bn254p_def, GSYM namedPrimesTheory.bn254_p_def] >>
  ACCEPT_TAC namedPrimesTheory.bn254_p_prime
QED

Theorem bn254_inverse_base_field[local]:
  bn254_base_field = GF bn254p
Proof
  simp[bn254_base_field_def, bn254p_def, namedPrimesTheory.bn254_p_def]
QED

Theorem bn254_fsub_field:
  x < bn254p /\ y < bn254p ==>
  bn254$fsub x y =
    bn254_base_field.sum.op x (bn254_base_field.sum.inv y)
Proof
  simp[bn254Theory.fsub_def, bn254_inverse_base_field,
       crypto_field_sub, bn254_inverse_modulus_positive]
QED

Theorem bn254_fsub_closed:
  x < bn254p /\ y < bn254p ==> bn254$fsub x y < bn254p
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `bn254p`] crypto_field_sub_closed) >>
  asm_simp_tac std_ss[GF_eval, bn254Theory.fsub_def,
    bn254_inverse_modulus_positive]
QED

Theorem bn254_fneg_field:
  x < bn254p ==> bn254$fneg x = bn254_base_field.sum.inv x
Proof
  simp[bn254Theory.fneg_def, bn254_inverse_base_field,
       crypto_field_neg, bn254_inverse_modulus_positive]
QED

Theorem bn254_fneg_closed:
  x < bn254p ==> bn254$fneg x < bn254p
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `bn254p`] crypto_field_neg_closed) >>
  asm_simp_tac std_ss[GF_eval, bn254Theory.fneg_def,
    bn254_inverse_modulus_positive]
QED

Theorem bn254_finv_loop_step:
  0 < a /\ x < bn254p /\ u < bn254p /\
  (t * x) MOD bn254p = b MOD bn254p /\
  (t * u) MOD bn254p = a MOD bn254p ==>
  bn254$fsub x (bn254$fmul u (b DIV a)) < bn254p /\
  (t * bn254$fsub x (bn254$fmul u (b DIV a))) MOD bn254p =
    (b MOD a) MOD bn254p
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `bn254p`] crypto_residue_euclid_step) >>
  asm_simp_tac std_ss[LET_THM, bn254Theory.fsub_def,
    bn254Theory.fmul_def, bn254_inverse_modulus_positive]
QED

Theorem bn254_finv_loop_zero:
  field_inv_loop bn254p 0 b x y u v = x
Proof
  ACCEPT_TAC (Q.INST [`p` |-> `bn254p`] crypto_field_inv_loop_zero)
QED

(* Specialize the shared executable-loop invariant to the BN254 modulus. *)
Theorem bn254_finv_loop_invariant:
  !a b x y u v.
    x < bn254p /\ u < bn254p /\
    (t * x) MOD bn254p = b MOD bn254p /\
    (t * u) MOD bn254p = a MOD bn254p ==>
    field_inv_loop bn254p a b x y u v < bn254p /\
    (t * field_inv_loop bn254p a b x y u v) MOD bn254p =
      (gcd a b) MOD bn254p
Proof
  rpt gen_tac >>
  strip_tac >>
  irule (Q.SPEC `bn254p` crypto_field_inv_loop_invariant) >>
  simp[bn254_inverse_modulus_positive]
QED

Theorem bn254_finv_gcd:
  bn254$finv t < bn254p /\
  (t * bn254$finv t) MOD bn254p = (gcd t bn254p) MOD bn254p
Proof
  simp[bn254Theory.finv_def, crypto_field_inv_gcd,
       bn254_inverse_modulus_positive]
QED

Theorem bn254_finv_zero:
  bn254$finv 0 = 0
Proof
  simp[bn254Theory.finv_def, crypto_field_inv_zero]
QED

Theorem bn254_finv_product:
  0 < t /\ t < bn254p ==>
  bn254$finv t < bn254p /\ (t * bn254$finv t) MOD bn254p = 1
Proof
  strip_tac >>
  `gcd t bn254p = 1`
    by metis_tac[bn254_inverse_modulus_prime, prime_coprime_all_lt,
                 GCD_SYM] >>
  mp_tac bn254_finv_gcd >>
  simp[LESS_MOD, bn254_inverse_modulus_positive]
QED

Theorem bn254_finv_correct:
  0 < t /\ t < bn254p ==>
  bn254$finv t = (Invertibles bn254_base_field.prod).inv t
Proof
  strip_tac >>
  `bn254$finv t < bn254p /\
   (t * bn254$finv t) MOD bn254p = 1`
    by metis_tac[bn254_finv_product] >>
  irule ring_unit_rinv_unique >>
  simp[GSYM field_nonzero_unit, field_nonzero_eq,
       field_is_ring, bn254_base_field_field,
       bn254_inverse_base_field, GF_eval]
QED
