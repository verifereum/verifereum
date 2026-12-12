(* secp256k1 base/scalar inversion and base-field power/residue correctness.
   k1_finv_correct and k1_finvN_correct identify inverses for nonzero
   canonical inputs; gcd invariants and zero cases describe total execution.
   k1_fpow_correct refines powering. k1_fsqrt_correct proves a canonical
   square root for canonical x only when x = 0 or fleg x = 1, rather than
   asserting that every field element has a square root. *)

Theory secp256k1FieldCorrectness
Ancestors
  cryptoField primeField secp256k1 arithmetic expMod gcd number
  namedPrimes namedPrimeFields field fieldInstances ring

(* Other crypto ancestors export identically named arithmetic helpers. *)
open secp256k1Theory;
Overload fmul = ``secp256k1$fmul``
Overload fsub = ``secp256k1$fsub``
Overload nmul = ``secp256k1$nmul``
Overload nsub = ``secp256k1$nsub``
Overload finv = ``secp256k1$finv``
Overload finvN = ``secp256k1$finvN``
Overload fpow = ``secp256k1$fpow``
Overload fleg = ``secp256k1$fleg``

Theorem k1_inverse_moduli[local]:
  secp256k1P = secp256k1_p /\ secp256k1N = secp256k1_n
Proof
  simp[secp256k1P_def, secp256k1N_def, secp256k1_p_def, secp256k1_n_def]
QED

Theorem k1_inverse_moduli_positive[local]:
  0 < secp256k1P /\ 1 < secp256k1P /\
  0 < secp256k1N /\ 1 < secp256k1N
Proof
  simp[secp256k1P_def, secp256k1N_def]
QED

Theorem k1_inverse_moduli_prime[local]:
  prime secp256k1P /\ prime secp256k1N
Proof
  simp[k1_inverse_moduli, secp256k1_p_prime, secp256k1_n_prime]
QED

Theorem k1_inverse_base_field[local]:
  secp256k1_base_field = GF secp256k1P
Proof
  simp[secp256k1_base_field_def, k1_inverse_moduli]
QED

Theorem k1_inverse_scalar_field[local]:
  secp256k1_scalar_field = GF secp256k1N
Proof
  simp[secp256k1_scalar_field_def, k1_inverse_moduli]
QED

(* Upstream shares the Euclidean state machine across moduli.  The historical
   theorem names retain the same invariants for its P and N instances. *)
Theorem k1_finv_loop_step:
  0 < a /\ x < secp256k1P /\ u < secp256k1P /\
  (t * x) MOD secp256k1P = b MOD secp256k1P /\
  (t * u) MOD secp256k1P = a MOD secp256k1P ==>
  fsub x (fmul u (b DIV a)) < secp256k1P /\
  (t * fsub x (fmul u (b DIV a))) MOD secp256k1P =
    (b MOD a) MOD secp256k1P
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `secp256k1P`] crypto_residue_euclid_step) >>
  asm_simp_tac std_ss[LET_THM, fsub_def, fmul_def,
    k1_inverse_moduli_positive]
QED

Theorem k1_finv_loop_zero:
  field_inv_loop secp256k1P 0 b x y u v = x
Proof
  simp[crypto_field_inv_loop_zero]
QED

Theorem k1_finv_loop_invariant:
  !a b x y u v.
    x < secp256k1P /\ u < secp256k1P /\
    (t * x) MOD secp256k1P = b MOD secp256k1P /\
    (t * u) MOD secp256k1P = a MOD secp256k1P ==>
    field_inv_loop secp256k1P a b x y u v < secp256k1P /\
    (t * field_inv_loop secp256k1P a b x y u v) MOD secp256k1P =
      (gcd a b) MOD secp256k1P
Proof
  rpt gen_tac >> strip_tac >>
  irule (Q.SPEC `secp256k1P` crypto_field_inv_loop_invariant) >>
  asm_simp_tac std_ss[k1_inverse_moduli_positive]
QED

Theorem k1_finv_gcd:
  finv t < secp256k1P /\
  (t * finv t) MOD secp256k1P = (gcd t secp256k1P) MOD secp256k1P
Proof
  simp[finv_def, crypto_field_inv_gcd, k1_inverse_moduli_positive]
QED

Theorem k1_finv_zero:
  finv 0 = 0
Proof
  simp[finv_def, crypto_field_inv_zero]
QED

Theorem k1_finv_product:
  0 < t /\ t < secp256k1P ==>
  finv t < secp256k1P /\ (t * finv t) MOD secp256k1P = 1
Proof
  strip_tac >>
  `gcd t secp256k1P = 1`
    by metis_tac[k1_inverse_moduli_prime, prime_coprime_all_lt, GCD_SYM] >>
  mp_tac k1_finv_gcd >>
  simp[LESS_MOD, k1_inverse_moduli_positive]
QED

Theorem k1_finv_correct:
  0 < t /\ t < secp256k1P ==>
  finv t = (Invertibles secp256k1_base_field.prod).inv t
Proof
  strip_tac >>
  `finv t < secp256k1P /\ (t * finv t) MOD secp256k1P = 1`
    by metis_tac[k1_finv_product] >>
  irule ring_unit_rinv_unique >>
  simp[GSYM field_nonzero_unit, field_nonzero_eq,
       field_is_ring, secp256k1_base_field_field, k1_inverse_base_field, GF_eval]
QED

(* The scalar loop uses N throughout, never the base-field modulus P. *)
Theorem k1_finvN_loop_step:
  0 < a /\ x < secp256k1N /\ u < secp256k1N /\
  (t * x) MOD secp256k1N = b MOD secp256k1N /\
  (t * u) MOD secp256k1N = a MOD secp256k1N ==>
  nsub x (nmul u (b DIV a)) < secp256k1N /\
  (t * nsub x (nmul u (b DIV a))) MOD secp256k1N =
    (b MOD a) MOD secp256k1N
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `secp256k1N`] crypto_residue_euclid_step) >>
  asm_simp_tac std_ss[LET_THM, nsub_def, nmul_def,
    k1_inverse_moduli_positive]
QED

Theorem k1_finvN_loop_zero:
  field_inv_loop secp256k1N 0 b x y u v = x
Proof
  simp[crypto_field_inv_loop_zero]
QED

Theorem k1_finvN_loop_invariant:
  !a b x y u v.
    x < secp256k1N /\ u < secp256k1N /\
    (t * x) MOD secp256k1N = b MOD secp256k1N /\
    (t * u) MOD secp256k1N = a MOD secp256k1N ==>
    field_inv_loop secp256k1N a b x y u v < secp256k1N /\
    (t * field_inv_loop secp256k1N a b x y u v) MOD secp256k1N =
      (gcd a b) MOD secp256k1N
Proof
  rpt gen_tac >> strip_tac >>
  irule (Q.SPEC `secp256k1N` crypto_field_inv_loop_invariant) >>
  asm_simp_tac std_ss[k1_inverse_moduli_positive]
QED

Theorem k1_finvN_gcd:
  finvN t < secp256k1N /\
  (t * finvN t) MOD secp256k1N = (gcd t secp256k1N) MOD secp256k1N
Proof
  simp[finvN_def, crypto_field_inv_gcd, k1_inverse_moduli_positive]
QED

Theorem k1_finvN_zero:
  finvN 0 = 0
Proof
  simp[finvN_def, crypto_field_inv_zero]
QED

Theorem k1_finvN_product:
  0 < t /\ t < secp256k1N ==>
  finvN t < secp256k1N /\ (t * finvN t) MOD secp256k1N = 1
Proof
  strip_tac >>
  `gcd t secp256k1N = 1`
    by metis_tac[k1_inverse_moduli_prime, prime_coprime_all_lt, GCD_SYM] >>
  mp_tac k1_finvN_gcd >>
  simp[LESS_MOD, k1_inverse_moduli_positive]
QED

Theorem k1_finvN_correct:
  0 < t /\ t < secp256k1N ==>
  finvN t = (Invertibles secp256k1_scalar_field.prod).inv t
Proof
  strip_tac >>
  `finvN t < secp256k1N /\ (t * finvN t) MOD secp256k1N = 1`
    by metis_tac[k1_finvN_product] >>
  irule ring_unit_rinv_unique >>
  simp[GSYM field_nonzero_unit, field_nonzero_eq,
       field_is_ring, secp256k1_scalar_field_field,
       k1_inverse_scalar_field, GF_eval]
QED

Theorem k1_power_fmul_canonical[local]:
  fmul x y < secp256k1P
Proof
  simp[fmul_def, secp256k1P_def]
QED

(* The upstream accumulator theorem is stronger: it also reduces an arbitrary
   accumulator in the zero-exponent branch.  Keep the canonical specialization. *)
Theorem k1_fpow_loop_correct:
  !a d n. a < secp256k1P ==>
  exp_mod_step d n secp256k1P a = (a * d ** n) MOD secp256k1P
Proof
  simp[exp_mod_step_eqn]
QED

Theorem k1_fpow_mod:
  x < secp256k1P ==> fpow x n = x ** n MOD secp256k1P
Proof
  rw[fpow_def, exp_mod_binary_eqn, k1_inverse_moduli_positive, LESS_MOD]
QED

Theorem k1_field_power_mod:
  secp256k1_base_field.prod.exp x n = x ** n MOD secp256k1P
Proof
  Induct_on `n` >>
  simp[field_exp_0, field_exp_SUC, k1_inverse_base_field, GF_eval,
       k1_inverse_moduli_positive, crypto_mod_mul_rreduce, EXP]
QED

Theorem k1_fpow_correct:
  x < secp256k1P ==>
  fpow x n = secp256k1_base_field.prod.exp x n
Proof
  simp[k1_fpow_mod, k1_field_power_mod]
QED

Theorem k1_fleg_power:
  x < secp256k1P ==>
  fleg x = secp256k1_base_field.prod.exp x ((secp256k1_p - 1) DIV 2)
Proof
  simp[fleg_def, p1mod2_def, k1_fpow_correct, k1_inverse_moduli]
QED

Theorem k1_residue_exponents[local]:
  2 * p1mod2 = secp256k1P - 1 /\
  2 * ((secp256k1P + 1) DIV 4) = p1mod2 + 1 /\ 0 < p1mod2
Proof
  EVAL_TAC
QED

Theorem k1_fleg_mod:
  x < secp256k1P ==> fleg x = x ** p1mod2 MOD secp256k1P
Proof
  simp[fleg_def, k1_fpow_mod]
QED

Theorem k1_fleg_zero:
  fleg 0 = 0
Proof
  simp[k1_fleg_mod, secp256k1P_def, ZERO_EXP, k1_residue_exponents]
QED

Theorem k1_fleg_square[local]:
  x < secp256k1P /\ fleg x = 1 ==>
  ?y. y < secp256k1P /\ fmul y y = x
Proof
  strip_tac >>
  `x ** p1mod2 MOD secp256k1P = 1` by metis_tac[k1_fleg_mod] >>
  qexists_tac `x ** ((secp256k1P + 1) DIV 4) MOD secp256k1P` >>
  conj_tac >- simp[secp256k1P_def] >>
  simp[fmul_def, crypto_mod_mul_lreduce, crypto_mod_mul_rreduce,
       GSYM EXP_2, GSYM EXP_EXP_MULT, k1_residue_exponents, EXP_ADD] >>
  ONCE_REWRITE_TAC [GSYM crypto_mod_mul_rreduce] >> simp[LESS_MOD]
QED

Theorem k1_square_fleg[local]:
  x < secp256k1P /\ x <> 0 /\ y < secp256k1P /\ fmul y y = x ==>
  fleg x = 1
Proof
  strip_tac >>
  `y <> 0` by (CCONTR_TAC >> fs[fmul_def]) >>
  `0 < y` by decide_tac >>
  `y ** (secp256k1P - 1) MOD secp256k1P = 1` by
    metis_tac[groupTheory.fermat_little, k1_inverse_moduli_prime] >>
  simp[k1_fleg_mod] >>
  qpat_x_assum `fmul y y = x` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
  simp[fmul_def, MOD_EXP, GSYM EXP_2, GSYM EXP_EXP_MULT,
       k1_residue_exponents]
QED

(* Zero is a square but its Legendre value is zero, not one. *)
Theorem k1_fleg_quadratic_residue:
  x < secp256k1P ==>
  (fleg x = 1 <=>
   x <> 0 /\ ?y. y IN secp256k1_base_field.carrier /\
     secp256k1_base_field.prod.op y y = x)
Proof
  strip_tac >>
  `(!y. y IN secp256k1_base_field.carrier <=> y < secp256k1P) /\
   (!y. secp256k1_base_field.prod.op y y = fmul y y)` by
    simp[k1_inverse_base_field, GF_eval, fmul_def] >>
  eq_tac
  >- (strip_tac >> conj_tac
      >- (CCONTR_TAC >> fs[k1_fleg_zero]) >>
      metis_tac[k1_fleg_square]) >>
  metis_tac[k1_square_fleg]
QED

(* Upstream specializes square root to p = 3 (mod 4), using (p+1)/4.
   The residue hypothesis still supplies the Euler-criterion power identity. *)
Theorem k1_sqrt_exponents[local]:
  2 * ((secp256k1P + 1) DIV 4) = p1mod2 + 1 /\
  0 < (secp256k1P + 1) DIV 4
Proof
  EVAL_TAC
QED

Theorem k1_sqrt_residue_power:
  x < secp256k1P /\ fleg x = 1 ==> fpow x p1mod2 = 1
Proof
  simp[fleg_def]
QED

Theorem k1_fsqrt_residue:
  x < secp256k1P /\ fleg x = 1 ==>
  secp256k1$fsqrt x = fpow x ((secp256k1P + 1) DIV 4)
Proof
  simp[fsqrt_def]
QED

Theorem k1_fsqrt_square:
  x < secp256k1P /\ fleg x = 1 ==>
  secp256k1$fsqrt x < secp256k1P /\
  fmul (secp256k1$fsqrt x) (secp256k1$fsqrt x) = x
Proof
  strip_tac >>
  `x ** p1mod2 MOD secp256k1P = 1` by metis_tac[k1_fleg_mod] >>
  simp[k1_fsqrt_residue, k1_fpow_mod, fmul_def, MOD_LESS,
       k1_inverse_moduli_positive, crypto_mod_mul_lreduce,
       crypto_mod_mul_rreduce, GSYM EXP_2, GSYM EXP_EXP_MULT,
       CONJUNCT1 k1_sqrt_exponents, EXP_ADD] >>
  ONCE_REWRITE_TAC [GSYM crypto_mod_mul_rreduce] >> simp[LESS_MOD]
QED

Theorem k1_fsqrt_zero:
  secp256k1$fsqrt 0 = 0
Proof
  simp[fsqrt_def, fpow_def, exp_mod_binary_eqn, secp256k1P_def]
QED

Theorem k1_fsqrt_correct:
  x < secp256k1P /\ (x = 0 \/ fleg x = 1) ==>
  secp256k1$fsqrt x IN secp256k1_base_field.carrier /\
  secp256k1_base_field.prod.op (secp256k1$fsqrt x)
    (secp256k1$fsqrt x) = x
Proof
  strip_tac >>
  `(!y. y IN secp256k1_base_field.carrier <=> y < secp256k1P) /\
   (!y. secp256k1_base_field.prod.op y y = fmul y y)` by
    simp[k1_inverse_base_field, GF_eval, fmul_def] >>
  Cases_on `x = 0`
  >- simp[k1_fsqrt_zero, fmul_def, k1_inverse_moduli_positive] >>
  metis_tac[k1_fsqrt_square]
QED
