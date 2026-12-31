(* P-256 base-field and scalar-field Euclidean inversion correctness.
   r1_finv_gcd and r1_finvN_gcd establish canonical output and modular gcd
   identities for arbitrary natural inputs. r1_finv_correct and
   r1_finvN_correct identify the respective field inverses when the input
   is strictly between zero and its modulus; the zero theorems separately
   establish the executable convention that inversion of zero returns zero. *)

Theory secp256r1FieldCorrectness
Ancestors
  cryptoField primeField secp256r1 arithmetic gcd number namedPrimes
  namedPrimeFields field fieldInstances ring

Theorem r1_inverse_moduli[local]:
  secp256r1P = p256_p /\ secp256r1N = p256_n
Proof
  simp[secp256r1P_def, secp256r1N_def, p256_p_def, p256_n_def]
QED

Theorem r1_moduli_positive:
  1 < secp256r1P /\ 1 < secp256r1N
Proof
  EVAL_TAC
QED

val r1_moduli_nonzero =
  LIST_CONJ (map (fn bound => MATCH_MP LESS_TRANS
    (CONJ (DECIDE ``(0:num) < 1``) bound))
    (CONJUNCTS r1_moduli_positive));

Theorem r1_inverse_base_field[local]:
  p256_base_field = GF secp256r1P
Proof
  simp[p256_base_field_def, r1_inverse_moduli]
QED

Theorem r1_inverse_scalar_field[local]:
  p256_scalar_field = GF secp256r1N
Proof
  simp[p256_scalar_field_def, r1_inverse_moduli]
QED

(* Upstream shares the Euclidean state machine across moduli.  The historical
   theorem names retain the same invariants for its P and N instances. *)
Theorem r1_finv_loop_step:
  0 < a /\ x < secp256r1P /\ u < secp256r1P /\
  (t * x) MOD secp256r1P = b MOD secp256r1P /\
  (t * u) MOD secp256r1P = a MOD secp256r1P ==>
  r1_fsub x (r1_fmul u (b DIV a)) < secp256r1P /\
  (t * r1_fsub x (r1_fmul u (b DIV a))) MOD secp256r1P =
    (b MOD a) MOD secp256r1P
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `secp256r1P`, `q` |-> `b DIV a`,
    `c` |-> `r1_fsub x (r1_fmul u (b DIV a))`] crypto_residue_euclid_step) >>
  asm_simp_tac std_ss[r1_fsub_def, r1_fmul_def,
    r1_moduli_nonzero]
QED

Theorem r1_finv_loop_zero:
  field_inv_loop secp256r1P 0 b x y u v = x
Proof
  simp[crypto_field_inv_loop_zero]
QED

Theorem r1_finv_loop_invariant:
  !a b x y u v.
    x < secp256r1P /\ u < secp256r1P /\
    (t * x) MOD secp256r1P = b MOD secp256r1P /\
    (t * u) MOD secp256r1P = a MOD secp256r1P ==>
    field_inv_loop secp256r1P a b x y u v < secp256r1P /\
    (t * field_inv_loop secp256r1P a b x y u v) MOD secp256r1P =
      (gcd a b) MOD secp256r1P
Proof
  rpt gen_tac >> strip_tac >>
  irule (Q.SPEC `secp256r1P` crypto_field_inv_loop_invariant) >>
  asm_simp_tac std_ss[r1_moduli_nonzero]
QED

Theorem r1_finv_gcd:
  r1_finv t < secp256r1P /\
  (t * r1_finv t) MOD secp256r1P = (gcd t secp256r1P) MOD secp256r1P
Proof
  simp[r1_finv_def, crypto_field_inv_gcd, r1_moduli_positive]
QED

Theorem r1_finv_zero:
  r1_finv 0 = 0
Proof
  simp[r1_finv_def, crypto_field_inv_zero]
QED

Theorem r1_finv_product:
  0 < t /\ t < secp256r1P ==>
  r1_finv t < secp256r1P /\ (t * r1_finv t) MOD secp256r1P = 1
Proof
  strip_tac >>
  `prime secp256r1P` by simp[r1_inverse_moduli, p256_p_prime] >>
  `gcd t secp256r1P = 1` by
    metis_tac[prime_coprime_all_lt, GCD_SYM] >>
  mp_tac r1_finv_gcd >>
  simp[LESS_MOD, r1_moduli_positive]
QED

Theorem r1_finv_correct:
  0 < t /\ t < secp256r1P ==>
  r1_finv t = (Invertibles p256_base_field.prod).inv t
Proof
  strip_tac >>
  `r1_finv t < secp256r1P /\ (t * r1_finv t) MOD secp256r1P = 1`
    by metis_tac[r1_finv_product] >>
  irule ring_unit_rinv_unique >>
  simp[GSYM field_nonzero_unit, field_nonzero_eq,
       field_is_ring, p256_base_field_field, r1_inverse_base_field, GF_eval]
QED

(* The scalar loop uses N throughout, never the base-field modulus P. *)
Theorem r1_finvN_loop_step:
  0 < a /\ x < secp256r1N /\ u < secp256r1N /\
  (t * x) MOD secp256r1N = b MOD secp256r1N /\
  (t * u) MOD secp256r1N = a MOD secp256r1N ==>
  r1_nsub x (r1_nmul u (b DIV a)) < secp256r1N /\
  (t * r1_nsub x (r1_nmul u (b DIV a))) MOD secp256r1N =
    (b MOD a) MOD secp256r1N
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `secp256r1N`, `q` |-> `b DIV a`,
    `c` |-> `r1_nsub x (r1_nmul u (b DIV a))`] crypto_residue_euclid_step) >>
  asm_simp_tac std_ss[r1_nsub_def, r1_nmul_def,
    r1_moduli_nonzero]
QED

Theorem r1_finvN_loop_zero:
  field_inv_loop secp256r1N 0 b x y u v = x
Proof
  simp[crypto_field_inv_loop_zero]
QED

Theorem r1_finvN_loop_invariant:
  !a b x y u v.
    x < secp256r1N /\ u < secp256r1N /\
    (t * x) MOD secp256r1N = b MOD secp256r1N /\
    (t * u) MOD secp256r1N = a MOD secp256r1N ==>
    field_inv_loop secp256r1N a b x y u v < secp256r1N /\
    (t * field_inv_loop secp256r1N a b x y u v) MOD secp256r1N =
      (gcd a b) MOD secp256r1N
Proof
  rpt gen_tac >> strip_tac >>
  irule (Q.SPEC `secp256r1N` crypto_field_inv_loop_invariant) >>
  asm_simp_tac std_ss[r1_moduli_nonzero]
QED

Theorem r1_finvN_gcd:
  r1_finvN t < secp256r1N /\
  (t * r1_finvN t) MOD secp256r1N = (gcd t secp256r1N) MOD secp256r1N
Proof
  simp[r1_finvN_def, crypto_field_inv_gcd, r1_moduli_positive]
QED

Theorem r1_finvN_zero:
  r1_finvN 0 = 0
Proof
  simp[r1_finvN_def, crypto_field_inv_zero]
QED

Theorem r1_finvN_product:
  0 < t /\ t < secp256r1N ==>
  r1_finvN t < secp256r1N /\ (t * r1_finvN t) MOD secp256r1N = 1
Proof
  strip_tac >>
  `prime secp256r1N` by simp[r1_inverse_moduli, p256_n_prime] >>
  `gcd t secp256r1N = 1` by
    metis_tac[prime_coprime_all_lt, GCD_SYM] >>
  mp_tac r1_finvN_gcd >>
  simp[LESS_MOD, r1_moduli_positive]
QED

Theorem r1_finvN_correct:
  0 < t /\ t < secp256r1N ==>
  r1_finvN t = (Invertibles p256_scalar_field.prod).inv t
Proof
  strip_tac >>
  `r1_finvN t < secp256r1N /\ (t * r1_finvN t) MOD secp256r1N = 1`
    by metis_tac[r1_finvN_product] >>
  irule ring_unit_rinv_unique >>
  simp[GSYM field_nonzero_unit, field_nonzero_eq,
       field_is_ring, p256_scalar_field_field,
       r1_inverse_scalar_field, GF_eval]
QED
