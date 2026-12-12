(* Refine BLS12-381 natural-number arithmetic to the named prime fields.
   bls12381_fields identifies both fields; bls12381_finv_gcd gives the Euclidean
   invariant and bls12381_finv_correct identifies inversion for nonzero canonical
   inputs. bls12381_fexp_correct proves exponentiation and canonical output for
   canonical bases; bls12381_finv_zero records the executable zero convention. *)

Theory bls12381FieldCorrectness
Ancestors
  cryptoField bls12381 primeField arithmetic gcd number namedPrimes
  namedPrimeFields field fieldInstances ring monoid expMod

Theorem bls12381_moduli:
  bls12381p = bls12381_p /\ bls12381n = bls12381_n
Proof
  simp[bls12381p_def, bls12381n_def, bls12381_p_def, bls12381_n_def]
QED

Theorem bls12381_moduli_positive:
  0 < bls12381p /\ 1 < bls12381p /\
  0 < bls12381n /\ 1 < bls12381n
Proof
  simp[bls12381p_def, bls12381n_def]
QED

Theorem bls12381_moduli_prime:
  prime bls12381p /\ prime bls12381n
Proof
  simp[bls12381_moduli, bls12381_p_prime, bls12381_n_prime]
QED

Theorem bls12381_fields:
  bls12381_base_field = GF bls12381p /\
  bls12381_scalar_field = GF bls12381n /\
  Field bls12381_base_field /\ Field bls12381_scalar_field
Proof
  simp[bls12381_base_field_def, bls12381_scalar_field_def,
       bls12381_moduli, GF_field, bls12381_p_prime, bls12381_n_prime]
QED

Theorem bls12381_base_carrier:
  x IN bls12381_base_field.carrier <=> x < bls12381p
Proof
  simp[bls12381_fields, GF_eval]
QED

Theorem bls12381_scalar_carrier:
  x IN bls12381_scalar_field.carrier <=> x < bls12381n
Proof
  simp[bls12381_fields, GF_eval]
QED

(* Addition and multiplication reduce arbitrary natural operands. *)
Theorem bls12381_fadd_field:
  bls12381$fadd x y = bls12381_base_field.sum.op x y
Proof
  simp[bls12381Theory.fadd_def, bls12381_fields, GF_eval]
QED

Theorem bls12381_fmul_field:
  bls12381$fmul x y = bls12381_base_field.prod.op x y
Proof
  simp[bls12381Theory.fmul_def, bls12381_fields, GF_eval]
QED

Theorem bls12381_fadd_closed:
  bls12381$fadd x y < bls12381p
Proof
  simp[bls12381Theory.fadd_def, MOD_LESS, bls12381_moduli_positive]
QED

Theorem bls12381_fmul_closed:
  bls12381$fmul x y < bls12381p
Proof
  simp[bls12381Theory.fmul_def, MOD_LESS, bls12381_moduli_positive]
QED

(* Conditional natural subtraction and negation require canonical operands. *)
Theorem bls12381_fsub_field:
  x < bls12381p /\ y < bls12381p ==>
  bls12381$fsub x y =
    bls12381_base_field.sum.op x (bls12381_base_field.sum.inv y)
Proof
  simp[bls12381Theory.fsub_def, bls12381_fields,
       crypto_field_sub, bls12381_moduli_positive]
QED

Theorem bls12381_fsub_closed:
  x < bls12381p /\ y < bls12381p ==> bls12381$fsub x y < bls12381p
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `bls12381p`] crypto_field_sub_closed) >>
  asm_simp_tac std_ss[GF_eval, bls12381Theory.fsub_def,
    bls12381_moduli_positive]
QED

Theorem bls12381_fneg_field:
  x < bls12381p ==> bls12381$fneg x = bls12381_base_field.sum.inv x
Proof
  simp[bls12381Theory.fneg_def, bls12381_fields,
       crypto_field_neg, bls12381_moduli_positive]
QED

Theorem bls12381_fneg_closed:
  x < bls12381p ==> bls12381$fneg x < bls12381p
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `bls12381p`] crypto_field_neg_closed) >>
  asm_simp_tac std_ss[GF_eval, bls12381Theory.fneg_def,
    bls12381_moduli_positive]
QED

Theorem bls12381_finv_loop_step:
  0 < a /\ x < bls12381p /\ u < bls12381p /\
  (t * x) MOD bls12381p = b MOD bls12381p /\
  (t * u) MOD bls12381p = a MOD bls12381p ==>
  bls12381$fsub x (bls12381$fmul u (b DIV a)) < bls12381p /\
  (t * bls12381$fsub x (bls12381$fmul u (b DIV a))) MOD bls12381p =
    (b MOD a) MOD bls12381p
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `bls12381p`] crypto_residue_euclid_step) >>
  asm_simp_tac std_ss[LET_THM, bls12381Theory.fsub_def,
    bls12381Theory.fmul_def, bls12381_moduli_positive]
QED

Theorem bls12381_finv_loop_zero:
  field_inv_loop bls12381p 0 b x y u v = x
Proof
  ACCEPT_TAC (Q.INST [`p` |-> `bls12381p`] crypto_field_inv_loop_zero)
QED

(* Specialize the shared executable-loop invariant to the BLS12-381 modulus. *)
Theorem bls12381_finv_loop_invariant:
  !a b x y u v.
    x < bls12381p /\ u < bls12381p /\
    (t * x) MOD bls12381p = b MOD bls12381p /\
    (t * u) MOD bls12381p = a MOD bls12381p ==>
    field_inv_loop bls12381p a b x y u v < bls12381p /\
    (t * field_inv_loop bls12381p a b x y u v) MOD bls12381p =
      (gcd a b) MOD bls12381p
Proof
  rpt gen_tac >>
  strip_tac >>
  irule (Q.SPEC `bls12381p` crypto_field_inv_loop_invariant) >>
  simp[bls12381_moduli_positive]
QED

Theorem bls12381_finv_gcd:
  bls12381$finv t < bls12381p /\
  (t * bls12381$finv t) MOD bls12381p = (gcd t bls12381p) MOD bls12381p
Proof
  simp[bls12381Theory.finv_def, crypto_field_inv_gcd,
       bls12381_moduli_positive]
QED

Theorem bls12381_finv_zero:
  bls12381$finv 0 = 0
Proof
  simp[bls12381Theory.finv_def, crypto_field_inv_zero]
QED

Theorem bls12381_finv_product:
  0 < t /\ t < bls12381p ==>
  bls12381$finv t < bls12381p /\ (t * bls12381$finv t) MOD bls12381p = 1
Proof
  strip_tac >>
  `gcd t bls12381p = 1`
    by metis_tac[bls12381_moduli_prime, prime_coprime_all_lt, GCD_SYM] >>
  mp_tac bls12381_finv_gcd >>
  simp[LESS_MOD, bls12381_moduli_positive]
QED

Theorem bls12381_finv_correct:
  0 < t /\ t < bls12381p ==>
  bls12381$finv t = (Invertibles bls12381_base_field.prod).inv t
Proof
  strip_tac >>
  `bls12381$finv t < bls12381p /\
   (t * bls12381$finv t) MOD bls12381p = 1`
    by metis_tac[bls12381_finv_product] >>
  irule ring_unit_rinv_unique >>
  simp[GSYM field_nonzero_unit, field_nonzero_eq,
       field_is_ring, bls12381_base_field_field, bls12381_fields, GF_eval]
QED

Theorem bls12381_base_exp_residue:
  !e b. bls12381_base_field.prod.exp b e = b ** e MOD bls12381p
Proof
  simp[bls12381_fields] >>
  Induct >>
  simp[monoid_exp_SUC, monoid_exp_0, GF_eval, EXP,
       crypto_mod_mul_rreduce, bls12381_moduli_positive]
QED

Theorem bls12381_exp_half[local]:
  !e (b:num).
    b ** e =
    if ODD e then b * (b * b) ** (e DIV 2) else (b * b) ** (e DIV 2)
Proof
  rpt gen_tac >>
  Cases_on `ODD e` >-
   (fs[ODD_EXISTS] >>
    simp[ADD1, DIV_MULT, EXP, GSYM EXP_2, GSYM EXP_EXP_MULT]) >>
  fs[GSYM EVEN_ODD, EVEN_EXISTS] >>
  simp[MULT_DIV_2, GSYM EXP_2, GSYM EXP_EXP_MULT, ODD_MULT]
QED

Theorem bls12381_mul_mod_exp[local]:
  !x y e p.
    (x * (y MOD p) ** e) MOD p = (x * y ** e) MOD p
Proof
  metis_tac[crypto_mod_mul_rreduce, MOD_EXP]
QED

(* The upstream accumulator theorem also covers exponent zero and zero base.
   The former returns the canonical accumulator unchanged. *)
Theorem bls12381_fexp_loop_residue:
  !b e acc.
    b < bls12381p /\ acc < bls12381p ==>
    exp_mod_step b e bls12381p acc < bls12381p /\
    exp_mod_step b e bls12381p acc = (acc * b ** e) MOD bls12381p
Proof
  simp[exp_mod_step_eqn, MOD_LESS, bls12381_moduli_positive]
QED

Theorem bls12381_fexp_loop_correct:
  b < bls12381p /\ acc < bls12381p ==>
  exp_mod_step b e bls12381p acc < bls12381p /\
  exp_mod_step b e bls12381p acc =
    bls12381_base_field.prod.op acc (bls12381_base_field.prod.exp b e)
Proof
  simp[bls12381_fexp_loop_residue, bls12381_base_exp_residue,
       bls12381_fields, GF_eval, crypto_mod_mul_rreduce]
QED

Theorem bls12381_fexp_correct:
  b < bls12381p ==>
  bls12381$fexp b e = bls12381_base_field.prod.exp b e /\
  bls12381$fexp b e < bls12381p
Proof
  simp[bls12381Theory.fexp_def, exp_mod_binary_eqn, MOD_LESS,
       bls12381_moduli_positive, bls12381_base_exp_residue]
QED

Theorem bls12381_fexp_zero:
  bls12381$fexp b 0 = 1
Proof
  simp[bls12381Theory.fexp_def, exp_mod_binary_eqn,
       bls12381_moduli_positive]
QED

Theorem bls12381_fexp_zero_base:
  bls12381$fexp 0 e = if e = 0 then 1 else 0
Proof
  mp_tac (Q.INST [`b` |-> `0`] bls12381_fexp_correct) >>
  simp[bls12381_moduli_positive, bls12381_base_exp_residue, ZERO_EXP] >>
  metis_tac[]
QED
