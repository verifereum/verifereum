(* Shared bridges between natural modular arithmetic and GF p operations.
   crypto_prime_field requires prime p; crypto_field_sub identifies the
   branch-based subtraction formula for positive p and canonical operands.
   crypto_residue_sub_add proves modular cancellation under those bounds;
   crypto_residue_euclid_step preserves the modular coefficient invariant of
   Euclid's algorithm when p and the current divisor are positive.
   The inverse-loop invariant below applies directly to the shared primeField
   implementation at either a base-field or scalar-field modulus. *)

Theory cryptoField
Ancestors
  arithmetic group fieldInstances primeField gcd

(* GF already represents its elements by natural numbers.  These bridges use
   that representation directly, for either a base modulus or a scalar
   modulus.  The arithmetic statements only need a positive modulus; primality
   is needed when using the resulting structure as a field. *)

Theorem crypto_prime_field:
  prime p ==> Field (GF p) /\ 1 < p
Proof
  simp[GF_field, dividesTheory.ONE_LT_PRIME]
QED

Theorem crypto_field_carrier:
  x IN (GF p).carrier <=> x < p
Proof
  simp[GF_eval]
QED

Theorem crypto_residue_canonical:
  0 < p ==> ((x MOD p = x) <=> x < p)
Proof
  metis_tac[MOD_LESS, LESS_MOD]
QED

Theorem crypto_field_reduce:
  0 < p ==> x MOD p IN (GF p).carrier
Proof
  simp[GF_eval, MOD_LESS]
QED

Theorem crypto_field_canonical_reduce:
  x IN (GF p).carrier ==> x MOD p = x
Proof
  simp[GF_eval, LESS_MOD]
QED

Theorem crypto_field_reduce_eq:
  x < p /\ y < p ==> ((x MOD p = y MOD p) <=> x = y)
Proof
  simp[LESS_MOD]
QED

Theorem crypto_field_reduce_unique:
  0 < p /\ y < p ==>
  ((x MOD p = y) <=> ?q. x = q * p + y)
Proof
  metis_tac[MOD_EQN]
QED

Theorem crypto_field_representative:
  0 < p ==> ?!y. y IN (GF p).carrier /\ x MOD p = y
Proof
  metis_tac[crypto_field_reduce]
QED

Theorem crypto_field_zero_one:
  prime p ==>
  0 IN (GF p).carrier /\ 1 IN (GF p).carrier /\
  (GF p).sum.id = 0 /\ (GF p).prod.id = 1
Proof
  rpt strip_tac >>
  `1 < p` by metis_tac[dividesTheory.ONE_LT_PRIME] >>
  simp[GF_eval] >>
  decide_tac
QED

(* Reduction accepts arbitrary naturals, including hash integers larger than
   the scalar order.  Canonical operands are supplied explicitly to the
   closure statements below, not assumed for arbitrary naturals. *)

Theorem crypto_field_add_reduce:
  0 < p ==>
  (GF p).sum.op (x MOD p) (y MOD p) = (x + y) MOD p
Proof
  simp[GF_eval, MOD_PLUS]
QED

Theorem crypto_field_mul_reduce:
  0 < p ==>
  (GF p).prod.op (x MOD p) (y MOD p) = (x * y) MOD p
Proof
  simp[GF_eval, MOD_TIMES2]
QED

Theorem crypto_field_add:
  0 < p /\ x < p /\ y < p ==>
  (x + y) MOD p IN (GF p).carrier /\
  (x + y) MOD p = (GF p).sum.op x y
Proof
  simp[GF_eval, MOD_LESS]
QED

Theorem crypto_field_mul:
  0 < p /\ x < p /\ y < p ==>
  (x * y) MOD p IN (GF p).carrier /\
  (x * y) MOD p = (GF p).prod.op x y
Proof
  simp[GF_eval, MOD_LESS]
QED

Theorem crypto_field_add_cong:
  x MOD p = x' MOD p /\ y MOD p = y' MOD p ==>
  (GF p).sum.op x y = (GF p).sum.op x' y'
Proof
  simp[GF_eval] >>
  metis_tac[MOD_PLUS]
QED

Theorem crypto_field_mul_cong:
  x MOD p = x' MOD p /\ y MOD p = y' MOD p ==>
  (GF p).prod.op x y = (GF p).prod.op x' y'
Proof
  simp[GF_eval] >>
  metis_tac[MOD_TIMES2]
QED

(* The conditional subtraction used by BN254, P-256 and BLS12-381.
   In the underflow branch x+p-y is already canonical.  Natural subtraction
   must not be interchanged with field subtraction without these bounds. *)

Theorem crypto_residue_sub:
  0 < p /\ x < p /\ y < p ==>
  (if x < y then x + p - y else (x - y) MOD p) =
  (x + (p - y) MOD p) MOD p
Proof
  rpt strip_tac >>
  Cases_on `y = 0` >- simp[LESS_MOD] >>
  `p - y < p` by decide_tac >>
  Cases_on `x < y` >-
   (`x + p - y < p /\ x + (p - y) = x + p - y` by decide_tac >>
    asm_simp_tac std_ss[LESS_MOD]) >>
  `x + (p - y) = (x - y) + p` by decide_tac >>
  asm_simp_tac std_ss[LESS_MOD, ADD_MODULUS]
QED

Theorem crypto_field_sub:
  0 < p /\ x < p /\ y < p ==>
  (if x < y then x + p - y else (x - y) MOD p) =
  (GF p).sum.op x ((GF p).sum.inv y)
Proof
  simp[GF_eval, GF_sum_inv, add_mod_inv, crypto_residue_sub]
QED

Theorem crypto_field_sub_closed:
  0 < p /\ x < p /\ y < p ==>
  (if x < y then x + p - y else (x - y) MOD p)
    IN (GF p).carrier
Proof
  rpt strip_tac >>
  simp[crypto_residue_sub, GF_eval, MOD_LESS]
QED

Theorem crypto_field_sub_underflow:
  0 < p /\ x < y /\ y < p ==>
  x + p - y < p /\
  x + p - y = (GF p).sum.op x ((GF p).sum.inv y)
Proof
  strip_tac >>
  `x < p` by decide_tac >>
  conj_tac >- decide_tac >>
  metis_tac[crypto_field_sub]
QED

Theorem crypto_field_sub_no_underflow:
  0 < p /\ y <= x /\ x < p ==>
  x - y < p /\
  x - y = (GF p).sum.op x ((GF p).sum.inv y)
Proof
  rpt strip_tac >>
  `y < p /\ ~(x < y) /\ x - y < p` by decide_tac >>
  simp[] >>
  metis_tac[crypto_field_sub, LESS_MOD]
QED

Theorem crypto_field_sub_self:
  0 < p /\ x < p ==>
  (if x < x then x + p - x else (x - x) MOD p) = 0 /\
  (GF p).sum.op x ((GF p).sum.inv x) = 0
Proof
  rpt strip_tac >>
  `((if x < x then x + p - x else (x - x) MOD p) =
    (GF p).sum.op x ((GF p).sum.inv x))`
    by metis_tac[crypto_field_sub] >>
  fs[]
QED

Theorem crypto_field_sub_zero:
  0 < p /\ x < p ==>
  (if x < 0 then x + p - 0 else (x - 0) MOD p) = x /\
  (GF p).sum.op x ((GF p).sum.inv 0) = x
Proof
  simp[GF_eval, GF_sum_inv, add_mod_inv, LESS_MOD]
QED

(* A zero test is essential for canonical natural negation.  The unguarded
   p-x used by some callers represents the same residue after reduction, but
   returns p, outside the carrier, when x=0. *)

Theorem crypto_field_neg_reduce:
  0 < p /\ x < p ==>
  (p - x) MOD p = (GF p).sum.inv x
Proof
  simp[GF_sum_inv, add_mod_inv]
QED

Theorem crypto_field_neg:
  0 < p /\ x < p ==>
  (if x = 0 then 0 else p - x) = (GF p).sum.inv x
Proof
  rpt strip_tac >>
  simp[GF_sum_inv, add_mod_inv] >>
  Cases_on `x = 0` >- simp[] >>
  `p - x < p` by decide_tac >>
  simp[LESS_MOD]
QED

Theorem crypto_field_neg_closed:
  0 < p /\ x < p ==>
  (if x = 0 then 0 else p - x) IN (GF p).carrier
Proof
  simp[GF_eval] >>
  rpt strip_tac >>
  rw[] >>
  decide_tac
QED

Theorem crypto_field_raw_neg_canonical:
  0 < p /\ x < p ==>
  (p - x IN (GF p).carrier <=> x <> 0)
Proof
  simp[GF_eval] >>
  decide_tac
QED

Theorem crypto_field_raw_neg_zero:
  0 < p ==>
  p - 0 = p /\ ~(p - 0 IN (GF p).carrier) /\
  (p - 0) MOD p = (GF p).sum.inv 0
Proof
  simp[GF_eval, GF_sum_inv, add_mod_inv]
QED

(* Congruence arithmetic for the coefficients of natural Euclidean loops. *)

Theorem crypto_mod_add_lreduce:
  (x MOD p + y) MOD p = (x + y) MOD p
Proof
  metis_tac[MOD_PLUS, MOD_MOD]
QED

Theorem crypto_mod_add_rreduce:
  (x + y MOD p) MOD p = (x + y) MOD p
Proof
  metis_tac[MOD_PLUS, MOD_MOD]
QED

Theorem crypto_mod_mul_lreduce:
  (x MOD p * y) MOD p = (x * y) MOD p
Proof
  metis_tac[MOD_TIMES2, MOD_MOD]
QED

Theorem crypto_mod_mul_rreduce:
  (x * (y MOD p)) MOD p = (x * y) MOD p
Proof
  metis_tac[MOD_TIMES2, MOD_MOD]
QED

Theorem crypto_mod_add_cancel:
  0 < p /\ (x + z) MOD p = (y + z) MOD p ==>
  x MOD p = y MOD p
Proof
  metis_tac[ADD_MOD]
QED

Theorem crypto_residue_sub_add:
  0 < p /\ x < p /\ y < p ==>
  ((if x < y then x + p - y else (x - y) MOD p) + y) MOD p = x
Proof
  rpt strip_tac >>
  Cases_on `x < y` >-
   (`x + p - y + y = x + p` by decide_tac >>
    asm_simp_tac std_ss[ADD_MODULUS, LESS_MOD]) >>
  `x - y < p /\ x - y + y = x` by decide_tac >>
  asm_simp_tac std_ss[LESS_MOD]
QED

Theorem crypto_residue_euclid_step:
  0 < p /\ 0 < a /\ x < p /\ u < p /\
  (t * x) MOD p = b MOD p /\ (t * u) MOD p = a MOD p ==>
  let q = b DIV a;
      c = if x < (u * q) MOD p then x + p - (u * q) MOD p
          else (x - (u * q) MOD p) MOD p
  in c < p /\ (t * c) MOD p = (b MOD a) MOD p
Proof
  rpt strip_tac >>
  simp_tac std_ss[LET_THM] >>
  qabbrev_tac `q = b DIV a` >>
  qabbrev_tac `c = if x < (u * q) MOD p
                  then x + p - (u * q) MOD p
                  else (x - (u * q) MOD p) MOD p` >>
  `(u * q) MOD p < p` by simp[MOD_LESS] >>
  `c < p` by
   (unabbrev_all_tac >> rw[] >> simp[MOD_LESS] >> decide_tac) >>
  simp[] >>
  `(c + (u * q) MOD p) MOD p = x`
    by metis_tac[crypto_residue_sub_add] >>
  `(t * (c + (u * q) MOD p)) MOD p = (t * x) MOD p`
    by metis_tac[crypto_mod_mul_rreduce] >>
  `(t * ((u * q) MOD p)) MOD p = (a * q) MOD p`
    by metis_tac[crypto_mod_mul_lreduce, crypto_mod_mul_rreduce,
                 MULT_ASSOC] >>
  `(t * c + a * q) MOD p = b MOD p`
    by metis_tac[LEFT_ADD_DISTRIB, MOD_PLUS] >>
  `b = a * q + b MOD a` by metis_tac[DIVISION, MULT_COMM] >>
  `(t * c + a * q) MOD p = (b MOD a + a * q) MOD p`
    by metis_tac[ADD_COMM] >>
  metis_tac[crypto_mod_add_cancel, MULT_COMM]
QED

Theorem crypto_field_inv_loop_zero:
  field_inv_loop p 0 b x y u v = x
Proof
  ONCE_REWRITE_TAC [field_inv_loop_def] >>
  simp_tac std_ss[]
QED

(* Only x and u contribute to the result.  Keep the unused y/v coefficients
   in the executable state without imposing unnecessary canonical bounds. *)
Theorem crypto_field_inv_loop_invariant:
  !p a b x y u v.
    0 < p /\ x < p /\ u < p /\
    (t * x) MOD p = b MOD p /\
    (t * u) MOD p = a MOD p ==>
    field_inv_loop p a b x y u v < p /\
    (t * field_inv_loop p a b x y u v) MOD p = (gcd a b) MOD p
Proof
  ho_match_mp_tac field_inv_loop_ind >>
  map_every qx_gen_tac [`p`, `a`, `b`, `x`, `y`, `u`, `v`] >>
  strip_tac >>
  strip_tac >>
  Cases_on `a = 0` >-
   (gvs[crypto_field_inv_loop_zero]) >>
  `0 < a` by decide_tac >>
  `field_sub p x (field_mul p u (b DIV a)) < p /\
   (t * field_sub p x (field_mul p u (b DIV a))) MOD p =
     (b MOD a) MOD p` by
   (mp_tac crypto_residue_euclid_step >>
    asm_simp_tac std_ss[LET_THM, field_sub_def, field_mul_def]) >>
  `gcd a b = gcd (b MOD a) a` by simp[Once GCD_EFFICIENTLY] >>
  conj_tac >>
  asm_simp_tac std_ss[Once field_inv_loop_def, LET_THM] >>
  fs[LET_THM] >>
  ONCE_REWRITE_TAC [field_inv_loop_def] >>
  simp[LET_THM]
QED

Theorem crypto_field_inv_gcd:
  1 < p ==>
  field_inv p t < p /\
  (t * field_inv p t) MOD p = (gcd t p) MOD p
Proof
  strip_tac >>
  `0 < p` by decide_tac >>
  mp_tac (Q.SPECL [`p`, `t`, `p`, `0`, `1`, `1`, `0`]
    crypto_field_inv_loop_invariant) >>
  simp[field_inv_def]
QED

Theorem crypto_field_inv_zero:
  field_inv p 0 = 0
Proof
  simp[field_inv_def, crypto_field_inv_loop_zero]
QED
