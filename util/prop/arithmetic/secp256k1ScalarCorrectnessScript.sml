(* Arithmetic correctness of secp256k1 GLV scalar splitting.
   k1_divNearest_rounding and k1_divNearest_tie specify nearest rounding
   for positive divisors, with ties rounded upward.
   k1_endo_signed_components identifies the signed lattice components;
   k1_endo_reconstruct proves reconstruction modulo the curve order and
   k1_endo_component_bounds bounds both magnitudes strictly below 2 ** 128
   for every natural scalar, without requiring an initially reduced scalar. *)

Theory secp256k1ScalarCorrectness
Ancestors
  secp256k1 secp256k1Endomorphism secp256k1Correctness cryptoField arithmetic integer
Libs
  intLib Omega

(* Half-integer ties round upwards; an odd divisor has no integer tie. *)
Theorem k1_divNearest_interval:
  0 < b ==>
  divNearest a b * b <= a + b DIV 2 /\
  a + b DIV 2 < (divNearest a b + 1) * b
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`divNearest a b`, `a + b DIV 2`, `b`] DIV_EQ_X) >>
  simp[divNearest_def, ADD1]
QED

Theorem k1_divNearest_quotient_remainder:
  0 < b ==>
  divNearest a b =
    a DIV b + (if a MOD b + b DIV 2 < b then 0 else 1)
Proof
  strip_tac >>
  `a = a DIV b * b + a MOD b /\ a MOD b < b` by
    metis_tac[DIVISION] >>
  `b DIV 2 < b` by (Cases_on `b = 1` >> fs[DIV_LESS]) >>
  `a + b DIV 2 = a DIV b * b + (a MOD b + b DIV 2)` by OMEGA_TAC >>
  simp[divNearest_def] >> pop_assum SUBST1_TAC >>
  simp[ADD_DIV_ADD_DIV] >> ONCE_REWRITE_TAC [MULT_COMM] >>
  asm_simp_tac std_ss[ADD_DIV_ADD_DIV] >> IF_CASES_TAC >>
  asm_simp_tac std_ss[DIV_EQ_X] >> OMEGA_TAC
QED


Theorem k1_divNearest_rounding:
  0 < b ==>
  divNearest a b =
    a DIV b + (if 2 * (a MOD b) < b then 0 else 1)
Proof
  strip_tac >>
  `b = b DIV 2 * 2 + b MOD 2 /\ b MOD 2 < 2` by
    metis_tac[DIVISION, DECIDE ``0n < 2``] >>
  `a MOD b + b DIV 2 < b <=> 2 * (a MOD b) < b` by OMEGA_TAC >>
  simp[k1_divNearest_quotient_remainder]
QED

Theorem k1_divNearest_tie:
  0 < b /\ 2 * (a MOD b) = b ==>
  divNearest a b = a DIV b + 1
Proof
  simp[k1_divNearest_rounding]
QED
Theorem k1_lattice_constants:
  endob2 = endoa1 /\
  endoa1 * endob2 + endoa2 * endonegb1 = secp256k1N /\
  secp256k1_lambda * endonegb1 =
    endoa1 + 98834128363575826231712400374302886273 * secp256k1N /\
  secp256k1_lambda * endob2 + endoa2 =
    21011179226632705335158493575954588082 * secp256k1N /\
  endobeta = secp256k1_beta /\ secp256k1N = secp256k1_n
Proof
  EVAL_TAC
QED

Theorem k1_natural_sub_integer[local]:
  y < p ==>
  &(if x < y then x + p - y else (x - y) MOD p) =
    ((&x:int) - &y) % &p
Proof
  strip_tac >> Cases_on `x < y` >> simp[]
  >- (sym_tac >> irule INT_MOD_UNIQUE >> qexists_tac `-1` >>
      simp[INT_SUB, INT_ADD] >> intLib.ARITH_TAC) >>
  `p <> 0 /\ y <= x` by OMEGA_TAC >>
  asm_simp_tac std_ss[GSYM INT_MOD, INT_SUB]
QED

Theorem k1_split_modulus_bounds[local]:
  0 < secp256k1N /\ 2 * pow2_128 < secp256k1N
Proof
  EVAL_TAC
QED

Theorem k1_split_modulus_nonzero[local]:
  secp256k1N <> 0 /\ (&secp256k1N:int) <> 0
Proof
  EVAL_TAC
QED

Theorem k1_nsub_lt[local]:
  y < secp256k1N ==> nsub x y < secp256k1N
Proof
  strip_tac >> Cases_on `x < y` >>
  simp[nsub_def, k1_split_modulus_bounds] >> OMEGA_TAC
QED

Theorem k1_nsub_integer[local]:
  y < secp256k1N ==>
  &(nsub x y) = ((&x:int) - &y) % &secp256k1N
Proof
  REWRITE_TAC [nsub_def] >>
  ACCEPT_TAC (Q.INST [`p` |-> `secp256k1N`] k1_natural_sub_integer)
QED

Theorem k1_integer_mod_sub_right[local]:
  (p:int) <> 0 ==> (x - y % p) % p = (x - y) % p
Proof
  strip_tac >>
  mp_tac (Q.INST [`i` |-> `x`, `j` |-> `y % p`, `k` |-> `p`]
    INT_MOD_SUB) >>
  mp_tac (Q.INST [`i` |-> `x`, `j` |-> `y`, `k` |-> `p`]
    INT_MOD_SUB) >>
  asm_simp_tac std_ss[INT_MOD_MOD]
QED

Theorem k1_integer_mod_sub_left[local]:
  (p:int) <> 0 ==> (x % p - y) % p = (x - y) % p
Proof
  strip_tac >>
  mp_tac (Q.INST [`i` |-> `x % p`, `j` |-> `y`, `k` |-> `p`]
    INT_MOD_SUB) >>
  mp_tac (Q.INST [`i` |-> `x`, `j` |-> `y`, `k` |-> `p`]
    INT_MOD_SUB) >>
  asm_simp_tac std_ss[INT_MOD_MOD]
QED

Theorem k1_split_raw_residues[local]:
  &(nsub (nsub k (nmul c1 endoa1)) (nmul c2 endoa2)) =
    ((&k:int) - &endoa1 * &c1 - &endoa2 * &c2) % &secp256k1N /\
  &(nsub (nmul endonegb1 c1) (nmul endob2 c2)) =
    ((&endonegb1:int) * &c1 - &endob2 * &c2) % &secp256k1N
Proof
  simp_tac std_ss[k1_nsub_integer, k1_nmul_canonical] >>
  simp_tac std_ss[nmul_def, GSYM INT_MOD, GSYM INT_MUL,
    k1_split_modulus_nonzero, k1_integer_mod_sub_right] >>
  simp_tac std_ss[k1_integer_mod_sub_left, k1_split_modulus_nonzero,
    INT_MUL_COMM]
QED

Theorem k1_rounding_error_bound[local]:
  ABS ((&a:int) - &secp256k1N * &(divNearest a secp256k1N)) <=
    &(secp256k1N DIV 2)
Proof
  mp_tac (Q.INST [`b` |-> `secp256k1N`] k1_divNearest_interval) >>
  simp[secp256k1N_def] >>
  qpat_abbrev_tac `q = divNearest _ _` >>
  qpat_x_assum `Abbrev _` kall_tac >>
  PURE_REWRITE_TAC [GSYM INT_LE, GSYM INT_LT, GSYM INT_ADD, GSYM INT_MUL,
    INT_ABS_LE] >>
  rpt strip_tac >> intLib.ARITH_TAC
QED

Theorem k1_weighted_abs_bound[local]:
  (0:int) < a /\ 0 < b /\ ABS x <= h /\ ABS y <= h ==>
  ABS (a * x + b * y) <= (a + b) * h
Proof
  strip_tac >>
  `ABS a = a /\ ABS b = b` by simp[INT_ABS_EQ_ID, INT_LT_IMP_LE] >>
  irule INT_LE_TRANS >>
  qexists_tac `ABS (a * x) + ABS (b * y)` >>
  simp[INT_ABS_TRIANGLE, INT_RDISTRIB] >>
  irule INT_LE_ADD2 >>
  asm_simp_tac std_ss[GSYM INT_ABS_MUL, INT_LE_MONO]
QED

(* Before modular encoding, these are the two coordinates of the residual
   lattice vector.  The estimates hold for every natural k, not just k<n. *)
Theorem k1_split_raw_bounds:
  c1 = divNearest (endob2 * k) secp256k1N /\
  c2 = divNearest (endonegb1 * k) secp256k1N ==>
  ABS ((&k:int) - &endoa1 * &c1 - &endoa2 * &c2) < &pow2_128 /\
  ABS ((&endonegb1:int) * &c1 - &endob2 * &c2) < &pow2_128
Proof
  strip_tac >>
  qabbrev_tac `e1 = (&(endob2 * k):int) - &secp256k1N * &c1` >>
  qabbrev_tac `e2 = (&(endonegb1 * k):int) - &secp256k1N * &c2` >>
  qabbrev_tac `l1 = (&k:int) - &endoa1 * &c1 - &endoa2 * &c2` >>
  qabbrev_tac `l2 = (&endonegb1:int) * &c1 - &endob2 * &c2` >>
  `ABS e1 <= &(secp256k1N DIV 2) /\ ABS e2 <= &(secp256k1N DIV 2)` by
    asm_simp_tac std_ss[Abbr `e1`, Abbr `e2`, k1_rounding_error_bound] >>
  `&secp256k1N * l1 = &endoa1 * e1 + &endoa2 * e2 /\
   &secp256k1N * l2 = &endob2 * e2 + &endonegb1 * -e1` by
    (simp_tac std_ss[Abbr `l1`, Abbr `l2`, Abbr `e1`, Abbr `e2`,
      endoa1_def, endoa2_def, endob2_def, endonegb1_def, secp256k1N_def,
      GSYM INT_MUL] >> conj_tac >> intLib.ARITH_TAC) >>
  `ABS (&endoa1 * e1 + &endoa2 * e2) <=
      (&endoa1 + &endoa2) * &(secp256k1N DIV 2) /\
   ABS (&endob2 * e2 + &endonegb1 * -e1) <=
      (&endob2 + &endonegb1) * &(secp256k1N DIV 2)` by
    (conj_tac >> irule k1_weighted_abs_bound >>
     asm_simp_tac std_ss[INT_ABS_NEG] >> EVAL_TAC) >>
  `(&endoa1 + &endoa2) * &(secp256k1N DIV 2) <
      (&secp256k1N:int) * &pow2_128 /\
   (&endob2 + &endonegb1) * &(secp256k1N DIV 2) <
      (&secp256k1N:int) * &pow2_128 /\ 0 < (&secp256k1N:int)` by EVAL_TAC >>
  `ABS (&secp256k1N * l1) < &secp256k1N * &pow2_128 /\
   ABS (&secp256k1N * l2) < &secp256k1N * &pow2_128` by
    metis_tac[INT_LET_TRANS] >>
  qpat_x_assum `ABS (&secp256k1N * l1) < _` mp_tac >>
  qpat_x_assum `ABS (&secp256k1N * l2) < _` mp_tac >>
  qpat_assum `0 < (&secp256k1N:int)` (fn positive =>
    simp_tac std_ss[GSYM INT_ABS_MUL, INT_ABS_NUM, INT_LT_MONO, positive])
QED

(* Natural subtraction is used only after establishing its range guard.
   This lemma decodes both sign branches, including the zero component. *)
Theorem k1_signed_residue_decode[local]:
  x < p /\ 2 * t < p /\ ABS (r:int) < &t /\ &x = r % &p ==>
  (if x > t then - &(p - x) else &x) = r /\
  (if x > t then p - x else x) < t
Proof
  strip_tac >> Cases_on `r < 0`
  >- (`r % &p = r + &p` by
        (irule INT_MOD_UNIQUE >> qexists_tac `-1` >>
         fs[INT_ABS] >> intLib.ARITH_TAC) >>
      fs[] >>
      `x > t` by (fs[INT_ABS] >> intLib.ARITH_TAC) >>
      simp[] >> fs[INT_ABS] >> intLib.ARITH_TAC) >>
  `r % &p = r` by
    (irule INT_LESS_MOD >> fs[INT_ABS] >> intLib.ARITH_TAC) >>
  fs[] >>
  `~(x > t)` by (fs[INT_ABS] >> intLib.ARITH_TAC) >>
  simp[] >> fs[INT_ABS] >> intLib.ARITH_TAC
QED

Theorem k1_split_raw_reconstruct[local]:
  ((&k:int) - &endoa1 * &c1 - &endoa2 * &c2 +
   &secp256k1_lambda * (&endonegb1 * &c1 - &endob2 * &c2)) %
    &secp256k1N = &k % &secp256k1N
Proof
  `(&k:int) - &endoa1 * &c1 - &endoa2 * &c2 +
   &secp256k1_lambda * (&endonegb1 * &c1 - &endob2 * &c2) =
   (98834128363575826231712400374302886273 * &c1 -
    21011179226632705335158493575954588082 * &c2) * &secp256k1N + &k` by
    (simp[endoa1_def, endoa2_def, endob2_def, endonegb1_def,
          secp256k1_lambda_def, secp256k1N_def] >> intLib.ARITH_TAC) >>
  asm_simp_tac std_ss[INT_MOD_ADD_MULTIPLES, k1_split_modulus_nonzero]
QED

(* No scalar-range hypothesis is needed: the natural subtraction helpers
   reduce their first argument correctly even when it is at least n. *)
Theorem k1_endo_signed_components:
  endo k = (k1, k1neg, k2, k2neg) /\
  c1 = divNearest (endob2 * k) secp256k1N /\
  c2 = divNearest (endonegb1 * k) secp256k1N ==>
  (if k1neg then - (&k1:int) else &k1) =
    &k - &endoa1 * &c1 - &endoa2 * &c2 /\
  (if k2neg then - (&k2:int) else &k2) =
    &endonegb1 * &c1 - &endob2 * &c2 /\
  k1 < pow2_128 /\ k2 < pow2_128
Proof
  strip_tac >>
  qabbrev_tac `x = nsub (nsub k (nmul c1 endoa1)) (nmul c2 endoa2)` >>
  qabbrev_tac `y = nsub (nmul endonegb1 c1) (nmul endob2 c2)` >>
  `x < secp256k1N /\ y < secp256k1N` by
    simp[Abbr `x`, Abbr `y`, k1_nsub_lt, k1_nmul_canonical] >>
  `ABS ((&k:int) - &endoa1 * &c1 - &endoa2 * &c2) < &pow2_128 /\
   ABS ((&endonegb1:int) * &c1 - &endob2 * &c2) < &pow2_128` by
    (irule k1_split_raw_bounds >> asm_rewrite_tac[]) >>
  `&x = ((&k:int) - &endoa1 * &c1 - &endoa2 * &c2) % &secp256k1N /\
   &y = ((&endonegb1:int) * &c1 - &endob2 * &c2) % &secp256k1N` by
    (simp_tac std_ss[Abbr `x`, Abbr `y`] >>
     ACCEPT_TAC k1_split_raw_residues) >>
  `(if x > pow2_128 then - &(secp256k1N - x) else &x) =
     ((&k:int) - &endoa1 * &c1 - &endoa2 * &c2) /\
   (if x > pow2_128 then secp256k1N - x else x) < pow2_128` by
    (irule k1_signed_residue_decode >>
     asm_simp_tac std_ss[k1_split_modulus_bounds]) >>
  `(if y > pow2_128 then - &(secp256k1N - y) else &y) =
     ((&endonegb1:int) * &c1 - &endob2 * &c2) /\
   (if y > pow2_128 then secp256k1N - y else y) < pow2_128` by
    (irule k1_signed_residue_decode >>
     asm_simp_tac std_ss[k1_split_modulus_bounds]) >>
  `endo k =
    (if x > pow2_128 then secp256k1N - x else x, x > pow2_128,
     if y > pow2_128 then secp256k1N - y else y, y > pow2_128)` by
    (qpat_assum `c1 = _` (fn c1_eq =>
      qpat_assum `c2 = _` (fn c2_eq =>
        simp_tac std_ss[endo_def, LET_THM, Abbr `x`, Abbr `y`, c1_eq, c2_eq]))) >>
  Cases_on `x > pow2_128` >> Cases_on `y > pow2_128` >> gvs[]
QED

val k1_endo_signed_components_inst =
  SIMP_RULE std_ss []
    (Q.INST [`c1` |-> `divNearest (endob2 * k) secp256k1N`,
             `c2` |-> `divNearest (endonegb1 * k) secp256k1N`]
       k1_endo_signed_components);

Theorem k1_endo_reconstruct:
  endo k = (k1, k1neg, k2, k2neg) ==>
  ((if k1neg then - (&k1:int) else &k1) +
   &secp256k1_lambda * (if k2neg then - (&k2:int) else &k2)) %
    &secp256k1N = &k % &secp256k1N
Proof
  strip_tac >> drule k1_endo_signed_components_inst >> strip_tac >>
  asm_simp_tac std_ss[k1_split_raw_reconstruct]
QED

Theorem k1_endo_reconstruct_reduced:
  k < secp256k1N /\ endo k = (k1, k1neg, k2, k2neg) ==>
  ((if k1neg then - (&k1:int) else &k1) +
   &secp256k1_lambda * (if k2neg then - (&k2:int) else &k2)) %
    &secp256k1N = &k
Proof
  strip_tac >> drule k1_endo_reconstruct >>
  asm_simp_tac std_ss[INT_MOD, LESS_MOD, k1_split_modulus_nonzero]
QED

Theorem k1_endo_component_bounds:
  endo k = (k1, k1neg, k2, k2neg) ==>
  k1 < 2 ** 128 /\ k2 < 2 ** 128
Proof
  strip_tac >> drule k1_endo_signed_components_inst >>
  simp_tac std_ss[pow2_128_def]
QED

Theorem k1_order_rounding_no_ties:
  ODD secp256k1N /\
  (!a. 2 * (a MOD secp256k1N) <> secp256k1N)
Proof
  CONJ_TAC >- EVAL_TAC >> simp[secp256k1N_def] >> OMEGA_TAC
QED

(* These are exactly the two scalar arguments of mul in recoverPoint.
   The split theorems above are stronger: they also cover unreduced k. *)
Theorem k1_recoverPoint_scalar_range:
  ir = finvN r /\
  h = w2n (msgHash:bytes32) MOD secp256k1N ==>
  ((secp256k1N - h) * ir) MOD secp256k1N < secp256k1N /\
  ((scalar_s:num) * ir) MOD secp256k1N < secp256k1N
Proof
  simp[k1_split_modulus_bounds]
QED
