(* Exact power normalization of the existing mathematical pairings.
   bls12381_positive_tate_normalization and bn254_optimal_tate_normalization
   identify them with explicit invertible powers of normalized r-Miller
   values on the named source groups; the inverse theorems recover those
   values. bls12381_signed_tate_normalization gives the inverse power for
   signed ate. These are pointwise identities, not a classical Tate quotient
   construction or an auxiliary-divisor independence theorem. *)

Theory cryptoPairingNormalization
Ancestors
  cryptoPairingTate cryptoPairingGroups cryptoPairingFunctions
  bn254PairingFunctions cryptoPairingFirstSource bn254PairingFirstSource
  namedPrimes group monoid field ring arithmetic pred_set
Libs
  cv_transLib

val _ = Parse.hide "X";
val _ = Parse.hide "Phi";
val _ = temp_overload_on ("+", numSyntax.plus_tm);

(* Finite-order power recovery identifies the precise normalization from the
   geometric Tate comparisons; it does not choose a pairing via logarithms. *)
Theorem pairing_normalization_exp_mod:
  Group (g:'a group) /\ x IN g.carrier /\ 0 < n /\ g.exp x n = g.id ==>
  !m. g.exp x m = g.exp x (m MOD n)
Proof
  rpt strip_tac >>
  `m = n * (m DIV n) + m MOD n` by metis_tac[DIVISION, MULT_COMM] >>
  `g.exp x (n * (m DIV n) + m MOD n) = g.exp x (m MOD n)` by
    ASM_SIMP_TAC bool_ss
      [group_exp_add, group_exp_mult, group_id_exp, group_lid,
       group_exp_element] >>
  metis_tac[]
QED

Theorem pairing_normalization_power_inverse:
  !d j n. Group (g:'a group) /\ x IN g.carrier /\ 0 < n /\
  g.exp x n = g.id /\ (d * j) MOD n = 1 ==>
  g.exp (g.exp x d) j = x
Proof
  rpt strip_tac >>
  `g.exp x (d * j) = g.exp x ((d * j) MOD n)` by
    (irule (SPEC_ALL pairing_normalization_exp_mod) >> ASM_REWRITE_TAC []) >>
  qpat_x_assum `g.exp x (d * j) = _` MP_TAC >>
  ASM_SIMP_TAC bool_ss [group_exp_mult, group_exp_1]
QED

Theorem pairing_normalization_power_injective:
  !d j n. Group (g:'a group) /\ x IN g.carrier /\ y IN g.carrier /\
  0 < n /\ g.exp x n = g.id /\ g.exp y n = g.id /\
  (d * j) MOD n = 1 /\ g.exp x d = g.exp y d ==> x = y
Proof
  rpt strip_tac >>
  MP_TAC (Q.SPECL [`x`,`d`,`j`,`n`]
    (Q.GEN `x` pairing_normalization_power_inverse)) >>
  MP_TAC (Q.SPECL [`y`,`d`,`j`,`n`]
    (Q.GEN `x` pairing_normalization_power_inverse)) >>
  ASM_REWRITE_TAC [] >> rpt strip_tac >> metis_tac[]
QED

Theorem pairing_normalization_from_comparison:
  !d j n c f k.
  Group (g:'a group) /\ u IN g.carrier /\ v IN g.carrier /\ 0 < n /\
  g.exp u n = g.id /\ g.exp v n = g.id /\ (d * j) MOD n = 1 /\
  (d * c + f) MOD n = (d * k) MOD n /\
  g.op (g.exp u d) (g.exp v f) = g.exp v (d * k) ==>
  u = g.exp v c
Proof
  rpt strip_tac >>
  `g.exp v (d * c + f) = g.exp v ((d * c + f) MOD n)` by
    (irule (SPEC_ALL pairing_normalization_exp_mod) >> ASM_REWRITE_TAC []) >>
  `g.exp v (d * k) = g.exp v ((d * k) MOD n)` by
    (irule (SPEC_ALL pairing_normalization_exp_mod) >> ASM_REWRITE_TAC []) >>
  `g.exp v (d * c + f) = g.exp v (d * k)` by metis_tac[] >>
  `g.op (g.exp (g.exp v c) d) (g.exp v f) = g.exp v (d * k)` by
    (qpat_x_assum `g.exp v (d * c + f) = g.exp v (d * k)` MP_TAC >>
     SIMP_TAC bool_ss
       [ASSUME ``Group (g:'a group)``,
        ASSUME ``(v:'a) IN (g:'a group).carrier``,
        GSYM group_exp_mult, group_exp_add, MULT_COMM]) >>
  `g.exp u d = g.exp (g.exp v c) d` by
    metis_tac[group_rcancel, group_exp_element] >>
  `g.exp (g.exp v c) n = g.id` by
    metis_tac[group_exp_mult_comm, group_id_exp] >>
  MP_TAC (Q.SPECL [`(u:'a)`,`(g:'a group).exp v c`,`d`,`j`,`n`]
    (Q.GENL [`x`,`y`] pairing_normalization_power_injective)) >>
  ASM_SIMP_TAC bool_ss [group_exp_element]
QED

(* Closed coefficients are certified below against the named curve parameters
   and the exact weighted Frobenius-word comparisons. *)
Definition bls12381_tate_power_normalizer_def:
  bls12381_tate_power_normalizer :num =
    34957250116750793652387636201111701838664323411903801418688208325794336855382
End

Definition bn254_tate_power_normalizer_def:
  bn254_tate_power_normalizer :num =
    21888242871839275209022642834368543561368262755397566088919001846935119466945
End

Definition bls12381_tate_power_normalizer_inverse_def:
  bls12381_tate_power_normalizer_inverse :num =
    13860579304294609275105078122750971113050745122615564566528
End

Definition bn254_tate_power_normalizer_inverse_def:
  bn254_tate_power_normalizer_inverse :num =
    2938613980197495895076858233552560042278411335567699396369
End

Theorem bls12381_tate_normalizer_arithmetic:
  0 < bls12381_tate_power_normalizer /\
  bls12381_tate_power_normalizer < bls12381_n /\
  ((12 * bls12381_p ** 11) *
    34957250116750793652965160338790643891793701667018425215067844768607142319446)
      MOD bls12381_n = 1 /\
  ((12 * bls12381_p ** 11) * bls12381_tate_power_normalizer +
    ((bls12381_p ** 12 - 1) DIV bls12381_n)) MOD bls12381_n =
  ((12 * bls12381_p ** 11) *
    ((15132376222941642752 + bls12381_p) DIV bls12381_n)) MOD bls12381_n /\
  (bls12381_tate_power_normalizer * bls12381_tate_power_normalizer_inverse)
    MOD bls12381_n = 1
Proof
  REWRITE_TAC
    [bls12381_tate_power_normalizer_def,
     bls12381_tate_power_normalizer_inverse_def,
     bls12381_p_def, bls12381_n_def] >>
  CONV_TAC cv_eval
QED

Theorem bn254_tate_normalizer_arithmetic:
  0 < bn254_tate_power_normalizer /\
  bn254_tate_power_normalizer < bn254_n /\
  ((12 * bn254_p ** 11) *
    10944121435919637611123202872628637544286511096614832948431671568960355723889)
      MOD bn254_n = 1 /\
  ((12 * bn254_p ** 11) * bn254_tate_power_normalizer +
    ((bn254_p ** 12 - 1) DIV bn254_n) *
      (1 + 3 * bn254_p ** 2 - 2 * bn254_p)) MOD bn254_n =
  ((12 * bn254_p ** 11) *
    ((29793968203157093288 + bn254_p + bn254_p ** 3 - bn254_p ** 2)
      DIV bn254_n)) MOD bn254_n /\
  (bn254_tate_power_normalizer * bn254_tate_power_normalizer_inverse)
    MOD bn254_n = 1
Proof
  REWRITE_TAC
    [bn254_tate_power_normalizer_def,
     bn254_tate_power_normalizer_inverse_def, bn254_p_def, bn254_n_def] >>
  CONV_TAC cv_eval
QED

(* These equalities cover every point in the named source domains, including
   infinity.  Power recovery gives uniqueness of the target VALUE, not of an
   exponent for each input; it does not assert classical quotient descent. *)
Theorem bls12381_positive_tate_normalization:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_math_pair Q P =
  bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P)
    bls12381_tate_power_normalizer
Proof
  strip_tac >>
  `Group bls12381_pairing_target` by
    metis_tac[bls12381_pairing_target_group, FiniteGroup_def] >>
  `bls12381_math_pair Q P IN bls12381_pairing_target.carrier /\
   bls12381_normalized_r_miller Q P IN bls12381_pairing_target.carrier` by
    metis_tac[bls12381_math_pair_target, bls12381_normalized_r_miller_target] >>
  `bls12381_pairing_target.exp (bls12381_math_pair Q P) bls12381_n =
     bls12381_pairing_target.id /\
   bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P) bls12381_n =
     bls12381_pairing_target.id` by
    metis_tac[bls12381_first_source_target_exp] >>
  MP_TAC
    (Q.ISPECL
      [`bls12381_pairing_target`, `bls12381_math_pair Q P`,
       `bls12381_normalized_r_miller Q P`, `12 * bls12381_p ** 11`,
       `(34957250116750793652965160338790643891793701667018425215067844768607142319446:num)`,
       `bls12381_n`, `bls12381_tate_power_normalizer`,
       `(bls12381_p ** 12 - 1) DIV bls12381_n`,
       `(15132376222941642752 + bls12381_p) DIV bls12381_n`]
      (Q.GENL [`g`,`u`,`v`] pairing_normalization_from_comparison)) >>
  ASM_SIMP_TAC bool_ss
    [bls12381_scalar_pos, bls12381_tate_normalizer_arithmetic,
     bls12381_positive_tate_comparison]
QED

Theorem bn254_optimal_tate_normalization:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier ==>
  bn254_math_pair Q P =
  bn254_pairing_target.exp (bn254_normalized_r_miller Q P)
    bn254_tate_power_normalizer
Proof
  strip_tac >>
  `Group bn254_pairing_target` by
    metis_tac[bn254_pairing_target_group, FiniteGroup_def] >>
  `bn254_math_pair Q P IN bn254_pairing_target.carrier /\
   bn254_normalized_r_miller Q P IN bn254_pairing_target.carrier` by
    metis_tac[bn254_math_pair_target, bn254_normalized_r_miller_target] >>
  `bn254_pairing_target.exp (bn254_math_pair Q P) bn254_n =
     bn254_pairing_target.id /\
   bn254_pairing_target.exp (bn254_normalized_r_miller Q P) bn254_n =
     bn254_pairing_target.id` by
    metis_tac[bn254_first_source_target_torsion] >>
  MP_TAC
    (Q.ISPECL
      [`bn254_pairing_target`, `bn254_math_pair Q P`,
       `bn254_normalized_r_miller Q P`, `12 * bn254_p ** 11`,
       `(10944121435919637611123202872628637544286511096614832948431671568960355723889:num)`,
       `bn254_n`, `bn254_tate_power_normalizer`,
       `((bn254_p ** 12 - 1) DIV bn254_n) *
          (1 + 3 * bn254_p ** 2 - 2 * bn254_p)`,
       `(29793968203157093288 + bn254_p + bn254_p ** 3 - bn254_p ** 2)
          DIV bn254_n`]
      (Q.GENL [`g`,`u`,`v`] pairing_normalization_from_comparison)) >>
  ASM_SIMP_TAC bool_ss
    [bn254_scalar_pos, bn254_tate_normalizer_arithmetic,
     bn254_optimal_tate_comparison]
QED

Theorem bls12381_tate_normalization_inverse:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_normalized_r_miller Q P =
  bls12381_pairing_target.exp (bls12381_math_pair Q P)
    bls12381_tate_power_normalizer_inverse
Proof
  strip_tac >>
  `Group bls12381_pairing_target` by
    metis_tac[bls12381_pairing_target_group, FiniteGroup_def] >>
  `bls12381_normalized_r_miller Q P IN bls12381_pairing_target.carrier` by
    metis_tac[bls12381_normalized_r_miller_target] >>
  `bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P) bls12381_n =
     bls12381_pairing_target.id` by
    metis_tac[bls12381_first_source_target_exp] >>
  MP_TAC
    (Q.ISPECL
      [`bls12381_pairing_target`, `bls12381_normalized_r_miller Q P`,
       `bls12381_tate_power_normalizer`,
       `bls12381_tate_power_normalizer_inverse`, `bls12381_n`]
      (Q.GENL [`g`,`x`] pairing_normalization_power_inverse)) >>
  ASM_SIMP_TAC bool_ss
    [bls12381_scalar_pos, bls12381_tate_normalizer_arithmetic,
     bls12381_positive_tate_normalization] >>
  metis_tac[]
QED

Theorem bn254_tate_normalization_inverse:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier ==>
  bn254_normalized_r_miller Q P =
  bn254_pairing_target.exp (bn254_math_pair Q P)
    bn254_tate_power_normalizer_inverse
Proof
  strip_tac >>
  `Group bn254_pairing_target` by
    metis_tac[bn254_pairing_target_group, FiniteGroup_def] >>
  `bn254_normalized_r_miller Q P IN bn254_pairing_target.carrier` by
    metis_tac[bn254_normalized_r_miller_target] >>
  `bn254_pairing_target.exp (bn254_normalized_r_miller Q P) bn254_n =
     bn254_pairing_target.id` by
    metis_tac[bn254_first_source_target_torsion] >>
  MP_TAC
    (Q.ISPECL
      [`bn254_pairing_target`, `bn254_normalized_r_miller Q P`,
       `bn254_tate_power_normalizer`, `bn254_tate_power_normalizer_inverse`,
       `bn254_n`]
      (Q.GENL [`g`,`x`] pairing_normalization_power_inverse)) >>
  ASM_SIMP_TAC bool_ss
    [bn254_scalar_pos, bn254_tate_normalizer_arithmetic,
     bn254_optimal_tate_normalization] >>
  metis_tac[]
QED

Theorem bls12381_signed_tate_normalization:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_signed_ate Q P =
  bls12381_pairing_target.inv
    (bls12381_pairing_target.exp (bls12381_normalized_r_miller Q P)
      bls12381_tate_power_normalizer)
Proof
  metis_tac[bls12381_tate_signed_inverse,
            bls12381_positive_tate_normalization]
QED
