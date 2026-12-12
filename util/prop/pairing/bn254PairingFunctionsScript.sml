(* Nonvanishing geometric definition of the G2-first bn254 pairing.
   bn254_math_pair_geometric identifies the total mathematical
   function with the existing geometric Miller normalization;
   bn254_math_pair_target and bn254_math_pair_nonzero prove
   target membership and nonzeroness on the named G2 subgroup and
   full cofactor-one G1 group. *)

Theory bn254PairingFunctions
Ancestors
  cryptoPairingFunctions cryptoPairingModel cryptoPairingGroups
  cryptoPairingMiller cryptoPairingNaturality cryptoExtensionEmbedding
  bn254PairingEndomorphism bn254G1Instance cofactorOneInstances
  pairingTwistInstances pairingTwistMorphisms pairingDegree12Fields
  namedPrimeFields namedPrimes ellipticMorphisms
  shortWeierstrass shortWeierstrassGroup fieldMap field ring group
  polyWeak polyRing polyDivision polynomial polyMonic fieldInstances
  bn254Degree12Certificate arithmetic gcd divides pred_set

(* G2-first, with the original mathematical twist subgroup and the full
   cofactor-one native G1 group.  The normalization is exactly the existing
   geometric N=6u+2 Miller word with Phi and -Phi^2 corrections. *)
Definition bn254_pairing_base_embedding_def:
  bn254_pairing_base_embedding =
    sw_map_point (\c. poly_chop (GF bn254_p) [c])
End

Theorem bn254_pairing_base_field_homo:
  FieldHomo (\c. poly_chop (GF bn254_p) [c])
    bn254_base_field bn254_fp12
Proof
  REWRITE_TAC[FieldHomo_def, bn254_base_field_def, bn254_fp12_def] >>
  irule extension_constant_homo >>
  simp[GF_ring, bn254_fp12_poly_monic, bn254_fp12_poly_degree,
       bn254_p_def]
QED

Theorem bn254_pairing_base_embedding_group_homo:
  GroupHomo bn254_pairing_base_embedding
    bn254_g1_group bn254_fp12_curve_group
Proof
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `GroupHomo (sw_map_point (\c. poly_chop (GF bn254_p) [c]))
    (sw_group bn254_base_field bn254_g1_a bn254_g1_b)
    (sw_group bn254_fp12
      (poly_chop (GF bn254_p) [bn254_g1_a])
      (poly_chop (GF bn254_p) [bn254_g1_b]))` by
    (mp_tac (Q.ISPECL
       [`\c. poly_chop (GF bn254_p) [c]`, `bn254_base_field`,
        `bn254_fp12`, `bn254_g1_a`, `bn254_g1_b`]
       (Q.GENL [`f`,`r`,`s`,`a`,`b`] sw_field_homo_group)) >>
     ASM_SIMP_TAC std_ss
       [bn254_g1_curve, bn254_pairing_base_field_homo]) >>
  fs[bn254_pairing_base_embedding_def, bn254_g1_group_def,
     bn254_fp12_curve_group_def, bn254_g1_a_def, bn254_g1_b_def,
     poly_chop_def, zero_poly_def, GF_eval]
QED

Theorem bn254_pairing_base_embedding_infinity:
  bn254_pairing_base_embedding ECInfinity = ECInfinity
Proof
  simp[bn254_pairing_base_embedding_def, sw_map_point_def]
QED

Theorem bn254_pairing_base_embedding_member:
  P IN bn254_g1_group.carrier ==>
  bn254_pairing_base_embedding P IN bn254_fp12_curve_group.carrier
Proof
  metis_tac[bn254_pairing_base_embedding_group_homo, group_homo_element]
QED

Theorem bn254_pairing_base_field_num:
  c IN bn254_base_field.carrier ==>
  bn254_fp12.sum.exp bn254_fp12.prod.id c =
    poly_chop (GF bn254_p) [c]
Proof
  strip_tac >>
  `c < bn254_p` by fs[bn254_base_field_def, GF_eval] >>
  `bn254_fp12.sum.exp bn254_fp12.prod.id c =
    poly_chop (GF bn254_p) [c MOD bn254_p]` by
    (REWRITE_TAC[bn254_fp12_def] >> irule extension_GF_numeral >>
     simp[bn254_fp12_poly_monic, bn254_fp12_poly_degree,
          bn254_p_def]) >>
  fs[LESS_MOD]
QED

Theorem bn254_pairing_base_embedding_frobenius_sixth:
  P IN bn254_g1_group.carrier ==>
  sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
    (bn254_pairing_base_embedding P) =
  bn254_pairing_base_embedding P
Proof
  Cases_on `P`
  >- simp[bn254_pairing_base_embedding_def, sw_map_point_def] >>
  rename1 `ECAffine u v` >> strip_tac >>
  `u IN bn254_base_field.carrier /\
   v IN bn254_base_field.carrier` by
    fs[bn254_g1_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def] >>
  `u < bn254_p /\ v < bn254_p` by
    fs[bn254_base_field_def, GF_eval] >>
  ASM_SIMP_TAC bool_ss
    [bn254_pairing_base_embedding_def, sw_map_point_def,
     GSYM bn254_pairing_base_field_num, bn254_base_frobenius_sixth]
QED

Theorem bn254_pairing_base_embedding_num:
  P IN bn254_g1_group.carrier ==>
  bn254_pairing_base_embedding P =
    sw_map_point (bn254_fp12.sum.exp bn254_fp12.prod.id) P
Proof
  Cases_on `P` >>
  simp[bn254_pairing_base_embedding_def, sw_map_point_def] >> strip_tac >>
  fs[bn254_g1_group_def, sw_group_carrier, sw_points_member, sw_on_curve_def] >>
  metis_tac[SIMP_RULE (srw_ss()) [] bn254_pairing_base_field_num]
QED

Theorem bn254_pairing_g1_annihilated:
  P IN bn254_g1_group.carrier ==>
  bn254_g1_group.exp P bn254_n = ECInfinity
Proof
  strip_tac >>
  `FiniteGroup bn254_g1_group` by
    metis_tac[bn254_g1_finite_group, FiniteAbelianGroup_def,
              FiniteGroup_def, AbelianGroup_def] >>
  `CARD bn254_g1_group.carrier = bn254_n` by
    simp[bn254_g1_group_def, sw_group_carrier, bn254_g1_card] >>
  metis_tac[finite_group_Fermat, bn254_g1_group_def, sw_group_id]
QED

Theorem bn254_pairing_base_embedding_annihilated:
  P IN bn254_g1_group.carrier ==>
  bn254_fp12_curve_group.exp (bn254_pairing_base_embedding P)
    bn254_n = ECInfinity
Proof
  strip_tac >>
  `Group bn254_g1_group /\ Group bn254_fp12_curve_group` by
    metis_tac[bn254_g1_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def, bn254_fp12_curve,
              bn254_fp12_curve_group_def, short_weierstrass_group] >>
  metis_tac[group_homo_exp, bn254_pairing_base_embedding_group_homo,
            bn254_pairing_g1_annihilated,
            bn254_pairing_base_embedding_infinity]
QED

Theorem bn254_pairing_base_affine_nonself:
  P IN bn254_g1_group.carrier /\
  bn254_pairing_base_embedding P = ECAffine x y ==>
  y <> bn254_fp12.sum.inv y
Proof
  strip_tac >>
  `Group bn254_fp12_curve_group /\
   ECAffine x y IN bn254_fp12_curve_group.carrier` by
    metis_tac[bn254_fp12_curve_group_def, bn254_fp12_curve,
              short_weierstrass_group,
              bn254_pairing_base_embedding_member] >>
  `coprime bn254_n 2` by
    (REWRITE_TAC[bn254_n_def] >> EVAL_TAC) >>
  `bn254_fp12_curve_group.exp (ECAffine x y) bn254_n =
   bn254_fp12_curve_group.id` by
    metis_tac[bn254_pairing_base_embedding_annihilated,
              bn254_fp12_curve_group_def, sw_group_id] >>
  `ECAffine x y <> bn254_fp12_curve_group.id` by
    simp[bn254_fp12_curve_group_def, sw_group_id] >>
  `bn254_fp12_curve_group.inv (ECAffine x y) <> ECAffine x y` by
    metis_tac[pairing_odd_torsion_nonself] >>
  `bn254_fp12_curve_group.inv (ECAffine x y) =
   sw_neg bn254_fp12 (ECAffine x y)` by
    metis_tac[bn254_fp12_curve_group_def, sw_group_inv,
              bn254_fp12_curve, sw_group_carrier] >>
  fs[sw_neg_def]
QED

Theorem bn254_pairing_field_constants[local]:
  bn254_fp12.sum.id = [] /\
  bn254_fp12.sum.exp bn254_fp12.prod.id 3 = [3]
Proof
  conj_tac >- EVAL_TAC >>
  REWRITE_TAC[bn254_fp12_def] >>
  mp_tac (Q.SPECL [`bn254_p`, `bn254_fp12_poly`, `3n`]
    extension_GF_numeral) >>
  simp[bn254_fp12_poly_monic, bn254_fp12_poly_degree,
       bn254_p_def, poly_chop_def, GF_eval]
QED

Theorem bn254_pairing_sixth_homo:
  FieldHomo (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
    bn254_fp12 bn254_fp12
Proof
  mp_tac (Q.INST [`r` |-> `bn254_fp12`, `k` |-> `6n`]
    (INST_TYPE [alpha |-> ``:num list``] pairing_field_frobenius_homo)) >>
  simp[bn254_fp12_finite_field, bn254_fp12_char]
QED

Theorem bn254_pairing_sixth_coefficients[local]:
  bn254_fp12.prod.exp [] (bn254_p ** 6) = [] /\
  bn254_fp12.prod.exp [3] (bn254_p ** 6) = [3]
Proof
  `0 IN bn254_base_field.carrier /\
   3 IN bn254_base_field.carrier` by
    simp[bn254_base_field_def, GF_eval, bn254_p_def] >>
  `0 < bn254_p /\ 3 < bn254_p` by simp[bn254_p_def] >>
  mp_tac (CONJ (Q.SPEC `0` bn254_base_frobenius_sixth)
               (Q.SPEC `3` bn254_base_frobenius_sixth)) >>
  asm_simp_tac std_ss
    [bn254_pairing_base_field_num, poly_chop_def, zero_poly_def, GF_eval]
QED

Theorem bn254_pairing_source_member:
  Q IN bn254_g2_group.carrier ==>
  bn254_twist_embedding Q IN
    pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
Proof
  strip_tac >>
  `bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier` by
    metis_tac[bn254_twist_embedding_group_homo, group_homo_element] >>
  fs[pairing_antifixed_source_def, bn254_fp12_curve_group_def,
     sw_group_carrier, bn254_twist_frobenius_sixth]
QED

Theorem bn254_native_miller_regular:
  Q IN bn254_g2_group.carrier /\
  P IN bn254_g1_group.carrier /\
  bn254_pairing_base_embedding P = ECAffine x y ==>
  !n. pairing_miller_regular bn254_fp12 [] [3]
    (bn254_twist_embedding Q) n x y
Proof
  strip_tac >>
  `sw_on_curve bn254_fp12 [] [3] (ECAffine x y)` by
    metis_tac[bn254_pairing_base_embedding_member,
              bn254_fp12_curve_group_def, sw_group_carrier,
              sw_points_member] >>
  `bn254_fp12.prod.exp x (bn254_p ** 6) = x /\
   bn254_fp12.prod.exp y (bn254_p ** 6) = y` by
    (mp_tac bn254_pairing_base_embedding_frobenius_sixth >>
     asm_simp_tac (srw_ss())[sw_map_point_def]) >>
  `y <> bn254_fp12.sum.inv y` by
    metis_tac[bn254_pairing_base_affine_nonself] >>
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[3]:num list`,
     `h` |-> `\z. bn254_fp12.prod.exp z (bn254_p ** 6)`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_antifixed_source_closed))) >>
  asm_simp_tac std_ss
    [bn254_fp12_curve, bn254_pairing_sixth_homo,
     bn254_pairing_sixth_coefficients] >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[3]:num list`,
     `h` |-> `\z. bn254_fp12.prod.exp z (bn254_p ** 6)`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_antifixed_source_regular))) >>
  asm_simp_tac std_ss
    [bn254_fp12_curve, bn254_pairing_sixth_homo,
     bn254_pairing_sixth_coefficients] >> strip_tac >>
  gen_tac >> irule pairing_closed_source_miller_regular >>
  qexists_tac
    `pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))` >>
  metis_tac[bn254_pairing_source_member]
QED


Theorem bn254_pairing_source_closed:
  ECInfinity IN pairing_antifixed_source bn254_fp12 [] [3]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) /\
  (!U V. U IN pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) /\
    V IN pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
    sw_add bn254_fp12 [] [3n] U V IN
      pairing_antifixed_source bn254_fp12 [] [3]
        (\z. bn254_fp12.prod.exp z (bn254_p ** 6)))
Proof
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[3]:num list`,
     `h` |-> `\z. bn254_fp12.prod.exp z (bn254_p ** 6)`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_antifixed_source_closed))) >>
  asm_simp_tac std_ss
    [bn254_fp12_curve, bn254_pairing_sixth_homo,
     bn254_pairing_sixth_coefficients] >> strip_tac >> metis_tac[]
QED

Theorem bn254_pairing_source_scalar:
  U IN pairing_antifixed_source bn254_fp12 [] [3]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
  bn254_fp12_curve_group.exp U n IN
    pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
Proof
  REWRITE_TAC[bn254_fp12_curve_group_def] >>
  metis_tac[bn254_pairing_source_closed, pairing_closed_source_scalar]
QED

Theorem bn254_pairing_source_neg:
  U IN pairing_antifixed_source bn254_fp12 [] [3]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
  sw_neg bn254_fp12 U IN pairing_antifixed_source bn254_fp12 [] [3]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  fs[pairing_antifixed_source_def] >>
  conj_tac >- metis_tac[sw_neg_on_curve, bn254_fp12_curve] >>
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bn254_fp12`, `s` |-> `bn254_fp12`,
     `a` |-> `[]:num list`, `b` |-> `[3n]`, `P` |-> `U`,
     `f` |-> `\z. bn254_fp12.prod.exp z (bn254_p ** 6)`]
    (INST_TYPE [alpha |-> ``:num list``, beta |-> ``:num list``]
      sw_field_homo_neg))) >>
  asm_simp_tac std_ss [bn254_pairing_sixth_homo, sw_points_member]
QED

Theorem bn254_pairing_source_factor_regular:
  P IN bn254_g1_group.carrier /\
  bn254_pairing_base_embedding P = ECAffine x y ==>
  !U V. U IN pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) /\
    V IN pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
    pairing_fraction_regular bn254_fp12
      (pairing_factor bn254_fp12 [] [3n] U V x y)
Proof
  strip_tac >>
  `sw_on_curve bn254_fp12 [] [3] (ECAffine x y)` by
    metis_tac[bn254_pairing_base_embedding_member,
              bn254_fp12_curve_group_def, sw_group_carrier,
              sw_points_member] >>
  `bn254_fp12.prod.exp x (bn254_p ** 6) = x /\
   bn254_fp12.prod.exp y (bn254_p ** 6) = y` by
    (mp_tac bn254_pairing_base_embedding_frobenius_sixth >>
     asm_simp_tac (srw_ss())[sw_map_point_def]) >>
  `y <> bn254_fp12.sum.inv y` by
    metis_tac[bn254_pairing_base_affine_nonself] >>
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[3]:num list`,
     `h` |-> `\z. bn254_fp12.prod.exp z (bn254_p ** 6)`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_antifixed_source_regular))) >>
  asm_simp_tac std_ss
    [bn254_fp12_curve, bn254_pairing_sixth_homo,
     bn254_pairing_sixth_coefficients]
QED

Definition bn254_math_pair_def:
  bn254_math_pair Q P =
    bn254_pairing_final
      (pairing_fraction_projection bn254_fp12
        (bn254_geometric_optimal_miller
          (bn254_twist_embedding Q)
          (bn254_pairing_base_embedding P)))
End

Theorem bn254_pairing_twist_embedding_infinity:
  bn254_twist_embedding ECInfinity = ECInfinity
Proof
  simp[bn254_twist_embedding_def, combinTheory.o_THM,
       sw_map_point_def, ellipticScalingTheory.sw_scale_point_def]
QED

Theorem bn254_math_pair_infinity:
  bn254_math_pair Q ECInfinity = bn254_fp12.prod.id /\
  bn254_math_pair ECInfinity P = bn254_fp12.prod.id
Proof
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  simp[bn254_math_pair_def, bn254_pairing_base_embedding_infinity,
       bn254_pairing_twist_embedding_infinity,
       bn254_geometric_optimal_miller_infinity,
       pairing_fraction_projection_def,
       field_inv_one, field_mult_lone, field_one_element,
       bn254_pairing_final_def, pairing_final_exponent_def, field_one_exp]
QED

(* The native psi homomorphism, its covariance and its iterates establish
   these correction domains; they are not additional public hypotheses. *)
Theorem bn254_pairing_correction_sources:
  Q IN bn254_g2_subgroup.carrier ==>
  sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (bn254_twist_embedding Q) IN
    pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) /\
  sw_neg bn254_fp12
    (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
      (bn254_twist_embedding Q)) IN
    pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
Proof
  strip_tac >>
  `Q IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_subgroup_is_subgroup, subgroup_element] >>
  `bn254_twist_embedding Q IN
    pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))` by
    metis_tac[bn254_pairing_source_member] >>
  `sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (bn254_twist_embedding Q) =
    bn254_fp12_curve_group.exp (bn254_twist_embedding Q) bn254_p /\
   sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
      (bn254_twist_embedding Q) =
    bn254_fp12_curve_group.exp (bn254_twist_embedding Q) (bn254_p ** 2)` by
    metis_tac[bn254_embedded_frobenius_scalar,
              bn254_embedded_frobenius_iterates] >>
  metis_tac[bn254_pairing_source_scalar, bn254_pairing_source_neg]
QED

Theorem bn254_native_geometric_miller_regular:
  Q IN bn254_g2_subgroup.carrier /\
  P IN bn254_g1_group.carrier ==>
  pairing_fraction_regular bn254_fp12
    (bn254_geometric_optimal_miller
      (bn254_twist_embedding Q) (bn254_pairing_base_embedding P))
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `Q IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_subgroup_is_subgroup, subgroup_element] >>
  Cases_on `bn254_pairing_base_embedding P`
  >- simp[bn254_geometric_optimal_miller_infinity,
          pairing_fraction_regular_def, field_one_nonzero] >>
  rename1 `bn254_pairing_base_embedding P = ECAffine x y` >>
  Cases_on `bn254_twist_embedding Q = ECInfinity`
  >- simp[bn254_geometric_optimal_miller_infinity,
          pairing_fraction_regular_def, field_one_nonzero] >>
  `bn254_twist_embedding Q IN
    pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))` by
    metis_tac[bn254_pairing_source_member] >>
  `bn254_fp12_curve_group.exp (bn254_twist_embedding Q)
      29793968203157093288 IN
    pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))` by
    metis_tac[bn254_pairing_source_scalar] >>
  drule_all bn254_pairing_correction_sources >> strip_tac >>
  `sw_add bn254_fp12 [] [3n]
    (bn254_fp12_curve_group.exp (bn254_twist_embedding Q)
      29793968203157093288)
    (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
      (bn254_twist_embedding Q)) IN
    pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))` by
    metis_tac[bn254_pairing_source_closed] >>
  asm_simp_tac std_ss
    [bn254_geometric_optimal_miller_def, bn254_pairing_field_constants,
     LET_THM, GSYM bn254_fp12_curve_group_def] >>
  metis_tac[bn254_native_miller_regular, pairing_miller_fraction_regular,
            bn254_pairing_source_factor_regular, pairing_fraction_regular_mul]
QED

Theorem bn254_native_geometric_miller_denominator:
  Q IN bn254_g2_subgroup.carrier /\
  P IN bn254_g1_group.carrier ==>
  SND (bn254_geometric_optimal_miller
    (bn254_twist_embedding Q) (bn254_pairing_base_embedding P)) <>
  bn254_fp12.sum.id
Proof
  metis_tac[bn254_native_geometric_miller_regular,
            pairing_fraction_regular_def, field_nonzero_eq,
            bn254_fp12_finite_field, finite_field_is_field]
QED

Theorem bn254_math_pair_geometric:
  Q IN bn254_g2_subgroup.carrier /\
  P IN bn254_g1_group.carrier ==>
  bn254_geometric_optimal_ate
    (bn254_twist_embedding Q) (bn254_pairing_base_embedding P) =
  SOME (bn254_math_pair Q P)
Proof
  strip_tac >>
  drule_all bn254_native_geometric_miller_denominator >> strip_tac >>
  simp[bn254_geometric_optimal_reduction, bn254_math_pair_def,
       pairing_fraction_projection_some]
QED

Theorem bn254_math_pair_target:
  Q IN bn254_g2_subgroup.carrier /\
  P IN bn254_g1_group.carrier ==>
  bn254_math_pair Q P IN bn254_pairing_target.carrier
Proof
  metis_tac[bn254_native_geometric_miller_regular,
            bn254_geometric_optimal_target,
            bn254_math_pair_geometric, optionTheory.SOME_11]
QED

Theorem bn254_math_pair_nonzero:
  Q IN bn254_g2_subgroup.carrier /\
  P IN bn254_g1_group.carrier ==>
  bn254_math_pair Q P IN ring_nonzero bn254_fp12
Proof
  metis_tac[bn254_math_pair_target, bn254_pairing_target_def,
            pairing_target_element, field_nonzero_eq,
            bn254_fp12_finite_field, finite_field_is_field]
QED
