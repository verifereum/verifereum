(* Nonvanishing geometric definition of the G2-first bls12381 pairing.
   bls12381_math_pair_geometric identifies the total mathematical
   function with the existing geometric Miller normalization;
   bls12381_math_pair_target and bls12381_math_pair_nonzero prove
   target membership and nonzeroness on the named G2 subgroup and
   G1 prime subgroup. *)

Theory cryptoPairingFunctions
Ancestors
  cryptoPairingModel cryptoPairingGroups
  cryptoPairingMiller cryptoPairingNaturality cryptoExtensionEmbedding
  bls12381G1Instance pairingTwistInstances pairingTwistMorphisms
  pairingDegree12Fields namedPrimeFields namedPrimes ellipticMorphisms
  shortWeierstrass shortWeierstrassGroup fieldMap field ring group
  polyWeak polyRing polyDivision polynomial polyMonic fieldInstances
  bls12381Degree12Certificate arithmetic gcd divides pred_set

(* Total division projects the very same geometric numerator/denominator.
   The theorems below establish that neither component vanishes on the
   original named source groups; no option choice supplies the callback. *)
Definition pairing_fraction_projection_def:
  pairing_fraction_projection (r:'a ring) f =
    r.prod.op (FST f) (Inv r (SND f))
End

Theorem pairing_fraction_projection_some:
  SND f <> (r:'a ring).sum.id ==>
  pairing_fraction_value r f = SOME (pairing_fraction_projection r f)
Proof
  PairCases_on `f` >>
  simp[pairing_fraction_value_def, pairing_fraction_projection_def]
QED

Theorem pairing_fraction_projection_nonzero:
  Field (r:'a ring) /\ pairing_fraction_regular r f ==>
  pairing_fraction_projection r f IN ring_nonzero r
Proof
  strip_tac >>
  `SND f <> r.sum.id` by
    fs[pairing_fraction_regular_def, field_nonzero_eq] >>
  metis_tac[pairing_fraction_regular_value,
            pairing_fraction_projection_some, optionTheory.SOME_11]
QED

Definition bls12381_pairing_base_embedding_def:
  bls12381_pairing_base_embedding =
    sw_map_point (\c. poly_chop (GF bls12381_p) [c])
End

Theorem bls12381_pairing_base_field_homo:
  FieldHomo (\c. poly_chop (GF bls12381_p) [c])
    bls12381_base_field bls12381_fp12
Proof
  REWRITE_TAC[FieldHomo_def, bls12381_base_field_def, bls12381_fp12_def] >>
  irule extension_constant_homo >>
  simp[GF_ring, bls12381_fp12_poly_monic, bls12381_fp12_poly_degree,
       bls12381_p_def]
QED

Theorem bls12381_pairing_base_embedding_group_homo:
  GroupHomo bls12381_pairing_base_embedding
    bls12381_g1_group bls12381_fp12_curve_group
Proof
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `GroupHomo (sw_map_point (\c. poly_chop (GF bls12381_p) [c]))
    (sw_group bls12381_base_field bls12381_g1_a bls12381_g1_b)
    (sw_group bls12381_fp12
      (poly_chop (GF bls12381_p) [bls12381_g1_a])
      (poly_chop (GF bls12381_p) [bls12381_g1_b]))` by
    (mp_tac (Q.ISPECL
       [`\c. poly_chop (GF bls12381_p) [c]`, `bls12381_base_field`,
        `bls12381_fp12`, `bls12381_g1_a`, `bls12381_g1_b`]
       (Q.GENL [`f`,`r`,`s`,`a`,`b`] sw_field_homo_group)) >>
     ASM_SIMP_TAC std_ss
       [bls12381_g1_curve, bls12381_pairing_base_field_homo]) >>
  fs[bls12381_pairing_base_embedding_def, bls12381_g1_group_def,
     bls12381_fp12_curve_group_def, bls12381_g1_a_def, bls12381_g1_b_def,
     poly_chop_def, zero_poly_def, GF_eval]
QED

Theorem bls12381_pairing_base_embedding_infinity:
  bls12381_pairing_base_embedding ECInfinity = ECInfinity
Proof
  simp[bls12381_pairing_base_embedding_def, sw_map_point_def]
QED

Theorem bls12381_pairing_base_embedding_member:
  P IN bls12381_g1_group.carrier ==>
  bls12381_pairing_base_embedding P IN bls12381_fp12_curve_group.carrier
Proof
  metis_tac[bls12381_pairing_base_embedding_group_homo, group_homo_element]
QED

Theorem bls12381_pairing_base_field_num:
  c IN bls12381_base_field.carrier ==>
  bls12381_fp12.sum.exp bls12381_fp12.prod.id c =
    poly_chop (GF bls12381_p) [c]
Proof
  strip_tac >>
  `c < bls12381_p` by fs[bls12381_base_field_def, GF_eval] >>
  `bls12381_fp12.sum.exp bls12381_fp12.prod.id c =
    poly_chop (GF bls12381_p) [c MOD bls12381_p]` by
    (REWRITE_TAC[bls12381_fp12_def] >> irule extension_GF_numeral >>
     simp[bls12381_fp12_poly_monic, bls12381_fp12_poly_degree,
          bls12381_p_def]) >>
  fs[LESS_MOD]
QED

Theorem bls12381_pairing_base_embedding_frobenius_sixth:
  P IN bls12381_g1_group.carrier ==>
  sw_map_point (\z. bls12381_fp12.prod.exp z (bls12381_p ** 6))
    (bls12381_pairing_base_embedding P) =
  bls12381_pairing_base_embedding P
Proof
  Cases_on `P`
  >- simp[bls12381_pairing_base_embedding_def, sw_map_point_def] >>
  rename1 `ECAffine u v` >> strip_tac >>
  `u IN bls12381_base_field.carrier /\
   v IN bls12381_base_field.carrier` by
    fs[bls12381_g1_group_def, sw_group_carrier, sw_points_member,
       sw_on_curve_def] >>
  `u < bls12381_p /\ v < bls12381_p` by
    fs[bls12381_base_field_def, GF_eval] >>
  ASM_SIMP_TAC bool_ss
    [bls12381_pairing_base_embedding_def, sw_map_point_def,
     GSYM bls12381_pairing_base_field_num, bls12381_base_frobenius_sixth]
QED

Theorem pairing_odd_torsion_nonself:
  Group (g:'a group) /\ x IN g.carrier /\ g.exp x n = g.id /\
  coprime n 2 /\ x <> g.id ==> g.inv x <> x
Proof
  strip_tac >> strip_tac >>
  `g.exp x 2 = g.id` by
    (`2 = SUC 1` by decide_tac >>
     asm_simp_tac bool_ss[group_exp_SUC, group_exp_1] >>
     metis_tac[group_linv]) >>
  `order g x divides n /\ order g x divides 2` by
    metis_tac[group_order_divides_exp] >>
  `order g x = 1` by
    metis_tac[GCD_IS_GREATEST_COMMON_DIVISOR, DIVIDES_ONE] >>
  metis_tac[group_order_eq_1]
QED

Theorem bls12381_pairing_g1_annihilated:
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_g1_group.exp P bls12381_n = ECInfinity
Proof
  strip_tac >>
  `FiniteGroup bls12381_g1_group` by
    metis_tac[bls12381_g1_finite_group, FiniteAbelianGroup_def,
              FiniteGroup_def, AbelianGroup_def] >>
  `FiniteGroup bls12381_g1_subgroup` by
    metis_tac[finite_subgroup_finite_group,
              bls12381_g1_subgroup_is_subgroup] >>
  `bls12381_g1_subgroup.exp P bls12381_n = bls12381_g1_subgroup.id` by
    metis_tac[finite_group_Fermat, bls12381_g1_subgroup_card] >>
  metis_tac[subgroup_exp, subgroup_id, bls12381_g1_subgroup_is_subgroup,
            bls12381_g1_group_def, sw_group_id]
QED

Theorem bls12381_pairing_base_embedding_annihilated:
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_fp12_curve_group.exp (bls12381_pairing_base_embedding P)
    bls12381_n = ECInfinity
Proof
  strip_tac >>
  `P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_subgroup_is_subgroup, subgroup_element] >>
  `Group bls12381_g1_group /\ Group bls12381_fp12_curve_group` by
    metis_tac[bls12381_g1_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def, bls12381_fp12_curve,
              bls12381_fp12_curve_group_def, short_weierstrass_group] >>
  metis_tac[group_homo_exp, bls12381_pairing_base_embedding_group_homo,
            bls12381_pairing_g1_annihilated,
            bls12381_pairing_base_embedding_infinity]
QED

Theorem bls12381_pairing_base_affine_nonself:
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y ==>
  y <> bls12381_fp12.sum.inv y
Proof
  strip_tac >>
  `P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_subgroup_is_subgroup, subgroup_element] >>
  `Group bls12381_fp12_curve_group /\
   ECAffine x y IN bls12381_fp12_curve_group.carrier` by
    metis_tac[bls12381_fp12_curve_group_def, bls12381_fp12_curve,
              short_weierstrass_group,
              bls12381_pairing_base_embedding_member] >>
  `coprime bls12381_n 2` by
    (REWRITE_TAC[bls12381_n_def] >> EVAL_TAC) >>
  `bls12381_fp12_curve_group.exp (ECAffine x y) bls12381_n =
   bls12381_fp12_curve_group.id` by
    metis_tac[bls12381_pairing_base_embedding_annihilated,
              bls12381_fp12_curve_group_def, sw_group_id] >>
  `ECAffine x y <> bls12381_fp12_curve_group.id` by
    simp[bls12381_fp12_curve_group_def, sw_group_id] >>
  `bls12381_fp12_curve_group.inv (ECAffine x y) <> ECAffine x y` by
    metis_tac[pairing_odd_torsion_nonself] >>
  `bls12381_fp12_curve_group.inv (ECAffine x y) =
   sw_neg bls12381_fp12 (ECAffine x y)` by
    metis_tac[bls12381_fp12_curve_group_def, sw_group_inv,
              bls12381_fp12_curve, sw_group_carrier] >>
  fs[sw_neg_def]
QED

(* Positive |x| is intentional: this is not silently the signed-x Ate
   normalization, and no executable line normalization is asserted here. *)
Definition bls12381_math_pair_def:
  bls12381_math_pair Q P =
    bls12381_pairing_final
      (pairing_fraction_projection bls12381_fp12
        (bls12381_geometric_positive_miller
          (bls12381_twist_embedding Q)
          (bls12381_pairing_base_embedding P)))
End

Theorem bls12381_pairing_twist_embedding_infinity:
  bls12381_twist_embedding ECInfinity = ECInfinity
Proof
  simp[bls12381_twist_embedding_def, combinTheory.o_THM,
       sw_map_point_def, ellipticScalingTheory.sw_scale_point_def]
QED

Theorem bls12381_math_pair_infinity:
  bls12381_math_pair Q ECInfinity = bls12381_fp12.prod.id /\
  bls12381_math_pair ECInfinity P = bls12381_fp12.prod.id
Proof
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  simp[bls12381_math_pair_def, bls12381_pairing_base_embedding_infinity,
       bls12381_pairing_twist_embedding_infinity,
       bls12381_geometric_positive_miller_def,
       pairing_geometric_miller_infinity, pairing_fraction_projection_def,
       field_inv_one, field_mult_lone, field_one_element,
       bls12381_pairing_final_def, pairing_final_exponent_def, field_one_exp]
QED

Theorem bls12381_pairing_field_constants[local]:
  bls12381_fp12.sum.id = [] /\
  bls12381_fp12.sum.exp bls12381_fp12.prod.id 4 = [4]
Proof
  conj_tac >- EVAL_TAC >>
  REWRITE_TAC[bls12381_fp12_def] >>
  mp_tac (Q.SPECL [`bls12381_p`, `bls12381_fp12_poly`, `4n`]
    extension_GF_numeral) >>
  simp[bls12381_fp12_poly_monic, bls12381_fp12_poly_degree,
       bls12381_p_def, poly_chop_def, GF_eval]
QED

Theorem bls12381_pairing_sixth_homo:
  FieldHomo (\z. bls12381_fp12.prod.exp z (bls12381_p ** 6))
    bls12381_fp12 bls12381_fp12
Proof
  mp_tac (Q.INST [`r` |-> `bls12381_fp12`, `k` |-> `6n`]
    (INST_TYPE [alpha |-> ``:num list``] pairing_field_frobenius_homo)) >>
  simp[bls12381_fp12_finite_field, bls12381_fp12_char]
QED

Theorem bls12381_pairing_sixth_coefficients[local]:
  bls12381_fp12.prod.exp [] (bls12381_p ** 6) = [] /\
  bls12381_fp12.prod.exp [4] (bls12381_p ** 6) = [4]
Proof
  `0 IN bls12381_base_field.carrier /\
   4 IN bls12381_base_field.carrier` by
    simp[bls12381_base_field_def, GF_eval, bls12381_p_def] >>
  `0 < bls12381_p /\ 4 < bls12381_p` by simp[bls12381_p_def] >>
  mp_tac (CONJ (Q.SPEC `0` bls12381_base_frobenius_sixth)
               (Q.SPEC `4` bls12381_base_frobenius_sixth)) >>
  asm_simp_tac std_ss
    [bls12381_pairing_base_field_num, poly_chop_def, zero_poly_def, GF_eval]
QED

Theorem bls12381_pairing_source_member:
  Q IN bls12381_g2_group.carrier ==>
  bls12381_twist_embedding Q IN
    pairing_antifixed_source bls12381_fp12 [] [4]
      (\z. bls12381_fp12.prod.exp z (bls12381_p ** 6))
Proof
  strip_tac >>
  `bls12381_twist_embedding Q IN bls12381_fp12_curve_group.carrier` by
    metis_tac[bls12381_twist_embedding_group_homo, group_homo_element] >>
  fs[pairing_antifixed_source_def, bls12381_fp12_curve_group_def,
     sw_group_carrier, bls12381_twist_frobenius_sixth]
QED

Theorem bls12381_native_miller_regular:
  Q IN bls12381_g2_group.carrier /\
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y ==>
  !n. pairing_miller_regular bls12381_fp12 [] [4]
    (bls12381_twist_embedding Q) n x y
Proof
  strip_tac >>
  `P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_subgroup_is_subgroup, subgroup_element] >>
  `sw_on_curve bls12381_fp12 [] [4] (ECAffine x y)` by
    metis_tac[bls12381_pairing_base_embedding_member,
              bls12381_fp12_curve_group_def, sw_group_carrier,
              sw_points_member] >>
  `bls12381_fp12.prod.exp x (bls12381_p ** 6) = x /\
   bls12381_fp12.prod.exp y (bls12381_p ** 6) = y` by
    (mp_tac bls12381_pairing_base_embedding_frobenius_sixth >>
     asm_simp_tac (srw_ss())[sw_map_point_def]) >>
  `y <> bls12381_fp12.sum.inv y` by
    metis_tac[bls12381_pairing_base_affine_nonself] >>
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bls12381_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[4]:num list`,
     `h` |-> `\z. bls12381_fp12.prod.exp z (bls12381_p ** 6)`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_antifixed_source_closed))) >>
  asm_simp_tac std_ss
    [bls12381_fp12_curve, bls12381_pairing_sixth_homo,
     bls12381_pairing_sixth_coefficients] >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bls12381_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[4]:num list`,
     `h` |-> `\z. bls12381_fp12.prod.exp z (bls12381_p ** 6)`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_antifixed_source_regular))) >>
  asm_simp_tac std_ss
    [bls12381_fp12_curve, bls12381_pairing_sixth_homo,
     bls12381_pairing_sixth_coefficients] >> strip_tac >>
  gen_tac >> irule pairing_closed_source_miller_regular >>
  qexists_tac
    `pairing_antifixed_source bls12381_fp12 [] [4]
      (\z. bls12381_fp12.prod.exp z (bls12381_p ** 6))` >>
  metis_tac[bls12381_pairing_source_member]
QED

Theorem bls12381_native_geometric_miller_regular:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  pairing_fraction_regular bls12381_fp12
    (bls12381_geometric_positive_miller
      (bls12381_twist_embedding Q) (bls12381_pairing_base_embedding P))
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field, finite_field_is_field] >>
  `Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_subgroup_is_subgroup, subgroup_element] >>
  Cases_on `bls12381_pairing_base_embedding P`
  >- simp[bls12381_geometric_positive_miller_def,
          pairing_geometric_miller_infinity, pairing_fraction_regular_def,
          field_one_nonzero] >>
  rename1 `bls12381_pairing_base_embedding P = ECAffine x y` >>
  Cases_on `bls12381_twist_embedding Q = ECInfinity`
  >- simp[bls12381_geometric_positive_miller_def,
          pairing_geometric_miller_infinity, pairing_fraction_regular_def,
          field_one_nonzero] >>
  asm_simp_tac std_ss
    [bls12381_geometric_positive_miller_def, pairing_geometric_miller_def,
     bls12381_pairing_field_constants] >>
  metis_tac[bls12381_native_miller_regular, pairing_miller_fraction_regular]
QED

Theorem bls12381_native_geometric_miller_denominator:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  SND (bls12381_geometric_positive_miller
    (bls12381_twist_embedding Q) (bls12381_pairing_base_embedding P)) <>
  bls12381_fp12.sum.id
Proof
  metis_tac[bls12381_native_geometric_miller_regular,
            pairing_fraction_regular_def, field_nonzero_eq,
            bls12381_fp12_finite_field, finite_field_is_field]
QED

Theorem bls12381_math_pair_geometric:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_geometric_positive_ate
    (bls12381_twist_embedding Q) (bls12381_pairing_base_embedding P) =
  SOME (bls12381_math_pair Q P)
Proof
  strip_tac >>
  drule_all bls12381_native_geometric_miller_denominator >>
  strip_tac >>
  simp[bls12381_geometric_positive_reduction, bls12381_math_pair_def,
       pairing_fraction_projection_some]
QED

Theorem bls12381_math_pair_target:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_math_pair Q P IN bls12381_pairing_target.carrier
Proof
  metis_tac[bls12381_native_geometric_miller_regular,
            bls12381_geometric_positive_target,
            bls12381_math_pair_geometric, optionTheory.SOME_11]
QED

Theorem bls12381_math_pair_nonzero:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_math_pair Q P IN ring_nonzero bls12381_fp12
Proof
  metis_tac[bls12381_math_pair_target, bls12381_pairing_target_def,
            pairing_target_element, field_nonzero_eq,
            bls12381_fp12_finite_field, finite_field_is_field]
QED
