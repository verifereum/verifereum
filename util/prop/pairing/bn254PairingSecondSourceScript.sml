(* Second-argument (G1) homomorphism laws for the bn254 pairing.
   bn254_math_pair_h1_homo and bn254_math_pair_h1_scalar
   prove additivity and natural-scalar compatibility for each named G2
   subgroup point, using concrete factor support and reciprocity. The G1
   domain is the full cofactor-one group. These are concrete laws, not
   generic bilinearity assumptions. *)

Theory bn254PairingSecondSource
Ancestors
  bn254PairingFirstSource bn254PairingFunctions bn254PairingEndomorphism
  cryptoPairingFunctions cryptoPairingGroups cryptoPairingModel
  cryptoPairingNaturality cryptoPairingSupport cryptoPairingWordGeometry
  cryptoPairingGeometry cryptoExtensionEmbedding pairingDegree12Fields
  pairingTwistInstances pairingTwistMorphisms bn254G1Instance
  ellipticMorphisms shortWeierstrass shortWeierstrassGroup
  cryptoPairingWords cryptoPairingReciprocity cryptoPairingDivisorEvaluation
  cryptoPairingMillerGeometry cryptoPairingCocycle
  namedPrimes ringLib integer
  fieldMap field ring group arithmetic list pred_set
  cryptoPairingReduction rich_list
Libs
  intLib

val _ = Parse.hide "X";

(* Separation uses the full cofactor-one G1 group, rather than a chosen
   generator.  Its nonzero affine points cannot be both Phi^6-fixed and
   Phi^6-antifixed: their odd torsion excludes self-negation. *)
Theorem bn254_second_source_base_outside:
  P IN bn254_g1_group.carrier /\
  bn254_pairing_base_embedding P = ECAffine x y ==>
  ~(ECAffine x y IN pairing_antifixed_source bn254_fp12 [] [3]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)))
Proof
  strip_tac >>
  `y <> bn254_fp12.sum.inv y` by
    metis_tac[bn254_pairing_base_affine_nonself] >>
  `sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
      (ECAffine x y) = ECAffine x y` by
    metis_tac[bn254_pairing_base_embedding_frobenius_sixth] >>
  fs[pairing_antifixed_source_def, sw_map_point_def, sw_neg_def]
QED

Theorem bn254_second_source_affine_outside_base:
  ECAffine x y IN pairing_antifixed_source bn254_fp12 [] [3]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
  ~(ECAffine x y IN
    IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier)
Proof
  simp[IN_IMAGE] >> metis_tac[bn254_second_source_base_outside]
QED

Theorem bn254_second_source_groups:
  Group bn254_g1_group /\ Group bn254_fp12_curve_group
Proof
  metis_tac[bn254_g1_finite_group, FiniteAbelianGroup_def, FiniteGroup_def,
    AbelianGroup_def, bn254_fp12_curve, short_weierstrass_group,
    bn254_fp12_curve_group_def]
QED

Theorem bn254_second_source_base_add:
  P IN bn254_g1_group.carrier /\ Q IN bn254_g1_group.carrier ==>
  bn254_pairing_base_embedding (bn254_g1_group.op P Q) =
  sw_add bn254_fp12 [] [3n] (bn254_pairing_base_embedding P)
    (bn254_pairing_base_embedding Q)
Proof
  strip_tac >>
  irule (CONJUNCT2 (REWRITE_RULE
    [GroupHomo_def, bn254_fp12_curve_group_def, sw_group_op]
    bn254_pairing_base_embedding_group_homo)) >>
  asm_rewrite_tac[]
QED

Theorem bn254_second_source_base_neg:
  P IN bn254_g1_group.carrier ==>
  bn254_pairing_base_embedding (bn254_g1_group.inv P) =
  sw_neg bn254_fp12 (bn254_pairing_base_embedding P)
Proof
  strip_tac >>
  `bn254_pairing_base_embedding P IN sw_points bn254_fp12 [] [3]` by
    metis_tac[bn254_pairing_base_embedding_member,
      bn254_fp12_curve_group_def, sw_group_carrier] >>
  mp_tac (Q.ISPECL [`bn254_pairing_base_embedding`, `bn254_g1_group`,
    `bn254_fp12_curve_group`] group_homo_inv) >>
  asm_simp_tac std_ss
    [bn254_second_source_groups, bn254_pairing_base_embedding_group_homo] >>
  disch_then (mp_tac o Q.SPEC `P`) >>
  asm_simp_tac std_ss
    [bn254_fp12_curve_group_def, sw_group_inv, bn254_fp12_curve]
QED

Theorem bn254_second_source_base_closed:
  (!R. R IN IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier ==>
    sw_on_curve bn254_fp12 [] [3n] R) /\
  (!R S.
    R IN IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier /\
    S IN IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier ==>
    sw_add bn254_fp12 [] [3n] R S IN
      IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier) /\
  (!R. R IN IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier ==>
    sw_neg bn254_fp12 R IN
      IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier)
Proof
  match_mp_tac extension_curve_image_closed >>
  asm_simp_tac std_ss
    [bn254_fp12_curve, bn254_second_source_groups,
     GSYM bn254_fp12_curve_group_def,
     bn254_pairing_base_embedding_group_homo]
QED

(* This is the actual canonical factor evaluated in the opposite source,
   with the same normalized value one at infinity as geometric words. *)
Definition bn254_pairing_kappa_def:
  (bn254_pairing_kappa P1 P2 ECInfinity = bn254_fp12.prod.id) /\
  (bn254_pairing_kappa P1 P2 (ECAffine x y) =
    pairing_fraction_projection bn254_fp12
      (pairing_factor bn254_fp12 [] [3]
        (bn254_pairing_base_embedding P1)
        (bn254_pairing_base_embedding P2) x y))
End

Theorem bn254_second_source_kappa_regular:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  ECAffine x y IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
  pairing_fraction_regular bn254_fp12
    (pairing_factor bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1)
      (bn254_pairing_base_embedding P2) x y)
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`, `b` |-> `[3n]`,
     `src` |->
       `IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_closed_source_factor_regular)) >>
  asm_simp_tac std_ss
    [bn254_fp12_curve, bn254_second_source_base_closed] >>
  impl_tac
  >- (conj_tac >- fs[pairing_antifixed_source_def] >>
      irule bn254_second_source_affine_outside_base >>
      asm_rewrite_tac[]) >>
  disch_then (mp_tac o Q.SPECL
    [`bn254_pairing_base_embedding P1`, `bn254_pairing_base_embedding P2`]) >>
  impl_tac
  >- (conj_tac >> irule IMAGE_IN >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[]
QED

Theorem bn254_second_source_kappa_nonzero:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
  bn254_pairing_kappa P1 P2 U IN ring_nonzero bn254_fp12
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  Cases_on `U`
  >- simp[bn254_pairing_kappa_def, field_one_nonzero] >>
  simp[bn254_pairing_kappa_def] >>
  irule pairing_fraction_projection_nonzero >> asm_rewrite_tac[] >>
  irule bn254_second_source_kappa_regular >> asm_rewrite_tac[]
QED

Theorem pairing_second_source_projection_homo[local]:
  Field (r:'a ring) /\ Field (s:'b ring) /\ FieldHomo f r s /\
  pairing_fraction_regular r u ==>
  pairing_fraction_projection s (f (FST u), f (SND u)) =
  f (pairing_fraction_projection r u)
Proof
  Cases_on `u` >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND,
    pairing_fraction_regular_def, pairing_fraction_projection_def] >>
  strip_tac >> irule EQ_SYM >>
  irule (REWRITE_RULE [field_div_def] pairing_field_homo_division) >>
  asm_rewrite_tac[] >> metis_tac[field_nonzero_element]
QED

Theorem bn254_second_source_kappa_transport:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) /\
  FieldHomo f bn254_fp12 bn254_fp12 /\ f [] = [] /\ f [3n] = [3n] /\
  sw_map_point f (bn254_pairing_base_embedding P1) =
    bn254_pairing_base_embedding P1 /\
  sw_map_point f (bn254_pairing_base_embedding P2) =
    bn254_pairing_base_embedding P2 ==>
  bn254_pairing_kappa P1 P2 (sw_map_point f U) =
    f (bn254_pairing_kappa P1 P2 U)
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  Cases_on `U`
  >- (simp[sw_map_point_def, bn254_pairing_kappa_def] >>
      metis_tac[field_homo_one]) >>
  rename1 `ECAffine x y IN pairing_antifixed_source _ _ _ _` >>
  `x IN bn254_fp12.carrier /\ y IN bn254_fp12.carrier` by
    fs[pairing_antifixed_source_def, sw_on_curve_ECAffine] >>
  `bn254_pairing_base_embedding P1 IN sw_points bn254_fp12 [] [3n] /\
   bn254_pairing_base_embedding P2 IN sw_points bn254_fp12 [] [3n]` by
    metis_tac[bn254_pairing_base_embedding_member,
      bn254_fp12_curve_group_def, sw_group_carrier] >>
  `pairing_factor bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1)
      (bn254_pairing_base_embedding P2) (f x) (f y) =
    (f (FST (pairing_factor bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1)
      (bn254_pairing_base_embedding P2) x y)),
     f (SND (pairing_factor bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1)
      (bn254_pairing_base_embedding P2) x y)))` by
    metis_tac[pairing_field_homo_factor, bn254_fp12_curve] >>
  asm_simp_tac std_ss [sw_map_point_def, bn254_pairing_kappa_def] >>
  irule pairing_second_source_projection_homo >> asm_rewrite_tac[] >>
  irule bn254_second_source_kappa_regular >> asm_rewrite_tac[]
QED

Theorem bn254_second_source_final_power:
  z IN bn254_fp12.carrier ==>
  bn254_pairing_final (bn254_fp12.prod.exp z k) =
  bn254_fp12.prod.exp (bn254_pairing_final z) k
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  PURE_REWRITE_TAC [bn254_pairing_final_def, pairing_final_exponent_def] >>
  metis_tac[field_exp_mult_comm]
QED

Theorem bn254_second_source_kappa_frobenius:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
  bn254_pairing_kappa P1 P2
    (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) U) =
  bn254_fp12.prod.exp (bn254_pairing_kappa P1 P2 U) bn254_p
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST
    [`f` |-> `\z. bn254_fp12.prod.exp z bn254_p`]
    bn254_second_source_kappa_transport)) >>
  asm_simp_tac std_ss
    [bn254_first_source_frobenius_homo, bn254_first_source_coefficients,
     bn254_first_source_base_frobenius]
QED

Theorem bn254_second_source_kappa_sixth:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
  bn254_pairing_kappa P1 P2 (sw_neg bn254_fp12 U) =
  bn254_fp12.prod.exp (bn254_pairing_kappa P1 P2 U) (bn254_p ** 6)
Proof
  strip_tac >>
  `sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) U =
    sw_neg bn254_fp12 U` by fs[pairing_antifixed_source_def] >>
  mp_tac (BETA_RULE (Q.INST
    [`f` |-> `\z. bn254_fp12.prod.exp z (bn254_p ** 6)`]
    bn254_second_source_kappa_transport)) >>
  asm_simp_tac std_ss
    [bn254_pairing_sixth_homo, bn254_first_source_coefficients,
     bn254_pairing_base_embedding_frobenius_sixth]
QED

Theorem bn254_second_source_sixth_period:
  bn254_p ** 6 + 1 =
    bn254_n * ((bn254_p ** 6 + 1) DIV bn254_n)
Proof
  REWRITE_TAC [namedPrimesTheory.bn254_p_def,
    namedPrimesTheory.bn254_n_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV >> REFL_TAC
QED

Theorem bn254_second_source_target_sixth_inverse:
  z IN bn254_pairing_target.carrier ==>
  bn254_fp12.prod.exp z (bn254_p ** 6) = Inv bn254_fp12 z
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `z IN ring_nonzero bn254_fp12 /\
   bn254_fp12.prod.exp z bn254_n = bn254_fp12.prod.id` by
    fs[bn254_pairing_target_def, pairing_target_element, field_nonzero_eq] >>
  `z IN bn254_fp12.carrier` by metis_tac[field_nonzero_element] >>
  `bn254_fp12.prod.exp z (bn254_p ** 6 + 1) = bn254_fp12.prod.id` by
    (ONCE_REWRITE_TAC [bn254_second_source_sixth_period] >>
     asm_simp_tac std_ss [field_exp_mult, field_one_exp]) >>
  `bn254_fp12.prod.op (bn254_fp12.prod.exp z (bn254_p ** 6)) z =
    bn254_fp12.prod.id` by metis_tac[field_exp_add, field_exp_1] >>
  metis_tac[field_linv_unique, field_exp_nonzero]
QED

Theorem bn254_second_source_original_domain:
  Q IN bn254_g2_subgroup.carrier ==>
  Q IN bn254_g2_group.carrier /\
  bn254_twist_embedding Q IN
    pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
Proof
  strip_tac >>
  `Q IN bn254_g2_group.carrier` by
    metis_tac[bn254_g2_subgroup_is_subgroup, subgroup_element] >>
  asm_rewrite_tac[] >> irule bn254_pairing_source_member >>
  asm_rewrite_tac[]
QED

Theorem bn254_second_source_kappa_psi:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  Q IN bn254_g2_subgroup.carrier ==>
  bn254_pairing_kappa P1 P2 (bn254_twist_embedding (bn254_twist_psi Q)) =
  bn254_fp12.prod.exp
    (bn254_pairing_kappa P1 P2 (bn254_twist_embedding Q)) bn254_p
Proof
  strip_tac >> drule bn254_second_source_original_domain >> strip_tac >>
  asm_simp_tac std_ss [bn254_twist_psi_covariance] >>
  irule bn254_second_source_kappa_frobenius >> asm_rewrite_tac[]
QED

Theorem bn254_second_source_kappa_negative:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
  bn254_pairing_final (bn254_pairing_kappa P1 P2 (sw_neg bn254_fp12 U)) =
  Inv bn254_fp12 (bn254_pairing_final (bn254_pairing_kappa P1 P2 U))
Proof
  strip_tac >>
  `bn254_pairing_kappa P1 P2 U IN ring_nonzero bn254_fp12` by
    (irule bn254_second_source_kappa_nonzero >> asm_rewrite_tac[]) >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `bn254_pairing_kappa P1 P2 U IN bn254_fp12.carrier /\
   bn254_pairing_kappa P1 P2 U <> bn254_fp12.sum.id` by
    metis_tac[field_nonzero_eq] >>
  asm_simp_tac std_ss
    [bn254_second_source_kappa_sixth, bn254_second_source_final_power] >>
  irule bn254_second_source_target_sixth_inverse >>
  irule bn254_pairing_final_target >> asm_rewrite_tac[]
QED

Theorem bn254_second_source_kappa_psi_iterates:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  Q IN bn254_g2_subgroup.carrier ==>
  !k. bn254_pairing_kappa P1 P2
        (bn254_twist_embedding (FUNPOW bn254_twist_psi k Q)) =
      bn254_fp12.prod.exp
        (bn254_pairing_kappa P1 P2 (bn254_twist_embedding Q)) (bn254_p ** k)
Proof
  strip_tac >>
  `Field bn254_fp12 /\ Group bn254_g2_subgroup` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field,
      bn254_g2_subgroup_cyclic, cyclic_group_abelian, AbelianGroup_def] >>
  `!k. FUNPOW bn254_twist_psi k Q IN bn254_g2_subgroup.carrier` by
    (gen_tac >> asm_simp_tac std_ss [bn254_twist_psi_iterates] >>
     metis_tac[group_exp_element]) >>
  `bn254_pairing_kappa P1 P2 (bn254_twist_embedding Q) IN
    bn254_fp12.carrier` by
    (irule field_nonzero_element >> asm_rewrite_tac[] >>
     irule bn254_second_source_kappa_nonzero >> asm_rewrite_tac[] >>
     metis_tac[bn254_second_source_original_domain]) >>
  Induct
  >- asm_simp_tac std_ss [FUNPOW, EXP, field_exp_1] >>
  asm_simp_tac std_ss [FUNPOW_SUC, bn254_second_source_kappa_psi, EXP] >>
  metis_tac[field_exp_mult, MULT_COMM]
QED

Theorem bn254_second_source_embedding_iterates:
  Q IN bn254_g2_subgroup.carrier ==>
  !k. sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** k))
        (bn254_twist_embedding Q) =
      bn254_twist_embedding (FUNPOW bn254_twist_psi k Q)
Proof
  strip_tac >> gen_tac >>
  `Group bn254_g2_subgroup` by
    metis_tac[bn254_g2_subgroup_cyclic, cyclic_group_abelian, AbelianGroup_def] >>
  asm_simp_tac std_ss
    [bn254_embedded_frobenius_iterates, bn254_twist_psi_iterates] >>
  irule EQ_SYM >>
  mp_tac (BETA_RULE (Q.ISPECL [`bn254_g2_subgroup`,
    `bn254_fp12_curve_group`, `bn254_twist_embedding`] group_homo_exp)) >>
  asm_simp_tac std_ss
    [bn254_second_source_groups, bn254_first_source_embedding_homo]
QED

Theorem bn254_second_source_kappa_phi_iterates:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  Q IN bn254_g2_subgroup.carrier ==>
  !k. bn254_pairing_kappa P1 P2
        (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** k))
          (bn254_twist_embedding Q)) =
      bn254_fp12.prod.exp
        (bn254_pairing_kappa P1 P2 (bn254_twist_embedding Q)) (bn254_p ** k)
Proof
  strip_tac >> gen_tac >>
  asm_simp_tac std_ss
    [bn254_second_source_embedding_iterates,
     bn254_second_source_kappa_psi_iterates]
QED

Theorem bn254_second_source_phi_domain:
  Q IN bn254_g2_subgroup.carrier ==>
  !k. sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** k))
        (bn254_twist_embedding Q) IN
      pairing_antifixed_source bn254_fp12 [] [3n]
        (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
Proof
  strip_tac >> gen_tac >>
  asm_simp_tac std_ss [bn254_embedded_frobenius_iterates] >>
  irule bn254_pairing_source_scalar >>
  metis_tac[bn254_second_source_original_domain]
QED

Theorem bn254_second_source_target_correction:
  z IN bn254_pairing_target.carrier ==>
  bn254_fp12.prod.op
    (bn254_fp12.prod.op
      (bn254_fp12.prod.exp z 29793968203157093288)
      (bn254_fp12.prod.exp z bn254_p))
    (Inv bn254_fp12 (bn254_fp12.prod.exp z (bn254_p ** 2))) =
  Inv bn254_fp12 (bn254_fp12.prod.exp z (bn254_p ** 3))
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `z IN ring_nonzero bn254_fp12 /\
   bn254_fp12.prod.exp z bn254_n = bn254_fp12.prod.id` by
    fs[bn254_pairing_target_def, pairing_target_element, field_nonzero_eq] >>
  `z IN bn254_fp12.carrier` by metis_tac[field_nonzero_element] >>
  `bn254_fp12.prod.exp z
      (29793968203157093288 + bn254_p + bn254_p ** 3) =
    bn254_fp12.prod.exp z (bn254_p ** 2)` by
    (ONCE_REWRITE_TAC [bn254_pairing_h_balance] >>
     asm_simp_tac std_ss
       [field_exp_add, field_exp_mult, field_one_exp, field_mult_rone,
        field_exp_element]) >>
  `bn254_fp12.prod.exp z (bn254_p ** 2) =
    bn254_fp12.prod.op
      (bn254_fp12.prod.exp z (29793968203157093288 + bn254_p))
      (bn254_fp12.prod.exp z (bn254_p ** 3))` by
    metis_tac[field_exp_add] >>
  `bn254_fp12.prod.op
      (bn254_fp12.prod.exp z 29793968203157093288)
      (bn254_fp12.prod.exp z bn254_p) =
    bn254_fp12.prod.exp z (29793968203157093288 + bn254_p)` by
    metis_tac[field_exp_add] >>
  asm_rewrite_tac[] >>
  asm_simp_tac std_ss [field_inv_mult, field_exp_nonzero] >>
  metis_tac[field_mult_linv_assoc, field_exp_nonzero, field_inv_element]
QED

Theorem bn254_second_source_kappa_reduced_phi:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  Q IN bn254_g2_subgroup.carrier ==>
  !k. bn254_pairing_final
        (bn254_pairing_kappa P1 P2
          (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** k))
            (bn254_twist_embedding Q))) =
      bn254_fp12.prod.exp
        (bn254_pairing_final
          (bn254_pairing_kappa P1 P2 (bn254_twist_embedding Q)))
        (bn254_p ** k)
Proof
  strip_tac >> gen_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `bn254_pairing_kappa P1 P2 (bn254_twist_embedding Q) IN
    ring_nonzero bn254_fp12` by
    (irule bn254_second_source_kappa_nonzero >> asm_rewrite_tac[] >>
     metis_tac[bn254_second_source_original_domain]) >>
  asm_simp_tac std_ss
    [bn254_second_source_kappa_phi_iterates,
     bn254_second_source_final_power, field_nonzero_element]
QED

Theorem bn254_second_source_kappa_reduced_negative_phi:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  Q IN bn254_g2_subgroup.carrier ==>
  !k. bn254_pairing_final
        (bn254_pairing_kappa P1 P2
          (sw_neg bn254_fp12
            (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** k))
              (bn254_twist_embedding Q)))) =
      Inv bn254_fp12
        (bn254_fp12.prod.exp
          (bn254_pairing_final
            (bn254_pairing_kappa P1 P2 (bn254_twist_embedding Q)))
          (bn254_p ** k))
Proof
  strip_tac >> gen_tac >>
  `sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** k))
      (bn254_twist_embedding Q) IN
    pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))` by
    metis_tac[bn254_second_source_phi_domain] >>
  asm_simp_tac std_ss
    [bn254_second_source_kappa_negative,
     bn254_second_source_kappa_reduced_phi]
QED

(* The complete N + Phi - Phi^2 + Phi^3 correction is used here.
   The negative coefficients are transported by actual Phi^6 geometry,
   not by assigning inverse values to a formal negative divisor. *)
Theorem bn254_second_source_kappa_correction:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  Q IN bn254_g2_subgroup.carrier ==>
  bn254_pairing_final
    (bn254_fp12.prod.op
      (bn254_fp12.prod.op
        (bn254_fp12.prod.exp
          (bn254_pairing_kappa P1 P2 (bn254_twist_embedding Q))
          29793968203157093288)
        (bn254_pairing_kappa P1 P2
          (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
            (bn254_twist_embedding Q))))
      (bn254_pairing_kappa P1 P2
        (sw_neg bn254_fp12
          (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
            (bn254_twist_embedding Q))))) =
  bn254_pairing_final
    (bn254_pairing_kappa P1 P2
      (sw_neg bn254_fp12
        (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 3))
          (bn254_twist_embedding Q))))
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `bn254_twist_embedding Q IN
    pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))` by
    metis_tac[bn254_second_source_original_domain] >>
  `bn254_pairing_kappa P1 P2 (bn254_twist_embedding Q) IN
    ring_nonzero bn254_fp12` by
    (irule bn254_second_source_kappa_nonzero >> asm_rewrite_tac[]) >>
  `bn254_pairing_kappa P1 P2 (bn254_twist_embedding Q) IN
    bn254_fp12.carrier` by metis_tac[field_nonzero_element] >>
  `!k. bn254_pairing_kappa P1 P2
        (sw_neg bn254_fp12
          (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** k))
            (bn254_twist_embedding Q))) IN bn254_fp12.carrier` by
    (gen_tac >> irule field_nonzero_element >> asm_rewrite_tac[] >>
     irule bn254_second_source_kappa_nonzero >> asm_rewrite_tac[] >>
     irule bn254_pairing_source_neg >>
     metis_tac[bn254_second_source_phi_domain]) >>
  asm_simp_tac std_ss
    [bn254_second_source_kappa_frobenius, bn254_pairing_final_mult,
     field_mult_element, field_exp_element, bn254_second_source_final_power,
     bn254_second_source_kappa_reduced_negative_phi] >>
  irule bn254_second_source_target_correction >>
  irule bn254_pairing_final_target >> metis_tac[field_nonzero_eq]
QED

Theorem bn254_second_source_curve_domains:
  Q IN bn254_g2_subgroup.carrier ==>
  bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier /\
  !k. sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** k))
        (bn254_twist_embedding Q) IN bn254_fp12_curve_group.carrier
Proof
  strip_tac >>
  `sw_on_curve bn254_fp12 [] [3n] (bn254_twist_embedding Q)` by
    (drule bn254_second_source_original_domain >>
     simp[pairing_antifixed_source_def]) >>
  `bn254_twist_embedding Q IN bn254_fp12_curve_group.carrier` by
    asm_simp_tac std_ss
      [bn254_fp12_curve_group_def, sw_group_carrier, sw_points_member] >>
  asm_rewrite_tac[] >> gen_tac >>
  asm_simp_tac std_ss [bn254_embedded_frobenius_iterates] >>
  metis_tac[bn254_second_source_groups, group_exp_element]
QED

Theorem pairing_second_source_endpoint_cancel[local]:
  Group (g:'a group) /\ x IN g.carrier /\ y IN g.carrier /\
  z IN g.carrier /\ t IN g.carrier /\
  g.op (g.op (g.op x y) (g.inv z)) t = g.id ==>
  g.op (g.op x y) (g.inv z) = g.inv t
Proof
  strip_tac >>
  `g.op (g.op x y) (g.inv z) IN g.carrier` by
    asm_simp_tac std_ss [group_op_element, group_inv_element] >>
  mp_tac (Q.SPECL [`g.op (g.op x y) (g.inv z)`, `t`]
    (MATCH_MP group_linv_unique (ASSUME ``Group (g:'a group)``))) >>
  asm_rewrite_tac[]
QED

Theorem bn254_second_source_endpoint_group:
  Q IN bn254_g2_subgroup.carrier ==>
  bn254_fp12_curve_group.op
    (bn254_fp12_curve_group.op
      (bn254_fp12_curve_group.exp (bn254_twist_embedding Q)
        29793968203157093288)
      (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
        (bn254_twist_embedding Q)))
    (bn254_fp12_curve_group.inv
      (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
        (bn254_twist_embedding Q))) =
  bn254_fp12_curve_group.inv
    (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 3))
      (bn254_twist_embedding Q))
Proof
  strip_tac >> drule bn254_second_source_curve_domains >> strip_tac >>
  `Group bn254_fp12_curve_group` by
    metis_tac[bn254_second_source_groups] >>
  assume_tac (PURE_REWRITE_RULE [EXP_1]
    (Q.SPEC `1n` (CONJUNCT2
      (UNDISCH bn254_second_source_curve_domains)))) >>
  irule pairing_second_source_endpoint_cancel >>
  asm_simp_tac std_ss [group_exp_element, bn254_embedded_h_frobenius] >>
  simp[bn254_fp12_curve_group_def]
QED

Theorem bn254_second_source_endpoint:
  Q IN bn254_g2_subgroup.carrier ==>
  sw_add bn254_fp12 [] [3n]
    (sw_add bn254_fp12 [] [3n]
      (bn254_fp12_curve_group.exp (bn254_twist_embedding Q)
        29793968203157093288)
      (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
        (bn254_twist_embedding Q)))
    (sw_neg bn254_fp12
      (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
        (bn254_twist_embedding Q))) =
  sw_neg bn254_fp12
    (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 3))
      (bn254_twist_embedding Q))
Proof
  strip_tac >>
  `!k. sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** k))
        (bn254_twist_embedding Q) IN sw_points bn254_fp12 [] [3n]` by
    (mp_tac bn254_second_source_curve_domains >>
     asm_simp_tac std_ss
       [bn254_fp12_curve_group_def, sw_group_carrier]) >>
  mp_tac bn254_second_source_endpoint_group >>
  asm_simp_tac std_ss
    [bn254_fp12_curve_group_def, sw_group_op, sw_group_inv, bn254_fp12_curve]
QED

Theorem pairing_second_source_word_value_append[local]:
  pairing_word_valid (r:'a Ring) a b fs /\ pairing_word_valid r a b gs /\
  x IN ring_carrier r /\ y IN ring_carrier r ==>
  pairing_word_value r (fs ++ gs) (x,y) =
  ring_mul r (pairing_word_value r fs (x,y)) (pairing_word_value r gs (x,y))
Proof
  strip_tac >>
  PURE_REWRITE_TAC [pairing_word_value_def, MAP_APPEND] >>
  irule pairing_ring_product_append >> simp[EVERY_MAP, EVERY_MEM] >>
  fs[pairing_word_valid_def, EVERY_MEM] >>
  metis_tac[pairing_intersection_value_carrier]
QED

Theorem pairing_second_source_word_points_append[local]:
  pairing_word_points (r:'a ring) (fs ++ gs) =
  pairing_word_points r fs ++ pairing_word_points r gs
Proof
  simp[pairing_word_points_def, pairing_word_roots_def,
    MAP_APPEND, FLAT_APPEND]
QED

Theorem pairing_second_source_word_divisor_append[local]:
  pairing_word_divisor (r:'a ring) (fn ++ gn) (fd ++ gd) U =
  integer$int_add (pairing_word_divisor r fn fd U)
    (pairing_word_divisor r gn gd U)
Proof
  PURE_REWRITE_TAC [pairing_word_divisor_def,
    pairing_second_source_word_points_append, pairing_point_divisor_append] >>
  intLib.ARITH_TAC
QED

Theorem pairing_second_source_word_value_append_native[local]:
  Field (r:'a ring) /\
  pairing_word_valid (toRing r) a b fs /\
  pairing_word_valid (toRing r) a b gs /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_word_value (toRing r) (fs ++ gs) (x,y) =
  r.prod.op (pairing_word_value (toRing r) fs (x,y))
    (pairing_word_value (toRing r) gs (x,y))
Proof
  strip_tac >> `Ring r` by metis_tac[field_is_ring] >>
  mp_tac (INST [``r:'a Ring`` |-> ``toRing (r:'a ring)``]
    pairing_second_source_word_value_append) >>
  asm_simp_tac std_ss [toRing_operations]
QED

Theorem pairing_second_source_word_fraction_append[local]:
  Field (r:'a ring) /\
  pairing_word_valid (toRing r) a b fn /\
  pairing_word_valid (toRing r) a b fd /\
  pairing_word_valid (toRing r) a b gn /\
  pairing_word_valid (toRing r) a b gd /\
  sw_on_curve r a b P ==>
  pairing_word_fraction r (fn ++ gn) (fd ++ gd) P =
  pairing_fraction_mul r (pairing_word_fraction r fn fd P)
    (pairing_word_fraction r gn gd P)
Proof
  strip_tac >> Cases_on `P`
  >- simp[pairing_word_fraction_def, pairing_fraction_mul_def,
      field_one_element, field_mult_lone] >>
  rename1 `sw_on_curve r a b (ECAffine x y)` >>
  `x IN r.carrier /\ y IN r.carrier` by fs[sw_on_curve_ECAffine] >>
  asm_simp_tac std_ss [pairing_word_fraction_def, pairing_fraction_mul_def] >>
  metis_tac[pairing_second_source_word_value_append_native]
QED

Theorem pairing_second_source_optimal_divisor_sum[local]:
  (g:'a sw_point group).id = ECInfinity /\ U <> ECInfinity ==>
  integer$int_add
    (integer$int_add (pairing_miller_divisor g Q n U)
      (pairing_boundary g (g.exp Q n) P1 U))
    (pairing_boundary g (g.op (g.exp Q n) P1) P2 U) =
  integer$int_sub
    (pairing_point_divisor (REPLICATE n Q ++ [P1;P2]) U)
    (pairing_point_divisor [g.op (g.op (g.exp Q n) P1) P2] U)
Proof
  strip_tac >>
  `pairing_delta g.id U = 0` by fs[pairing_delta_def] >>
  PURE_REWRITE_TAC [pairing_miller_divisor_def, pairing_boundary_def,
    pairing_point_divisor_append, pairing_point_divisor_replicate,
    pairing_point_divisor_def, INT_MUL_RZERO, INT_SUB_RZERO] >>
  asm_rewrite_tac[] >> intLib.ARITH_TAC
QED

Theorem bn254_second_source_base_factor_support:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier ==>
  EVERY
    (\U. U IN IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier)
    (pairing_intersection_points (toRing bn254_fp12)
      (FST (pairing_factor_intersections bn254_fp12 [] [3n]
        (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2))) ++
     pairing_intersection_points (toRing bn254_fp12)
      (SND (pairing_factor_intersections bn254_fp12 [] [3n]
        (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2))))
Proof
  strip_tac >>
  `bn254_pairing_base_embedding P1 IN
     IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier /\
   bn254_pairing_base_embedding P2 IN
     IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier` by
    (conj_tac >> irule IMAGE_IN >> asm_rewrite_tac[]) >>
  `sw_add bn254_fp12 [] [3n] (bn254_pairing_base_embedding P1)
      (bn254_pairing_base_embedding P2) IN
    IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier` by
    (irule (CONJUNCT1 (CONJUNCT2 bn254_second_source_base_closed)) >>
     asm_rewrite_tac[]) >>
  `sw_neg bn254_fp12
      (sw_add bn254_fp12 [] [3n] (bn254_pairing_base_embedding P1)
        (bn254_pairing_base_embedding P2)) IN
    IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier` by
    (irule (CONJUNCT2 (CONJUNCT2 bn254_second_source_base_closed)) >>
     asm_rewrite_tac[]) >>
  `sw_on_curve bn254_fp12 [] [3n] (bn254_pairing_base_embedding P1) /\
   sw_on_curve bn254_fp12 [] [3n] (bn254_pairing_base_embedding P2)` by
    metis_tac[bn254_pairing_base_embedding_member,
      bn254_fp12_curve_group_def, sw_group_carrier, sw_points_member] >>
  mp_tac (Q.INST
    [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`, `b` |-> `[3n]`,
     `P` |-> `bn254_pairing_base_embedding P1`,
     `Q` |-> `bn254_pairing_base_embedding P2`,
     `src` |->
       `IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier`]
    (INST_TYPE [alpha |-> ``:num list``] pairing_factor_root_support)) >>
  asm_simp_tac std_ss [bn254_fp12_curve, EVERY_APPEND]
QED

(* The canonical scalar-linear Miller word followed by precisely the two
   actual optimal-Ate correction factors, with no vertical suppression. *)
Definition bn254_pairing_optimal_word_def:
  bn254_pairing_optimal_word Q =
    let u = bn254_twist_embedding Q;
        q1 = sw_map_point (\z. bn254_fp12.prod.exp z bn254_p) u;
        q2 = sw_neg bn254_fp12
          (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2)) u);
        t0 = bn254_fp12_curve_group.exp u 29793968203157093288;
        t1 = sw_add bn254_fp12 [] [3n] t0 q1;
        f = pairing_miller_word bn254_fp12 [] [3n] u 29793968203157093288;
        g = pairing_factor_word bn254_fp12 [] [3n] t0 q1;
        h = pairing_factor_word bn254_fp12 [] [3n] t1 q2
    in ((FST f ++ FST g) ++ FST h, (SND f ++ SND g) ++ SND h)
End

Theorem bn254_second_source_word_domains:
  Q IN bn254_g2_subgroup.carrier ==>
  EVERY
    (\U. U IN pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)))
    [bn254_twist_embedding Q;
     bn254_fp12_curve_group.exp (bn254_twist_embedding Q)
       29793968203157093288;
     sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
       (bn254_twist_embedding Q);
     sw_neg bn254_fp12
       (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
         (bn254_twist_embedding Q));
     sw_add bn254_fp12 [] [3n]
       (bn254_fp12_curve_group.exp (bn254_twist_embedding Q)
         29793968203157093288)
       (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
         (bn254_twist_embedding Q))]
Proof
  strip_tac >> drule bn254_second_source_original_domain >> strip_tac >>
  drule bn254_pairing_correction_sources >> strip_tac >>
  `bn254_fp12_curve_group.exp (bn254_twist_embedding Q)
      29793968203157093288 IN
    pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))` by
    (irule bn254_pairing_source_scalar >> asm_rewrite_tac[]) >>
  asm_simp_tac std_ss [EVERY_DEF] >>
  metis_tac[bn254_pairing_source_closed]
QED

Theorem bn254_second_source_word_valid:
  Q IN bn254_g2_subgroup.carrier ==>
  pairing_word_valid (toRing bn254_fp12) [] [3n]
    (FST (bn254_pairing_optimal_word Q)) /\
  pairing_word_valid (toRing bn254_fp12) [] [3n]
    (SND (bn254_pairing_optimal_word Q))
Proof
  strip_tac >> drule bn254_second_source_word_domains >>
  PURE_REWRITE_TAC [EVERY_DEF] >> BETA_TAC >> strip_tac >>
  `sw_on_curve bn254_fp12 [] [3n] (bn254_twist_embedding Q) /\
   sw_on_curve bn254_fp12 [] [3n]
     (bn254_fp12_curve_group.exp (bn254_twist_embedding Q)
       29793968203157093288) /\
   sw_on_curve bn254_fp12 [] [3n]
     (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
       (bn254_twist_embedding Q)) /\
   sw_on_curve bn254_fp12 [] [3n]
     (sw_neg bn254_fp12
       (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
         (bn254_twist_embedding Q))) /\
   sw_on_curve bn254_fp12 [] [3n]
     (sw_add bn254_fp12 [] [3n]
       (bn254_fp12_curve_group.exp (bn254_twist_embedding Q)
         29793968203157093288)
       (sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
         (bn254_twist_embedding Q)))` by fs[pairing_antifixed_source_def] >>
  simp[bn254_pairing_optimal_word_def, LET_THM,
    pairing_word_valid_def, EVERY_APPEND] >>
  metis_tac[pairing_miller_word_valid, pairing_factor_word_valid,
    bn254_fp12_curve, pairing_word_valid_def]
QED

Theorem bn254_second_source_antifixed_geometry:
  ECInfinity IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) /\
  (!U. U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
    sw_on_curve bn254_fp12 [] [3n] U) /\
  (!U V.
    U IN pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) /\
    V IN pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
    sw_add bn254_fp12 [] [3n] U V IN
      pairing_antifixed_source bn254_fp12 [] [3n]
        (\z. bn254_fp12.prod.exp z (bn254_p ** 6))) /\
  (!U. U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
    sw_neg bn254_fp12 U IN pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)))
Proof
  rpt conj_tac
  >- metis_tac[bn254_pairing_source_closed]
  >- simp[pairing_antifixed_source_def]
  >- metis_tac[bn254_pairing_source_closed] >>
  metis_tac[bn254_pairing_source_neg]
QED

Theorem bn254_second_source_factor_support:
  U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) /\
  V IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
  EVERY (\T. T IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)))
    (pairing_intersection_points (toRing bn254_fp12)
      (FST (pairing_factor_intersections bn254_fp12 [] [3n] U V))) /\
  EVERY (\T. T IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)))
    (pairing_intersection_points (toRing bn254_fp12)
      (SND (pairing_factor_intersections bn254_fp12 [] [3n] U V)))
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`, `b` |-> `[3n]`,
     `P` |-> `U`, `Q` |-> `V`,
     `src` |-> `pairing_antifixed_source bn254_fp12 [] [3n]
       (\z. bn254_fp12.prod.exp z (bn254_p ** 6))`]
    (INST_TYPE [alpha |-> ``:num list``] pairing_factor_root_support)) >>
  asm_simp_tac std_ss
    [bn254_fp12_curve, bn254_second_source_antifixed_geometry]
QED

Theorem bn254_second_source_word_support:
  Q IN bn254_g2_subgroup.carrier ==>
  EVERY (\U. U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)))
    (pairing_word_points bn254_fp12 (FST (bn254_pairing_optimal_word Q))) /\
  EVERY (\U. U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)))
    (pairing_word_points bn254_fp12 (SND (bn254_pairing_optimal_word Q)))
Proof
  strip_tac >> drule bn254_second_source_word_domains >>
  PURE_REWRITE_TAC [EVERY_DEF] >> BETA_TAC >> strip_tac >>
  `!n.
    EVERY (\U. U IN pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)))
      (pairing_word_points bn254_fp12
        (FST (pairing_miller_word bn254_fp12 [] [3n]
          (bn254_twist_embedding Q) n))) /\
    EVERY (\U. U IN pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)))
      (pairing_word_points bn254_fp12
        (SND (pairing_miller_word bn254_fp12 [] [3n]
          (bn254_twist_embedding Q) n)))` by
    (mp_tac (Q.INST
      [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`, `b` |-> `[3n]`,
       `P` |-> `bn254_twist_embedding Q`,
       `src` |-> `pairing_antifixed_source bn254_fp12 [] [3n]
         (\z. bn254_fp12.prod.exp z (bn254_p ** 6))`]
      (INST_TYPE [alpha |-> ``:num list``]
        pairing_miller_word_source_support)) >>
     asm_simp_tac std_ss
       [bn254_fp12_curve, bn254_second_source_antifixed_geometry]) >>
  asm_simp_tac std_ss [bn254_pairing_optimal_word_def, LET_THM,
    pairing_second_source_word_points_append, pairing_factor_word_points,
    EVERY_APPEND, bn254_second_source_factor_support]
QED

val BN_WORD_APPEND = Q.INST
  [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`, `b` |-> `[3n]`]
  (INST_TYPE [alpha |-> ``:num list``]
    pairing_second_source_word_fraction_append);

Theorem pairing_second_source_word_valid_append[local]:
  pairing_word_valid (r:'a Ring) a b (fs ++ gs) <=>
  pairing_word_valid r a b fs /\ pairing_word_valid r a b gs
Proof
  simp[pairing_word_valid_def, EVERY_APPEND]
QED

Theorem bn254_second_source_infinity_exp:
  !n. bn254_fp12_curve_group.exp ECInfinity n = ECInfinity
Proof
  `bn254_fp12_curve_group.id = ECInfinity` by
    simp[bn254_fp12_curve_group_def] >>
  metis_tac[bn254_second_source_groups, group_id_exp]
QED

Theorem pairing_second_source_antifixed_curves[local]:
  EVERY (\U. U IN pairing_antifixed_source (r:'a ring) a b h) ps ==>
  EVERY (sw_on_curve r a b) ps
Proof
  simp[EVERY_MEM, pairing_antifixed_source_def] >> metis_tac[]
QED

Theorem bn254_second_source_word_value:
  Q IN bn254_g2_subgroup.carrier /\ sw_on_curve bn254_fp12 [] [3n] U ==>
  pairing_word_fraction bn254_fp12
    (FST (bn254_pairing_optimal_word Q))
    (SND (bn254_pairing_optimal_word Q)) U =
  bn254_geometric_optimal_miller (bn254_twist_embedding Q) U
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  drule bn254_second_source_word_domains >>
  disch_then (mp_tac o MATCH_MP pairing_second_source_antifixed_curves) >>
  PURE_REWRITE_TAC [EVERY_DEF] >> BETA_TAC >> strip_tac >>
  Cases_on `U`
  >- simp[pairing_word_fraction_def, bn254_geometric_optimal_miller_infinity] >>
  rename1 `sw_on_curve bn254_fp12 [] [3n] (ECAffine x y)` >>
  `x IN bn254_fp12.carrier /\ y IN bn254_fp12.carrier` by
    fs[sw_on_curve_ECAffine] >>
  Cases_on `bn254_twist_embedding Q = ECInfinity` >>
  asm_simp_tac std_ss
    [bn254_pairing_optimal_word_def, LET_THM, BN_WORD_APPEND,
     pairing_second_source_word_valid_append, pairing_miller_word_valid,
     pairing_factor_word_valid, bn254_fp12_curve, pairing_miller_word_value,
     pairing_factor_word_value, bn254_geometric_optimal_miller_def,
     bn254_first_source_constants, GSYM bn254_fp12_curve_group_def,
     pairing_miller_fraction_infinity, pairing_factor_infinity,
     sw_map_point_def, sw_neg_infinity, sw_on_curve_ECInfinity,
     sw_add_l_infinity, bn254_second_source_infinity_exp,
     pairing_fraction_mul_def, field_one_element, field_mult_lone]
QED

Theorem bn254_second_source_word_divisor:
  Q IN bn254_g2_subgroup.carrier /\ X <> ECInfinity ==>
  pairing_word_divisor bn254_fp12
    (FST (bn254_pairing_optimal_word Q))
    (SND (bn254_pairing_optimal_word Q)) X =
  integer$int_sub
    (pairing_point_divisor
      (REPLICATE 29793968203157093288 (bn254_twist_embedding Q) ++
       [sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
          (bn254_twist_embedding Q);
        sw_neg bn254_fp12
          (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
            (bn254_twist_embedding Q))]) X)
    (pairing_point_divisor
      [sw_neg bn254_fp12
        (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 3))
          (bn254_twist_embedding Q))] X)
Proof
  strip_tac >> drule bn254_second_source_word_domains >>
  disch_then (mp_tac o MATCH_MP pairing_second_source_antifixed_curves) >>
  PURE_REWRITE_TAC [EVERY_DEF] >> BETA_TAC >> strip_tac >>
  asm_simp_tac std_ss
    [bn254_pairing_optimal_word_def, LET_THM,
     pairing_second_source_word_divisor_append, pairing_miller_word_divisor,
     pairing_factor_word_divisor, bn254_fp12_curve,
     GSYM bn254_fp12_curve_group_def] >>
  mp_tac (Q.INST
    [`g` |-> `bn254_fp12_curve_group`, `Q` |-> `bn254_twist_embedding Q`,
     `n` |-> `29793968203157093288`,
     `P1` |-> `sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
       (bn254_twist_embedding Q)`,
     `P2` |-> `sw_neg bn254_fp12
       (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
         (bn254_twist_embedding Q))`,
     `U` |-> `X`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_second_source_optimal_divisor_sum)) >>
  asm_simp_tac std_ss
    [bn254_fp12_curve_group_def, sw_group_op, sw_group_id,
     REWRITE_RULE [bn254_fp12_curve_group_def] bn254_second_source_endpoint]
QED

Theorem bn254_second_source_kappa_factor_word:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  sw_on_curve bn254_fp12 [] [3n] U ==>
  pairing_word_ratio bn254_fp12
    (FST (pairing_factor_word bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2)))
    (SND (pairing_factor_word bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2))) U =
  bn254_pairing_kappa P1 P2 U
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `sw_on_curve bn254_fp12 [] [3n] (bn254_pairing_base_embedding P1) /\
   sw_on_curve bn254_fp12 [] [3n] (bn254_pairing_base_embedding P2)` by
    metis_tac[bn254_pairing_base_embedding_member,
      bn254_fp12_curve_group_def, sw_group_carrier, sw_points_member] >>
  Cases_on `U`
  >- simp[pairing_word_ratio_def, pairing_word_fraction_def,
      bn254_pairing_kappa_def, field_inv_one, field_mult_lone,
      field_one_element] >>
  rename1 `sw_on_curve bn254_fp12 [] [3n] (ECAffine x y)` >>
  `x IN bn254_fp12.carrier /\ y IN bn254_fp12.carrier` by
    fs[sw_on_curve_ECAffine] >>
  asm_simp_tac std_ss
    [pairing_word_ratio_def, bn254_pairing_kappa_def,
     pairing_factor_word_value, bn254_fp12_curve, pairing_fraction_projection_def]
QED

Theorem bn254_second_source_factor_word_regular:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
  pairing_fraction_regular bn254_fp12
    (pairing_word_fraction bn254_fp12
      (FST (pairing_factor_word bn254_fp12 [] [3n]
        (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2)))
      (SND (pairing_factor_word bn254_fp12 [] [3n]
        (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2))) U)
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `sw_on_curve bn254_fp12 [] [3n] (bn254_pairing_base_embedding P1) /\
   sw_on_curve bn254_fp12 [] [3n] (bn254_pairing_base_embedding P2)` by
    metis_tac[bn254_pairing_base_embedding_member,
      bn254_fp12_curve_group_def, sw_group_carrier, sw_points_member] >>
  Cases_on `U`
  >- simp[pairing_word_fraction_def, pairing_fraction_regular_def,
      field_one_nonzero] >>
  rename1 `ECAffine x y IN pairing_antifixed_source _ _ _ _` >>
  `sw_on_curve bn254_fp12 [] [3n] (ECAffine x y)` by
    fs[pairing_antifixed_source_def] >>
  `x IN bn254_fp12.carrier /\ y IN bn254_fp12.carrier` by
    fs[sw_on_curve_ECAffine] >>
  asm_simp_tac std_ss [pairing_factor_word_value, bn254_fp12_curve] >>
  irule bn254_second_source_kappa_regular >> asm_rewrite_tac[]
QED

Theorem bn254_second_source_word_regular:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier ==>
  pairing_fraction_regular bn254_fp12
    (pairing_word_fraction bn254_fp12
      (FST (bn254_pairing_optimal_word Q))
      (SND (bn254_pairing_optimal_word Q)) (bn254_pairing_base_embedding P))
Proof
  strip_tac >>
  `sw_on_curve bn254_fp12 [] [3n] (bn254_pairing_base_embedding P)` by
    metis_tac[bn254_pairing_base_embedding_member,
      bn254_fp12_curve_group_def, sw_group_carrier, sw_points_member] >>
  asm_simp_tac std_ss [bn254_second_source_word_value] >>
  irule bn254_native_geometric_miller_regular >> asm_rewrite_tac[]
QED

Theorem bn254_second_source_word_regular_image:
  Q IN bn254_g2_subgroup.carrier /\
  U IN IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier ==>
  pairing_fraction_regular bn254_fp12
    (pairing_word_fraction bn254_fp12
      (FST (bn254_pairing_optimal_word Q))
      (SND (bn254_pairing_optimal_word Q)) U)
Proof
  simp[IN_IMAGE] >> metis_tac[bn254_second_source_word_regular]
QED

Theorem bn254_second_source_word_pair:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier ==>
  bn254_pairing_final
    (pairing_word_ratio bn254_fp12
      (FST (bn254_pairing_optimal_word Q))
      (SND (bn254_pairing_optimal_word Q)) (bn254_pairing_base_embedding P)) =
  bn254_math_pair Q P
Proof
  strip_tac >>
  `sw_on_curve bn254_fp12 [] [3n] (bn254_pairing_base_embedding P)` by
    metis_tac[bn254_pairing_base_embedding_member,
      bn254_fp12_curve_group_def, sw_group_carrier, sw_points_member] >>
  asm_simp_tac std_ss [pairing_word_ratio_def,
    bn254_second_source_word_value, bn254_math_pair_def,
    pairing_fraction_projection_def]
QED

Theorem bn254_second_source_factor_word_valid:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier ==>
  pairing_word_valid (toRing bn254_fp12) [] [3n]
    (FST (pairing_factor_word bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2))) /\
  pairing_word_valid (toRing bn254_fp12) [] [3n]
    (SND (pairing_factor_word bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2)))
Proof
  strip_tac >> irule pairing_factor_word_valid >>
  asm_rewrite_tac[bn254_fp12_curve] >>
  metis_tac[bn254_pairing_base_embedding_member,
    bn254_fp12_curve_group_def, sw_group_carrier, sw_points_member]
QED

Theorem bn254_second_source_factor_word_divisor:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  X <> ECInfinity ==>
  pairing_word_divisor bn254_fp12
    (FST (pairing_factor_word bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2)))
    (SND (pairing_factor_word bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2))) X =
  integer$int_sub
    (integer$int_add (pairing_delta (bn254_pairing_base_embedding P1) X)
      (pairing_delta (bn254_pairing_base_embedding P2) X))
    (pairing_delta (bn254_pairing_base_embedding
      (bn254_g1_group.op P1 P2)) X)
Proof
  strip_tac >>
  `sw_on_curve bn254_fp12 [] [3n] (bn254_pairing_base_embedding P1) /\
   sw_on_curve bn254_fp12 [] [3n] (bn254_pairing_base_embedding P2)` by
    metis_tac[bn254_pairing_base_embedding_member,
      bn254_fp12_curve_group_def, sw_group_carrier, sw_points_member] >>
  `pairing_delta ECInfinity X = 0` by fs[pairing_delta_def] >>
  asm_simp_tac std_ss
    [pairing_factor_word_divisor, bn254_fp12_curve, pairing_boundary_def,
     sw_group_op, sw_group_id, GSYM bn254_second_source_base_add,
     INT_SUB_RZERO]
QED

Theorem bn254_second_source_factor_word_support:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier ==>
  EVERY (\U. U IN IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier)
    (pairing_word_points bn254_fp12
      (FST (pairing_factor_word bn254_fp12 [] [3n]
        (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2))) ++
     pairing_word_points bn254_fp12
      (SND (pairing_factor_word bn254_fp12 [] [3n]
        (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2))))
Proof
  strip_tac >> mp_tac bn254_second_source_base_factor_support >>
  asm_simp_tac std_ss [pairing_factor_word_points]
QED

Theorem bn254_second_source_factor_word_regular_list:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
  EVERY (\U. U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6))) ps ==>
  EVERY (\U. pairing_fraction_regular bn254_fp12
    (pairing_word_fraction bn254_fp12
      (FST (pairing_factor_word bn254_fp12 [] [3n]
        (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2)))
      (SND (pairing_factor_word bn254_fp12 [] [3n]
        (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2))) U)) ps
Proof
  simp[EVERY_MEM] >> metis_tac[bn254_second_source_factor_word_regular]
QED

Theorem bn254_second_source_correction_domains:
  Q IN bn254_g2_subgroup.carrier ==>
  EVERY (\U. U IN pairing_antifixed_source bn254_fp12 [] [3n]
    (\z. bn254_fp12.prod.exp z (bn254_p ** 6)))
    ((REPLICATE 29793968203157093288 (bn254_twist_embedding Q) ++
      [sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
         (bn254_twist_embedding Q);
       sw_neg bn254_fp12
         (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
           (bn254_twist_embedding Q))]) ++
     [sw_neg bn254_fp12
       (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 3))
         (bn254_twist_embedding Q))])
Proof
  strip_tac >> drule bn254_second_source_original_domain >> strip_tac >>
  drule bn254_pairing_correction_sources >> strip_tac >>
  `sw_neg bn254_fp12
      (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 3))
        (bn254_twist_embedding Q)) IN
    pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))` by
    (irule bn254_pairing_source_neg >>
     metis_tac[bn254_second_source_phi_domain]) >>
  asm_simp_tac std_ss [EVERY_APPEND, EVERY_REPLICATE, EVERY_DEF]
QED

Theorem bn254_second_source_reduction_nonzero:
  z IN ring_nonzero bn254_fp12 ==>
  bn254_pairing_final z IN ring_nonzero bn254_fp12
Proof
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  metis_tac[bn254_pairing_final_target, bn254_pairing_target_def,
    pairing_target_element, field_nonzero_eq]
QED

Theorem bn254_second_source_word_regular_image_list:
  Q IN bn254_g2_subgroup.carrier /\
  EVERY (\U. U IN IMAGE bn254_pairing_base_embedding bn254_g1_group.carrier)
    ps ==>
  EVERY (\U. pairing_fraction_regular bn254_fp12
    (pairing_word_fraction bn254_fp12
      (FST (bn254_pairing_optimal_word Q))
      (SND (bn254_pairing_optimal_word Q)) U)) ps
Proof
  PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
  strip_tac >> gen_tac >> strip_tac >>
  irule bn254_second_source_word_regular_image >> asm_rewrite_tac[] >>
  metis_tac[]
QED

Theorem bn254_second_source_cross_regular:
  Q IN bn254_g2_subgroup.carrier /\
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier ==>
  pairing_word_cross_regular bn254_fp12
    (FST (bn254_pairing_optimal_word Q))
    (SND (bn254_pairing_optimal_word Q))
    (FST (pairing_factor_word bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2)))
    (SND (pairing_factor_word bn254_fp12 [] [3n]
      (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2)))
Proof
  strip_tac >> PURE_REWRITE_TAC [pairing_word_cross_regular_def] >>
  conj_tac
  >- (irule bn254_second_source_word_regular_image_list >>
      asm_rewrite_tac[] >> irule bn254_second_source_factor_word_support >>
      asm_rewrite_tac[]) >>
  irule bn254_second_source_factor_word_regular_list >> asm_rewrite_tac[] >>
  asm_simp_tac std_ss [EVERY_APPEND, bn254_second_source_word_support]
QED

Theorem bn254_second_source_correction_product:
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier /\
    Q IN bn254_g2_subgroup.carrier /\
  w = pairing_factor_word bn254_fp12 [] [3n]
          (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2) /\
  rn = REPLICATE 29793968203157093288 (bn254_twist_embedding Q) ++
          [sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
             (bn254_twist_embedding Q);
           sw_neg bn254_fp12
             (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
               (bn254_twist_embedding Q))] /\
  rd = [sw_neg bn254_fp12
          (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 3))
            (bn254_twist_embedding Q))] ==>
  bn254_pairing_final
         (pairing_word_point_product bn254_fp12 (FST w) (SND w) rn) =
       bn254_pairing_final
         (pairing_word_point_product bn254_fp12 (FST w) (SND w) rd)
Proof
  strip_tac >>
  qpat_x_assum `rd = _` SUBST_ALL_TAC >>
  qpat_x_assum `rn = _` SUBST_ALL_TAC >>
  qpat_x_assum `w = _` SUBST_ALL_TAC >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  drule bn254_second_source_correction_domains >> strip_tac >>
  first_assum (fn th =>
    if can (match_term ``EVERY _ _``) (concl th) then
      mp_tac (MATCH_MP pairing_second_source_antifixed_curves th)
    else NO_TAC) >>
  PURE_REWRITE_TAC [EVERY_APPEND, EVERY_DEF, EVERY_REPLICATE] >>
  BETA_TAC >> strip_tac >>
  `!U. U IN pairing_antifixed_source bn254_fp12 [] [3n]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6)) ==>
    bn254_pairing_kappa P1 P2 U IN bn254_fp12.carrier` by
    (rpt strip_tac >> irule field_nonzero_element >> asm_rewrite_tac[] >>
     irule bn254_second_source_kappa_nonzero >> asm_rewrite_tac[]) >>
  `EVERY
    (pairing_word_defined bn254_fp12
      (FST (pairing_factor_word bn254_fp12 [] [3n]
        (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2)))
      (SND (pairing_factor_word bn254_fp12 [] [3n]
        (bn254_pairing_base_embedding P1) (bn254_pairing_base_embedding P2))))
    (REPLICATE 29793968203157093288 (bn254_twist_embedding Q) ++
      [sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
         (bn254_twist_embedding Q);
       sw_neg bn254_fp12
         (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
           (bn254_twist_embedding Q))])` by
    (irule pairing_word_regular_every_defined >> asm_rewrite_tac[] >>
     irule bn254_second_source_factor_word_regular_list >>
     asm_rewrite_tac[] >> fs[EVERY_APPEND]) >>
  fs[EVERY_APPEND, EVERY_REPLICATE, EVERY_DEF] >>
  asm_simp_tac std_ss
    [pairing_word_point_product_append, pairing_word_point_product_replicate,
     pairing_word_point_product_lists, bn254_second_source_kappa_factor_word,
     EVERY_APPEND, EVERY_REPLICATE, EVERY_DEF, field_mult_rone,
     GSYM field_mult_assoc, field_exp_element, field_mult_element] >>
  irule bn254_second_source_kappa_correction >> asm_rewrite_tac[]
QED

(* Primitive signed reciprocity for the actual corrected Miller word and
   the actual opposite-source factor.  Reduction cancels only units, and
   the complete correction product equality was proved above. *)
Theorem bn254_second_source_add:
  Q IN bn254_g2_subgroup.carrier /\
  P IN bn254_g1_group.carrier /\ P' IN bn254_g1_group.carrier ==>
  bn254_math_pair Q (bn254_g1_group.op P P') =
  bn254_fp12.prod.op (bn254_math_pair Q P) (bn254_math_pair Q P')
Proof
  strip_tac >>
  `Field bn254_fp12 /\ Ring bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field, field_is_ring] >>
  `bn254_g1_group.op P P' IN bn254_g1_group.carrier` by
    metis_tac[bn254_second_source_groups, group_op_element] >>
  qabbrev_tac `fw = bn254_pairing_optimal_word Q` >>
  qabbrev_tac `gw = pairing_factor_word bn254_fp12 [] [3n]
    (bn254_pairing_base_embedding P) (bn254_pairing_base_embedding P')` >>
  qabbrev_tac `rn =
    REPLICATE 29793968203157093288 (bn254_twist_embedding Q) ++
    [sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
       (bn254_twist_embedding Q);
     sw_neg bn254_fp12
       (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 2))
         (bn254_twist_embedding Q))]` >>
  qabbrev_tac `rd = [sw_neg bn254_fp12
    (sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 3))
      (bn254_twist_embedding Q))]` >>
  `pairing_word_valid (toRing bn254_fp12) [] [3n] (FST fw) /\
   pairing_word_valid (toRing bn254_fp12) [] [3n] (SND fw) /\
   pairing_word_valid (toRing bn254_fp12) [] [3n] (FST gw) /\
   pairing_word_valid (toRing bn254_fp12) [] [3n] (SND gw) /\
   pairing_word_cross_regular bn254_fp12 (FST fw) (SND fw)
     (FST gw) (SND gw)` by
    asm_simp_tac std_ss [Abbr `fw`, Abbr `gw`,
      bn254_second_source_word_valid, bn254_second_source_factor_word_valid,
      bn254_second_source_cross_regular] >>
  `EVERY (\U. pairing_fraction_regular bn254_fp12
      (pairing_word_fraction bn254_fp12 (FST fw) (SND fw) U))
    [bn254_pairing_base_embedding P; bn254_pairing_base_embedding P';
     bn254_pairing_base_embedding (bn254_g1_group.op P P')]` by
    asm_simp_tac std_ss
      [Abbr `fw`, EVERY_DEF, bn254_second_source_word_regular] >>
  `EVERY (\U. pairing_fraction_regular bn254_fp12
      (pairing_word_fraction bn254_fp12 (FST gw) (SND gw) U))
    (rn ++ rd)` by
    (asm_simp_tac std_ss [Abbr `gw`] >>
     irule bn254_second_source_factor_word_regular_list >>
     asm_rewrite_tac[] >>
     asm_simp_tac std_ss
       [Abbr `rn`, Abbr `rd`, bn254_second_source_correction_domains]) >>
  `!X. X <> ECInfinity ==>
    pairing_word_divisor bn254_fp12 (FST gw) (SND gw) X =
    integer$int_sub
      (integer$int_add (pairing_delta (bn254_pairing_base_embedding P) X)
        (pairing_delta (bn254_pairing_base_embedding P') X))
      (pairing_delta (bn254_pairing_base_embedding
        (bn254_g1_group.op P P')) X)` by
    asm_simp_tac std_ss
      [Abbr `gw`, bn254_second_source_factor_word_divisor] >>
  `!X. X <> ECInfinity ==>
    pairing_word_divisor bn254_fp12 (FST fw) (SND fw) X =
    integer$int_sub (pairing_point_divisor rn X)
      (pairing_point_divisor rd X)` by
    asm_simp_tac std_ss
      [Abbr `fw`, Abbr `rn`, Abbr `rd`, bn254_second_source_word_divisor] >>
  `bn254_fp12.prod.op
      (bn254_fp12.prod.op
        (pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
          (bn254_pairing_base_embedding P))
        (pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
          (bn254_pairing_base_embedding P')))
      (pairing_word_point_product bn254_fp12 (FST gw) (SND gw) rd) =
    pairing_sign (toRing bn254_fp12)
      (pairing_signed_word_odd (FST fw) (SND fw) /\
       pairing_signed_word_odd (FST gw) (SND gw))
      (bn254_fp12.prod.op
        (pairing_word_point_product bn254_fp12 (FST gw) (SND gw) rn)
        (pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
          (bn254_pairing_base_embedding (bn254_g1_group.op P P'))))` by
    (irule (Q.INST
       [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`, `b` |-> `[3n]`]
       (INST_TYPE [alpha |-> ``:num list``]
         pairing_word_source_addition_cleared)) >>
     asm_rewrite_tac[] >>
     metis_tac[bn254_fp12_curve, ShortWeierstrassCurve_def]) >>
  `EVERY (\z. z IN ring_nonzero bn254_fp12)
    [pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
       (bn254_pairing_base_embedding P);
     pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
       (bn254_pairing_base_embedding P');
     pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
       (bn254_pairing_base_embedding (bn254_g1_group.op P P'));
     pairing_word_point_product bn254_fp12 (FST gw) (SND gw) rn;
     pairing_word_point_product bn254_fp12 (FST gw) (SND gw) rd]` by
    (fs[EVERY_DEF, EVERY_APPEND] >>
     metis_tac[pairing_word_regular_value,
       pairing_word_native_regular_product]) >>
  `bn254_pairing_final
      (pairing_word_point_product bn254_fp12 (FST gw) (SND gw) rn) =
    bn254_pairing_final
      (pairing_word_point_product bn254_fp12 (FST gw) (SND gw) rd)` by
    (mp_tac (Q.INST [`P1` |-> `P`, `P2` |-> `P'`, `w` |-> `gw`]
      bn254_second_source_correction_product) >>
     asm_simp_tac std_ss [Abbr `gw`, Abbr `rn`, Abbr `rd`]) >>
  `bn254_pairing_final
      (pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
        (bn254_pairing_base_embedding (bn254_g1_group.op P P'))) =
    bn254_fp12.prod.op
      (bn254_pairing_final
        (pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
          (bn254_pairing_base_embedding P)))
      (bn254_pairing_final
        (pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
          (bn254_pairing_base_embedding P')))` by
    (mp_tac (Q.INST
       [`r` |-> `bn254_fp12`,
        `a` |-> `pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
          (bn254_pairing_base_embedding P)`,
        `b` |-> `pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
          (bn254_pairing_base_embedding P')`,
        `c` |-> `pairing_word_ratio bn254_fp12 (FST fw) (SND fw)
          (bn254_pairing_base_embedding (bn254_g1_group.op P P'))`,
        `u` |-> `pairing_word_point_product bn254_fp12
          (FST gw) (SND gw) rn`,
        `v` |-> `pairing_word_point_product bn254_fp12
          (FST gw) (SND gw) rd`]
       (Q.ISPECL
         [`bn254_pairing_final`,
          `pairing_signed_word_odd
             (FST (bn254_pairing_optimal_word Q))
             (SND (bn254_pairing_optimal_word Q)) /\
           pairing_signed_word_odd
             (FST (pairing_factor_word bn254_fp12 [] [3n]
               (bn254_pairing_base_embedding P)
               (bn254_pairing_base_embedding P')))
             (SND (pairing_factor_word bn254_fp12 [] [3n]
               (bn254_pairing_base_embedding P)
               (bn254_pairing_base_embedding P')))`]
         pairing_reduced_cleared_cancel)) >>
     impl_tac
     >- (asm_simp_tac std_ss
           [bn254_pairing_final_mult, bn254_pairing_final_neg,
            bn254_second_source_reduction_nonzero] >>
         fs[Abbr `fw`, Abbr `gw`, pairing_sign_def, toRing_operations] >>
         asm_simp_tac std_ss [sw_ring_ops]) >>
     asm_rewrite_tac[]) >>
  fs[Abbr `fw`, bn254_second_source_word_pair] >>
  metis_tac[bn254_second_source_word_pair]
QED

Theorem bn254_second_source_target_op:
  bn254_pairing_target.op = bn254_fp12.prod.op
Proof
  metis_tac[bn254_pairing_target_group, subgroup_op, group_excluding_op]
QED

(* Original H2 and the full cofactor-one G1 group are the only domains.
   Infinity and inverse-sum inputs are handled by normalized actual words. *)
Theorem bn254_math_pair_h1_homo:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
  GroupHomo (bn254_math_pair Q) bn254_g1_group bn254_pairing_target
Proof
  gen_tac >> strip_tac >> PURE_REWRITE_TAC [GroupHomo_def] >>
  conj_tac
  >- (rpt strip_tac >> irule bn254_math_pair_target >> asm_rewrite_tac[]) >>
  rpt strip_tac >> PURE_REWRITE_TAC [bn254_second_source_target_op] >>
  irule bn254_second_source_add >> asm_rewrite_tac[]
QED

Theorem bn254_math_pair_h1_add:
  Q IN bn254_g2_subgroup.carrier /\
  P1 IN bn254_g1_group.carrier /\ P2 IN bn254_g1_group.carrier ==>
  bn254_math_pair Q (bn254_g1_group.op P1 P2) =
  bn254_pairing_target.op (bn254_math_pair Q P1) (bn254_math_pair Q P2)
Proof
  strip_tac >> PURE_REWRITE_TAC [bn254_second_source_target_op] >>
  irule bn254_second_source_add >> asm_rewrite_tac[]
QED

Theorem bn254_math_pair_h1_scalar:
  Q IN bn254_g2_subgroup.carrier /\ P IN bn254_g1_group.carrier ==>
  !n. bn254_math_pair Q (bn254_g1_group.exp P n) =
    bn254_pairing_target.exp (bn254_math_pair Q P) n
Proof
  strip_tac >>
  mp_tac (Q.ISPECL [`bn254_g1_group`, `bn254_pairing_target`,
    `bn254_math_pair Q`] group_homo_exp) >>
  asm_simp_tac std_ss
    [bn254_math_pair_h1_homo, bn254_second_source_groups] >>
  impl_tac
  >- metis_tac[bn254_pairing_target_group, FiniteGroup_def] >>
  metis_tac[]
QED
