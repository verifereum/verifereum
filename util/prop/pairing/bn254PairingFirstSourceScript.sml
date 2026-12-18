(* First-argument (G2) homomorphism laws for the bn254 pairing.
   bn254_math_pair_h2_homo and bn254_math_pair_h2_scalar
   prove additivity and natural-scalar compatibility into the target for
   each fixed point of the full cofactor-one G1 group.
   The proof uses the actual N=6u+2 word with Phi and -Phi^2 corrections. *)

Theory bn254PairingFirstSource
Ancestors
  bn254PairingFunctions cryptoPairingFunctions
  cryptoPairingLiftModel cryptoPairingLifts cryptoPairingModel
  cryptoPairingGroups cryptoPairingMiller cryptoPairingNaturality
  cryptoExtensionEmbedding bn254PairingEndomorphism bn254G1Instance
  pairingTwistInstances pairingTwistMorphisms pairingDegree12Fields
  namedPrimeFields namedPrimes ellipticMorphisms
  shortWeierstrass shortWeierstrassGroup fieldMap field ring group monoid
  polyWeak polyRing polyDivision polynomial polyMonic fieldInstances
  bn254Degree12Certificate arithmetic gcd divides pred_set

(* First-source laws for the existing G2-first, N=6u+2 optimal word.
   The Phi/-Phi^2 normalization is retained; the two residual verticals
   are removed only by the proven Fp6-fixed final-exponent identity. *)
Theorem pairing_geometric_optimal_reduced_homo:
  !psi:'b -> 'b. !red:'a -> 'c.
  pairing_geometric_frobenius (r:'a ring) a b (g:'b group) h E x y c psi p /\
  Group (k:'c group) /\ GroupHomo red h k /\ 0 < n /\
  (!z. z IN k.carrier ==> k.exp z n = k.id) /\
  (N + p + p ** 3) MOD n = (p ** 2) MOD n /\
  (!Q. Q IN g.carrier ==>
    g.op (g.op (g.op (g.exp Q N) (psi Q))
      (g.inv (psi (psi Q)))) (psi (psi (psi Q))) = g.id) ==>
  GroupHomo (pairing_reduced_optimal g h c psi p N red) g k
Proof
  rpt gen_tac >> strip_tac >>
  `pairing_cocycle g h c /\ AbelianGroup g /\ GroupHomo psi g g /\
   (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) /\
   (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
     c (psi P) (psi Q) = h.exp (c P Q) p)` by
    metis_tac[pairing_geometric_frobenius_laws] >>
  `Group g /\ Group h` by fs[pairing_cocycle_def, AbelianGroup_def] >>
  `GroupHomo (pairing_optimal_word (pairing_extension g h c)
      (pairing_frobenius h psi p) N)
    (pairing_extension g h c) (pairing_extension g h c)` by
    metis_tac[pairing_native_words_homo] >>
  `!Q. Q IN g.carrier ==>
    SND (pairing_optimal_word (pairing_extension g h c)
      (pairing_frobenius h psi p) N (pairing_lift h Q)) = g.id` by
    (rpt strip_tac >>
     `pairing_lift h Q IN (pairing_extension g h c).carrier` by
       metis_tac[pairing_lift_carrier] >>
     `SND (pairing_lift h Q) = Q` by simp[pairing_lift_def] >>
     metis_tac[pairing_optimal_word_source]) >>
  rw[GroupHomo_def]
  >- (rewrite_tac[pairing_reduced_optimal_def] >>
      metis_tac[pairing_lift_carrier, group_homo_element,
                pairing_extension_first_carrier]) >>
  irule (Q.INST [`n` |-> `n`] pairing_reduced_optimal_additive) >>
  asm_rewrite_tac[] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[] >>
  qexists_tac `n` >> asm_rewrite_tac[]
QED

Theorem bn254_first_source_frobenius_homo:
  FieldHomo (\z. bn254_fp12.prod.exp z bn254_p) bn254_fp12 bn254_fp12
Proof
  mp_tac (Q.INST [`r` |-> `bn254_fp12`, `k` |-> `1n`]
    (INST_TYPE [alpha |-> ``:num list``] pairing_field_frobenius_homo)) >>
  simp[bn254_fp12_finite_field, bn254_fp12_char]
QED

Theorem bn254_first_source_base_frobenius:
  P IN bn254_g1_group.carrier ==>
  sw_map_point (\z. bn254_fp12.prod.exp z bn254_p)
    (bn254_pairing_base_embedding P) = bn254_pairing_base_embedding P
Proof
  Cases_on `P` >>
  simp[bn254_pairing_base_embedding_def, sw_map_point_def] >>
  rename1 `ECAffine u v` >> strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `u IN bn254_base_field.carrier /\ v IN bn254_base_field.carrier` by
    fs[bn254_g1_group_def, sw_group_carrier, sw_points_member, sw_on_curve_def] >>
  `poly_chop (GF bn254_p) [u] = bn254_fp12.sum.exp bn254_fp12.prod.id u /\
   poly_chop (GF bn254_p) [v] = bn254_fp12.sum.exp bn254_fp12.prod.id v` by
    metis_tac[bn254_pairing_base_field_num] >>
  `!n. bn254_fp12.prod.exp
     (bn254_fp12.sum.exp bn254_fp12.prod.id n) bn254_p =
     bn254_fp12.sum.exp bn254_fp12.prod.id n` by
    MATCH_ACCEPT_TAC (BETA_RULE (MATCH_MP field_homo_num
      (CONJ (ASSUME ``Field bn254_fp12``)
        (CONJ (ASSUME ``Field bn254_fp12``)
          bn254_first_source_frobenius_homo)))) >> fs[]
QED

Theorem bn254_first_source_final_homo:
  GroupHomo bn254_pairing_final
    (bn254_fp12.prod excluding bn254_fp12.sum.id) bn254_pairing_target
Proof
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `bn254_pairing_target.op = bn254_fp12.prod.op` by
    metis_tac[bn254_pairing_target_group, subgroup_op, group_excluding_op] >>
  `(bn254_fp12.prod excluding bn254_fp12.sum.id).carrier =
   ring_nonzero bn254_fp12` by
    metis_tac[field_nonzero_mult_property] >>
  rw[GroupHomo_def, group_excluding_op] >>
  metis_tac[field_nonzero_element, bn254_pairing_final_target,
            bn254_pairing_final_mult, field_nonzero_eq]
QED

Theorem bn254_first_source_constants:
  bn254_fp12.sum.id = [] /\
  bn254_fp12.sum.exp bn254_fp12.prod.id 3 = [3]
Proof
  conj_tac >- EVAL_TAC >>
  mp_tac (Q.INST [`c` |-> `3n`] bn254_pairing_base_field_num) >>
  simp[bn254_base_field_def, poly_chop_def, GF_eval, bn254_p_def]
QED

Theorem bn254_first_source_coefficients:
  bn254_fp12.prod.exp [] bn254_p = [] /\
  bn254_fp12.prod.exp [3] bn254_p = [3] /\
  bn254_fp12.prod.exp [] (bn254_p ** 6) = [] /\
  bn254_fp12.prod.exp [3] (bn254_p ** 6) = [3]
Proof
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `!f:num list -> num list. FieldHomo f bn254_fp12 bn254_fp12 ==>
    f [] = [] /\ f [3] = [3]` by
    (rpt strip_tac >>
     `f bn254_fp12.sum.id = bn254_fp12.sum.id /\
      f (bn254_fp12.sum.exp bn254_fp12.prod.id 3) =
        bn254_fp12.sum.exp bn254_fp12.prod.id 3` by
       metis_tac[field_homo_zero, field_homo_num] >>
     fs[bn254_first_source_constants]) >>
  mp_tac (BETA_RULE (Q.SPEC `\z. bn254_fp12.prod.exp z bn254_p`
    (ASSUME ``!f:num list -> num list.
      FieldHomo f bn254_fp12 bn254_fp12 ==> f [] = [] /\ f [3] = [3]``))) >>
  mp_tac (BETA_RULE (Q.SPEC `\z. bn254_fp12.prod.exp z (bn254_p ** 6)`
    (ASSUME ``!f:num list -> num list.
      FieldHomo f bn254_fp12 bn254_fp12 ==> f [] = [] /\ f [3] = [3]``))) >>
  simp[bn254_first_source_frobenius_homo, bn254_pairing_sixth_homo]
QED

Theorem bn254_first_source_embedding_homo:
  GroupHomo bn254_twist_embedding bn254_g2_subgroup bn254_fp12_curve_group
Proof
  `bn254_g2_subgroup.op = bn254_g2_group.op` by
    metis_tac[subgroup_op, bn254_g2_subgroup_is_subgroup] >>
  rw[GroupHomo_def] >>
  metis_tac[bn254_twist_embedding_group_homo, GroupHomo_def,
            group_homo_element, subgroup_element, bn254_g2_subgroup_is_subgroup]
QED

Theorem bn254_first_source_factor_regular:
  P IN bn254_g1_group.carrier /\
  bn254_pairing_base_embedding P = ECAffine x y /\
  U IN bn254_g2_subgroup.carrier /\ V IN bn254_g2_subgroup.carrier ==>
  pairing_fraction_regular bn254_fp12
    (pairing_factor bn254_fp12 [] [3n]
      (bn254_twist_embedding U) (bn254_twist_embedding V) x y)
Proof
  metis_tac[bn254_pairing_source_factor_regular, bn254_pairing_source_member,
            subgroup_element, bn254_g2_subgroup_is_subgroup]
QED

Theorem bn254_first_source_geometric:
  P IN bn254_g1_group.carrier /\
  bn254_pairing_base_embedding P = ECAffine x y ==>
  ?c. pairing_geometric_frobenius bn254_fp12 [] [3]
    bn254_g2_subgroup (bn254_fp12.prod excluding bn254_fp12.sum.id)
    bn254_twist_embedding x y c bn254_twist_psi bn254_p
Proof
  strip_tac >>
  `AbelianGroup bn254_g2_subgroup` by
    metis_tac[bn254_g2_subgroup_cyclic, cyclic_group_abelian] >>
  `GroupHomo bn254_twist_embedding bn254_g2_subgroup
    (sw_group bn254_fp12 [] [3])` by
    metis_tac[bn254_first_source_embedding_homo, bn254_fp12_curve_group_def] >>
  `sw_on_curve bn254_fp12 [] [3] (ECAffine x y)` by
    metis_tac[bn254_pairing_base_embedding_member,
              bn254_fp12_curve_group_def, sw_group_carrier, sw_points_member] >>
  `!U V. U IN bn254_g2_subgroup.carrier /\ V IN bn254_g2_subgroup.carrier ==>
    pairing_fraction_regular bn254_fp12
      (pairing_factor bn254_fp12 [] [3n]
        (bn254_twist_embedding U) (bn254_twist_embedding V) x y)` by
    metis_tac[bn254_first_source_factor_regular] >>
  `?c. pairing_geometric_cocycle bn254_fp12 [] [3]
    bn254_g2_subgroup (bn254_fp12.prod excluding bn254_fp12.sum.id)
    bn254_twist_embedding x y c` by
    (irule pairing_geometric_cocycle_exists >>
     asm_rewrite_tac[bn254_fp12_curve]) >>
  pop_assum strip_assume_tac >> qexists_tac `c` >>
  `bn254_fp12.prod.exp x bn254_p = x /\
   bn254_fp12.prod.exp y bn254_p = y` by
    (mp_tac bn254_first_source_base_frobenius >>
     asm_simp_tac (srw_ss())[sw_map_point_def]) >>
  simp[pairing_geometric_frobenius_def, bn254_twist_psi_subgroup_homo,
       bn254_first_source_frobenius_homo, bn254_first_source_coefficients] >>
  metis_tac[bn254_twist_psi_covariance, bn254_g2_subgroup_is_subgroup,
            subgroup_element]
QED

Theorem bn254_first_source_vertical:
  P IN bn254_g1_group.carrier /\
  bn254_pairing_base_embedding P = ECAffine x y /\
  Q IN bn254_g2_group.carrier ==>
  pairing_vertical bn254_fp12 (bn254_twist_embedding Q) x IN
    ring_nonzero bn254_fp12 /\
  bn254_pairing_final
    (pairing_vertical bn254_fp12 (bn254_twist_embedding Q) x) =
    bn254_fp12.prod.id
Proof
  strip_tac >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `sw_on_curve bn254_fp12 [] [3] (ECAffine x y)` by
    metis_tac[bn254_pairing_base_embedding_member,
              bn254_fp12_curve_group_def, sw_group_carrier, sw_points_member] >>
  `bn254_fp12.prod.exp x (bn254_p ** 6) = x /\
   bn254_fp12.prod.exp y (bn254_p ** 6) = y` by
    (mp_tac bn254_pairing_base_embedding_frobenius_sixth >>
     asm_simp_tac (srw_ss())[sw_map_point_def]) >>
  `y <> bn254_fp12.sum.inv y` by
    metis_tac[bn254_pairing_base_affine_nonself] >>
  `bn254_twist_embedding Q IN
    pairing_antifixed_source bn254_fp12 [] [3]
      (\z. bn254_fp12.prod.exp z (bn254_p ** 6))` by
    metis_tac[bn254_pairing_source_member] >>
  `bn254_twist_embedding Q IN sw_points bn254_fp12 [] [3] /\
   sw_map_point (\z. bn254_fp12.prod.exp z (bn254_p ** 6))
     (bn254_twist_embedding Q) = sw_neg bn254_fp12 (bn254_twist_embedding Q)` by
    fs[pairing_antifixed_source_def] >>
  `pairing_vertical bn254_fp12 (bn254_twist_embedding Q) x IN
    ring_nonzero bn254_fp12` by
    (mp_tac (BETA_RULE (Q.INST
      [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`, `b` |-> `[3n]`,
       `h` |-> `\z. bn254_fp12.prod.exp z (bn254_p ** 6)`,
       `P` |-> `bn254_twist_embedding Q`]
      (INST_TYPE [alpha |-> ``:num list``] pairing_antifixed_vertical_regular))) >>
     asm_simp_tac std_ss [bn254_fp12_curve, bn254_pairing_sixth_homo,
                         bn254_first_source_coefficients]) >>
  `x IN bn254_fp12.carrier` by metis_tac[sw_on_curve_ECAffine] >>
  `bn254_fp12.prod.exp
     (pairing_vertical bn254_fp12 (bn254_twist_embedding Q) x)
     (bn254_p ** 6) = pairing_vertical bn254_fp12 (bn254_twist_embedding Q) x` by
    (mp_tac (BETA_RULE (Q.INST
      [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`, `b` |-> `[3n]`,
       `h` |-> `\z. bn254_fp12.prod.exp z (bn254_p ** 6)`,
       `P` |-> `bn254_twist_embedding Q`]
      (INST_TYPE [alpha |-> ``:num list``] pairing_antifixed_vertical_fixed))) >>
     asm_simp_tac std_ss [bn254_pairing_sixth_homo]) >>
  metis_tac[bn254_pairing_final_fp6_fixed]
QED

Theorem bn254_first_source_reduced:
  pairing_geometric_cocycle bn254_fp12 [] [3] bn254_g2_subgroup h
    bn254_twist_embedding x y c /\
  P IN bn254_g1_group.carrier /\
  bn254_pairing_base_embedding P = ECAffine x y /\
  Q IN bn254_g2_subgroup.carrier ==>
  bn254_math_pair Q P =
  pairing_reduced_optimal bn254_g2_subgroup h c
    bn254_twist_psi bn254_p 29793968203157093288 bn254_pairing_final Q
Proof
  strip_tac >>
  qabbrev_tac `u = pairing_fraction_projection bn254_fp12
    (bn254_geometric_optimal_miller
      (bn254_twist_embedding Q) (ECAffine x y))` >>
  `Field bn254_fp12` by metis_tac[pairing_geometric_embedding] >>
  `pairing_geometric_cocycle bn254_fp12 bn254_fp12.sum.id
    (bn254_fp12.sum.exp bn254_fp12.prod.id 3) bn254_g2_subgroup h
    bn254_twist_embedding x y c` by fs[bn254_first_source_constants] >>
  `pairing_fraction_value bn254_fp12
    (bn254_geometric_optimal_miller
      (bn254_twist_embedding Q) (ECAffine x y)) = SOME u` by
    (fs[Abbr `u`] >>
     metis_tac[bn254_native_geometric_miller_denominator,
               pairing_fraction_projection_some]) >>
  `FST (pairing_optimal_word (pairing_extension bn254_g2_subgroup h c)
    (pairing_frobenius h bn254_twist_psi bn254_p)
    29793968203157093288 (pairing_lift h Q)) =
    bn254_fp12.prod.op
      (bn254_fp12.prod.op u
        (pairing_vertical bn254_fp12
          (bn254_twist_embedding
            (bn254_twist_psi (bn254_twist_psi (bn254_twist_psi Q)))) x))
      (Inv bn254_fp12 (pairing_vertical bn254_fp12
        (bn254_twist_embedding (bn254_twist_psi (bn254_twist_psi Q))) x))` by
    metis_tac[bn254_geometric_optimal_word_normalization] >>
  `bn254_math_pair Q P = bn254_pairing_final u` by
    simp[bn254_math_pair_def, Abbr `u`] >>
  `u IN ring_nonzero bn254_fp12` by
    (fs[Abbr `u`] >>
     metis_tac[bn254_native_geometric_miller_regular,
               pairing_fraction_projection_nonzero]) >>
  `bn254_twist_psi (bn254_twist_psi Q) IN bn254_g2_subgroup.carrier /\
   bn254_twist_psi (bn254_twist_psi (bn254_twist_psi Q)) IN
     bn254_g2_subgroup.carrier` by
    metis_tac[bn254_twist_psi_subgroup_closed] >>
  qabbrev_tac `v2 = pairing_vertical bn254_fp12
    (bn254_twist_embedding (bn254_twist_psi (bn254_twist_psi Q))) x` >>
  qabbrev_tac `v3 = pairing_vertical bn254_fp12
    (bn254_twist_embedding
      (bn254_twist_psi (bn254_twist_psi (bn254_twist_psi Q)))) x` >>
  `v2 IN ring_nonzero bn254_fp12 /\ v3 IN ring_nonzero bn254_fp12 /\
   bn254_pairing_final v2 = bn254_fp12.prod.id /\
   bn254_pairing_final v3 = bn254_fp12.prod.id` by
    (fs[Abbr `v2`, Abbr `v3`] >>
     metis_tac[bn254_first_source_vertical, subgroup_element,
               bn254_g2_subgroup_is_subgroup]) >>
  `u IN bn254_fp12.carrier /\ v2 IN bn254_fp12.carrier /\
   v3 IN bn254_fp12.carrier /\ v2 <> bn254_fp12.sum.id /\
   bn254_pairing_final u IN bn254_fp12.carrier /\
   bn254_fp12.prod.op u v3 IN bn254_fp12.carrier /\
   Inv bn254_fp12 v2 IN bn254_fp12.carrier` by
    metis_tac[field_nonzero_element, field_nonzero_eq,
              bn254_math_pair_nonzero, field_mult_element, field_inv_element] >>
  asm_simp_tac std_ss
    [pairing_reduced_optimal_def, GSYM (ASSUME
      ``v2 = pairing_vertical bn254_fp12
        (bn254_twist_embedding (bn254_twist_psi (bn254_twist_psi Q))) x``),
     GSYM (ASSUME ``v3 = pairing_vertical bn254_fp12
       (bn254_twist_embedding
         (bn254_twist_psi (bn254_twist_psi (bn254_twist_psi Q)))) x``),
     bn254_pairing_final_mult, bn254_pairing_final_inverse,
     field_inv_one, field_mult_rone]
QED

Theorem bn254_first_source_target_torsion:
  !z. z IN bn254_pairing_target.carrier ==>
    bn254_pairing_target.exp z bn254_n = bn254_pairing_target.id
Proof
  metis_tac[bn254_pairing_target_group, bn254_pairing_target_card,
            finite_group_Fermat]
QED

Theorem bn254_first_source_balance:
  (29793968203157093288 + bn254_p + bn254_p ** 3) MOD bn254_n =
  (bn254_p ** 2) MOD bn254_n
Proof
  ONCE_REWRITE_TAC[bn254_pairing_h_balance] >>
  simp[MOD_PLUS, bn254_scalar_pos]
QED

Theorem bn254_first_source_closed_word:
  !Q. Q IN bn254_g2_subgroup.carrier ==>
  bn254_g2_subgroup.op
    (bn254_g2_subgroup.op
      (bn254_g2_subgroup.op
        (bn254_g2_subgroup.exp Q 29793968203157093288)
        (bn254_twist_psi Q))
      (bn254_g2_subgroup.inv (bn254_twist_psi (bn254_twist_psi Q))))
    (bn254_twist_psi (bn254_twist_psi (bn254_twist_psi Q))) =
  bn254_g2_subgroup.id
Proof
  rpt strip_tac >>
  `bn254_g2_subgroup.id = ECInfinity` by
    simp[bn254_g2_subgroup_def, Generated_def, bn254_g2_group_def] >>
  mp_tac (Q.SPEC `Q` bn254_twist_h_psi) >>
  asm_simp_tac std_ss [FUNPOW_2, pairing_funpow_three]
QED

(* No public regularity, eigenvalue or pairing-law premise remains.
   The evaluation-infinity case is the constant target identity. *)
Theorem bn254_math_pair_h2_homo:
  !P. P IN bn254_g1_group.carrier ==>
  GroupHomo (\Q. bn254_math_pair Q P)
    bn254_g2_subgroup bn254_pairing_target
Proof
  gen_tac >> strip_tac >>
  `Group bn254_g2_subgroup` by
    metis_tac[bn254_g2_subgroup_cyclic, cyclic_group_abelian, AbelianGroup_def] >>
  `Field bn254_fp12` by
    metis_tac[bn254_fp12_finite_field, finite_field_is_field] >>
  `Group bn254_pairing_target /\
   bn254_pairing_target.id = bn254_fp12.prod.id /\
   bn254_pairing_target.op = bn254_fp12.prod.op` by
    metis_tac[bn254_pairing_target_group, FiniteGroup_def,
              subgroup_id, subgroup_op, group_excluding_property,
              group_excluding_op] >>
  Cases_on `bn254_pairing_base_embedding P`
  >- (asm_simp_tac std_ss
        [GroupHomo_def, bn254_math_pair_def,
         bn254_geometric_optimal_miller_infinity,
         pairing_fraction_projection_def, bn254_pairing_final_def,
         pairing_final_exponent_def, field_inv_one, field_mult_lone,
         field_one_exp, field_one_element] >>
      metis_tac[group_id_element, group_lid]) >>
  rename1 `bn254_pairing_base_embedding P = ECAffine x y` >>
  drule_all bn254_first_source_geometric >> strip_tac >>
  `GroupHomo (pairing_reduced_optimal bn254_g2_subgroup
      (bn254_fp12.prod excluding bn254_fp12.sum.id) c
      bn254_twist_psi bn254_p 29793968203157093288 bn254_pairing_final)
    bn254_g2_subgroup bn254_pairing_target` by
    (mp_tac (Q.INST
      [`r` |-> `bn254_fp12`, `a` |-> `[]:num list`, `b` |-> `[3n]`,
       `g` |-> `bn254_g2_subgroup`,
       `h` |-> `bn254_fp12.prod excluding bn254_fp12.sum.id`,
       `E` |-> `bn254_twist_embedding`, `k` |-> `bn254_pairing_target`,
       `p` |-> `bn254_p`, `N` |-> `29793968203157093288`, `n` |-> `bn254_n`]
      (Q.ISPECL [`bn254_twist_psi`, `bn254_pairing_final`]
        pairing_geometric_optimal_reduced_homo)) >>
     asm_rewrite_tac[bn254_first_source_final_homo, bn254_scalar_pos,
       bn254_first_source_target_torsion, bn254_first_source_balance,
       bn254_first_source_closed_word]) >>
  `!Q. Q IN bn254_g2_subgroup.carrier ==>
    bn254_math_pair Q P =
    pairing_reduced_optimal bn254_g2_subgroup
      (bn254_fp12.prod excluding bn254_fp12.sum.id) c
      bn254_twist_psi bn254_p 29793968203157093288 bn254_pairing_final Q` by
    (rpt strip_tac >> irule bn254_first_source_reduced >>
     asm_rewrite_tac[] >> fs[pairing_geometric_frobenius_def]) >>
  fs[GroupHomo_def] >> metis_tac[group_op_element]
QED

Theorem bn254_math_pair_h2_add:
  P IN bn254_g1_group.carrier /\
  Q1 IN bn254_g2_subgroup.carrier /\ Q2 IN bn254_g2_subgroup.carrier ==>
  bn254_math_pair (bn254_g2_subgroup.op Q1 Q2) P =
  bn254_pairing_target.op (bn254_math_pair Q1 P) (bn254_math_pair Q2 P)
Proof
  strip_tac >>
  mp_tac (SIMP_RULE std_ss [GroupHomo_def] bn254_math_pair_h2_homo) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem bn254_math_pair_h2_scalar:
  P IN bn254_g1_group.carrier /\ Q IN bn254_g2_subgroup.carrier ==>
  !n. bn254_math_pair (bn254_g2_subgroup.exp Q n) P =
    bn254_pairing_target.exp (bn254_math_pair Q P) n
Proof
  strip_tac >> gen_tac >>
  mp_tac (BETA_RULE (Q.ISPECL
    [`bn254_g2_subgroup`, `bn254_pairing_target`,
     `\Q. bn254_math_pair Q P`] group_homo_exp)) >>
  impl_tac >-
    metis_tac[bn254_math_pair_h2_homo, bn254_g2_subgroup_cyclic,
              cyclic_group_abelian, AbelianGroup_def,
              bn254_pairing_target_group, FiniteGroup_def] >>
  metis_tac[]
QED
