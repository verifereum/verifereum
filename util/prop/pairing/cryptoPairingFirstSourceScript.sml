(* First-argument (G2) homomorphism laws for the bls12381 pairing.
   bls12381_math_pair_h2_homo and bls12381_math_pair_h2_scalar
   prove additivity and natural-scalar compatibility into the target for
   each fixed G1 prime-subgroup point.
   The proof uses the actual positive-|x| closed Frobenius word. *)

Theory cryptoPairingFirstSource
Ancestors
  bls12381SourceGroups
  cryptoPairingFunctions cryptoPairingLiftModel cryptoPairingLifts
  cryptoPairingModel cryptoPairingGroups cryptoPairingNaturality
  cryptoExtensionEmbedding bls12381PairingEndomorphism
  bls12381G1Instance pairingTwistInstances pairingTwistMorphisms
  pairingDegree12Fields namedPrimeFields namedPrimes
  shortWeierstrass shortWeierstrassGroup ellipticMorphisms
  field fieldMap ring group monoid polynomial fieldInstances arithmetic pred_set

Theorem pairing_first_source_num:
  Field (r:'a ring) /\ FieldHomo f r r ==>
  !n. f (r.sum.exp r.prod.id n) = r.sum.exp r.prod.id n
Proof
  metis_tac[field_homo_num]
QED

Theorem pairing_first_source_coefficients:
  Field (r:'a ring) /\ FieldHomo f r r ==>
  f r.sum.id = r.sum.id /\
  f (r.sum.exp r.prod.id 4) = r.sum.exp r.prod.id 4
Proof
  metis_tac[field_homo_zero,field_homo_num]
QED

Theorem bls12381_pairing_base_frobenius:
  P IN bls12381_g1_group.carrier ==>
  sw_map_point (\z. bls12381_fp12.prod.exp z bls12381_p)
    (bls12381_pairing_base_embedding P) = bls12381_pairing_base_embedding P
Proof
  Cases_on `P` >>
  simp[bls12381_pairing_base_embedding_def,sw_map_point_def] >>
  rename1 `ECAffine u v` >> strip_tac >>
  `Field bls12381_fp12`
    by metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  `u IN bls12381_base_field.carrier /\ v IN bls12381_base_field.carrier`
    by fs[bls12381_g1_group_def,sw_group_carrier,sw_points_member,
          sw_on_curve_def] >>
  `poly_chop (GF bls12381_p) [u] =
     bls12381_fp12.sum.exp bls12381_fp12.prod.id u /\
   poly_chop (GF bls12381_p) [v] =
     bls12381_fp12.sum.exp bls12381_fp12.prod.id v`
    by metis_tac[bls12381_pairing_base_field_num] >>
  `!n. bls12381_fp12.prod.exp
     (bls12381_fp12.sum.exp bls12381_fp12.prod.id n) bls12381_p =
     bls12381_fp12.sum.exp bls12381_fp12.prod.id n`
    by MATCH_ACCEPT_TAC (BETA_RULE (MATCH_MP pairing_first_source_num
      (CONJ (ASSUME ``Field bls12381_fp12``)
        bls12381_pairing_fp12_frobenius_homo))) >> fs[]
QED

Theorem pairing_first_source_reduction_homo:
  !red:'a -> 'a.
  Field (r:'a ring) /\ k <= (r.prod excluding r.sum.id) /\
  (!z. z IN ring_nonzero r ==> red z IN k.carrier) /\
  (!u v. u IN r.carrier /\ v IN r.carrier ==>
    red (r.prod.op u v) = r.prod.op (red u) (red v)) ==>
  GroupHomo red (r.prod excluding r.sum.id) k
Proof
  gen_tac >> strip_tac >>
  `k.op = r.prod.op` by metis_tac[subgroup_op,group_excluding_op] >>
  `(r.prod excluding r.sum.id).carrier = ring_nonzero r`
    by metis_tac[field_nonzero_mult_property] >>
  rw[GroupHomo_def,group_excluding_op] >> metis_tac[field_nonzero_element]
QED

Theorem bls12381_pairing_final_homo:
  GroupHomo bls12381_pairing_final
    (bls12381_fp12.prod excluding bls12381_fp12.sum.id)
    bls12381_pairing_target
Proof
  irule pairing_first_source_reduction_homo >>
  simp[bls12381_pairing_target_group] >>
  `Field bls12381_fp12`
    by metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  asm_rewrite_tac[] >>
  metis_tac[bls12381_pairing_final_target,bls12381_pairing_final_mult,
            field_nonzero_eq]
QED

Theorem bls12381_first_source_constants:
  bls12381_fp12.sum.id = [] /\
  bls12381_fp12.sum.exp bls12381_fp12.prod.id 4 = [4]
Proof
  conj_tac >- EVAL_TAC >>
  mp_tac (Q.INST [`c` |-> `4n`] bls12381_pairing_base_field_num) >>
  simp[bls12381_base_field_def,poly_chop_def,GF_eval,bls12381_p_def]
QED

Theorem bls12381_first_source_coefficients:
  bls12381_fp12.prod.exp [] bls12381_p = [] /\
  bls12381_fp12.prod.exp [4] bls12381_p = [4] /\
  bls12381_fp12.prod.exp [] (bls12381_p ** 6) = [] /\
  bls12381_fp12.prod.exp [4] (bls12381_p ** 6) = [4]
Proof
  `Field bls12381_fp12`
    by metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  mp_tac (BETA_RULE (MATCH_MP pairing_first_source_coefficients
    (CONJ (ASSUME ``Field bls12381_fp12``) bls12381_pairing_sixth_homo))) >>
  mp_tac (BETA_RULE (MATCH_MP pairing_first_source_coefficients
    (CONJ (ASSUME ``Field bls12381_fp12``)
      bls12381_pairing_fp12_frobenius_homo))) >>
  simp[bls12381_first_source_constants]
QED

Theorem bls12381_first_source_factor_regular:
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y /\
  U IN bls12381_g2_subgroup.carrier /\ V IN bls12381_g2_subgroup.carrier ==>
  pairing_fraction_regular bls12381_fp12
    (pairing_factor bls12381_fp12 [] ([4]:num list)
      (bls12381_twist_embedding U) (bls12381_twist_embedding V) x y)
Proof
  strip_tac >>
  `P IN bls12381_g1_group.carrier /\ U IN bls12381_g2_group.carrier /\
   V IN bls12381_g2_group.carrier`
    by metis_tac[bls12381_g1_subgroup_is_subgroup,
                 bls12381_g2_subgroup_is_subgroup,subgroup_element] >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list) (ECAffine x y)`
    by metis_tac[bls12381_pairing_base_embedding_member,
                 bls12381_fp12_curve_group_def,sw_group_carrier,
                 sw_points_member] >>
  `bls12381_fp12.prod.exp x (bls12381_p ** 6) = x /\
   bls12381_fp12.prod.exp y (bls12381_p ** 6) = y`
    by (mp_tac bls12381_pairing_base_embedding_frobenius_sixth >>
        asm_simp_tac (srw_ss())[sw_map_point_def]) >>
  `y <> bls12381_fp12.sum.inv y`
    by metis_tac[bls12381_pairing_base_affine_nonself] >>
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bls12381_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[4]:num list`,
     `h` |-> `\z. bls12381_fp12.prod.exp z (bls12381_p ** 6)`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_antifixed_source_regular))) >>
  asm_simp_tac std_ss
    [bls12381_fp12_curve,bls12381_pairing_sixth_homo,
     bls12381_first_source_coefficients] >>
  metis_tac[bls12381_pairing_source_member]
QED

Theorem pairing_first_source_positive_homo:
  !psi:'a -> 'a. !red:'b -> 'c.
  pairing_cocycle (g:'a group) (h:'b group) c /\ AbelianGroup g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==> c P Q = c Q P) /\
  GroupHomo psi g g /\
  (!P Q. P IN g.carrier /\ Q IN g.carrier ==>
    c (psi P) (psi Q) = h.exp (c P Q) p) /\
  Group k /\ GroupHomo red h k /\ 0 < n /\
  (!z. z IN k.carrier ==> k.exp z n = k.id) /\ n divides (arithmetic$+ N p) /\
  (!Q. Q IN g.carrier ==> g.op (g.exp Q N) (psi Q) = g.id) ==>
  GroupHomo (pairing_reduced_positive g h c psi p N red) g k
Proof
  rpt gen_tac >> strip_tac >>
  `GroupHomo (pairing_positive_word (pairing_extension g h c)
     (pairing_frobenius h psi p) N)
     (pairing_extension g h c) (pairing_extension g h c)`
    by metis_tac[pairing_native_words_homo] >>
  `!P. P IN g.carrier ==>
     pairing_lift h P IN (pairing_extension g h c).carrier`
    by metis_tac[pairing_lift_carrier] >>
  `!P. P IN g.carrier ==>
     pairing_positive_word (pairing_extension g h c)
       (pairing_frobenius h psi p) N (pairing_lift h P) IN
       (pairing_extension g h c).carrier` by metis_tac[group_homo_element] >>
  `!P. P IN g.carrier ==>
     FST (pairing_positive_word (pairing_extension g h c)
       (pairing_frobenius h psi p) N (pairing_lift h P)) IN h.carrier`
    by metis_tac[pairing_extension_first_carrier] >>
  `!P. P IN g.carrier ==>
     pairing_reduced_positive g h c psi p N red P IN k.carrier`
    by (fs[pairing_reduced_positive_def] >> metis_tac[group_homo_element]) >>
  `!P. P IN g.carrier ==>
     SND (pairing_positive_word (pairing_extension g h c)
       (pairing_frobenius h psi p) N (pairing_lift h P)) = g.id`
    by metis_tac[pairing_positive_word_source,pairing_lift_def,pairTheory.SND] >>
  rw[GroupHomo_def] >> irule pairing_reduced_positive_additive >>
  asm_rewrite_tac[] >> conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
  qexists_tac `n` >> asm_rewrite_tac[]
QED

Theorem pairing_first_source_target_exp:
  Field (r:'a ring) /\ z IN (pairing_target r n).carrier ==>
  (pairing_target r n).exp z n = (pairing_target r n).id
Proof
  strip_tac >>
  `pairing_target r n <= (r.prod excluding r.sum.id)`
    by metis_tac[pairing_target_subgroup] >>
  `(pairing_target r n).exp z n = (r.prod excluding r.sum.id).exp z n`
    by metis_tac[subgroup_exp] >>
  `(pairing_target r n).id = (r.prod excluding r.sum.id).id`
    by metis_tac[subgroup_id] >>
  metis_tac[pairing_target_element,group_excluding_exp,group_excluding_property]
QED

Theorem pairing_first_source_homo_cong:
  Group g /\ GroupHomo f g k /\
  (!Q. Q IN g.carrier ==> j Q = f Q) ==> GroupHomo j g k
Proof
  rw[GroupHomo_def] >> metis_tac[group_op_element]
QED

Theorem bls12381_first_source_cocycle:
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y ==>
  ?c. pairing_geometric_frobenius bls12381_fp12 [] ([4]:num list)
    bls12381_g2_subgroup
    (bls12381_fp12.prod excluding bls12381_fp12.sum.id)
    bls12381_twist_embedding x y c bls12381_pairing_psi bls12381_p
Proof
  strip_tac >>
  `P IN bls12381_g1_group.carrier`
    by metis_tac[bls12381_g1_subgroup_is_subgroup,subgroup_element] >>
  `AbelianGroup bls12381_g2_subgroup`
    by metis_tac[abelian_subgroup_abelian,
                 bls12381_g2_subgroup_is_subgroup,bls12381_g2_group_def,
                 bls12381_g2_curve,short_weierstrass_abelian_group] >>
  `GroupHomo bls12381_twist_embedding bls12381_g2_subgroup
     (sw_group bls12381_fp12 [] ([4]:num list))`
    by metis_tac[bls12381_twist_embedding_group_homo,subgroup_homo_homo,
                 subgroup_homomorphism,bls12381_g2_subgroup_is_subgroup,
                 bls12381_fp12_curve_group_def] >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list) (ECAffine x y)`
    by metis_tac[bls12381_pairing_base_embedding_member,
                 bls12381_fp12_curve_group_def,sw_group_carrier,
                 sw_points_member] >>
  `bls12381_fp12.prod.exp x bls12381_p = x /\
   bls12381_fp12.prod.exp y bls12381_p = y`
    by (mp_tac bls12381_pairing_base_frobenius >>
        asm_simp_tac (srw_ss())[sw_map_point_def]) >>
  `?c. pairing_geometric_cocycle bls12381_fp12 [] ([4]:num list)
     bls12381_g2_subgroup
     (bls12381_fp12.prod excluding bls12381_fp12.sum.id)
     bls12381_twist_embedding x y c`
    by (irule pairing_geometric_cocycle_exists >>
        asm_rewrite_tac[bls12381_fp12_curve] >>
        metis_tac[bls12381_first_source_factor_regular]) >>
  pop_assum strip_assume_tac >> qexists_tac `c` >>
  asm_rewrite_tac
    [pairing_geometric_frobenius_def,bls12381_pairing_psi_subgroup_homo,
     bls12381_pairing_fp12_frobenius_homo,bls12381_first_source_coefficients] >>
  metis_tac[bls12381_pairing_twist_frobenius,
            bls12381_g2_subgroup_is_subgroup,subgroup_element]
QED

Theorem bls12381_first_source_vertical:
  pairing_geometric_cocycle bls12381_fp12 [] ([4]:num list)
    bls12381_g2_subgroup h bls12381_twist_embedding x y c /\
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y /\
  Q IN bls12381_g2_subgroup.carrier ==>
  pairing_vertical bls12381_fp12 (bls12381_twist_embedding Q) x IN
    ring_nonzero bls12381_fp12 /\
  bls12381_pairing_final
    (pairing_vertical bls12381_fp12 (bls12381_twist_embedding Q) x) =
    bls12381_fp12.prod.id
Proof
  strip_tac >>
  `Field bls12381_fp12 /\
   h = bls12381_fp12.prod excluding bls12381_fp12.sum.id`
    by metis_tac[pairing_geometric_embedding,pairing_geometric_cocycle_def] >>
  `pairing_vertical bls12381_fp12 (bls12381_twist_embedding Q) x IN h.carrier`
    by metis_tac[pairing_geometric_vertical] >>
  `pairing_vertical bls12381_fp12 (bls12381_twist_embedding Q) x IN
     ring_nonzero bls12381_fp12`
    by metis_tac[field_nonzero_mult_property] >>
  `P IN bls12381_g1_group.carrier /\ Q IN bls12381_g2_group.carrier`
    by metis_tac[bls12381_g1_subgroup_is_subgroup,
                 bls12381_g2_subgroup_is_subgroup,subgroup_element] >>
  `bls12381_twist_embedding Q IN
     pairing_antifixed_source bls12381_fp12 [] ([4]:num list)
       (\z. bls12381_fp12.prod.exp z (bls12381_p ** 6))`
    by metis_tac[bls12381_pairing_source_member] >>
  `bls12381_twist_embedding Q IN
     sw_points bls12381_fp12 [] ([4]:num list) /\
   sw_map_point (\z. bls12381_fp12.prod.exp z (bls12381_p ** 6))
     (bls12381_twist_embedding Q) =
     sw_neg bls12381_fp12 (bls12381_twist_embedding Q)`
    by fs[pairing_antifixed_source_def] >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list) (ECAffine x y)`
    by fs[pairing_geometric_cocycle_def] >>
  `x IN bls12381_fp12.carrier` by metis_tac[sw_on_curve_ECAffine] >>
  `bls12381_fp12.prod.exp x (bls12381_p ** 6) = x`
    by (mp_tac bls12381_pairing_base_embedding_frobenius_sixth >>
        asm_simp_tac (srw_ss())[sw_map_point_def]) >>
  mp_tac (BETA_RULE (Q.INST
    [`r` |-> `bls12381_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[4]:num list`,
     `h` |-> `\z. bls12381_fp12.prod.exp z (bls12381_p ** 6)`,
     `P` |-> `bls12381_twist_embedding Q`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_antifixed_vertical_fixed))) >>
  asm_rewrite_tac[bls12381_pairing_sixth_homo] >>
  metis_tac[bls12381_pairing_final_fp6_fixed]
QED

Theorem bls12381_first_source_reduced:
  pairing_geometric_cocycle bls12381_fp12 [] ([4]:num list)
    bls12381_g2_subgroup h bls12381_twist_embedding x y c /\
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y /\
  Q IN bls12381_g2_subgroup.carrier ==>
  bls12381_math_pair Q P =
  pairing_reduced_positive bls12381_g2_subgroup h c
    bls12381_pairing_psi bls12381_p 15132376222941642752
    bls12381_pairing_final Q
Proof
  strip_tac >>
  qabbrev_tac `u = pairing_fraction_projection bls12381_fp12
    (bls12381_geometric_positive_miller
      (bls12381_twist_embedding Q) (ECAffine x y))` >>
  `Field bls12381_fp12` by metis_tac[pairing_geometric_embedding] >>
  `pairing_geometric_cocycle bls12381_fp12 bls12381_fp12.sum.id
     (bls12381_fp12.sum.exp bls12381_fp12.prod.id 4)
     bls12381_g2_subgroup h bls12381_twist_embedding x y c`
    by fs[bls12381_first_source_constants] >>
  `pairing_fraction_value bls12381_fp12
     (bls12381_geometric_positive_miller
       (bls12381_twist_embedding Q) (ECAffine x y)) = SOME u`
    by (fs[Abbr `u`] >>
        metis_tac[bls12381_native_geometric_miller_denominator,
                  pairing_fraction_projection_some]) >>
  `FST (pairing_positive_word (pairing_extension bls12381_g2_subgroup h c)
     (pairing_frobenius h bls12381_pairing_psi bls12381_p)
     15132376222941642752 (pairing_lift h Q)) =
     bls12381_fp12.prod.op u
       (pairing_vertical bls12381_fp12
         (bls12381_twist_embedding (bls12381_pairing_psi Q)) x)`
    by metis_tac[bls12381_geometric_positive_word_normalization] >>
  `bls12381_math_pair Q P = bls12381_pairing_final u`
    by simp[bls12381_math_pair_def,Abbr `u`] >>
  `u IN ring_nonzero bls12381_fp12`
    by (fs[Abbr `u`] >>
        metis_tac[bls12381_native_geometric_miller_regular,
                  pairing_fraction_projection_nonzero]) >>
  `bls12381_pairing_psi Q IN bls12381_g2_subgroup.carrier`
    by metis_tac[bls12381_pairing_psi_subgroup_closed] >>
  `pairing_vertical bls12381_fp12
     (bls12381_twist_embedding (bls12381_pairing_psi Q)) x IN
       ring_nonzero bls12381_fp12 /\
   bls12381_pairing_final (pairing_vertical bls12381_fp12
     (bls12381_twist_embedding (bls12381_pairing_psi Q)) x) =
       bls12381_fp12.prod.id` by metis_tac[bls12381_first_source_vertical] >>
  `u IN bls12381_fp12.carrier /\
   bls12381_pairing_final u IN bls12381_fp12.carrier /\
   pairing_vertical bls12381_fp12
     (bls12381_twist_embedding (bls12381_pairing_psi Q)) x IN
       bls12381_fp12.carrier`
    by metis_tac[field_nonzero_element,bls12381_math_pair_nonzero] >>
  simp[pairing_reduced_positive_def,bls12381_pairing_final_mult,field_mult_rone]
QED

Theorem bls12381_first_source_target_exp:
  !z. z IN bls12381_pairing_target.carrier ==>
  bls12381_pairing_target.exp z bls12381_n = bls12381_pairing_target.id
Proof
  rw[bls12381_pairing_target_def] >>
  irule pairing_first_source_target_exp >> asm_rewrite_tac[] >>
  metis_tac[bls12381_fp12_finite_field,finite_field_is_field]
QED

Theorem bls12381_first_source_divides:
  bls12381_n divides (arithmetic$+ 15132376222941642752 bls12381_p)
Proof
  metis_tac[bls12381_pairing_positive_scalar_divisibility,
            bls12381_pairing_absx_def]
QED

Theorem bls12381_first_source_closed:
  !Q. Q IN bls12381_g2_subgroup.carrier ==>
  bls12381_g2_subgroup.op
    (bls12381_g2_subgroup.exp Q 15132376222941642752)
    (bls12381_pairing_psi Q) = bls12381_g2_subgroup.id
Proof
  metis_tac[bls12381_pairing_psi_subgroup_relation,bls12381_pairing_absx_def]
QED

(* No public regularity or eigenvalue premise.  At evaluation infinity the
   callback is the constant target identity; otherwise the actual factor
   cocycle, source polynomial and fixed vertical correction prove the law. *)
Theorem bls12381_math_pair_h2_homo:
  P IN bls12381_g1_subgroup.carrier ==>
  GroupHomo (\Q. bls12381_math_pair Q P)
    bls12381_g2_subgroup bls12381_pairing_target
Proof
  strip_tac >>
  `Field bls12381_fp12`
    by metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  `Group bls12381_pairing_target /\
   bls12381_pairing_target.id = bls12381_fp12.prod.id /\
   bls12381_pairing_target.op = bls12381_fp12.prod.op`
    by metis_tac[bls12381_pairing_target_group,AbelianGroup_def,
                 subgroup_id,subgroup_op,group_excluding_property,
                 group_excluding_op] >>
  Cases_on `bls12381_pairing_base_embedding P` >- (
    asm_simp_tac std_ss
      [GroupHomo_def,bls12381_math_pair_def,
       bls12381_geometric_positive_miller_def,
       pairing_geometric_miller_infinity,pairing_fraction_projection_def,
       bls12381_pairing_final_def,pairing_final_exponent_def,
       field_inv_one,field_mult_lone,field_one_exp,field_one_element] >>
    metis_tac[group_id_element,group_lid]) >>
  rename1 `bls12381_pairing_base_embedding P = ECAffine x y` >>
  `?c. pairing_geometric_frobenius bls12381_fp12 [] ([4]:num list)
     bls12381_g2_subgroup
     (bls12381_fp12.prod excluding bls12381_fp12.sum.id)
     bls12381_twist_embedding x y c bls12381_pairing_psi bls12381_p`
    by metis_tac[bls12381_first_source_cocycle] >>
  pop_assum strip_assume_tac >>
  `pairing_geometric_cocycle bls12381_fp12 [] ([4]:num list)
     bls12381_g2_subgroup
     (bls12381_fp12.prod excluding bls12381_fp12.sum.id)
     bls12381_twist_embedding x y c`
    by fs[pairing_geometric_frobenius_def] >>
  `pairing_cocycle bls12381_g2_subgroup
     (bls12381_fp12.prod excluding bls12381_fp12.sum.id) c /\
   AbelianGroup bls12381_g2_subgroup /\
   GroupHomo bls12381_pairing_psi
     bls12381_g2_subgroup bls12381_g2_subgroup /\
   (!U V. U IN bls12381_g2_subgroup.carrier /\
          V IN bls12381_g2_subgroup.carrier ==> c U V = c V U) /\
   (!U V. U IN bls12381_g2_subgroup.carrier /\
          V IN bls12381_g2_subgroup.carrier ==>
     c (bls12381_pairing_psi U) (bls12381_pairing_psi V) =
     (bls12381_fp12.prod excluding bls12381_fp12.sum.id).exp
       (c U V) bls12381_p)` by metis_tac[pairing_geometric_frobenius_laws] >>
  `GroupHomo
     (pairing_reduced_positive bls12381_g2_subgroup
       (bls12381_fp12.prod excluding bls12381_fp12.sum.id) c
       bls12381_pairing_psi bls12381_p 15132376222941642752
       bls12381_pairing_final)
     bls12381_g2_subgroup bls12381_pairing_target`
    by (irule (Q.INST [`n` |-> `bls12381_n`]
          (Q.ISPECL [`bls12381_pairing_psi`,`bls12381_pairing_final`]
            pairing_first_source_positive_homo)) >>
        asm_rewrite_tac
          [bls12381_pairing_final_homo,bls12381_scalar_pos,
           bls12381_first_source_target_exp,bls12381_first_source_divides,
           bls12381_first_source_closed]) >>
  `!Q. Q IN bls12381_g2_subgroup.carrier ==>
     bls12381_math_pair Q P =
     pairing_reduced_positive bls12381_g2_subgroup
       (bls12381_fp12.prod excluding bls12381_fp12.sum.id) c
       bls12381_pairing_psi bls12381_p 15132376222941642752
       bls12381_pairing_final Q`
    by (rpt strip_tac >>
        mp_tac (Q.INST
          [`h` |-> `bls12381_fp12.prod excluding bls12381_fp12.sum.id`]
          bls12381_first_source_reduced) >> asm_rewrite_tac[]) >>
  `Group bls12381_g2_subgroup` by fs[AbelianGroup_def] >>
  irule (Q.INST
    [`f` |-> `pairing_reduced_positive bls12381_g2_subgroup
       (bls12381_fp12.prod excluding bls12381_fp12.sum.id) c
       bls12381_pairing_psi bls12381_p 15132376222941642752
       bls12381_pairing_final`]
    (INST_TYPE [alpha |-> ``:num list sw_point``, beta |-> ``:num list``]
      pairing_first_source_homo_cong)) >>
  asm_rewrite_tac[] >> qexists_tac `c` >> asm_simp_tac std_ss []
QED

Theorem bls12381_math_pair_h2_additive:
  P IN bls12381_g1_subgroup.carrier /\ Q IN bls12381_g2_subgroup.carrier /\
  U IN bls12381_g2_subgroup.carrier ==>
  bls12381_math_pair (bls12381_g2_subgroup.op Q U) P =
  bls12381_pairing_target.op (bls12381_math_pair Q P) (bls12381_math_pair U P)
Proof
  strip_tac >>
  mp_tac (SIMP_RULE std_ss [GroupHomo_def] bls12381_math_pair_h2_homo) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem bls12381_math_pair_h2_scalar:
  P IN bls12381_g1_subgroup.carrier /\ Q IN bls12381_g2_subgroup.carrier ==>
  bls12381_math_pair (bls12381_g2_subgroup.exp Q m) P =
  bls12381_pairing_target.exp (bls12381_math_pair Q P) m
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.ISPECL
    [`bls12381_g2_subgroup`,`bls12381_pairing_target`,
     `\Q. bls12381_math_pair Q P`] group_homo_exp)) >>
  impl_tac >-
    metis_tac[bls12381_math_pair_h2_homo,
              bls12381_pairing_g2_subgroup_group,
              bls12381_pairing_target_group,AbelianGroup_def] >>
  metis_tac[]
QED
