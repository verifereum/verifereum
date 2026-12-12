(* Second-argument (G1) homomorphism laws for the bls12381 pairing.
   bls12381_math_pair_h1_homo and bls12381_math_pair_h1_scalar
   prove additivity and natural-scalar compatibility for each named G2
   subgroup point, using concrete factor support and reciprocity. The G1
   domain is the prime subgroup. These are concrete laws, not
   generic bilinearity assumptions. *)

Theory bls12381PairingSecondSource
Ancestors
  cryptoPairingFirstSource cryptoPairingFunctions cryptoPairingSupport
  cryptoPairingWordGeometry cryptoPairingGeometry cryptoPairingWords
  cryptoPairingReciprocity cryptoPairingCocycle cryptoPairingNaturality
  cryptoPairingModel cryptoPairingGroups cryptoPairingLiftModel
  cryptoPairingLifts
  cryptoPairingMillerGeometry cryptoPairingReduction
  cryptoPairingDivisorEvaluation
  cryptoExtensionEmbedding bls12381PairingEndomorphism bls12381G1Instance
  pairingTwistInstances pairingTwistMorphisms pairingDegree12Fields
  namedPrimeFields namedPrimes shortWeierstrass shortWeierstrassGroup
  ellipticMorphisms
  field fieldMap ring ringLib group list pred_set
  arithmetic divides integer rich_list
Libs
  certificateComputeLib

(* These are the actual canonical factor descriptors at the two embedded
   base points, not a pairing chosen by its values on generators. *)
Definition bls12381_second_source_word_def:
  bls12381_second_source_word P1 P2 =
    pairing_factor_intersections bls12381_fp12 [] ([4]:num list)
      (bls12381_pairing_base_embedding P1)
      (bls12381_pairing_base_embedding P2)
End

Definition bls12381_second_source_kappa_def:
  bls12381_second_source_kappa P1 P2 R =
    pairing_word_ratio bls12381_fp12
      [FST (bls12381_second_source_word P1 P2)]
      [SND (bls12381_second_source_word P1 P2)]
      (bls12381_twist_embedding R)
End

Theorem bls12381_second_source_affine_disjoint:
  P IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y ==>
  bls12381_twist_embedding U <> ECAffine x y
Proof
  strip_tac >>
  `P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_subgroup_is_subgroup,subgroup_element] >>
  `sw_map_point (\z. bls12381_fp12.prod.exp z (bls12381_p ** 6))
     (ECAffine x y) = ECAffine x y` by
    metis_tac[bls12381_pairing_base_embedding_frobenius_sixth] >>
  `sw_map_point (\z. bls12381_fp12.prod.exp z (bls12381_p ** 6))
     (bls12381_twist_embedding U) =
     sw_neg bls12381_fp12 (bls12381_twist_embedding U)` by
    metis_tac[bls12381_twist_frobenius_sixth] >>
  `y <> bls12381_fp12.sum.inv y` by
    metis_tac[bls12381_pairing_base_affine_nonself] >>
  strip_tac >> fs[sw_neg_def]
QED

Theorem bls12381_second_source_intersection:
  P IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier /\
  bls12381_pairing_base_embedding P = bls12381_twist_embedding U ==>
  bls12381_pairing_base_embedding P = ECInfinity
Proof
  strip_tac >> Cases_on `bls12381_pairing_base_embedding P` >> fs[] >>
  metis_tac[bls12381_second_source_affine_disjoint]
QED

Theorem bls12381_second_source_base_homo:
  GroupHomo bls12381_pairing_base_embedding bls12381_g1_subgroup
    (sw_group bls12381_fp12 [] ([4]:num list))
Proof
  metis_tac[bls12381_pairing_base_embedding_group_homo,subgroup_homo_homo,
            subgroup_homomorphism,bls12381_g1_subgroup_is_subgroup,
            bls12381_fp12_curve_group_def]
QED

Theorem bls12381_second_source_base_group:
  Group bls12381_g1_subgroup
Proof
  metis_tac[bls12381_g1_subgroup_is_subgroup,subgroup_property]
QED

Theorem pairing_second_source_image_closed:
  ShortWeierstrassCurve (r:'a ring) a b /\ Group g /\
  GroupHomo E g (sw_group r a b) ==>
  (!P. P IN IMAGE E g.carrier ==> sw_on_curve r a b P) /\
  (!P Q. P IN IMAGE E g.carrier /\ Q IN IMAGE E g.carrier ==>
    sw_add r a b P Q IN IMAGE E g.carrier) /\
  (!P. P IN IMAGE E g.carrier ==> sw_neg r P IN IMAGE E g.carrier)
Proof
  metis_tac[extension_curve_image_closed]
QED

Theorem bls12381_second_source_base_closed =
  MATCH_MP pairing_second_source_image_closed
    (LIST_CONJ [bls12381_fp12_curve,bls12381_second_source_base_group,
                bls12381_second_source_base_homo]);

Theorem bls12381_second_source_factor_regular:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier /\
  bls12381_twist_embedding U = ECAffine x y ==>
  pairing_fraction_regular bls12381_fp12
    (pairing_factor bls12381_fp12 [] ([4]:num list)
      (bls12381_pairing_base_embedding P1)
      (bls12381_pairing_base_embedding P2) x y)
Proof
  strip_tac >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list) (ECAffine x y)` by
    metis_tac[bls12381_twist_embedding_group_homo,group_homo_element,
              bls12381_fp12_curve_group_def,sw_group_carrier,
              sw_points_member] >>
  `~(ECAffine x y IN IMAGE bls12381_pairing_base_embedding
      bls12381_g1_subgroup.carrier)` by
    (rw[IN_IMAGE] >> metis_tac[bls12381_second_source_affine_disjoint]) >>
  mp_tac (Q.INST
    [`src` |-> `IMAGE bls12381_pairing_base_embedding
                  bls12381_g1_subgroup.carrier`,
     `r` |-> `bls12381_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[4]:num list`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_closed_source_factor_regular)) >>
  asm_rewrite_tac[bls12381_fp12_curve] >>
  impl_tac >- metis_tac[bls12381_second_source_base_closed] >>
  metis_tac[IN_IMAGE]
QED

Theorem pairing_second_source_singleton_fraction:
  ShortWeierstrassCurve (r:'a ring) a b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  x IN r.carrier /\ y IN r.carrier ==>
  pairing_word_fraction r
    [FST (pairing_factor_intersections r a b P Q)]
    [SND (pairing_factor_intersections r a b P Q)] (ECAffine x y) =
  pairing_factor r a b P Q x y
Proof
  strip_tac >>
  `Field r /\ Ring r` by
    metis_tac[ShortWeierstrassCurve_def,field_is_ring] >>
  `pairing_factor r a b P Q x y =
    (pairing_intersection_value (toRing r)
       (FST (pairing_factor_intersections r a b P Q)) (x,y),
     pairing_intersection_value (toRing r)
       (SND (pairing_factor_intersections r a b P Q)) (x,y))` by
    metis_tac[pairing_factor_intersections_value] >>
  `pairing_intersection_value (toRing r)
     (FST (pairing_factor_intersections r a b P Q)) (x,y) IN r.carrier /\
   pairing_intersection_value (toRing r)
     (SND (pairing_factor_intersections r a b P Q)) (x,y) IN r.carrier` by
    metis_tac[pairing_factor_carrier,pairTheory.FST,pairTheory.SND] >>
  asm_simp_tac std_ss
    [pairing_word_fraction_def,pairing_word_value_def,MAP,
     pairing_ring_product_def,toRing_operations,field_mult_rone]
QED

Theorem bls12381_second_source_word_valid:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier ==>
  pairing_word_valid (toRing bls12381_fp12) [] ([4]:num list)
    [FST (bls12381_second_source_word P1 P2)] /\
  pairing_word_valid (toRing bls12381_fp12) [] ([4]:num list)
    [SND (bls12381_second_source_word P1 P2)]
Proof
  strip_tac >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_pairing_base_embedding P1) /\
   sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_pairing_base_embedding P2)` by
    metis_tac[bls12381_pairing_base_embedding_member,
              bls12381_g1_subgroup_is_subgroup,subgroup_element,
              bls12381_fp12_curve_group_def,sw_group_carrier,
              sw_points_member] >>
  simp[bls12381_second_source_word_def,pairing_word_valid_def] >>
  metis_tac[pairing_factor_intersections_valid,bls12381_fp12_curve]
QED

Theorem bls12381_second_source_word_regular:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier ==>
  pairing_fraction_regular bls12381_fp12
    (pairing_word_fraction bls12381_fp12
      [FST (bls12381_second_source_word P1 P2)]
      [SND (bls12381_second_source_word P1 P2)]
      (bls12381_twist_embedding U))
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  Cases_on `bls12381_twist_embedding U` >-
    metis_tac[pairing_word_infinity] >>
  rename1 `bls12381_twist_embedding U = ECAffine x y` >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_pairing_base_embedding P1) /\
   sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_pairing_base_embedding P2)` by
    metis_tac[bls12381_second_source_base_closed,IN_IMAGE] >>
  `x IN bls12381_fp12.carrier /\ y IN bls12381_fp12.carrier` by
    metis_tac[bls12381_twist_embedding_group_homo,group_homo_element,
              bls12381_fp12_curve_group_def,sw_group_carrier,
              sw_points_member,sw_on_curve_ECAffine] >>
  simp[bls12381_second_source_word_def] >>
  `pairing_word_fraction bls12381_fp12
    [FST (pairing_factor_intersections bls12381_fp12 [] ([4]:num list)
      (bls12381_pairing_base_embedding P1)
      (bls12381_pairing_base_embedding P2))]
    [SND (pairing_factor_intersections bls12381_fp12 [] ([4]:num list)
      (bls12381_pairing_base_embedding P1)
      (bls12381_pairing_base_embedding P2))] (ECAffine x y) =
   pairing_factor bls12381_fp12 [] ([4]:num list)
      (bls12381_pairing_base_embedding P1)
      (bls12381_pairing_base_embedding P2) x y` by
    metis_tac[pairing_second_source_singleton_fraction,bls12381_fp12_curve] >>
  asm_rewrite_tac[] >> metis_tac[bls12381_second_source_factor_regular]
QED

Theorem bls12381_second_source_kappa_nonzero:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier ==>
  bls12381_second_source_kappa P1 P2 U IN ring_nonzero bls12381_fp12
Proof
  simp[bls12381_second_source_kappa_def] >>
  metis_tac[bls12381_second_source_word_regular,pairing_word_regular_value,
            bls12381_fp12_finite_field,finite_field_is_field]
QED

Theorem bls12381_second_source_kappa_infinity:
  bls12381_second_source_kappa P1 P2 ECInfinity = bls12381_fp12.prod.id
Proof
  simp[bls12381_second_source_kappa_def,
       bls12381_pairing_twist_embedding_infinity] >>
  metis_tac[pairing_word_infinity,bls12381_fp12_finite_field,
            finite_field_is_field]
QED

Theorem pairing_second_source_projection_transport:
  Field (r:'a ring) /\ Field (s:'b ring) /\ FieldHomo f r s /\
  pairing_fraction_regular r k ==>
  pairing_fraction_projection s (f (FST k),f (SND k)) =
  f (pairing_fraction_projection r k)
Proof
  strip_tac >>
  `FST k IN r.carrier /\ SND k IN ring_nonzero r` by
    metis_tac[pairing_fraction_regular_def,field_nonzero_element] >>
  PURE_REWRITE_TAC
    [pairing_fraction_projection_def,pairTheory.FST,pairTheory.SND] >>
  metis_tac[REWRITE_RULE[field_div_def] pairing_field_homo_division]
QED

(* Transport changes the evaluation point, while both actual base-factor
   sources remain fixed.  The infinity branch is its normalized unit. *)
Theorem pairing_second_source_factor_transport:
  ShortWeierstrassCurve (r:'a ring) a b /\ FieldHomo f r r /\
  f a = a /\ f b = b /\
  sw_on_curve r a b P /\ sw_on_curve r a b Q /\
  sw_map_point f P = P /\ sw_map_point f Q = Q /\
  sw_on_curve r a b point /\
  pairing_fraction_regular r
    (pairing_word_fraction r
      [FST (pairing_factor_intersections r a b P Q)]
      [SND (pairing_factor_intersections r a b P Q)] point) ==>
  pairing_word_ratio r
    [FST (pairing_factor_intersections r a b P Q)]
    [SND (pairing_factor_intersections r a b P Q)]
    (sw_map_point f point) =
  f (pairing_word_ratio r
    [FST (pairing_factor_intersections r a b P Q)]
    [SND (pairing_factor_intersections r a b P Q)] point)
Proof
  strip_tac >>
  `Field r` by metis_tac[ShortWeierstrassCurve_def] >>
  Cases_on `point` >-
    (simp[sw_map_point_def] >>
     metis_tac[pairing_word_infinity,field_homo_one]) >>
  rename1 `ECAffine x y` >>
  `x IN r.carrier /\ y IN r.carrier /\
   f x IN r.carrier /\ f y IN r.carrier` by
    metis_tac[sw_on_curve_ECAffine,field_homo_element] >>
  `pairing_word_fraction r
     [FST (pairing_factor_intersections r a b P Q)]
     [SND (pairing_factor_intersections r a b P Q)] (ECAffine x y) =
     pairing_factor r a b P Q x y /\
   pairing_word_fraction r
     [FST (pairing_factor_intersections r a b P Q)]
     [SND (pairing_factor_intersections r a b P Q)]
     (ECAffine (f x) (f y)) = pairing_factor r a b P Q (f x) (f y)` by
    metis_tac[pairing_second_source_singleton_fraction] >>
  `pairing_factor r a b P Q (f x) (f y) =
    (f (FST (pairing_factor r a b P Q x y)),
     f (SND (pairing_factor r a b P Q x y)))` by
    metis_tac[pairing_field_homo_factor,sw_points_member] >>
  fs[sw_map_point_def,pairing_word_ratio_def] >>
  metis_tac[REWRITE_RULE
    [pairing_fraction_projection_def,pairTheory.FST,pairTheory.SND]
    pairing_second_source_projection_transport]
QED

Theorem bls12381_second_source_kappa_transport:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier /\
  FieldHomo f bls12381_fp12 bls12381_fp12 /\
  f [] = [] /\ f [4] = [4] /\
  sw_map_point f (bls12381_pairing_base_embedding P1) =
    bls12381_pairing_base_embedding P1 /\
  sw_map_point f (bls12381_pairing_base_embedding P2) =
    bls12381_pairing_base_embedding P2 /\
  sw_map_point f (bls12381_twist_embedding U) =
    bls12381_twist_embedding V ==>
  bls12381_second_source_kappa P1 P2 V =
    f (bls12381_second_source_kappa P1 P2 U)
Proof
  strip_tac >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_pairing_base_embedding P1) /\
   sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_pairing_base_embedding P2)` by
    metis_tac[bls12381_second_source_base_closed,IN_IMAGE] >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_twist_embedding U)` by
    metis_tac[bls12381_twist_embedding_group_homo,group_homo_element,
              bls12381_fp12_curve_group_def,sw_group_carrier,
              sw_points_member] >>
  `pairing_fraction_regular bls12381_fp12
    (pairing_word_fraction bls12381_fp12
      [FST (bls12381_second_source_word P1 P2)]
      [SND (bls12381_second_source_word P1 P2)]
      (bls12381_twist_embedding U))` by
    metis_tac[bls12381_second_source_word_regular] >>
  fs[bls12381_second_source_kappa_def,bls12381_second_source_word_def] >>
  metis_tac[pairing_second_source_factor_transport,bls12381_fp12_curve]
QED

Theorem bls12381_second_source_kappa_frobenius:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier ==>
  bls12381_second_source_kappa P1 P2 (bls12381_pairing_psi U) =
  bls12381_fp12.prod.exp (bls12381_second_source_kappa P1 P2 U) bls12381_p
Proof
  strip_tac >>
  `P1 IN bls12381_g1_group.carrier /\ P2 IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_subgroup_is_subgroup,subgroup_element] >>
  mp_tac (BETA_RULE (Q.INST
    [`f` |-> `\z. bls12381_fp12.prod.exp z bls12381_p`,
     `V` |-> `bls12381_pairing_psi U`]
    bls12381_second_source_kappa_transport)) >>
  asm_rewrite_tac[bls12381_pairing_fp12_frobenius_homo,
                  bls12381_first_source_coefficients] >>
  metis_tac[bls12381_pairing_base_frobenius,
            bls12381_pairing_twist_frobenius]
QED

Theorem bls12381_second_source_twist_inverse:
  U IN bls12381_g2_group.carrier ==>
  bls12381_twist_embedding (bls12381_g2_group.inv U) =
    sw_neg bls12381_fp12 (bls12381_twist_embedding U)
Proof
  strip_tac >>
  `bls12381_twist_embedding U IN bls12381_fp12_curve_group.carrier` by
    metis_tac[bls12381_twist_embedding_group_homo,group_homo_element] >>
  `bls12381_twist_embedding (bls12381_g2_group.inv U) =
     bls12381_fp12_curve_group.inv (bls12381_twist_embedding U)` by
    metis_tac[group_homo_inv,bls12381_twist_embedding_group_homo,
              bls12381_pairing_g2_group,bls12381_pairing_fp12_curve_group] >>
  fs[bls12381_fp12_curve_group_def,sw_group_carrier] >>
  metis_tac[sw_group_inv,bls12381_fp12_curve,sw_points_member]
QED

Theorem bls12381_second_source_kappa_sixth:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier ==>
  bls12381_second_source_kappa P1 P2 (bls12381_g2_group.inv U) =
  bls12381_fp12.prod.exp
    (bls12381_second_source_kappa P1 P2 U) (bls12381_p ** 6)
Proof
  strip_tac >>
  `P1 IN bls12381_g1_group.carrier /\ P2 IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_subgroup_is_subgroup,subgroup_element] >>
  mp_tac (BETA_RULE (Q.INST
    [`f` |-> `\z. bls12381_fp12.prod.exp z (bls12381_p ** 6)`,
     `V` |-> `bls12381_g2_group.inv U`]
    bls12381_second_source_kappa_transport)) >>
  asm_rewrite_tac[bls12381_pairing_sixth_homo,
                  bls12381_first_source_coefficients] >>
  metis_tac[bls12381_pairing_base_embedding_frobenius_sixth,
            bls12381_twist_frobenius_sixth,
            bls12381_second_source_twist_inverse]
QED

Theorem bls12381_second_source_final_power:
  z IN ring_nonzero bls12381_fp12 ==>
  bls12381_pairing_final (bls12381_fp12.prod.exp z m) =
  bls12381_pairing_target.exp (bls12381_pairing_final z) m
Proof
  strip_tac >>
  `Group (bls12381_fp12.prod excluding bls12381_fp12.sum.id) /\
   Group bls12381_pairing_target` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field,
              field_mult_group,bls12381_pairing_target_group,
              AbelianGroup_def] >>
  `z IN (bls12381_fp12.prod excluding bls12381_fp12.sum.id).carrier` by
    metis_tac[field_nonzero_mult_property,bls12381_fp12_finite_field,
              finite_field_is_field] >>
  mp_tac (BETA_RULE (Q.ISPECL
    [`bls12381_fp12.prod excluding bls12381_fp12.sum.id`,
     `bls12381_pairing_target`,`bls12381_pairing_final`] group_homo_exp)) >>
  asm_rewrite_tac[bls12381_pairing_final_homo,group_excluding_exp] >>
  metis_tac[]
QED

Theorem pairing_second_source_inverse_power:
  Group k /\ z IN k.carrier /\ k.exp z n = k.id /\ n divides (m+1) ==>
  k.exp z m = k.inv z
Proof
  strip_tac >>
  `k.exp z (m+1) = k.id` by metis_tac[pairing_power_divides] >>
  `k.op (k.exp z m) z = k.id` by
    metis_tac[group_exp_add,group_exp_1] >>
  metis_tac[group_linv_unique,group_exp_element]
QED

Theorem bls12381_second_source_sixth_divides:
  bls12381_n divides (bls12381_p ** 6 + 1)
Proof
  REWRITE_TAC[bls12381_n_def,bls12381_p_def,dividesTheory.divides_def] >>
  qexists_tac `((bls12381_p ** 6 + 1) DIV bls12381_n)` >>
  REWRITE_TAC[bls12381_n_def,bls12381_p_def] >>
  CONV_TAC certificateComputeLib.NAT_CONV
QED

Theorem bls12381_second_source_kappa_target:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier ==>
  bls12381_pairing_final (bls12381_second_source_kappa P1 P2 U) IN
    bls12381_pairing_target.carrier
Proof
  metis_tac[bls12381_second_source_kappa_nonzero,
            bls12381_pairing_final_target,field_nonzero_eq,
            bls12381_fp12_finite_field,finite_field_is_field]
QED

Theorem bls12381_second_source_kappa_reduced_inverse:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier ==>
  bls12381_pairing_final
    (bls12381_second_source_kappa P1 P2 (bls12381_g2_group.inv U)) =
  bls12381_pairing_target.inv
    (bls12381_pairing_final (bls12381_second_source_kappa P1 P2 U))
Proof
  strip_tac >>
  `Field bls12381_fp12 /\ Group bls12381_pairing_target` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field,
              bls12381_pairing_target_group,AbelianGroup_def] >>
  `bls12381_pairing_final (bls12381_second_source_kappa P1 P2 U) IN
     bls12381_pairing_target.carrier` by
    metis_tac[bls12381_second_source_kappa_target] >>
  `bls12381_pairing_target.exp
     (bls12381_pairing_final (bls12381_second_source_kappa P1 P2 U))
     bls12381_n = bls12381_pairing_target.id` by
    metis_tac[bls12381_first_source_target_exp] >>
  `bls12381_pairing_target.exp
     (bls12381_pairing_final (bls12381_second_source_kappa P1 P2 U))
     (bls12381_p ** 6) =
   bls12381_pairing_target.inv
     (bls12381_pairing_final (bls12381_second_source_kappa P1 P2 U))` by
    metis_tac[pairing_second_source_inverse_power,
              bls12381_second_source_sixth_divides] >>
  metis_tac[bls12381_second_source_kappa_sixth,
            bls12381_second_source_final_power,
            bls12381_second_source_kappa_nonzero]
QED

Theorem pairing_second_source_complementary_powers:
  Group k /\ z IN k.carrier /\ k.exp z n = k.id /\ n divides (N+p) ==>
  k.exp z N = k.inv (k.exp z p)
Proof
  strip_tac >>
  `k.exp z (N+p) = k.id` by metis_tac[pairing_power_divides] >>
  `k.op (k.exp z N) (k.exp z p) = k.id` by metis_tac[group_exp_add] >>
  metis_tac[group_linv_unique,group_exp_element]
QED

Theorem bls12381_second_source_endpoint:
  Q IN bls12381_g2_subgroup.carrier ==>
  bls12381_g2_group.exp Q bls12381_pairing_absx =
    bls12381_g2_group.inv (bls12381_pairing_psi Q)
Proof
  strip_tac >>
  `Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_subgroup_is_subgroup,subgroup_element] >>
  `bls12381_g2_group.exp Q bls12381_pairing_absx IN
     bls12381_g2_group.carrier` by
    metis_tac[bls12381_pairing_g2_group,group_exp_element] >>
  metis_tac[bls12381_pairing_psi_eigenvalue,group_inv_inv,
            bls12381_pairing_g2_group]
QED

(* The denominator endpoint is moved to the opposite product.  Its reduced
   value is precisely the positive N-fold numerator correction, because
   N+p is a multiple of the original scalar order. *)
Theorem bls12381_second_source_kappa_correction:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  Q IN bls12381_g2_subgroup.carrier ==>
  bls12381_pairing_final
    (bls12381_fp12.prod.exp (bls12381_second_source_kappa P1 P2 Q)
      bls12381_pairing_absx) =
  bls12381_pairing_final
    (bls12381_second_source_kappa P1 P2
      (bls12381_g2_group.exp Q bls12381_pairing_absx))
Proof
  strip_tac >>
  `Q IN bls12381_g2_group.carrier /\
   bls12381_pairing_psi Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_subgroup_is_subgroup,subgroup_element,
              bls12381_pairing_psi_group_homo,group_homo_element] >>
  `Field bls12381_fp12 /\ Group bls12381_pairing_target` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field,
              bls12381_pairing_target_group,AbelianGroup_def] >>
  `bls12381_pairing_final (bls12381_second_source_kappa P1 P2 Q) IN
     bls12381_pairing_target.carrier` by
    metis_tac[bls12381_second_source_kappa_target] >>
  `bls12381_pairing_target.exp
     (bls12381_pairing_final (bls12381_second_source_kappa P1 P2 Q))
     bls12381_n = bls12381_pairing_target.id` by
    metis_tac[bls12381_first_source_target_exp] >>
  `bls12381_pairing_target.exp
     (bls12381_pairing_final (bls12381_second_source_kappa P1 P2 Q))
     bls12381_pairing_absx =
   bls12381_pairing_target.inv
     (bls12381_pairing_target.exp
       (bls12381_pairing_final (bls12381_second_source_kappa P1 P2 Q))
       bls12381_p)` by
    metis_tac[pairing_second_source_complementary_powers,
              bls12381_pairing_positive_scalar_divisibility] >>
  `bls12381_pairing_final
     (bls12381_second_source_kappa P1 P2 (bls12381_pairing_psi Q)) =
   bls12381_pairing_target.exp
     (bls12381_pairing_final (bls12381_second_source_kappa P1 P2 Q))
     bls12381_p` by
    metis_tac[bls12381_second_source_kappa_frobenius,
              bls12381_second_source_final_power,
              bls12381_second_source_kappa_nonzero] >>
  metis_tac[bls12381_second_source_final_power,
            bls12381_second_source_kappa_nonzero,
            bls12381_second_source_endpoint,
            bls12381_second_source_kappa_reduced_inverse]
QED

Theorem bls12381_second_source_final_sign:
  z IN bls12381_fp12.carrier ==>
  bls12381_pairing_final (pairing_sign (toRing bls12381_fp12) s z) =
    bls12381_pairing_final z
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  Cases_on `s` >>
  asm_simp_tac std_ss
    [pairing_sign_def,
     MATCH_MP sw_ring_ops (ASSUME ``Field bls12381_fp12``),
     bls12381_pairing_final_neg]
QED

Theorem pairing_second_source_singleton_points:
  pairing_word_points (r:'a ring) [d] =
    pairing_intersection_points (toRing r) d
Proof
  simp[pairing_word_points_def,pairing_word_roots_def,
       pairing_intersection_points_def] >>
  AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM,pairTheory.FORALL_PROD]
QED

Theorem bls12381_second_source_word_support:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier ==>
  EVERY (\point. point IN IMAGE bls12381_pairing_base_embedding
                           bls12381_g1_subgroup.carrier)
    (pairing_word_points bls12381_fp12
       [FST (bls12381_second_source_word P1 P2)] ++
     pairing_word_points bls12381_fp12
       [SND (bls12381_second_source_word P1 P2)])
Proof
  strip_tac >>
  `bls12381_pairing_base_embedding P1 IN
     IMAGE bls12381_pairing_base_embedding bls12381_g1_subgroup.carrier /\
   bls12381_pairing_base_embedding P2 IN
     IMAGE bls12381_pairing_base_embedding bls12381_g1_subgroup.carrier` by
    metis_tac[IN_IMAGE] >>
  PURE_REWRITE_TAC
    [EVERY_APPEND,pairing_second_source_singleton_points,
     bls12381_second_source_word_def] >>
  metis_tac[pairing_factor_root_support,bls12381_second_source_base_closed,
            bls12381_fp12_curve]
QED

Theorem bls12381_second_source_twist_closed =
  MATCH_MP pairing_second_source_image_closed
    (LIST_CONJ [bls12381_fp12_curve,bls12381_pairing_g2_group,
      REWRITE_RULE[bls12381_fp12_curve_group_def]
        bls12381_twist_embedding_group_homo]);

Theorem bls12381_second_source_image_infinity:
  ECInfinity IN IMAGE bls12381_pairing_base_embedding
                      bls12381_g1_subgroup.carrier /\
  ECInfinity IN IMAGE bls12381_twist_embedding bls12381_g2_group.carrier
Proof
  `bls12381_g1_subgroup.id = ECInfinity` by
    metis_tac[bls12381_g1_subgroup_is_subgroup,subgroup_id,
              bls12381_g1_group_def,sw_group_id] >>
  `ECInfinity IN bls12381_g1_subgroup.carrier` by
    metis_tac[bls12381_second_source_base_group,group_id_element] >>
  `ECInfinity IN bls12381_g2_group.carrier` by
    simp[bls12381_g2_group_def,sw_group_carrier,sw_points_member,
         sw_on_curve_def] >>
  metis_tac[IN_IMAGE,bls12381_pairing_base_embedding_infinity,
            bls12381_pairing_twist_embedding_infinity]
QED

Theorem bls12381_second_source_base_outside_twist:
  P IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P = ECAffine x y ==>
  ~(ECAffine x y IN IMAGE bls12381_twist_embedding
                         bls12381_g2_group.carrier)
Proof
  rw[IN_IMAGE] >> metis_tac[bls12381_second_source_affine_disjoint]
QED

Theorem bls12381_second_source_twist_outside_base:
  U IN bls12381_g2_group.carrier /\
  bls12381_twist_embedding U = ECAffine x y ==>
  ~(ECAffine x y IN IMAGE bls12381_pairing_base_embedding
                         bls12381_g1_subgroup.carrier)
Proof
  rw[IN_IMAGE] >> metis_tac[bls12381_second_source_affine_disjoint]
QED

Theorem bls12381_second_source_word_infinity:
  bls12381_second_source_word ECInfinity P =
    (PairingUnitRoots,PairingUnitRoots) /\
  bls12381_second_source_word P ECInfinity =
    (PairingUnitRoots,PairingUnitRoots)
Proof
  Cases_on `bls12381_pairing_base_embedding P` >>
  simp[bls12381_second_source_word_def,
       bls12381_pairing_base_embedding_infinity,
       pairing_factor_intersections_def]
QED

Theorem bls12381_second_source_kappa_unit:
  bls12381_second_source_kappa ECInfinity P U = bls12381_fp12.prod.id /\
  bls12381_second_source_kappa P ECInfinity U = bls12381_fp12.prod.id
Proof
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  Cases_on `bls12381_twist_embedding U` >>
  simp[bls12381_second_source_kappa_def,
       bls12381_second_source_word_infinity,pairing_word_ratio_def,
       pairing_word_fraction_def,pairing_word_value_def,
       pairing_ring_product_def,pairing_intersection_value_def,
       toRing_operations,field_one_element,field_mult_lone,field_inv_one]
QED

Theorem bls12381_second_source_base_add:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier ==>
  bls12381_pairing_base_embedding (bls12381_g1_subgroup.op P1 P2) =
  sw_add bls12381_fp12 [] ([4]:num list)
    (bls12381_pairing_base_embedding P1) (bls12381_pairing_base_embedding P2)
Proof
  metis_tac[bls12381_second_source_base_homo,GroupHomo_def,sw_group_op]
QED

Theorem pairing_second_source_roots_affine:
  ~MEM ECInfinity (pairing_word_points (r:'a ring) ds)
Proof
  simp[pairing_word_points_def,MEM_MAP,pairTheory.EXISTS_PROD]
QED

Theorem bls12381_second_source_word_regular_on_image:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  point IN IMAGE bls12381_twist_embedding bls12381_g2_group.carrier ==>
  pairing_fraction_regular bls12381_fp12
    (pairing_word_fraction bls12381_fp12
      [FST (bls12381_second_source_word P1 P2)]
      [SND (bls12381_second_source_word P1 P2)] point)
Proof
  rw[IN_IMAGE] >> metis_tac[bls12381_second_source_word_regular]
QED

Theorem bls12381_second_source_correction_products:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  Q IN bls12381_g2_subgroup.carrier ==>
  bls12381_pairing_final
    (pairing_word_point_product bls12381_fp12
      [FST (bls12381_second_source_word P1 P2)]
      [SND (bls12381_second_source_word P1 P2)]
      (REPLICATE bls12381_pairing_absx (bls12381_twist_embedding Q))) =
  bls12381_pairing_final
    (pairing_word_point_product bls12381_fp12
      [FST (bls12381_second_source_word P1 P2)]
      [SND (bls12381_second_source_word P1 P2)]
      [(sw_group bls12381_fp12 [] ([4]:num list)).exp
        (bls12381_twist_embedding Q) bls12381_pairing_absx])
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  `Q IN bls12381_g2_group.carrier /\
   bls12381_g2_group.exp Q bls12381_pairing_absx IN
     bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_subgroup_is_subgroup,subgroup_element,
              bls12381_pairing_g2_group,group_exp_element] >>
  `bls12381_second_source_kappa P1 P2
     (bls12381_g2_group.exp Q bls12381_pairing_absx) IN
     bls12381_fp12.carrier` by
    metis_tac[bls12381_second_source_kappa_nonzero,field_nonzero_element] >>
  `bls12381_twist_embedding
     (bls12381_g2_group.exp Q bls12381_pairing_absx) =
   (sw_group bls12381_fp12 [] ([4]:num list)).exp
     (bls12381_twist_embedding Q) bls12381_pairing_absx` by
    metis_tac[bls12381_twist_embedding_scalar,
              bls12381_fp12_curve_group_def] >>
  ONCE_REWRITE_TAC[GSYM (ASSUME
    ``bls12381_twist_embedding
       (bls12381_g2_group.exp Q bls12381_pairing_absx) =
     (sw_group bls12381_fp12 [] ([4]:num list)).exp
       (bls12381_twist_embedding Q) bls12381_pairing_absx``)] >>
  asm_simp_tac std_ss
    [pairing_word_point_product_replicate,pairing_word_point_product_lists,
     GSYM bls12381_second_source_kappa_def,field_mult_rone] >>
  metis_tac[bls12381_second_source_kappa_correction]
QED

Theorem bls12381_second_source_word_root_domains:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier ==>
  EVERY (\point.
    sw_on_curve bls12381_fp12 [] ([4]:num list) point /\
    ~(point IN IMAGE bls12381_twist_embedding bls12381_g2_group.carrier))
    (pairing_word_points bls12381_fp12
       [FST (bls12381_second_source_word P1 P2)] ++
     pairing_word_points bls12381_fp12
       [SND (bls12381_second_source_word P1 P2)])
Proof
  strip_tac >>
  `!point. MEM point
     (pairing_word_points bls12381_fp12
        [FST (bls12381_second_source_word P1 P2)] ++
      pairing_word_points bls12381_fp12
        [SND (bls12381_second_source_word P1 P2)]) ==>
     point IN IMAGE bls12381_pairing_base_embedding
                    bls12381_g1_subgroup.carrier` by
    metis_tac[SIMP_RULE bool_ss [EVERY_MEM]
                bls12381_second_source_word_support] >>
  PURE_REWRITE_TAC[EVERY_MEM] >> BETA_TAC >>
  qx_gen_tac `point` >> strip_tac >>
  `point IN IMAGE bls12381_pairing_base_embedding
                  bls12381_g1_subgroup.carrier` by metis_tac[] >>
  `point <> ECInfinity` by
    metis_tac[pairing_second_source_roots_affine,MEM_APPEND] >>
  conj_tac >- metis_tac[bls12381_second_source_base_closed] >>
  Cases_on `point` >- fs[] >>
  metis_tac[bls12381_second_source_base_outside_twist,IN_IMAGE]
QED

Theorem bls12381_second_source_kappa_evaluate:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier ==>
  pairing_word_evaluate bls12381_fp12
    [FST (bls12381_second_source_word P1 P2)]
    [SND (bls12381_second_source_word P1 P2)]
    (bls12381_twist_embedding U) =
  SOME (bls12381_second_source_kappa P1 P2 U)
Proof
  simp[bls12381_second_source_kappa_def] >>
  metis_tac[bls12381_second_source_word_regular,pairing_word_regular_value,
            bls12381_fp12_finite_field,finite_field_is_field]
QED

Theorem bls12381_second_source_image_intersection:
  IMAGE bls12381_pairing_base_embedding bls12381_g1_subgroup.carrier INTER
  IMAGE bls12381_twist_embedding bls12381_g2_group.carrier = {ECInfinity}
Proof
  REWRITE_TAC[EXTENSION,IN_INTER,IN_SING] >>
  gen_tac >> eq_tac >-
    (rw[IN_IMAGE] >> metis_tac[bls12381_second_source_intersection]) >>
  strip_tac >> asm_rewrite_tac[] >>
  metis_tac[bls12381_second_source_image_infinity]
QED

Theorem bls12381_second_source_psi_iterates_closed:
  !n U. U IN bls12381_g2_group.carrier ==>
    FUNPOW bls12381_pairing_psi n U IN bls12381_g2_group.carrier
Proof
  Induct >> simp[FUNPOW_0,FUNPOW_SUC] >>
  metis_tac[bls12381_pairing_psi_group_homo,group_homo_element]
QED

Theorem bls12381_second_source_kappa_frobenius_iterates:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  U IN bls12381_g2_group.carrier ==>
  !n. bls12381_second_source_kappa P1 P2
        (FUNPOW bls12381_pairing_psi n U) =
      bls12381_fp12.prod.exp
        (bls12381_second_source_kappa P1 P2 U) (bls12381_p ** n)
Proof
  strip_tac >>
  `Field bls12381_fp12 /\
   bls12381_second_source_kappa P1 P2 U IN bls12381_fp12.carrier` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field,
              bls12381_second_source_kappa_nonzero,
              field_nonzero_element] >>
  Induct >- asm_simp_tac std_ss [FUNPOW_0,EXP,field_exp_1] >>
  `FUNPOW bls12381_pairing_psi n U IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_second_source_psi_iterates_closed] >>
  asm_simp_tac std_ss
    [FUNPOW_SUC,bls12381_second_source_kappa_frobenius,EXP] >>
  metis_tac[field_exp_mult,MULT_COMM]
QED

(* A nontrivial source sum at infinity is a vertical/unit word, not an
   affine evaluation assigned to infinity. *)
Theorem bls12381_second_source_word_opposite:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  bls12381_pairing_base_embedding P1 = ECAffine u v /\
  bls12381_pairing_base_embedding P2 = ECAffine s t /\
  bls12381_g1_subgroup.op P1 P2 = ECInfinity ==>
  bls12381_second_source_word P1 P2 =
    (PairingVerticalRoots u v,PairingUnitRoots)
Proof
  strip_tac >>
  `sw_add bls12381_fp12 [] ([4]:num list)
     (ECAffine u v) (ECAffine s t) = ECInfinity` by
    metis_tac[bls12381_second_source_base_add,
              bls12381_pairing_base_embedding_infinity] >>
  asm_simp_tac (srw_ss())
    [bls12381_second_source_word_def,pairing_factor_intersections_def]
QED

Theorem bls12381_second_source_miller_callback:
  Q IN bls12381_g2_group.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_math_pair Q P =
  bls12381_pairing_final
    (pairing_word_ratio bls12381_fp12
      (FST (pairing_miller_word bls12381_fp12 [] ([4]:num list)
        (bls12381_twist_embedding Q) bls12381_pairing_absx))
      (SND (pairing_miller_word bls12381_fp12 [] ([4]:num list)
        (bls12381_twist_embedding Q) bls12381_pairing_absx))
      (bls12381_pairing_base_embedding P))
Proof
  strip_tac >>
  `P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_subgroup_is_subgroup,subgroup_element] >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_twist_embedding Q) /\
   sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_pairing_base_embedding P)` by
    metis_tac[bls12381_twist_embedding_group_homo,group_homo_element,
              bls12381_pairing_base_embedding_member,
              bls12381_fp12_curve_group_def,sw_group_carrier,
              sw_points_member] >>
  `pairing_word_fraction bls12381_fp12
     (FST (pairing_miller_word bls12381_fp12 [] ([4]:num list)
       (bls12381_twist_embedding Q) bls12381_pairing_absx))
     (SND (pairing_miller_word bls12381_fp12 [] ([4]:num list)
       (bls12381_twist_embedding Q) bls12381_pairing_absx))
     (bls12381_pairing_base_embedding P) =
   pairing_geometric_miller bls12381_fp12 [] ([4]:num list)
     bls12381_pairing_absx (bls12381_twist_embedding Q)
     (bls12381_pairing_base_embedding P)` by
    metis_tac[pairing_miller_word_geometric,bls12381_fp12_curve] >>
  asm_rewrite_tac
    [bls12381_math_pair_def,bls12381_geometric_positive_miller_def,
     GSYM bls12381_first_source_constants,GSYM bls12381_pairing_absx_def,
     pairing_word_ratio_def,pairing_fraction_projection_def]
QED

Theorem pairing_second_source_miller_boundary_lists:
  ShortWeierstrassCurve (r:'a ring) a b /\ sw_on_curve r a b P /\
  at <> ECInfinity ==>
  !n. pairing_word_divisor r
        (FST (pairing_miller_word r a b P n))
        (SND (pairing_miller_word r a b P n)) at =
      pairing_point_divisor (REPLICATE n P) at -
      pairing_point_divisor [(sw_group r a b).exp P n] at
Proof
  strip_tac >>
  `pairing_delta ECInfinity at = 0` by metis_tac[pairing_delta_def] >>
  gen_tac >>
  `pairing_word_divisor r
     (FST (pairing_miller_word r a b P n))
     (SND (pairing_miller_word r a b P n)) at =
   pairing_miller_divisor (sw_group r a b) P n at` by
    metis_tac[pairing_miller_word_divisor] >>
  asm_simp_tac std_ss
    [pairing_miller_divisor_def,sw_group_id,
     pairing_point_divisor_replicate,pairing_point_divisor_def,
     INT_MUL_RZERO,INT_SUB_RZERO,INT_ADD_RID]
QED

Theorem bls12381_second_source_final_nonzero:
  z IN ring_nonzero bls12381_fp12 ==>
  bls12381_pairing_final z IN ring_nonzero bls12381_fp12
Proof
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  metis_tac[bls12381_pairing_final_target,bls12381_pairing_target_def,
            pairing_target_element,field_nonzero_eq]
QED

Theorem bls12381_second_source_target_operation:
  bls12381_pairing_target.op = bls12381_fp12.prod.op
Proof
  metis_tac[bls12381_pairing_target_group,subgroup_op,group_excluding_op]
QED

Theorem bls12381_second_source_miller_regular:
  Q IN bls12381_g2_group.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  !n. pairing_fraction_regular bls12381_fp12
        (pairing_word_fraction bls12381_fp12
          (FST (pairing_miller_word bls12381_fp12 [] ([4]:num list)
            (bls12381_twist_embedding Q) n))
          (SND (pairing_miller_word bls12381_fp12 [] ([4]:num list)
            (bls12381_twist_embedding Q) n))
          (bls12381_pairing_base_embedding P))
Proof
  strip_tac >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  Cases_on `bls12381_pairing_base_embedding P` >-
    metis_tac[pairing_word_infinity] >>
  rename1 `bls12381_pairing_base_embedding P = ECAffine x y` >>
  `P IN bls12381_g1_group.carrier` by
    metis_tac[bls12381_g1_subgroup_is_subgroup,subgroup_element] >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list) (ECAffine x y)` by
    metis_tac[bls12381_pairing_base_embedding_member,
              bls12381_fp12_curve_group_def,sw_group_carrier,
              sw_points_member] >>
  `~(ECAffine x y IN IMAGE bls12381_twist_embedding
                           bls12381_g2_group.carrier)` by
    metis_tac[bls12381_second_source_base_outside_twist] >>
  mp_tac (Q.INST
    [`r` |-> `bls12381_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[4]:num list`, `P` |-> `bls12381_twist_embedding Q`,
     `src` |-> `IMAGE bls12381_twist_embedding bls12381_g2_group.carrier`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_miller_word_regular_outside)) >>
  asm_rewrite_tac[bls12381_fp12_curve] >>
  impl_tac >-
    metis_tac[bls12381_second_source_twist_closed,
              bls12381_second_source_image_infinity,IN_IMAGE] >>
  metis_tac[]
QED

Theorem bls12381_second_source_miller_support:
  Q IN bls12381_g2_group.carrier ==>
  !n. EVERY (\point. point IN IMAGE bls12381_twist_embedding
                             bls12381_g2_group.carrier)
        (pairing_word_points bls12381_fp12
           (FST (pairing_miller_word bls12381_fp12 [] ([4]:num list)
             (bls12381_twist_embedding Q) n)) ++
         pairing_word_points bls12381_fp12
           (SND (pairing_miller_word bls12381_fp12 [] ([4]:num list)
             (bls12381_twist_embedding Q) n)))
Proof
  strip_tac >> PURE_REWRITE_TAC[EVERY_APPEND] >>
  mp_tac (Q.INST
    [`r` |-> `bls12381_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[4]:num list`, `P` |-> `bls12381_twist_embedding Q`,
     `src` |-> `IMAGE bls12381_twist_embedding bls12381_g2_group.carrier`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_miller_word_source_support)) >>
  asm_rewrite_tac[bls12381_fp12_curve] >>
  impl_tac >-
    metis_tac[bls12381_second_source_twist_closed,
              bls12381_second_source_image_infinity,IN_IMAGE] >>
  metis_tac[]
QED

Theorem bls12381_second_source_miller_regular_on_image:
  Q IN bls12381_g2_group.carrier /\
  point IN IMAGE bls12381_pairing_base_embedding
                 bls12381_g1_subgroup.carrier ==>
  !n. pairing_fraction_regular bls12381_fp12
        (pairing_word_fraction bls12381_fp12
          (FST (pairing_miller_word bls12381_fp12 [] ([4]:num list)
            (bls12381_twist_embedding Q) n))
          (SND (pairing_miller_word bls12381_fp12 [] ([4]:num list)
            (bls12381_twist_embedding Q) n)) point)
Proof
  rw[IN_IMAGE] >> metis_tac[bls12381_second_source_miller_regular]
QED

Theorem bls12381_second_source_cross_regular:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  Q IN bls12381_g2_group.carrier ==>
  !n. pairing_word_cross_regular bls12381_fp12
        (FST (pairing_miller_word bls12381_fp12 [] ([4]:num list)
          (bls12381_twist_embedding Q) n))
        (SND (pairing_miller_word bls12381_fp12 [] ([4]:num list)
          (bls12381_twist_embedding Q) n))
        [FST (bls12381_second_source_word P1 P2)]
        [SND (bls12381_second_source_word P1 P2)]
Proof
  strip_tac >> gen_tac >>
  PURE_REWRITE_TAC[pairing_word_cross_regular_def,EVERY_MEM] >>
  BETA_TAC >> conj_tac >> rpt strip_tac >-
    metis_tac[SIMP_RULE bool_ss [EVERY_MEM]
                bls12381_second_source_word_support,
              bls12381_second_source_miller_regular_on_image] >>
  metis_tac[SIMP_RULE bool_ss [EVERY_MEM]
              bls12381_second_source_miller_support,
            bls12381_second_source_word_regular_on_image]
QED

Theorem bls12381_second_source_factor_boundary:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\ at <> ECInfinity ==>
  pairing_word_divisor bls12381_fp12
    [FST (bls12381_second_source_word P1 P2)]
    [SND (bls12381_second_source_word P1 P2)] at =
  pairing_delta (bls12381_pairing_base_embedding P1) at +
  pairing_delta (bls12381_pairing_base_embedding P2) at -
  pairing_delta
    (bls12381_pairing_base_embedding (bls12381_g1_subgroup.op P1 P2)) at
Proof
  strip_tac >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_pairing_base_embedding P1) /\
   sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_pairing_base_embedding P2)` by
    metis_tac[bls12381_second_source_base_closed,IN_IMAGE] >>
  `pairing_delta ECInfinity at = 0` by metis_tac[pairing_delta_def] >>
  mp_tac (Q.INST
    [`r` |-> `bls12381_fp12`, `a` |-> `[]:num list`,
     `b` |-> `[4]:num list`, `P` |-> `bls12381_pairing_base_embedding P1`,
     `Q` |-> `bls12381_pairing_base_embedding P2`]
    (INST [mk_var ("X", ``:num list sw_point``) |->
             ``at:num list sw_point``]
      (INST_TYPE [alpha |-> ``:num list``] pairing_factor_word_divisor))) >>
  asm_simp_tac std_ss
    [bls12381_fp12_curve,pairing_factor_word_def,
     GSYM bls12381_second_source_word_def,pairing_boundary_def,
     sw_group_op,sw_group_id,INT_SUB_RZERO] >>
  metis_tac[bls12381_second_source_base_add]
QED

Theorem bls12381_second_source_correction_regular:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  Q IN bls12381_g2_group.carrier ==>
  !n. EVERY (\point. pairing_fraction_regular bls12381_fp12
        (pairing_word_fraction bls12381_fp12
          [FST (bls12381_second_source_word P1 P2)]
          [SND (bls12381_second_source_word P1 P2)] point))
        (REPLICATE n (bls12381_twist_embedding Q) ++
         [(sw_group bls12381_fp12 [] ([4]:num list)).exp
           (bls12381_twist_embedding Q) n])
Proof
  strip_tac >> gen_tac >>
  `bls12381_g2_group.exp Q n IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_pairing_g2_group,group_exp_element] >>
  `bls12381_twist_embedding (bls12381_g2_group.exp Q n) =
   (sw_group bls12381_fp12 [] ([4]:num list)).exp
     (bls12381_twist_embedding Q) n` by
    metis_tac[bls12381_twist_embedding_scalar,
              bls12381_fp12_curve_group_def] >>
  PURE_REWRITE_TAC[EVERY_APPEND,EVERY_REPLICATE,EVERY_DEF] >> BETA_TAC >>
  metis_tac[bls12381_second_source_word_regular]
QED

(* This is the actual finite primitive reciprocity identity.  No pairing
   additivity is assumed; the signed endpoint correction is still present. *)
Theorem bls12381_second_source_addition_cleared:
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier /\
  Q IN bls12381_g2_group.carrier ==>
  !n.
    let w = pairing_miller_word bls12381_fp12 [] ([4]:num list)
              (bls12381_twist_embedding Q) n;
        g = bls12381_second_source_word P1 P2
    in
      bls12381_fp12.prod.op
        (bls12381_fp12.prod.op
          (pairing_word_ratio bls12381_fp12 (FST w) (SND w)
            (bls12381_pairing_base_embedding P1))
          (pairing_word_ratio bls12381_fp12 (FST w) (SND w)
            (bls12381_pairing_base_embedding P2)))
        (pairing_word_point_product bls12381_fp12 [FST g] [SND g]
          [(sw_group bls12381_fp12 [] ([4]:num list)).exp
            (bls12381_twist_embedding Q) n]) =
      pairing_sign (toRing bls12381_fp12)
        (pairing_signed_word_odd (FST w) (SND w) /\
         pairing_signed_word_odd [FST g] [SND g])
        (bls12381_fp12.prod.op
          (pairing_word_point_product bls12381_fp12 [FST g] [SND g]
            (REPLICATE n (bls12381_twist_embedding Q)))
          (pairing_word_ratio bls12381_fp12 (FST w) (SND w)
            (bls12381_pairing_base_embedding
              (bls12381_g1_subgroup.op P1 P2))))
Proof
  PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >> strip_tac >> gen_tac >>
  `Field bls12381_fp12 /\ [] IN bls12381_fp12.carrier /\
   ([4]:num list) IN bls12381_fp12.carrier` by
    metis_tac[bls12381_fp12_curve,ShortWeierstrassCurve_def] >>
  `sw_on_curve bls12381_fp12 [] ([4]:num list)
     (bls12381_twist_embedding Q)` by
    metis_tac[bls12381_twist_embedding_group_homo,group_homo_element,
              bls12381_fp12_curve_group_def,sw_group_carrier,
              sw_points_member] >>
  `bls12381_g1_subgroup.op P1 P2 IN bls12381_g1_subgroup.carrier` by
    metis_tac[bls12381_second_source_base_group,group_op_element] >>
  irule (Q.INST [`a` |-> `[]:num list`, `b` |-> `[4]:num list`]
    (INST_TYPE [alpha |-> ``:num list``]
      pairing_word_source_addition_cleared)) >>
  asm_simp_tac std_ss
    [EVERY_DEF,bls12381_second_source_miller_regular,
     bls12381_second_source_word_valid,bls12381_second_source_cross_regular,
     bls12381_second_source_correction_regular,
     bls12381_second_source_factor_boundary] >>
  metis_tac[pairing_miller_word_valid,
            pairing_second_source_miller_boundary_lists,
            bls12381_fp12_curve]
QED

Theorem bls12381_math_pair_h1_additive:
  Q IN bls12381_g2_subgroup.carrier /\
  P1 IN bls12381_g1_subgroup.carrier /\
  P2 IN bls12381_g1_subgroup.carrier ==>
  bls12381_math_pair Q (bls12381_g1_subgroup.op P1 P2) =
  bls12381_pairing_target.op
    (bls12381_math_pair Q P1) (bls12381_math_pair Q P2)
Proof
  strip_tac >>
  `Q IN bls12381_g2_group.carrier` by
    metis_tac[bls12381_g2_subgroup_is_subgroup,subgroup_element] >>
  `bls12381_g1_subgroup.op P1 P2 IN bls12381_g1_subgroup.carrier` by
    metis_tac[bls12381_second_source_base_group,group_op_element] >>
  `Field bls12381_fp12` by
    metis_tac[bls12381_fp12_finite_field,finite_field_is_field] >>
  qabbrev_tac
    `w = pairing_miller_word bls12381_fp12 [] ([4]:num list)
           (bls12381_twist_embedding Q) bls12381_pairing_absx` >>
  qabbrev_tac `g = bls12381_second_source_word P1 P2` >>
  qabbrev_tac
    `a = pairing_word_ratio bls12381_fp12 (FST w) (SND w)
           (bls12381_pairing_base_embedding P1)` >>
  qabbrev_tac
    `b = pairing_word_ratio bls12381_fp12 (FST w) (SND w)
           (bls12381_pairing_base_embedding P2)` >>
  qabbrev_tac
    `c = pairing_word_ratio bls12381_fp12 (FST w) (SND w)
           (bls12381_pairing_base_embedding
             (bls12381_g1_subgroup.op P1 P2))` >>
  qabbrev_tac
    `u = pairing_word_point_product bls12381_fp12 [FST g] [SND g]
           (REPLICATE bls12381_pairing_absx
             (bls12381_twist_embedding Q))` >>
  qabbrev_tac
    `v = pairing_word_point_product bls12381_fp12 [FST g] [SND g]
           [(sw_group bls12381_fp12 [] ([4]:num list)).exp
             (bls12381_twist_embedding Q) bls12381_pairing_absx]` >>
  `a IN ring_nonzero bls12381_fp12 /\
   b IN ring_nonzero bls12381_fp12 /\
   c IN ring_nonzero bls12381_fp12` by
    (simp[Abbr`a`,Abbr`b`,Abbr`c`,Abbr`w`] >>
     metis_tac[bls12381_second_source_miller_regular,
               pairing_word_regular_value]) >>
  `u IN ring_nonzero bls12381_fp12 /\
   v IN ring_nonzero bls12381_fp12` by
    (simp[Abbr`u`,Abbr`v`,Abbr`g`] >>
     metis_tac[SIMP_RULE bool_ss [EVERY_APPEND]
                 bls12381_second_source_correction_regular,
               pairing_word_native_regular_product]) >>
  `bls12381_pairing_final u = bls12381_pairing_final v` by
    (simp[Abbr`u`,Abbr`v`,Abbr`g`] >>
     metis_tac[bls12381_second_source_correction_products]) >>
  `bls12381_fp12.prod.op (bls12381_fp12.prod.op a b) v =
   pairing_sign (toRing bls12381_fp12)
     (pairing_signed_word_odd (FST w) (SND w) /\
      pairing_signed_word_odd [FST g] [SND g])
     (bls12381_fp12.prod.op u c)` by
    (mp_tac (Q.SPEC `bls12381_pairing_absx`
      (MATCH_MP bls12381_second_source_addition_cleared
        (LIST_CONJ
          [ASSUME ``P1 IN bls12381_g1_subgroup.carrier``,
           ASSUME ``P2 IN bls12381_g1_subgroup.carrier``,
           ASSUME ``Q IN bls12381_g2_group.carrier``]))) >>
     simp[LET_THM,Abbr`a`,Abbr`b`,Abbr`c`,Abbr`u`,Abbr`v`,
          Abbr`w`,Abbr`g`]) >>
  `bls12381_pairing_final c =
   bls12381_fp12.prod.op
     (bls12381_pairing_final a) (bls12381_pairing_final b)` by
    (irule (Q.ISPECL
      [`bls12381_pairing_final`,
       `pairing_signed_word_odd
          (FST (w:num list pairing_intersection list #
                  num list pairing_intersection list)) (SND w) /\
        pairing_signed_word_odd
          [FST (g:num list pairing_intersection #
                  num list pairing_intersection)] [SND g]`]
      pairing_reduced_cleared_cancel) >>
     asm_simp_tac std_ss
       [EVERY_DEF,bls12381_pairing_final_mult,bls12381_pairing_final_neg,
        bls12381_second_source_final_nonzero] >>
     map_every qexists_tac [`g`,`u`,`v`,`w`] >>
     fs[pairing_sign_def,
        MATCH_MP sw_ring_ops (ASSUME ``Field bls12381_fp12``)]) >>
  `bls12381_math_pair Q P1 = bls12381_pairing_final a /\
   bls12381_math_pair Q P2 = bls12381_pairing_final b /\
   bls12381_math_pair Q (bls12381_g1_subgroup.op P1 P2) =
     bls12381_pairing_final c` by
    (simp[Abbr`a`,Abbr`b`,Abbr`c`,Abbr`w`] >>
     metis_tac[bls12381_second_source_miller_callback]) >>
  asm_rewrite_tac[bls12381_second_source_target_operation]
QED

Theorem bls12381_math_pair_h1_homo:
  Q IN bls12381_g2_subgroup.carrier ==>
  GroupHomo (bls12381_math_pair Q)
    bls12381_g1_subgroup bls12381_pairing_target
Proof
  rw[GroupHomo_def] >>
  metis_tac[bls12381_math_pair_target,bls12381_math_pair_h1_additive]
QED

Theorem bls12381_math_pair_h1_scalar:
  Q IN bls12381_g2_subgroup.carrier /\
  P IN bls12381_g1_subgroup.carrier ==>
  bls12381_math_pair Q (bls12381_g1_subgroup.exp P m) =
  bls12381_pairing_target.exp (bls12381_math_pair Q P) m
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.ISPECL
    [`bls12381_g1_subgroup`,`bls12381_pairing_target`,
     `bls12381_math_pair Q`] group_homo_exp)) >>
  impl_tac >-
    metis_tac[bls12381_math_pair_h1_homo,
              bls12381_second_source_base_group,
              bls12381_pairing_target_group,AbelianGroup_def] >>
  metis_tac[]
QED

Theorem bls12381_math_pair_source_homos:
  (!P. P IN bls12381_g1_subgroup.carrier ==>
    GroupHomo (\Q. bls12381_math_pair Q P)
      bls12381_g2_subgroup bls12381_pairing_target) /\
  (!Q. Q IN bls12381_g2_subgroup.carrier ==>
    GroupHomo (bls12381_math_pair Q)
      bls12381_g1_subgroup bls12381_pairing_target)
Proof
  metis_tac[bls12381_math_pair_h2_homo,bls12381_math_pair_h1_homo]
QED
