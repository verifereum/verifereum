(* Concrete separation in both sources for the mathematical pairings.
   bls12381_math_pair_nondegenerate and bn254_math_pair_nondegenerate
   give a partner with nonidentity value for every nonidentity source point;
   BLS uses both prime subgroups, BN uses G2 and the full G1 group. *)

Theory cryptoPairingNondegeneracyInstances
Ancestors
  bls12381SourceGroups
  cryptoPairingNondegeneracy cryptoPairingBilinearity cryptoPairingWitness
  cryptoPairingGroups pairingTwistInstances pairingDegree12Fields
  bn254G1Instance bls12381G1Instance cofactorOneInstances
  namedPrimes shortWeierstrass shortWeierstrassGroup field ring group pred_set

Theorem pairing_model_target_ids[local]:
  bls12381_pairing_target.id = bls12381_fp12.prod.id /\
  bn254_pairing_target.id = bn254_fp12.prod.id
Proof
  simp[bls12381_pairing_target_def,bn254_pairing_target_def,
       pairing_target_def,roots_of_unity_def,excluding_def]
QED

Theorem bls_pairing_sources_finite[local]:
  FiniteGroup bls12381_g2_subgroup /\ FiniteGroup bls12381_g1_subgroup
Proof
  rw[FiniteGroup_def] >>
  metis_tac[bls12381_g2_subgroup_is_subgroup,
    bls12381_g1_subgroup_is_subgroup,Subgroup_def,
    bls12381_g2_finite_group,bls12381_g1_finite_group,
    FiniteAbelianGroup_def,AbelianGroup_def,SUBSET_FINITE]
QED

Theorem bn_pairing_sources_finite[local]:
  FiniteGroup bn254_g2_subgroup /\ FiniteGroup bn254_g1_group
Proof
  rw[FiniteGroup_def] >>
  metis_tac[bn254_g2_subgroup_is_subgroup,Subgroup_def,
    bn254_g2_finite_group,bn254_g1_finite_group,
    FiniteAbelianGroup_def,AbelianGroup_def,SUBSET_FINITE]
QED

Theorem bn_pairing_full_g1_card[local]:
  CARD bn254_g1_group.carrier = bn254_n
Proof
  simp[bn254_g1_group_def,sw_group_def,bn254_g1_card]
QED

Theorem bn_pairing_witness_members[local]:
  bn254_g2_generator IN bn254_g2_subgroup.carrier /\
  ECAffine (1:num) 2 IN bn254_g1_group.carrier
Proof
  conj_tac >-
    metis_tac[bn254_pairing_witness_generator,bn254_pairing_witness_subgroup] >>
  simp[bn254_g1_group_def,sw_group_def,
       GSYM bn254_g1_generator_def,bn254_g1_generator_member]
QED

Theorem bls12381_math_pair_nondegenerate:
  (!Q. Q IN bls12381_g2_subgroup.carrier /\
       Q <> bls12381_g2_subgroup.id ==>
       ?P. P IN bls12381_g1_subgroup.carrier /\
           bls12381_math_pair Q P <> bls12381_pairing_target.id) /\
  (!P. P IN bls12381_g1_subgroup.carrier /\
       P <> bls12381_g1_subgroup.id ==>
       ?Q. Q IN bls12381_g2_subgroup.carrier /\
           bls12381_math_pair Q P <> bls12381_pairing_target.id)
Proof
  strip_assume_tac (REWRITE_RULE [FiniteGroup_def] bls_pairing_sources_finite) >>
  `Group bls12381_pairing_target` by
    metis_tac[bls12381_pairing_target_group,FiniteGroup_def] >>
  mp_tac (Q.ISPECL
    [`bls12381_g2_subgroup`,`bls12381_g1_subgroup`,
     `bls12381_pairing_target`,`bls12381_math_pair`,
     `bls12381_g2_generator`,`bls12381_g1_generator`]
    (Q.GENL [`g2`,`g1`,`h`,`e`,`a`,`b`] pairing_prime_nondegenerate)) >>
  asm_simp_tac std_ss
    [bls12381_g2_subgroup_card,bls12381_g1_subgroup_card,
     bls12381_n_prime,bls12381_math_pair_bilinear,
     bls12381_pairing_witness_subgroups,pairing_model_target_ids,
     bls12381_math_pair_witness_nonidentity] >>
  metis_tac[]
QED

Theorem bn254_math_pair_nondegenerate:
  (!Q. Q IN bn254_g2_subgroup.carrier /\ Q <> bn254_g2_subgroup.id ==>
       ?P. P IN bn254_g1_group.carrier /\
           bn254_math_pair Q P <> bn254_pairing_target.id) /\
  (!P. P IN bn254_g1_group.carrier /\ P <> bn254_g1_group.id ==>
       ?Q. Q IN bn254_g2_subgroup.carrier /\
           bn254_math_pair Q P <> bn254_pairing_target.id)
Proof
  strip_assume_tac (REWRITE_RULE [FiniteGroup_def] bn_pairing_sources_finite) >>
  `Group bn254_pairing_target` by
    metis_tac[bn254_pairing_target_group,FiniteGroup_def] >>
  mp_tac (Q.ISPECL
    [`bn254_g2_subgroup`,`bn254_g1_group`,
     `bn254_pairing_target`,`bn254_math_pair`,
     `bn254_g2_generator`,`ECAffine (1:num) 2`]
    (Q.GENL [`g2`,`g1`,`h`,`e`,`a`,`b`] pairing_prime_nondegenerate)) >>
  asm_simp_tac std_ss
    [bn254_g2_subgroup_card,bn_pairing_full_g1_card,bn254_n_prime,
     bn254_math_pair_bilinear,bn_pairing_witness_members,
     pairing_model_target_ids,bn254_math_pair_witness_nonidentity] >>
  metis_tac[]
QED
