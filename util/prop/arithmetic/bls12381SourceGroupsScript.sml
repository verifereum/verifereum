Theory bls12381SourceGroups
Ancestors
  bls12381G1Instance pairingTwistInstances shortWeierstrassGroup group

Theorem bls12381_g1_group_is_group:
  Group bls12381_g1_group
Proof
  metis_tac[bls12381_g1_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem bls12381_g2_group_is_group:
  Group bls12381_g2_group
Proof
  metis_tac[bls12381_g2_finite_group, FiniteAbelianGroup_def, AbelianGroup_def]
QED

Theorem bls12381_second_source_base_group:
  Group bls12381_g1_subgroup
Proof
  metis_tac[bls12381_g1_subgroup_is_subgroup,subgroup_property]
QED

Theorem bls12381_pairing_g2_subgroup_group:
  Group bls12381_g2_subgroup
Proof
  metis_tac[bls12381_g2_subgroup_is_subgroup, subgroup_property]
QED

Theorem bls12381_ambient_generators_member:
  bls12381_g1_generator IN bls12381_g1_group.carrier /\
  bls12381_g2_generator IN bls12381_g2_group.carrier
Proof
  simp[bls12381_g1_group_def, bls12381_g2_group_def, sw_group_carrier,
       bls12381_g1_generator_member, bls12381_g2_generator_member]
QED

Theorem bls12381_pairing_witness_subgroups:
  bls12381_g1_generator IN bls12381_g1_subgroup.carrier /\
  bls12381_g2_generator IN bls12381_g2_subgroup.carrier
Proof
  REWRITE_TAC[bls12381_g1_subgroup_def, bls12381_g2_subgroup_def] >>
  metis_tac[generated_gen_element, bls12381_g1_group_is_group, bls12381_g2_group_is_group,
            bls12381_ambient_generators_member]
QED
