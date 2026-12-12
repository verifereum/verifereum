(* Identify prime-order torsion in the full BN254 twist.
   bn254_g2_subgroup_index_coprime establishes coprimality of the subgroup
   order and full cofactor. bn254_g2_subgroup_identity then proves, for every
   full-curve member P, that [bn254_n]P = infinity is equivalent to membership
   in bn254_g2_subgroup; generator order alone is not the argument. *)

Theory bn254G2Subgroup
Ancestors
  bn254G2Correctness bn254TwistCardinality pairingTwistInstances
  pairingQuadraticFields cryptoSubgroup namedPrimes
  shortWeierstrassGroup field group arithmetic pred_set

Theorem bn254_g2_subgroup_index_coprime:
  coprime bn254_n bn254_g2_full_cofactor
Proof
  EVAL_TAC
QED

val bn254_g2_prime_torsion_subset = MATCH_MP
  (Q.SPECL
    [`bn254_g2_group`, `bn254_g2_subgroup`, `bn254_n`,
     `bn254_g2_full_cofactor`]
    (INST_TYPE [alpha |-> type_of ``bn254_g2_generator``]
      crypto_coprime_index_torsion_subset))
  (LIST_CONJ
    [bn254_g2_finite_group, bn254_g2_subgroup_is_subgroup,
     bn254_g2_subgroup_card, CONJUNCT1 bn254_g2_full_cofactor_relation,
     EQT_ELIM (EVAL ``0 < bn254_n``), bn254_g2_subgroup_index_coprime]);

Theorem bn254_g2_subgroup_identity:
  P IN bn254_g2_group.carrier ==>
  (bn254_g2_group.exp P bn254_n = ECInfinity <=>
   P IN bn254_g2_subgroup.carrier)
Proof
  strip_tac >>
  `bn254_g2_group.id = ECInfinity` by
    simp[bn254_g2_group_def, sw_group_id] >>
  `FiniteGroup bn254_g2_group` by
    metis_tac[bn254_g2_finite_group, FiniteAbelianGroup_def,
              AbelianGroup_def, FiniteGroup_def] >>
  eq_tac
  >- metis_tac[bn254_g2_prime_torsion_subset] >>
  strip_tac >>
  metis_tac[generated_Fermat, bn254_g2_subgroup_def,
            bn254_g2_subgroup_card, bn254_g2_generator_member,
            bn254_g2_group_def, sw_group_carrier]
QED
