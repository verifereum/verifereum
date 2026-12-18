(* Certified nonidentity values for the actual executable and mathematical
   pairings at named generators. bn254_math_pair_witness_nonidentity and
   bls12381_math_pair_witness_nonidentity supply concrete witnesses; these
   alone do not assert bilinearity or separation of every nonzero point. *)

Theory cryptoPairingWitness
Ancestors
  bn254 bls12381 bn254G2Correctness
  bls12381G1Correctness bls12381G2Correctness
  pairingTwistInstances cryptoQuadraticField namedPrimes
  bn254PairingCorrectness group
  bls12381PairingApiCorrectness bls12381G1ApiCorrectness bls12381G2ApiCorrectness
  bls12381G1Instance cryptoFinalExponentiation polynomial polyWeak fieldInstances
Libs
  cv_transLib

(* These finite computation certificates supply nonidentity witnesses only.
   Universal nondegeneracy additionally needs the independent pairing bridge
   and the whole-group bilinearity laws. The BN coordinates are the pinned
   upstream pairingTwistInstances generator, in ascending real/imaginary order. *)
Definition bn254_pairing_witness_g2_def:
  bn254_pairing_witness_g2 =
    ((10857046999023057135944570762232829481370756359578518086990519993285655852781n,
      11559732032986387107991004021392285783925812861821192530917403151452391805634n),
     (8495653923123431417604973247489272438418190587263600148770280649306958101930n,
      4082367875863433681332203403145435568316851327593401208105741076214120093531n))
End

Theorem bn254_pairing_witness_generator:
  bn254_g2_wire_point bn254_pairing_witness_g2 = bn254_g2_generator
Proof
  simp[bn254_pairing_witness_g2_def,bn254_g2_wire_point_def,
       bn254Theory.f2zero_def,bn254_g2_generator_def,
       fp2_of_pair_cases,bn254_p_def]
QED

Theorem bls12381_raw_generators_final_nonidentity:
  bls12381$final_exponentiation
    (bls12381$miller_loop bls12381$g2_gen bls12381$g1_gen) <>
  bls12381$poly12_one
Proof
  CONV_TAC cv_eval
QED

fun witness_condition_conv tm =
  if boolSyntax.is_cond tm then
    (RATOR_CONV (RATOR_CONV (RAND_CONV cv_eval)) THENC COND_CONV) tm
  else raise UNCHANGED;

val witness_let_conv = REWR_CONV LET_THM THENC BETA_CONV;
val witness_loop_conv = REWR_CONV bn254Theory.miller_loop_def THENC
  witness_condition_conv THENC witness_let_conv THENC witness_let_conv;

val witness_iteration_conv =
  REWR_CONV bn254Theory.poly12_miller_iter_def THENC
  SIMP_CONV bool_ss [LET_THM, pairTheory.ELIM_UNCURRY] THENC
  DEPTH_CONV witness_condition_conv THENC
  REWRITE_CONV [pairTheory.FST, pairTheory.SND] THENC
  funpow 6 (fn conv => RATOR_CONV conv THENC RAND_CONV cv_eval) ALL_CONV;

val witness_miller_prefix_tac =
  CONV_TAC (RAND_CONV (LAND_CONV (RAND_CONV (RAND_CONV
    (witness_iteration_conv THENC witness_iteration_conv)))));

Theorem bn254_raw_generators_final_nonidentity:
  bn254$final_exponentiation
    (bn254$miller_loop (FST bn254_pairing_witness_g2)
       (SND bn254_pairing_witness_g2) (1,2)) <> bn254$poly12_one
Proof
  simp[bn254_pairing_witness_g2_def] >>
  CONV_TAC (ONCE_DEPTH_CONV witness_loop_conv) >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  witness_miller_prefix_tac >>
  CONV_TAC (RAND_CONV (LAND_CONV (RAND_CONV cv_eval))) >>
  CONV_TAC cv_eval
QED

Theorem bn254_pairing_witness_valid:
  bn254$validAffine (1,2) /\
  bn254$validAffineF2 bn254_pairing_witness_g2
Proof
  simp[bn254_pairing_witness_g2_def] >> CONV_TAC cv_eval
QED

Theorem bn254_pairing_witness_subgroup:
  bn254_g2_wire_point bn254_pairing_witness_g2 IN
    bn254_g2_subgroup.carrier
Proof
  `Group bn254_g2_group` by
    metis_tac[bn254_g2_subgroup_is_subgroup,subgroup_groups] >>
  `bn254_g2_generator IN bn254_g2_group.carrier` by
    simp[bn254_g2_group_def,bn254_g2_generator_member] >>
  rw[bn254_pairing_witness_generator,bn254_g2_subgroup_def] >>
  metis_tac[generated_gen_element]
QED

Theorem bn254_math_pair_witness_nonidentity:
  bn254_math_pair bn254_g2_generator (ECAffine 1 2) <>
    bn254_fp12.prod.id
Proof
  `bn254_g2_generator IN bn254_g2_subgroup.carrier` by
    metis_tac[bn254_pairing_witness_generator,bn254_pairing_witness_subgroup] >>
  mp_tac (Q.INST
    [`px`|->`1`,`py`|->`2`,
     `qx`|->`FST bn254_pairing_witness_g2`,
     `qy`|->`SND bn254_pairing_witness_g2`] bn254_pairing_is_one) >>
  simp[pairTheory.PAIR,bn254_pairing_witness_valid,bn254_pairing_witness_subgroup,
       bn254_pairing_witness_generator,
       bn254CorrectnessTheory.bn254_wire_point_def,bn254Theory.pairing_def,
       bn254_raw_generators_final_nonidentity]
QED

Theorem bls12381_pairing_witness_canonical:
  bls12381_g1_canonical bls12381_g1_generator = bls12381$g1_gen /\
  bls12381_g2_canonical bls12381_g2_generator = bls12381$g2_gen
Proof
  simp[bls12381_g1_canonical_def,bls12381_g2_canonical_def,
       bls12381_g1_generator_def,bls12381_g2_generator_def,
       bls12381Theory.g1_gen_def,bls12381Theory.g2_gen_def,bls12381Theory.f2one_def,
       poly_coeff_def,poly_deg_def,GF_eval]
QED

Theorem bls12381_pairing_witness_subgroups:
  bls12381_g1_generator IN bls12381_g1_subgroup.carrier /\
  bls12381_g2_generator IN bls12381_g2_subgroup.carrier
Proof
  `Group bls12381_g1_group /\ Group bls12381_g2_group` by
    metis_tac[bls12381_g1_subgroup_is_subgroup,
              bls12381_g2_subgroup_is_subgroup,subgroup_groups] >>
  `bls12381_g1_generator IN bls12381_g1_group.carrier /\
   bls12381_g2_generator IN bls12381_g2_group.carrier` by
    simp[bls12381_g1_group_def,bls12381_g2_group_def,
         bls12381_g1_generator_member,bls12381_g2_generator_member] >>
  rw[bls12381_g1_subgroup_def,bls12381_g2_subgroup_def] >>
  metis_tac[generated_gen_element]
QED

Theorem bls12381_pairing_witness_from_miller_refinement:
  bls12381_pairing_miller_refinement math_pair ==>
  math_pair bls12381_g2_generator bls12381_g1_generator <>
    bls12381_fp12.prod.id
Proof
  strip_tac >>
  `?f. fp12_rep bls12381_p
      (bls12381$miller_loop bls12381$g2_gen bls12381$g1_gen) f /\
      bls12381_pairing_final f =
        math_pair bls12381_g2_generator bls12381_g1_generator` by
    (fs[bls12381_pairing_miller_refinement_def] >>
     metis_tac[bls12381_pairing_witness_canonical,
               bls12381_pairing_witness_subgroups]) >>
  `(bls12381$final_exponentiation
      (bls12381$miller_loop bls12381$g2_gen bls12381$g1_gen) =
     bls12381$poly12_one) <=>
   (math_pair bls12381_g2_generator bls12381_g1_generator =
     bls12381_fp12.prod.id)` by
    metis_tac[bls12381_final_exponentiation_is_one] >>
  metis_tac[bls12381_raw_generators_final_nonidentity]
QED

Theorem bls12381_math_pair_witness_nonidentity:
  bls12381_math_pair bls12381_g2_generator bls12381_g1_generator <>
    bls12381_fp12.prod.id
Proof
  metis_tac[bls12381_pairing_witness_from_miller_refinement,
            bls12381_pairing_miller_refinement_correct]
QED
