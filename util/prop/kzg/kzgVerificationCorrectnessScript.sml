(* Refinement of the executable KZG verifier to its public pairing equation.
   kzg_verify_math_equation specializes the represented/subgroup-point
   verifier theorem using the proved actual Miller-image refinement.
   kzg_bls_encoded_opening_decode and kzg_bls_decoded_opening connect
   compressed bytes and decoded points with the opening predicate. The
   predicate requires subgroup membership and the public equation; it does
   not assert an honestly committed polynomial, binding or cryptographic
   security. Infinity and cancellation remain within the group model. *)

Theory kzgVerificationCorrectness
Ancestors
  kzgSetupCorrectness bls12381G1Correctness bls12381G2Correctness
  bls12381G2GroupCorrectness
  bls12381PairingCorrectness
  bls12381CompressedCorrectness cryptoFinalExponentiation
  cryptoDegree12Multiplication cryptoDegree12Field cryptoPairingGroups
  cryptoPairingFunctions kzgScalarActions
  bls12381FieldCorrectness bls12381G1Instance pairingTwistInstances
  bls12381 shortWeierstrassGroup group monoid field ring

(* The verifier forms represented subgroup arguments and its actual Miller
   loops refine the independent mathematical pairing on every represented
   projective point, including infinity and cancellation. The final theorem
   discharges the primitive image premises using that closed refinement.
   The public opening predicate means the public equation, not possession
   of an honestly committed polynomial, binding, setup secrecy or an
   acceptance-to-evaluation security claim. *)

Theorem kzg_generator_g1_mul_rep:
  !y. bls12381_g1_rep (g1_mul g1_gen y)
    (bls12381_g1_group.exp bls12381_g1_generator y)
Proof
  gen_tac >> irule bls12381_g1_mul_exact_rep >>
  simp[bls12381_g1_generator_rep, bls12381_moduli,
       bls12381_g1_generator_annihilated]
QED

(* All natural scalars are covered, without assuming y<r or z<r.  The G1
   reduction is justified by the actual generator's annihilation theorem.
   Full group representation includes infinity and cancellation. *)
Theorem kzg_verifier_group_arguments:
  bls12381_g1_rep commitment commitment_point /\
  bls12381_g2_rep setup setup_point ==>
  bls12381_g1_rep
    (g1_add commitment (g1_neg (g1_mul g1_gen y)))
    (bls12381_g1_group.op commitment_point
      (bls12381_g1_group.inv
        (bls12381_g1_group.exp bls12381_g1_generator y))) /\
  bls12381_g2_rep (g2_neg g2_gen)
    (bls12381_g2_group.inv bls12381_g2_generator) /\
  bls12381_g2_rep
    (g2_add setup (g2_neg (g2_mul g2_gen z)))
    (bls12381_g2_group.op setup_point
      (bls12381_g2_group.inv
        (bls12381_g2_group.exp bls12381_g2_generator z)))
Proof
  strip_tac >> conj_tac
  >- (irule bls12381_g1_add_rep >> asm_rewrite_tac[] >>
      irule bls12381_g1_neg_rep >> REWRITE_TAC[kzg_generator_g1_mul_rep]) >>
  conj_tac
  >- metis_tac[bls12381_g2_neg_rep, bls12381_g2_generator_rep] >>
  metis_tac[bls12381_g2_add_rep, bls12381_g2_neg_rep,
            bls12381_g2_mul_rep, bls12381_g2_generator_rep]
QED

Theorem kzg_compressed_subgroup:
  bls_g1_compressed_relation bs p ==> p IN bls12381_g1_subgroup.carrier
Proof
  `Group bls12381_g1_subgroup`
    by metis_tac[bls12381_g1_subgroup_is_subgroup, Subgroup_def] >>
  `bls12381_g1_subgroup.id = ECInfinity`
    by metis_tac[subgroup_id, bls12381_g1_subgroup_is_subgroup,
                  bls12381_g1_group_def, sw_group_id] >>
  Cases_on `p` >> fs[bls_g1_compressed_relation_def] >>
  metis_tac[group_id_element]
QED

Theorem kzg_target_projections:
  bls12381_pairing_target.op = bls12381_fp12.prod.op /\
  bls12381_pairing_target.id = bls12381_fp12.prod.id
Proof
  simp[bls12381_pairing_target_def, pairing_target_def,
       roots_of_unity_def, group_excluding_property]
QED

(* A reusable field-power equivalence; the final composition below supplies
   these represented Miller values without any extra public premise. *)
Theorem kzg_verify_field_projection:
  fp12_rep bls12381_p
    (miller_loop (g2_neg g2_gen)
      (g1_add commitment (g1_neg (g1_mul g1_gen y)))) m1 /\
  fp12_rep bls12381_p
    (miller_loop
      (g2_add kzg_setup_g2 (g2_neg (g2_mul g2_gen z))) proof) m2 ==>
  (verify_kzg_proof commitment z y proof <=>
   bls12381_pairing_final (bls12381_fp12.prod.op m1 m2) =
   bls12381_fp12.prod.id)
Proof
  strip_tac >> REWRITE_TAC[verify_kzg_proof_def, LET_THM] >> BETA_TAC >>
  irule bls12381_final_exponentiation_is_one >>
  metis_tac[fp12_rep_bls12381_mul]
QED

(* Compositional helper for the two Miller images. The final fixed-model
   theorem supplies them from the universal represented-point refinement. *)
Theorem kzg_verify_from_miller_refinements:
  fp12_rep bls12381_p
    (miller_loop (g2_neg g2_gen)
      (g1_add commitment (g1_neg (g1_mul g1_gen y)))) m1 /\
  fp12_rep bls12381_p
    (miller_loop
      (g2_add kzg_setup_g2 (g2_neg (g2_mul g2_gen z))) proof) m2 /\
  bls12381_pairing_final m1 =
    math_pairing (bls12381_g2_group.inv bls12381_g2_generator)
      (bls12381_g1_group.op commitment_point
        (bls12381_g1_group.inv
          (bls12381_g1_group.exp bls12381_g1_generator y))) /\
  bls12381_pairing_final m2 =
    math_pairing
      (bls12381_g2_group.op setup_point
        (bls12381_g2_group.inv
          (bls12381_g2_group.exp bls12381_g2_generator z))) proof_point ==>
  (verify_kzg_proof commitment z y proof <=>
   bls12381_pairing_target.op
     (math_pairing (bls12381_g2_group.inv bls12381_g2_generator)
       (bls12381_g1_group.op commitment_point
         (bls12381_g1_group.inv
           (bls12381_g1_group.exp bls12381_g1_generator y))))
     (math_pairing
       (bls12381_g2_group.op setup_point
         (bls12381_g2_group.inv
           (bls12381_g2_group.exp bls12381_g2_generator z))) proof_point) =
   bls12381_pairing_target.id)
Proof
  strip_tac >>
  `m1 IN bls12381_fp12.carrier /\ m2 IN bls12381_fp12.carrier`
    by metis_tac[fp12_rep_bls12381_iff] >>
  drule_all kzg_verify_field_projection >>
  asm_simp_tac std_ss
    [bls12381_pairing_final_mult, kzg_target_projections]
QED

Theorem kzg_verify_public_equation_from_miller_refinements =
  REWRITE_RULE
    [GSYM kzg_public_equation_def, GSYM kzg_bls_public_equation_def]
    (Q.INST [`setup_point` |-> `kzg_setup_point`]
      kzg_verify_from_miller_refinements)

Theorem kzg_verifier_fixed_group_arguments:
  bls12381_g1_rep commitment commitment_point ==>
  bls12381_g1_rep
    (g1_add commitment (g1_neg (g1_mul g1_gen y)))
    (bls12381_g1_group.op commitment_point
      (bls12381_g1_group.inv
        (bls12381_g1_group.exp bls12381_g1_generator y))) /\
  bls12381_g2_rep (g2_neg g2_gen)
    (bls12381_g2_group.inv bls12381_g2_generator) /\
  bls12381_g2_rep
    (g2_add kzg_setup_g2 (g2_neg (g2_mul g2_gen z)))
    (bls12381_g2_group.op kzg_setup_point
      (bls12381_g2_group.inv
        (bls12381_g2_group.exp bls12381_g2_generator z)))
Proof
  metis_tac[kzg_verifier_group_arguments, kzg_setup_rep]
QED

(* A public opening means subgroup/scalar admissibility plus the selected
   public equation.  It intentionally does not existentially assert an
   honestly committed polynomial or a relationship with a secret tau. *)
Definition kzg_bls_opening_def:
  kzg_bls_opening math_pairing commitment_point z y proof_point <=>
  commitment_point IN bls12381_g1_subgroup.carrier /\
  proof_point IN bls12381_g1_subgroup.carrier /\
  z < bls12381_n /\ y < bls12381_n /\
  kzg_bls_public_equation bls12381_pairing_target math_pairing
    commitment_point z y proof_point
End

Definition kzg_bls_encoded_opening_def:
  kzg_bls_encoded_opening math_pairing commitment_bytes z y proof_bytes <=>
  ?commitment_point proof_point.
    bls_g1_compressed_relation commitment_bytes commitment_point /\
    bls_g1_compressed_relation proof_bytes proof_point /\
    kzg_bls_opening math_pairing commitment_point z y proof_point
End

Theorem kzg_bls_encoded_opening_decode:
  kzg_bls_encoded_opening math_pairing commitment_bytes z y proof_bytes <=>
  ?commitment proof commitment_point proof_point.
    g1_decompress commitment_bytes = SOME commitment /\
    bls12381_g1_rep commitment commitment_point /\
    g1_decompress proof_bytes = SOME proof /\
    bls12381_g1_rep proof proof_point /\
    kzg_bls_opening math_pairing commitment_point z y proof_point
Proof
  REWRITE_TAC[kzg_bls_encoded_opening_def] >>
  metis_tac[bls_g1_decompress_correct]
QED

Theorem kzg_bls_decoded_opening:
  g1_decompress commitment_bytes = SOME commitment /\
  bls12381_g1_rep commitment commitment_point /\
  g1_decompress proof_bytes = SOME proof /\
  bls12381_g1_rep proof proof_point ==>
  (kzg_bls_encoded_opening math_pairing commitment_bytes z y proof_bytes <=>
   kzg_bls_opening math_pairing commitment_point z y proof_point)
Proof
  strip_tac >>
  `bls_g1_compressed_relation commitment_bytes commitment_point /\
   bls_g1_compressed_relation proof_bytes proof_point`
    by metis_tac[bls_g1_decompress_correct] >>
  REWRITE_TAC[kzg_bls_encoded_opening_def] >>
  metis_tac[bls_compressed_relation_unique]
QED

(* Unlike the byte-API bridge, this quantifies over every represented raw
   point. The verifier's additions and scalar multiplications need not return
   the canonical representatives chosen by the compressed decoder. *)
Definition kzg_bls_miller_image_refinement_def:
  kzg_bls_miller_image_refinement <=>
  !q p Q P.
    bls12381_g2_rep q Q /\ bls12381_g1_rep p P /\
    Q IN bls12381_g2_subgroup.carrier /\
    P IN bls12381_g1_subgroup.carrier ==>
    ?f. fp12_rep bls12381_p (bls12381$miller_loop q p) f /\
        bls12381_pairing_final f = bls12381_math_pair Q P
End

Theorem kzg_verifier_subgroup_arguments:
  commitment_point IN bls12381_g1_subgroup.carrier ==>
  bls12381_g1_group.op commitment_point
    (bls12381_g1_group.inv
      (bls12381_g1_group.exp bls12381_g1_generator y)) IN
    bls12381_g1_subgroup.carrier /\
  bls12381_g2_group.inv bls12381_g2_generator IN
    bls12381_g2_subgroup.carrier /\
  bls12381_g2_group.op kzg_setup_point
    (bls12381_g2_group.inv
      (bls12381_g2_group.exp bls12381_g2_generator z)) IN
    bls12381_g2_subgroup.carrier
Proof
  strip_tac >>
  `bls12381_g1_subgroup.op = bls12381_g1_group.op /\
   bls12381_g2_subgroup.op = bls12381_g2_group.op`
    by metis_tac[bls12381_g1_subgroup_is_subgroup,
                 bls12381_g2_subgroup_is_subgroup, Subgroup_def] >>
  `bls12381_g1_group.exp bls12381_g1_generator y IN
     bls12381_g1_subgroup.carrier /\
   bls12381_g2_group.exp bls12381_g2_generator z IN
     bls12381_g2_subgroup.carrier`
    by metis_tac[subgroup_exp, group_exp_element, kzg_bls_source_groups,
                 kzg_bls_generators_member,
                 bls12381_g1_subgroup_is_subgroup,
                 bls12381_g2_subgroup_is_subgroup] >>
  metis_tac[subgroup_inv, group_inv_element, group_op_element,
            kzg_bls_source_groups, kzg_bls_generators_member,
            kzg_setup_subgroup_member, bls12381_g1_subgroup_is_subgroup,
            bls12381_g2_subgroup_is_subgroup]
QED

(* All group arguments, including cancellation/infinity, have just been
   proved represented and subgroup-valued. This compositional helper is
   specialized below using the closed actual Miller image theorem. *)
Theorem kzg_verify_math_equation_from_miller_image:
  kzg_bls_miller_image_refinement /\
  bls12381_g1_rep commitment commitment_point /\
  bls12381_g1_rep proof proof_point /\
  commitment_point IN bls12381_g1_subgroup.carrier /\
  proof_point IN bls12381_g1_subgroup.carrier ==>
  (verify_kzg_proof commitment z y proof <=>
   kzg_bls_public_equation bls12381_pairing_target bls12381_math_pair
     commitment_point z y proof_point)
Proof
  strip_tac >>
  qpat_assum `bls12381_g1_rep commitment commitment_point`
    (strip_assume_tac o MATCH_MP kzg_verifier_fixed_group_arguments) >>
  qpat_assum `commitment_point IN bls12381_g1_subgroup.carrier`
    (strip_assume_tac o MATCH_MP kzg_verifier_subgroup_arguments) >>
  `?m1. fp12_rep bls12381_p
      (miller_loop (g2_neg g2_gen)
        (g1_add commitment (g1_neg (g1_mul g1_gen y)))) m1 /\
    bls12381_pairing_final m1 =
      bls12381_math_pair (bls12381_g2_group.inv bls12381_g2_generator)
        (bls12381_g1_group.op commitment_point
          (bls12381_g1_group.inv
            (bls12381_g1_group.exp bls12381_g1_generator y)))`
    by metis_tac[kzg_bls_miller_image_refinement_def] >>
  `?m2. fp12_rep bls12381_p
      (miller_loop
        (g2_add kzg_setup_g2 (g2_neg (g2_mul g2_gen z))) proof) m2 /\
    bls12381_pairing_final m2 =
      bls12381_math_pair
        (bls12381_g2_group.op kzg_setup_point
          (bls12381_g2_group.inv
            (bls12381_g2_group.exp bls12381_g2_generator z))) proof_point`
    by metis_tac[kzg_bls_miller_image_refinement_def] >>
  metis_tac[kzg_verify_public_equation_from_miller_refinements]
QED

Definition kzg_bls_math_opening_def:
  kzg_bls_math_opening = kzg_bls_opening bls12381_math_pair
End

Definition kzg_bls_math_encoded_opening_def:
  kzg_bls_math_encoded_opening =
    kzg_bls_encoded_opening bls12381_math_pair
End

Theorem kzg_bls_miller_image_refinement_proved:
  kzg_bls_miller_image_refinement
Proof
  REWRITE_TAC[kzg_bls_miller_image_refinement_def] >>
  metis_tac[bls12381_pairing_miller_loop_image]
QED

Theorem kzg_verify_math_equation =
  REWRITE_RULE [kzg_bls_miller_image_refinement_proved]
    kzg_verify_math_equation_from_miller_image;
