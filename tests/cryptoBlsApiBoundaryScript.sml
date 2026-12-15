(* Concrete EIP-2537 G1/G2 API and gas regressions, not universal proofs.
   bls_api_g1_full_curve_add_no_subgroup_guard and its G2 counterpart
   accept full-curve torsion fixtures in addition, whereas
   bls_api_g1_nonsubgroup_zero_scalar_rejects and its G2 counterpart reject
   them in MSM even at scalar zero. bls_api_g1_scalar_above_order_accepts
   and its G2 counterpart accept n+1 on generators.
   bls_api_g2msm_rounding_and_gas_boundaries checks the 62302 threshold
   and paid malformed-input rejection; cancellation and wire edges follow. *)

Theory cryptoBlsApiBoundary
Ancestors
  bls12381 bls12381G1ApiCorrectness bls12381G1Correctness
  bls12381G2Correctness bls12381G2GroupCorrectness cryptoQuadraticField
  bls12381FieldCorrectness namedPrimes namedPrimeFields pairingQuadraticFields
  pairingTwistInstances shortWeierstrass shortWeierstrassGroup field
  cryptoPrecompileBoundary vfmExecution vfmContext vfmBuffer vfmTypes
  arithmetic words byte list rich_list
Libs
  wordsLib cv_transLib pairingCurveCertificateLib

(* EIP-2537 wire components. Neither inputs nor expected outputs call the
   implementation's point encoders. Generator coordinates are the published
   EIP-2537 literals; the full-twist fixture is the independent upstream
   bls12381TwistCardinalityCertificates large-point literal. *)
Definition bls_api_boundary_fp_def:
  bls_api_boundary_fp n = PAD_LEFT (0w:word8) 64 (num_to_be_bytes n)
End

Definition bls_api_boundary_scalar_def:
  bls_api_boundary_scalar n = PAD_LEFT (0w:word8) 32 (num_to_be_bytes n)
End

Definition bls_api_boundary_g1_def:
  bls_api_boundary_g1 (x,y) =
    bls_api_boundary_fp x ++ bls_api_boundary_fp y
End

Definition bls_api_boundary_g2_def:
  bls_api_boundary_g2 ((x0,x1),(y0,y1)) =
    bls_api_boundary_fp x0 ++ bls_api_boundary_fp x1 ++
    bls_api_boundary_fp y0 ++ bls_api_boundary_fp y1
End

Definition bls_api_boundary_g1_generator_def:
  bls_api_boundary_g1_generator =
    (3685416753713387016781088315183077757961620795782546409894578378688607592378376318836054947676345821548104185464507n,
     1339506544944476473020471379941921221584933875938349620426543736416511423956333506472724655353366534992391756441569n)
End

Definition bls_api_boundary_g2_generator_def:
  bls_api_boundary_g2_generator =
    ((352701069587466618187139116011060144890029952792775240219908644239793785735715026873347600343865175952761926303160n,
      3059144344244213709971259814753781636986470325476647558659373206291635324768958432433509563104347017837885763365758n),
     (1985150602287291935568054521177171638300868978215655730859378665066344726373823718423869104263333984641494340347905n,
      927553665492332455747201965776037880757740193453592970025027978793976877002675564980949289727957565575433344219582n))
End

Definition bls_api_boundary_g2_outside_x_def:
  bls_api_boundary_g2_outside_x =
    (3969264096345269692399260831745939410953236272103079138813879945504403168173217859890302962785334991213756532919067n,
     2526376528915160304622687113565443165292028877965648425379749597565070901837300017327021393176384700751789052913195n)
End

Definition bls_api_boundary_g2_outside_y_def:
  bls_api_boundary_g2_outside_y =
    (3893169903476087090171938873954532638650318663722427930480736565013676668190723894657748185034432214004175922008027n,
     2681765413216606954115250685496429789652924474312280786094288272994836786115165885502975888324305895405674309963874n)
End

Definition bls_api_boundary_g2_outside_point_def:
  bls_api_boundary_g2_outside_point = ECAffine
    (fp2_of_pair bls12381_p bls_api_boundary_g2_outside_x)
    (fp2_of_pair bls12381_p bls_api_boundary_g2_outside_y)
End

val bls_api_boundary_wire_defs =
  [bls_api_boundary_fp_def, bls_api_boundary_scalar_def,
   bls_api_boundary_g1_def, bls_api_boundary_g2_def,
   bls_api_boundary_g1_generator_def, bls_api_boundary_g2_generator_def,
   bls_api_boundary_g2_outside_x_def, bls_api_boundary_g2_outside_y_def,
   bls12381_p_def, bls12381_n_def];

Theorem bls_api_g1_small_torsion_checks:
  g1_on_curve 0 2 /\ ~g1_in_subgroup (0,2,1)
Proof
  CONV_TAC cv_eval
QED

Theorem bls_api_g1_small_torsion_not_named_subgroup:
  ~(ECAffine 0 2 IN bls12381_g1_subgroup.carrier)
Proof
  `ECAffine 0 2 IN bls12381_g1_group.carrier` by
   (mp_tac (Q.INST [`x` |-> `0`, `y` |-> `2`]
      bls12381_g1_on_curve_correct) >>
    simp[bls12381_base_carrier, bls12381_moduli,
         bls12381_p_def, bls_api_g1_small_torsion_checks]) >>
  `bls12381_g1_rep (0,2,1) (ECAffine 0 2)` by
   (mp_tac (Q.INST [`P` |-> `ECAffine 0 2`]
      bls12381_g1_canonical_rep) >>
    simp[bls12381_g1_canonical_def]) >>
  metis_tac[bls12381_g1_in_subgroup_correct,
            bls_api_g1_small_torsion_checks]
QED

Theorem bls_api_g1_full_curve_add_no_subgroup_guard:
  bls_g1add
    (bls_api_boundary_g1 (0,2) ++ REPLICATE 128 0w) =
  SOME (bls_api_boundary_g1 (0,2))
Proof
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g1_nonsubgroup_zero_scalar_rejects:
  bls_g1msm (bls_api_boundary_g1 (0,2) ++
             bls_api_boundary_scalar 0) = NONE
Proof
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g1_scalar_above_order_accepts:
  bls_g1msm
    (bls_api_boundary_g1 bls_api_boundary_g1_generator ++
     bls_api_boundary_scalar (bls12381_n + 1)) =
  SOME (bls_api_boundary_g1 bls_api_boundary_g1_generator)
Proof
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g1_valid_zero_and_infinity:
  bls_g1msm
    (bls_api_boundary_g1 bls_api_boundary_g1_generator ++
     bls_api_boundary_scalar 0) = SOME (REPLICATE 128 0w) /\
  bls_g1msm (REPLICATE 128 0w ++
             bls_api_boundary_scalar (bls12381_n + 1)) =
    SOME (REPLICATE 128 0w) /\
  bls_g1add (REPLICATE 256 0w) = SOME (REPLICATE 128 0w)
Proof
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g1_add_cancellation:
  !x y. (x,y) = bls_api_boundary_g1_generator ==>
  bls_g1add (bls_api_boundary_g1 (x,y) ++
             bls_api_boundary_g1 (x,bls12381_p-y)) =
    SOME (REPLICATE 128 0w)
Proof
  rpt gen_tac >> strip_tac >> gvs[bls_api_boundary_g1_generator_def] >>
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g1_msm_cancellation:
  !x y. (x,y) = bls_api_boundary_g1_generator ==>
  bls_g1msm (bls_api_boundary_g1 (x,y) ++ bls_api_boundary_scalar 1 ++
             bls_api_boundary_g1 (x,bls12381_p-y) ++
             bls_api_boundary_scalar 1) = SOME (REPLICATE 128 0w)
Proof
  rpt gen_tac >> strip_tac >> gvs[bls_api_boundary_g1_generator_def] >>
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g1_bad_input_boundaries:
  bls_g1msm [] = NONE /\
  bls_g1msm (REPLICATE 159 0w) = NONE /\
  bls_g1msm (REPLICATE 161 0w) = NONE /\
  bls_g1add (REPLICATE 255 0w) = NONE /\
  bls_g1add (REPLICATE 257 0w) = NONE /\
  bls_g1add (bls_api_boundary_g1 (bls12381_p,0) ++
             REPLICATE 128 0w) = NONE
Proof
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g2_full_fixture_checks:
  g2_on_curve bls_api_boundary_g2_outside_x
              bls_api_boundary_g2_outside_y /\
  ~g2_in_subgroup
    (bls_api_boundary_g2_outside_x,bls_api_boundary_g2_outside_y,(1,0))
Proof
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_boundary_fp2_field[local]:
  Field bls12381_fp2
Proof
  metis_tac[bls12381_fp2_finite_field, FiniteField_def]
QED

Theorem bls_api_g2_full_fixture_member:
  bls_api_boundary_g2_outside_point IN bls12381_g2_group.carrier
Proof
  let
    val defs = [bls_api_boundary_g2_outside_point_def,
      bls_api_boundary_g2_outside_x_def, bls_api_boundary_g2_outside_y_def,
      fp2_of_pair_cases, bls12381_fp2_def, bls12381_fp2_poly_def,
      bls12381_p_def, bls12381_g2_a_def, bls12381_g2_b_def,
      bls12381_g2_group_def, sw_group_carrier, sw_points_member,
      sw_on_curve_def, sw_curve_rhs_def];
    val prime = REWRITE_RULE defs bls12381_p_prime;
    val field = REWRITE_RULE defs bls_api_boundary_fp2_field;
  in
    CONV_TAC (REWRITE_CONV defs THENC
      pairingCurveCertificateLib.FIELD_CONV prime field)
  end
QED

Theorem bls_api_g2_full_fixture_rep:
  bls12381_g2_rep
    (bls_api_boundary_g2_outside_x,bls_api_boundary_g2_outside_y,(1,0))
    bls_api_boundary_g2_outside_point
Proof
  `fp2_rep bls12381_p bls_api_boundary_g2_outside_x
      (fp2_of_pair bls12381_p bls_api_boundary_g2_outside_x) /\
   fp2_rep bls12381_p bls_api_boundary_g2_outside_y
      (fp2_of_pair bls12381_p bls_api_boundary_g2_outside_y)` by
    simp[fp2_rep_def, bls_api_boundary_g2_outside_x_def,
         bls_api_boundary_g2_outside_y_def, bls12381_p_def] >>
  mp_tac bls_api_g2_full_fixture_member >>
  simp[bls_api_boundary_g2_outside_point_def] >> strip_tac >>
  metis_tac[bls12381_g2_affine_rep, f2one_def]
QED

Theorem bls_api_g2_full_fixture_not_named_subgroup:
  ~(bls_api_boundary_g2_outside_point IN bls12381_g2_subgroup.carrier)
Proof
  metis_tac[bls_api_g2_full_fixture_rep, bls_api_g2_full_fixture_checks,
            bls12381_g2_in_subgroup_complete]
QED

Theorem bls_api_g2_full_curve_add_no_subgroup_guard:
  bls_g2add
    (bls_api_boundary_g2
       (bls_api_boundary_g2_outside_x,bls_api_boundary_g2_outside_y) ++
     REPLICATE 256 0w) =
  SOME (bls_api_boundary_g2
    (bls_api_boundary_g2_outside_x,bls_api_boundary_g2_outside_y))
Proof
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g2_nonsubgroup_zero_scalar_rejects:
  bls_g2msm
    (bls_api_boundary_g2
       (bls_api_boundary_g2_outside_x,bls_api_boundary_g2_outside_y) ++
     bls_api_boundary_scalar 0) = NONE
Proof
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g2_scalar_above_order_accepts:
  bls_g2msm
    (bls_api_boundary_g2 bls_api_boundary_g2_generator ++
     bls_api_boundary_scalar (bls12381_n + 1)) =
  SOME (bls_api_boundary_g2 bls_api_boundary_g2_generator)
Proof
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g2_valid_zero_and_infinity:
  bls_g2msm
    (bls_api_boundary_g2 bls_api_boundary_g2_generator ++
     bls_api_boundary_scalar 0) = SOME (REPLICATE 256 0w) /\
  bls_g2msm (REPLICATE 256 0w ++ bls_api_boundary_scalar 1) =
    SOME (REPLICATE 256 0w) /\
  bls_g2add (REPLICATE 512 0w) = SOME (REPLICATE 256 0w)
Proof
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g2_add_cancellation:
  !x y0 y1. (x,(y0,y1)) = bls_api_boundary_g2_generator ==>
  bls_g2add
    (bls_api_boundary_g2 (x,(y0,y1)) ++
     bls_api_boundary_g2 (x,(bls12381_p-y0,bls12381_p-y1))) =
  SOME (REPLICATE 256 0w)
Proof
  rpt gen_tac >> strip_tac >> gvs[bls_api_boundary_g2_generator_def] >>
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g2_msm_cancellation:
  !x y0 y1. (x,(y0,y1)) = bls_api_boundary_g2_generator ==>
  bls_g2msm
    (bls_api_boundary_g2 (x,(y0,y1)) ++ bls_api_boundary_scalar 1 ++
     bls_api_boundary_g2 (x,(bls12381_p-y0,bls12381_p-y1)) ++
     bls_api_boundary_scalar 1) = SOME (REPLICATE 256 0w)
Proof
  rpt gen_tac >> strip_tac >> gvs[bls_api_boundary_g2_generator_def] >>
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

Theorem bls_api_g2_bad_input_boundaries:
  bls_g2msm [] = NONE /\
  bls_g2msm (REPLICATE 287 0w) = NONE /\
  bls_g2msm (REPLICATE 289 0w) = NONE /\
  bls_g2add (REPLICATE 511 0w) = NONE /\
  bls_g2add (REPLICATE 513 0w) = NONE /\
  bls_g2add (bls_api_boundary_g2 ((bls12381_p,0),(0,0)) ++
             REPLICATE 256 0w) = NONE
Proof
  simp bls_api_boundary_wire_defs >> CONV_TAC cv_eval
QED

val bls_api_boundary_state_defs =
  [crypto_precompile_observe_def, get_call_data_def, consume_gas_def,
   bind_def, ignore_bind_def, get_current_context_def, return_def,
   assert_def, fail_def, set_current_context_def, set_return_data_def,
   finish_def];

Theorem bls_api_g1add_gas_boundaries:
  crypto_precompile_observe precompile_bls_g1add 374
    (REPLICATE 256 0w) = (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_bls_g1add 375
    (REPLICATE 256 0w) = (INR NONE,375,REPLICATE 128 0w) /\
  crypto_precompile_observe precompile_bls_g1add 374 [] =
    (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_bls_g1add 375 [] =
    (INR (SOME OutOfGas),375,[])
Proof
  simp (precompile_bls_g1add_def ::
        bls_api_g1_valid_zero_and_infinity :: bls_g1add_def ::
        bls_api_boundary_state_defs) >> EVAL_TAC
QED

Theorem bls_api_g2add_gas_boundaries:
  crypto_precompile_observe precompile_bls_g2add 599
    (REPLICATE 512 0w) = (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_bls_g2add 600
    (REPLICATE 512 0w) = (INR NONE,600,REPLICATE 256 0w) /\
  crypto_precompile_observe precompile_bls_g2add 599 [] =
    (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_bls_g2add 600 [] =
    (INR (SOME OutOfGas),600,[])
Proof
  simp (precompile_bls_g2add_def ::
        bls_api_g2_valid_zero_and_infinity :: bls_g2add_def ::
        bls_api_boundary_state_defs) >> EVAL_TAC
QED

Theorem bls_api_g1msm_gas_boundaries:
  crypto_precompile_observe precompile_bls_g1msm 11999
    (REPLICATE 160 0w) = (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_bls_g1msm 12000
    (REPLICATE 160 0w) = (INR NONE,12000,REPLICATE 128 0w)
Proof
  simp ([precompile_bls_g1msm_def,
         cv_eval ``bls_g1msm (REPLICATE 160 (0w:byte))``] @
        bls_api_boundary_state_defs) >> EVAL_TAC
QED

Theorem bls_api_g2msm_rounding_and_gas_boundaries:
  crypto_precompile_observe precompile_bls_g2msm 62301
    (REPLICATE 864 0w) = (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_bls_g2msm 62302
    (REPLICATE 864 0w) = (INR NONE,62302,REPLICATE 256 0w) /\
  crypto_precompile_observe precompile_bls_g2msm 62302
    (REPLICATE 863 0w) = (INR (SOME OutOfGas),45000,[])
Proof
  simp ([precompile_bls_g2msm_def,
         cv_eval ``bls_g2msm (REPLICATE 864 (0w:byte))``,
         cv_eval ``bls_g2msm (REPLICATE 863 (0w:byte))``] @
        bls_api_boundary_state_defs) >> EVAL_TAC
QED
