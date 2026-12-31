(* Concrete BLS/BN254 pairing wire, Boolean-output and gas regressions.
   bls_pairing_published_false and bls_pairing_published_cancel check fixed
   vectors; bls_pairing_false_is_normal_success distinguishes encoded false
   from failure. bls_pairing_paid_invalid_input checks charged rejection,
   including empty input. bn_pairing_empty_and_infinity_gas contrasts
   EIP-197's accepted empty product; bn_pairing_malformed_floor_charge checks
   truncated/overlong chunks charge by floor pair count before rejection.
   These executable examples are not general pairing algebra theorems. *)

Theory cryptoPairingBoundary
Ancestors
  bls12381 bn254 cryptoPrecompileBoundary vfmBn254PairingCorrectness
  vfmExecution vfmContext vfmBuffer vfmTypes
  namedPrimes arithmetic words byte list
Libs
  wordsLib cv_transLib

val _ = augment_srw_ss [wordsLib.SIZES_ss];

(* Pinned independent EIP-2537 fixtures, not outputs copied from this code:
   https://github.com/ethereum/EIPs/blob/66cf1f2ba4455873a82a59798baa28684d957528/assets/eip-2537/pairing_check_bls.json *)
Definition pairing_false_input_def:
  pairing_false_input =
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be))
End

Definition pairing_cancel_input_def:
  pairing_cancel_input =
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x0d1b3cc2c7027888be51d9ef691d77bcb679afda66c73f17f9ee3837a55024f78c71363275a75d75d86bab79f74782aa)) ++
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes 0x13fa4d4a0ad8b1ce186ed5061789213d993923066dddaf1040bc3ff59f825c78df74f2d75467e25e0f55f8a00fa030ed))
End

val pairing_false_length = REWRITE_RULE [GSYM pairing_false_input_def]
  (cv_eval ``LENGTH ^(rhs (concl pairing_false_input_def))``);
val pairing_cancel_length = REWRITE_RULE [GSYM pairing_cancel_input_def]
  (cv_eval ``LENGTH ^(rhs (concl pairing_cancel_input_def))``);
val pairing_bn_final_one = REWRITE_RULE [GSYM bn254Theory.poly12_one_def]
  (cv_eval ``bn254$final_exponentiation bn254$poly12_one``);
val pairing_bn_zero_wire =
  EVAL ``bn254_pairing_wire (REPLICATE 192 (0w:word8))``;
Theorem pairing_bn_infinity_wire[local]:
  ecpairing (REPLICATE 192 (0w:word8)) bn254$poly12_one =
    SOME bn254$poly12_one
Proof
  `bn254_pairing_admissible (0,0) ((0,0),(0,0))` by
    (CCONTR_TAC >> fs[bn254Theory.f2zero_def] >>
     mp_tac bn254_pairing_chunk_infinity >>
     simp[bn254_pairing_chunk_def,pairing_bn_zero_wire,
          bn254Theory.f2zero_def]) >>
  mp_tac (Q.INST [`data` |-> `REPLICATE 192 (0w:word8)`,
                  `res` |-> `bn254$poly12_one`,
                  `p` |-> `(0,0)`, `q` |-> `((0,0),(0,0))`]
            bn254_pairing_ecpairing_step) >>
  simp[pairing_bn_zero_wire,bn254_pairing_acc_step_def,
       bn254_pairing_ecpairing_empty,bn254Theory.f2zero_def]
QED

Theorem bls_pairing_published_false:
  bls12381$bls_pairing pairing_false_input = SOME (REPLICATE 32 (0w:word8))
Proof
  simp[pairing_false_input_def] >> CONV_TAC cv_eval
QED

Theorem bls_pairing_published_cancel:
  bls12381$bls_pairing pairing_cancel_input =
    SOME (REPLICATE 31 (0w:word8) ++ [1w])
Proof
  simp[pairing_cancel_input_def] >> CONV_TAC cv_eval
QED

Theorem bls_pairing_infinity_input:
  bls12381$bls_pairing (REPLICATE 384 (0w:word8)) =
    SOME (REPLICATE 31 (0w:word8) ++ [1w])
Proof
  CONV_TAC cv_eval
QED

Theorem bls_pairing_rejection_boundaries:
  bls12381$bls_pairing ([]:word8 list) = NONE /\
  bls12381$bls_pairing (REPLICATE 383 (0w:word8)) = NONE /\
  bls12381$bls_pairing (REPLICATE 385 (0w:word8)) = NONE /\
  bls12381$bls_pairing
    (REPLICATE 127 (0w:word8) ++ [2w] ++ REPLICATE 256 0w) = NONE /\
  bls12381$bls_pairing
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes bls12381_p) ++
     REPLICATE 320 0w) = NONE
Proof
  simp[bls12381_p_def] >> CONV_TAC cv_eval
QED

val pairing_boundary_state_defs =
  [crypto_precompile_observe_def, get_call_data_def, consume_gas_def,
   bind_def, ignore_bind_def, get_current_context_def, return_def,
   assert_def, fail_def, set_current_context_def, set_return_data_def,
   finish_def];

Theorem bls_pairing_false_is_normal_success:
  crypto_precompile_observe precompile_bls_pairing 70299 pairing_false_input =
    (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_bls_pairing 70300 pairing_false_input =
    (INR NONE,70300,REPLICATE 32 (0w:word8))
Proof
  simp ([precompile_bls_pairing_def, bls_pairing_published_false,
         pairing_false_length] @ pairing_boundary_state_defs) >> EVAL_TAC
QED

Theorem bls_pairing_cancel_batch_gas:
  crypto_precompile_observe precompile_bls_pairing 102899 pairing_cancel_input =
    (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_bls_pairing 102900 pairing_cancel_input =
    (INR NONE,102900,REPLICATE 31 (0w:word8) ++ [1w])
Proof
  simp ([precompile_bls_pairing_def, bls_pairing_published_cancel,
         pairing_cancel_length] @ pairing_boundary_state_defs) >> EVAL_TAC
QED

Theorem bls_pairing_paid_invalid_input:
  crypto_precompile_observe precompile_bls_pairing 37700 [] =
    (INR (SOME OutOfGas),37700,[]) /\
  crypto_precompile_observe precompile_bls_pairing 37700 (REPLICATE 383 0w) =
    (INR (SOME OutOfGas),37700,[]) /\
  crypto_precompile_observe precompile_bls_pairing 70300 (REPLICATE 385 0w) =
    (INR (SOME OutOfGas),70300,[]) /\
  crypto_precompile_observe precompile_bls_pairing 70300
    (REPLICATE 127 0w ++ [2w] ++ REPLICATE 256 0w) =
    (INR (SOME OutOfGas),70300,[])
Proof
  simp ([precompile_bls_pairing_def, bls_pairing_rejection_boundaries] @
        pairing_boundary_state_defs) >> EVAL_TAC
QED

Theorem bn_pairing_empty_and_infinity_gas:
  crypto_precompile_observe precompile_ecpairing 44999 [] =
    (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_ecpairing 45000 [] =
    (INR NONE,45000,REPLICATE 31 (0w:word8) ++ [1w]) /\
  crypto_precompile_observe precompile_ecpairing 78999 (REPLICATE 192 0w) =
    (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_ecpairing 79000 (REPLICATE 192 0w) =
    (INR NONE,79000,REPLICATE 31 (0w:word8) ++ [1w])
Proof
  simp ([precompile_ecpairing_def, bn254_pairing_ecpairing_empty,
         pairing_bn_infinity_wire, pairing_bn_final_one] @
        pairing_boundary_state_defs) >> EVAL_TAC
QED

Theorem bn_pairing_malformed_floor_charge:
  crypto_precompile_observe precompile_ecpairing 45000 (REPLICATE 191 0w) =
    (INR (SOME OutOfGas),45000,[]) /\
  crypto_precompile_observe precompile_ecpairing 79000 (REPLICATE 193 0w) =
    (INR (SOME OutOfGas),79000,[])
Proof
  simp ([precompile_ecpairing_def] @ pairing_boundary_state_defs) >> EVAL_TAC
QED
