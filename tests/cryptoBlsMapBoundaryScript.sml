(* Concrete EIP-2537 map-to-curve published vectors and boundary regressions.
   bls_map_g1_published_vector and bls_map_g2_published_vector check exact
   output bytes; bls_map_g1_input_boundaries and bls_map_g2_input_boundaries
   reject wrong widths and noncanonical field components.
   bls_map_g1_gas_boundaries and bls_map_g2_gas_boundaries distinguish
   unpaid gas failure from paid malformed-input rejection at 5500/23800.
   These examples test field maps, not hash-to-curve. *)

Theory cryptoBlsMapBoundary
Ancestors
  bls12381 vfmBlsMapG1Correctness cryptoPrecompileBoundary
  vfmExecution vfmContext vfmBuffer vfmTypes namedPrimes arithmetic words byte list
Libs
  wordsLib cv_transLib

(* CV's polymorphic byte conversions need fixed word dimensions reduced. *)
val _ = augment_srw_ss [wordsLib.SIZES_ss];

(* Single-field-element vector0, not a byte-string hash-to-curve vector:
   https://github.com/ethereum/EIPs/blob/66cf1f2ba4455873a82a59798baa28684d957528/assets/eip-2537/map_fp_to_G1_bls.json *)
Definition bls_map_boundary_input_def:
  bls_map_boundary_input = PAD_LEFT (0w:word8) 64 (num_to_be_bytes
    0x156c8a6a2c184569d69a76be144b5cdc5141d2d2ca4fe341f011e25e3969c55ad9e9b9ce2eb833c81a908e5fa4ac5f03)
End

Definition bls_map_boundary_output_def:
  bls_map_boundary_output =
    PAD_LEFT (0w:word8) 64 (num_to_be_bytes
      0x184bb665c37ff561a89ec2122dd343f20e0f4cbcaec84e3c3052ea81d1834e192c426074b02ed3dca4e7676ce4ce48ba) ++
    PAD_LEFT (0w:word8) 64 (num_to_be_bytes
      0x04407b8d35af4dacc809927071fc0405218f1401a6d15af775810e4e460064bcc9468beeba82fdc751be70476c888bf3)
End

Theorem bls_map_g1_published_vector:
  bls12381$bls_map_fp_to_g1 bls_map_boundary_input =
    SOME bls_map_boundary_output
Proof
  simp[bls_map_boundary_input_def, bls_map_boundary_output_def] >>
  CONV_TAC cv_eval
QED

Theorem bls_map_g1_input_boundaries:
  bls12381$bls_map_fp_to_g1 (REPLICATE 63 (0w:word8)) = (NONE:word8 list option) /\
  bls12381$bls_map_fp_to_g1 (REPLICATE 65 (0w:word8)) = (NONE:word8 list option) /\
  bls12381$bls_map_fp_to_g1
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes bls12381_p)) = (NONE:word8 list option) /\
  bls12381$bls_map_fp_to_g1
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes (2 ** 384))) = (NONE:word8 list option)
Proof
  simp[bls12381_p_def] >> CONV_TAC cv_eval
QED

val bls_map_boundary_state_defs =
  [crypto_precompile_observe_def, get_call_data_def, consume_gas_def,
   bind_def, ignore_bind_def, get_current_context_def, return_def,
   assert_def, fail_def, set_current_context_def, set_return_data_def,
   finish_def];

Theorem bls_map_g1_gas_boundaries:
  crypto_precompile_observe precompile_bls_map_fp_to_g1 5499
    bls_map_boundary_input = (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_bls_map_fp_to_g1 5500
    bls_map_boundary_input = (INR NONE,5500,bls_map_boundary_output) /\
  crypto_precompile_observe precompile_bls_map_fp_to_g1 5500
    (REPLICATE 63 0w) = (INR (SOME OutOfGas),5500,[])
Proof
  simp ([precompile_bls_map_fp_to_g1_def,
         bls_map_g1_published_vector, bls_map_g1_input_boundaries] @
        bls_map_boundary_state_defs) >> EVAL_TAC
QED

(* Vector0 from the same pinned Ethereum fixture set, map_fp2_to_G2_bls.json.
   Both input and output serialize c0 before c1. This is not EIP-197 order. *)
Definition bls_map_g2_boundary_input_def:
  bls_map_g2_boundary_input =
    PAD_LEFT (0w:word8) 64 (num_to_be_bytes
      0x07355d25caf6e7f2f0cb2812ca0e513bd026ed09dda65b177500fa31714e09ea0ded3a078b526bed3307f804d4b93b04) ++
    PAD_LEFT (0w:word8) 64 (num_to_be_bytes
      0x02829ce3c021339ccb5caf3e187f6370e1e2a311dec9b75363117063ab2015603ff52c3d3b98f19c2f65575e99e8b78c)
End

Definition bls_map_g2_boundary_output_def:
  bls_map_g2_boundary_output =
    PAD_LEFT (0w:word8) 64 (num_to_be_bytes
      0x00e7f4568a82b4b7dc1f14c6aaa055edf51502319c723c4dc2688c7fe5944c213f510328082396515734b6612c4e7bb7) ++
    PAD_LEFT (0w:word8) 64 (num_to_be_bytes
      0x126b855e9e69b1f691f816e48ac6977664d24d99f8724868a184186469ddfd4617367e94527d4b74fc86413483afb35b) ++
    PAD_LEFT (0w:word8) 64 (num_to_be_bytes
      0x0caead0fd7b6176c01436833c79d305c78be307da5f6af6c133c47311def6ff1e0babf57a0fb5539fce7ee12407b0a42) ++
    PAD_LEFT (0w:word8) 64 (num_to_be_bytes
      0x1498aadcf7ae2b345243e281ae076df6de84455d766ab6fcdaad71fab60abb2e8b980a440043cd305db09d283c895e3d)
End

Theorem bls_map_g2_published_vector:
  bls12381$bls_map_fp2_to_g2 bls_map_g2_boundary_input =
    SOME bls_map_g2_boundary_output
Proof
  simp[bls_map_g2_boundary_input_def, bls_map_g2_boundary_output_def] >>
  CONV_TAC cv_eval
QED

Theorem bls_map_g2_input_boundaries:
  bls12381$bls_map_fp2_to_g2 (REPLICATE 127 (0w:word8)) = (NONE:word8 list option) /\
  bls12381$bls_map_fp2_to_g2 (REPLICATE 129 (0w:word8)) = (NONE:word8 list option) /\
  bls12381$bls_map_fp2_to_g2
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes bls12381_p) ++
     REPLICATE 64 0w) = (NONE:word8 list option) /\
  bls12381$bls_map_fp2_to_g2
    (REPLICATE 64 (0w:word8) ++
     PAD_LEFT 0w 64 (num_to_be_bytes bls12381_p)) = (NONE:word8 list option) /\
  bls12381$bls_map_fp2_to_g2
    (PAD_LEFT (0w:word8) 64 (num_to_be_bytes (2 ** 384)) ++
     REPLICATE 64 0w) = (NONE:word8 list option)
Proof
  simp[bls12381_p_def] >> CONV_TAC cv_eval
QED

Theorem bls_map_g2_gas_boundaries:
  crypto_precompile_observe precompile_bls_map_fp2_to_g2 23799
    bls_map_g2_boundary_input = (INR (SOME OutOfGas),0,[]) /\
  crypto_precompile_observe precompile_bls_map_fp2_to_g2 23800
    bls_map_g2_boundary_input = (INR NONE,23800,bls_map_g2_boundary_output) /\
  crypto_precompile_observe precompile_bls_map_fp2_to_g2 23800
    (REPLICATE 127 0w) = (INR (SOME OutOfGas),23800,[])
Proof
  simp ([precompile_bls_map_fp2_to_g2_def,
         bls_map_g2_published_vector, bls_map_g2_input_boundaries] @
        bls_map_boundary_state_defs) >> EVAL_TAC
QED
