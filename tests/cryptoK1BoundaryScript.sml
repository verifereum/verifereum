(* secp256k1 recovery vectors and EVM wire/gas regression theorems.
   k1_ecrecover_secret_one and k1_ecrecover_high_s recover the same address;
   k1_ecrecover_infinity, k1_ecrecover_nonresidue and invalid-parameter
   theorems check rejection. k1_precompile_2999 and k1_precompile_charged
   expose the 3000 gas boundary; k1_precompile_right_padding and
   k1_precompile_ignored_suffix cover arbitrary padded/truncated inputs.
   k1_precompile_existing_return_data checks normal rejection preserves
   an old buffer. Numeric vectors supplement, not replace, general recovery. *)

Theory cryptoK1Boundary
Ancestors
  vfmEcrecoverCorrectness vfmExecution vfmContext vfmBuffer vfmTypes
  secp256k1 cryptoBytes cryptoHashInterface list rich_list arithmetic words
  byte cv_std
Libs
  wordsLib cv_transLib

val _ = Parse.hide "r";
val _ = Parse.hide "s";

Definition k1_boundary_address_def:
  k1_boundary_address : address = 0x7e5f4552091a69125d5dfcb7b8c2659029395bdfw
End

Definition k1_boundary_input_def:
  k1_boundary_input h v rr ss =
    PAD_LEFT 0w 32 (num_to_be_bytes h) ++
    PAD_LEFT 0w 32 (num_to_be_bytes v) ++
    PAD_LEFT 0w 32 (num_to_be_bytes rr) ++
    PAD_LEFT 0w 32 (num_to_be_bytes ss)
End

Definition k1_precompile_observe_def:
  k1_precompile_observe limit input =
    let c = (ARB:context) with <|
      gasUsed := 0; returnData := [];
      msgParams := (ARB:message_parameters) with <|
        gasLimit := limit; data := buffer_of_list input |> |> in
    let st = (ARB:execution_state) with contexts := [(c,ARB)] in
    let (result,t) =
      (precompile_ecrecover : execution_state -> unit execution_result) st in
    (result, (FST (HD t.contexts)).gasUsed,
             (FST (HD t.contexts)).returnData)
End

(* Secret = nonce = 1, hash = 0.  These execute the real inverse, square
   root, signed GLV multiplication, serialization and Keccak code.  Only
   the typed word/natural boundary is normalized before cv_eval. *)
Theorem k1_ecrecover_secret_one:
  ecrecover (0w:bytes32) 27 secp256k1Gx secp256k1Gx =
  SOME k1_boundary_address
Proof
  simp[k1_boundary_address_def, ecrecover_def, secp256k1Gx_def,
       secp256k1N_def, recoverPoint_def, LET_THM,
       GSYM word_of_bytes_be_def, word_of_bytes_be_eq_num_of_bytes,
       n2w_11, dividesTheory.compute_divides] >>
  CONV_TAC (DEPTH_CONV wordsLib.SIZES_CONV) >> CONV_TAC cv_eval
QED

Theorem k1_ecrecover_high_s:
  ecrecover (0w:bytes32) 28 secp256k1Gx (secp256k1N - secp256k1Gx) =
  SOME k1_boundary_address
Proof
  simp[k1_boundary_address_def, ecrecover_def, secp256k1Gx_def,
       secp256k1N_def, recoverPoint_def, LET_THM,
       GSYM word_of_bytes_be_def, word_of_bytes_be_eq_num_of_bytes,
       n2w_11, dividesTheory.compute_divides] >>
  CONV_TAC (DEPTH_CONV wordsLib.SIZES_CONV) >> CONV_TAC cv_eval
QED

Theorem k1_recoverPoint_infinity_z:
  SND (SND (recoverPoint secp256k1Gx 1 0 (1w:bytes32))) = 0
Proof
  simp[recoverPoint_def, secp256k1Gx_def, secp256k1N_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV wordsLib.SIZES_CONV) >> CONV_TAC cv_eval
QED

Theorem k1_ecrecover_infinity:
  ecrecover (1w:bytes32) 27 secp256k1Gx 1 = NONE
Proof
  simp[ecrecover_def, k1_recoverPoint_infinity_z]
QED

Theorem k1_boundary_nonresidue:
  secp256k1$fleg (secp256k1$weierstrassEquation 5) = secp256k1P - 1
Proof
  CONV_TAC cv_eval
QED

Theorem k1_ecrecover_nonresidue:
  ecrecover (0w:bytes32) 27 5 1 = NONE
Proof
  simp[ecrecover_def, k1_boundary_nonresidue, secp256k1P_def, secp256k1N_def]
QED

Theorem k1_ecrecover_invalid_v:
  ecrecover (0w:bytes32) 0 secp256k1Gx secp256k1Gx = NONE /\
  ecrecover (0w:bytes32) 26 secp256k1Gx secp256k1Gx = NONE /\
  ecrecover (0w:bytes32) 29 secp256k1Gx secp256k1Gx = NONE /\
  ecrecover (0w:bytes32) 255 secp256k1Gx secp256k1Gx = NONE
Proof
  simp[ecrecover_def]
QED

Theorem k1_ecrecover_invalid_scalars:
  ecrecover (0w:bytes32) 27 0 secp256k1Gx = NONE /\
  ecrecover (0w:bytes32) 27 secp256k1N secp256k1Gx = NONE /\
  ecrecover (0w:bytes32) 27 secp256k1Gx 0 = NONE /\
  ecrecover (0w:bytes32) 27 secp256k1Gx secp256k1N = NONE
Proof
  simp[ecrecover_def]
QED

Theorem k1_boundary_ranges:
  secp256k1Gx < 256 ** 32 /\ secp256k1N < 256 ** 32 /\
  secp256k1N - secp256k1Gx < 256 ** 32
Proof
  EVAL_TAC
QED

Theorem k1_boundary_high_s:
  0 < secp256k1Gx /\ secp256k1Gx < secp256k1N /\
  secp256k1N DIV 2 < secp256k1N - secp256k1Gx /\
  secp256k1N - secp256k1Gx < secp256k1N
Proof
  EVAL_TAC
QED

Theorem k1_precompile_2999:
  k1_precompile_observe 2999 input = (INR (SOME OutOfGas),0,[])
Proof
  simp[k1_precompile_observe_def, precompile_ecrecover_def,
       get_call_data_def, consume_gas_def, bind_def, ignore_bind_def,
       get_current_context_def, return_def, assert_def, fail_def,
       set_current_context_def]
QED

Theorem k1_precompile_charged:
  k1_precompile_observe 3000 input =
    (INR NONE,3000,
      case ecrecover (k1_input_hash input) (k1_input_word 32 input)
        (k1_input_word 64 input) (k1_input_word 96 input) of
        NONE => []
      | SOME addr => PAD_LEFT 0w 32 (word_to_bytes addr T))
Proof
  Cases_on `ecrecover (k1_input_hash input) (k1_input_word 32 input)
    (k1_input_word 64 input) (k1_input_word 96 input)` >>
  fs[k1_input_hash_def, k1_input_word_def] >>
  rw[k1_precompile_observe_def, k1_input_hash_def, k1_input_word_def,
     precompile_ecrecover_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, set_return_data_def,
     finish_def] >> gvs[]
QED

Theorem k1_precompile_input:
  !h v rr ss:num.
    h < 256 ** 32 /\ v < 256 ** 32 /\
    rr < 256 ** 32 /\ ss < 256 ** 32 ==>
    k1_precompile_observe 3000 (k1_boundary_input h v rr ss) =
      (INR NONE,3000,
        case ecrecover (n2w h:bytes32) v rr ss of
          NONE => []
        | SOME addr => PAD_LEFT 0w 32 (word_to_bytes addr T))
Proof
  rpt strip_tac >>
  simp[k1_precompile_charged, k1_boundary_input_def,
       k1_input_hash_def, k1_input_word_def, take_pad_0_def, PAD_RIGHT,
       padded_be_bytes_length, TAKE_APPEND, DROP_APPEND,
       word256_of_padded_be_bytes] >>
  simp[TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG,
       padded_be_bytes_length, word256_of_padded_be_bytes]
QED

Theorem k1_precompile_secret_one:
  k1_precompile_observe 3000
    (k1_boundary_input 0 27 secp256k1Gx secp256k1Gx) =
    (INR NONE,3000,PAD_LEFT 0w 32 (word_to_bytes k1_boundary_address T))
Proof
  simp[k1_precompile_input, k1_boundary_ranges, k1_ecrecover_secret_one]
QED

Theorem k1_precompile_high_s:
  k1_precompile_observe 3000
    (k1_boundary_input 0 28 secp256k1Gx (secp256k1N - secp256k1Gx)) =
    (INR NONE,3000,PAD_LEFT 0w 32 (word_to_bytes k1_boundary_address T))
Proof
  simp[k1_precompile_input, k1_boundary_ranges, k1_ecrecover_high_s]
QED

Theorem k1_precompile_infinity:
  k1_precompile_observe 3000 (k1_boundary_input 1 27 secp256k1Gx 1) =
    (INR NONE,3000,[])
Proof
  simp[k1_precompile_input, k1_boundary_ranges, k1_ecrecover_infinity]
QED

Theorem k1_precompile_nonresidue:
  k1_precompile_observe 3000 (k1_boundary_input 0 27 5 1) =
    (INR NONE,3000,[])
Proof
  simp[k1_precompile_input, k1_ecrecover_nonresidue]
QED

Theorem k1_precompile_invalid_v_scalars:
  k1_precompile_observe 3000
    (k1_boundary_input 0 26 secp256k1Gx secp256k1Gx) = (INR NONE,3000,[]) /\
  k1_precompile_observe 3000
    (k1_boundary_input 0 29 secp256k1Gx secp256k1Gx) = (INR NONE,3000,[]) /\
  k1_precompile_observe 3000
    (k1_boundary_input 0 27 0 secp256k1Gx) = (INR NONE,3000,[]) /\
  k1_precompile_observe 3000
    (k1_boundary_input 0 27 secp256k1N secp256k1Gx) = (INR NONE,3000,[]) /\
  k1_precompile_observe 3000
    (k1_boundary_input 0 27 secp256k1Gx 0) = (INR NONE,3000,[]) /\
  k1_precompile_observe 3000
    (k1_boundary_input 0 27 secp256k1Gx secp256k1N) = (INR NONE,3000,[])
Proof
  simp[k1_precompile_input, k1_boundary_ranges,
       k1_ecrecover_invalid_v, k1_ecrecover_invalid_scalars]
QED

Theorem k1_precompile_empty:
  k1_precompile_observe 3000 [] = (INR NONE,3000,[])
Proof
  simp[k1_precompile_charged, k1_input_hash_def, k1_input_word_def,
       take_pad_0_def, PAD_RIGHT, ecrecover_def, num_of_be_bytes_def,
       numposrepTheory.l2n_def]
QED

Theorem k1_precompile_ignored_suffix:
  128 <= LENGTH input ==>
  k1_precompile_observe 3000 (input ++ suffix) =
  k1_precompile_observe 3000 input
Proof
  strip_tac >>
  `32 <= LENGTH input /\ 32 + 32 <= LENGTH input /\
   64 + 32 <= LENGTH input /\ 96 + 32 <= LENGTH input` by decide_tac >>
  simp[k1_precompile_charged, k1_input_word_suffix, k1_input_hash_suffix]
QED

Theorem k1_precompile_right_padding:
  k1_precompile_observe 3000 (take_pad_0 128 input) =
  k1_precompile_observe 3000 input
Proof
  simp[k1_precompile_charged, k1_input_hash_normalize,
       k1_input_word_normalize]
QED

Theorem k1_precompile_valid_suffix:
  k1_precompile_observe 3000
    (k1_boundary_input 0 27 secp256k1Gx secp256k1Gx ++ [255w;66w]) =
    (INR NONE,3000,PAD_LEFT 0w 32 (word_to_bytes k1_boundary_address T))
Proof
  `LENGTH (k1_boundary_input 0 27 secp256k1Gx secp256k1Gx) = 128` by
    simp[k1_boundary_input_def, padded_be_bytes_length, k1_boundary_ranges] >>
  simp[k1_precompile_ignored_suffix, k1_precompile_secret_one]
QED

(* Dropping a terminal zero from s=256 leaves a 127-byte input.  Its
   right-padded scalar is still 256, not one and not a length rejection. *)
Theorem k1_partial_word_padding:
  take_pad_0 128 (TAKE 127 (k1_boundary_input 0 27 secp256k1Gx 256)) =
  k1_boundary_input 0 27 secp256k1Gx 256
Proof
  EVAL_TAC
QED

Theorem k1_precompile_partial_word:
  k1_precompile_observe 3000
    (TAKE 127 (k1_boundary_input 0 27 secp256k1Gx 256)) =
  k1_precompile_observe 3000 (k1_boundary_input 0 27 secp256k1Gx 256)
Proof
  metis_tac[k1_precompile_right_padding, k1_partial_word_padding]
QED

Theorem k1_partial_word_decoding:
  w2n (k1_input_hash
    (TAKE 127 (k1_boundary_input 0 27 secp256k1Gx 256))) = 0 /\
  k1_input_word 32 (TAKE 127 (k1_boundary_input 0 27 secp256k1Gx 256)) = 27 /\
  k1_input_word 64 (TAKE 127 (k1_boundary_input 0 27 secp256k1Gx 256)) =
    secp256k1Gx /\
  k1_input_word 96 (TAKE 127 (k1_boundary_input 0 27 secp256k1Gx 256)) = 256
Proof
  PURE_REWRITE_TAC [k1_input_hash_numeric] >> EVAL_TAC
QED

Theorem k1_precompile_existing_return_data:
  st.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.data = buffer_of_list [] /\
  ctxt.msgParams.gasLimit = 3000 /\ ctxt.gasUsed = 0 /\
  ctxt.returnData = [7w;8w] ==>
  precompile_ecrecover st =
    (INR NONE,
     st with contexts := ((ctxt with gasUsed := 3000),rb)::rest)
Proof
  rw[precompile_ecrecover_def, get_call_data_def, consume_gas_def,
     bind_def, ignore_bind_def, get_current_context_def, return_def,
     assert_def, fail_def, set_current_context_def, finish_def,
     take_pad_0_def, PAD_RIGHT, ecrecover_def,
     num_of_be_bytes_def, numposrepTheory.l2n_def] >>
  simp[execution_state_component_equality, context_component_equality]
QED
